{-# OPTIONS --safe --without-K #-}
-- Evaluation of Stepanov's auxiliary polynomial for y^m = f(x) and of its Hasse derivatives at points of F_q.
--
-- Setting. F = Fin q, q = N + 1, is a field in the form of `LinearAlgebra.WideKernel`; f ∈ F[X]. For exponents
-- n_i, i < m, and grids w i : Fin L → Fin K → F let
--     Wm w = Σ_{i<m} Σ_{l<L} Σ_{j<K} w i l j · f^(n_i) X^j X^(l q).
-- Suppose that for k < M the clearing identities f^k H_k(f^(n_i) X^j) = f^(n_i) B_{i,k,j} hold (they do for
-- k ≤ n_i, by `Algebra.Polynomial.HasseClearing`, and for n_i = 0 with B = f^k H_k(X^j)).
--
-- Result (`low-eval`). For M ≤ q, k < M, and x ∈ F with f(x)^(n_i) = c_i for all i,
--     f(x)^k · (H_k Wm w)(x) = (Σ_i Σ_l Σ_j w i l j · P i l j k)(x),   P i l j k = c_i · (B_{i,k,j} X^l).
--
-- Proof. H_k is additive and homogeneous, H_k(g X^(l q)) = H_k g · X^(l q) for k < q, evaluation is a ring
-- homomorphism, and x^(l q) = x^l in F_q.
--
-- Source: W. M. Schmidt, Equations over Finite Fields: An Elementary Approach, LNM 536, Ch. I §3 and Ch. II.
-- The case m = 2 is `Curves.StepanovEvaluation`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Curves.StepanovEvaluationMany {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)}
  {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
open import Algebra.Polynomial.DegreeBound isField using (Below)
open import Algebra.Polynomial.HasseDeriv isField using (hasse; hasse-+; hasse-·; hasse-[]; hasse-cong)
import Algebra.Polynomial.HasseClearing isField as HC
import Algebra.Polynomial.HasseFrobenius isField as HF
import LinearAlgebra.FiniteFieldBinomial isField inverse nontrivial as FFB
import LinearAlgebra.FiniteFieldFrobenius isField inverse nontrivial as FFF
open import Polynomial.ListTaylor Ring using (pow)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Ring) using (_^_; ^-homo-*)
import Polynomial.IntegerSolver as IS
open import Data.Nat.Base as ℕ using (_*_; _≤_; _<_)
import Data.Nat.Properties as ℕP
open import Data.Integer.Base using (+_)
open import Data.Fin.Base as Fin using (toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.List.Base using (foldr; replicate; [])
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Properties.Monoid.Sum (CommutativeRing.+-monoid Ring) using () renaming (sum to sumF)
open import Algebra.Properties.Monoid.Sum (CommutativeRing.+-monoid polyRing) using () renaming (sum to sumP)
import Curves.FinSumHom (CommutativeRing.+-monoid Ring) as SF
import Curves.FinSumHom (CommutativeRing.+-monoid polyRing) as SP
open SF.Into (CommutativeRing.+-monoid Ring) using () renaming (sum-hom to sumF-hom)
open SP.Into (CommutativeRing.+-monoid Ring) using () renaming (sum-hom to sumP→F)
open SP.Into (CommutativeRing.+-monoid polyRing) using () renaming (sum-hom to sumP-hom)
private
  module F = CommutativeRing Ring
  module FS = IS Ring

q : ℕ
q = suc N

------------------------------------------------------------------------
-- Powers in F_q.

pow-foldr : ∀ n a → a ^ n ≡ foldr _⊗_ 𝟙 (replicate n a)
pow-foldr ℕ.zero a = refl
pow-foldr (suc n) a = cong (a ⊗_) (pow-foldr n a)

fermat : ∀ a → a ^ q ≡ a
fermat a = trans (pow-foldr q a) (FFF.frobenius a)

pow-q : ∀ a l → a ^ (l * q) ≡ a ^ l
pow-q a ℕ.zero = refl
pow-q a (suc l) = trans (^-homo-* a q (l * q)) (cong₂ _⊗_ (fermat a) (pow-q a l))

eval-pow : ∀ p n x → eval (pow p n) x ≡ eval p x ^ n
eval-pow p ℕ.zero x = eval-const 𝟙 x
eval-pow p (suc n) x = trans (eval-* p (pow p n) x) (cong (eval p x ⊗_) (eval-pow p n x))

eval-X : ∀ x → eval X x ≡ x
eval-X x = FS.solve 1 (λ x → FS.con (+ 0) FS.:+ x FS.:* (FS.con (+ 1) FS.:+ x FS.:* FS.con (+ 0)) FS.:= x) refl x

eval-X-pow : ∀ n x → eval (pow X n) x ≡ x ^ n
eval-X-pow n x = trans (eval-pow X n x) (cong (_^ n) (eval-X x))

------------------------------------------------------------------------
-- Sums.

sum2 : ∀ {L K} → (Fin L → Fin K → Fin q) → Fin q
sum2 g = sumF λ l → sumF λ j → g l j

scale-sum : ∀ {n} a (g : Fin n → Fin q) → a ⊗ sumF g ≡ sumF (λ i → a ⊗ g i)
scale-sum a g = sumF-hom (a ⊗_) (F.zeroʳ a) (F.distribˡ a) g

scale-sum2 : ∀ {L K} a (g : Fin L → Fin K → Fin q) → a ⊗ sum2 g ≡ sum2 (λ l j → a ⊗ g l j)
scale-sum2 a g = trans (scale-sum a (λ l → sumF λ j → g l j)) (SF.sum-cong λ l → scale-sum a (λ j → g l j))

eval-sum : ∀ x {n} (g : Fin n → Poly) → eval (sumP g) x ≡ sumF λ i → eval (g i) x
eval-sum x g = sumP→F (λ p → eval p x) (eval-zero x (≈-refl {[]})) (λ p r → eval-+ p r x) g

eval-sum2 : ∀ x {L K} (p : Fin L → Fin K → Poly) →
  eval (sumP λ l → sumP λ j → p l j) x ≡ sum2 λ l j → eval (p l j) x
eval-sum2 x p = trans (eval-sum x (λ l → sumP λ j → p l j)) (SF.sum-cong λ l → eval-sum x (λ j → p l j))

eval-hasse-sum : ∀ k x {n} (g : Fin n → Poly) → eval (hasse k (sumP g)) x ≡ sumF λ i → eval (hasse k (g i)) x
eval-hasse-sum k x g = sumP→F (λ p → eval (hasse k p) x) (eval-zero x (hasse-[] k))
  (λ p r → trans (eval-cong x (hasse-+ k p r)) (eval-+ (hasse k p) (hasse k r) x)) g

eval-hasse-sum2 : ∀ k x {L K} (p : Fin L → Fin K → Poly) →
  eval (hasse k (sumP λ l → sumP λ j → p l j)) x ≡ sum2 λ l j → eval (hasse k (p l j)) x
eval-hasse-sum2 k x p = trans (eval-hasse-sum k x (λ l → sumP λ j → p l j)) (SF.sum-cong λ l → eval-hasse-sum k x (λ j → p l j))

------------------------------------------------------------------------
-- One term.

van : _
van = FFB.finite-field-binomial-vanishing

-- (H_k (a · g X^(l q)))(x) = a · (H_k g)(x) · x^l, for k < q.
eval-term : ∀ k x l a g → k < q → eval (hasse k (a · (g *ₚ pow X (l * q)))) x ≡ a ⊗ (eval (hasse k g) x ⊗ (x ^ l))
eval-term k x l a g k<q =
  trans (eval-cong x (hasse-· a k (g *ₚ pow X (l * q)))) (trans (eval-· a (hasse k (g *ₚ pow X (l * q))) x)
    (cong (a ⊗_) (trans (eval-cong x (HF.hasse-mul-X-pow-q van k g l k<q))
      (trans (eval-* (hasse k g) (pow X (l * q)) x)
        (cong (eval (hasse k g) x ⊗_) (trans (eval-X-pow (l * q) x) (pow-q x l)))))))

------------------------------------------------------------------------
-- The auxiliary polynomial.

-- The part of Wm with exponent e.
Wn : ∀ {L K} → Poly → ℕ → (Fin L → Fin K → Fin q) → Poly
Wn f e g = sumP λ l → sumP λ j → g l j · ((pow f e *ₚ pow X (toℕ j)) *ₚ pow X (toℕ l * q))

module _ (f : Poly) (m : ℕ) (n : Fin m → ℕ) (c : Fin m → Fin q) (B : Fin m → ℕ → ℕ → Poly) where

  Wm : ∀ {L K} → (Fin m → Fin L → Fin K → Fin q) → Poly
  Wm w = sumP λ i → Wn f (n i) (w i)

  module Grids {L K M : ℕ} (M≤q : M ℕ.≤ q)
    (clr : ∀ i k j → k < M → pow f k *ₚ hasse k (pow f (n i) *ₚ pow X j) ≈ₚ pow f (n i) *ₚ B i k j) where

    k<q : ∀ (k : Fin M) → toℕ k < q
    k<q k = ℕP.<-≤-trans (toℕ<n k) M≤q

    P : Fin m → Fin L → Fin K → Fin M → Poly
    P i l j k = c i · (B i (toℕ k) (toℕ j) *ₚ pow X (toℕ l))

    sum2-cong′ : ∀ {g h : Fin L → Fin K → Fin q} → (∀ l j → g l j ≡ h l j) → sum2 g ≡ sum2 h
    sum2-cong′ e = SF.sum-cong λ l → SF.sum-cong λ j → e l j

    mult-assoc : ∀ fk a H xl → fk ⊗ (a ⊗ (H ⊗ xl)) ≡ a ⊗ ((fk ⊗ H) ⊗ xl)
    mult-assoc = FS.solve 4 (λ fk a H xl → fk FS.:* (a FS.:* (H FS.:* xl)) FS.:= a FS.:* ((fk FS.:* H) FS.:* xl)) refl

    mult-assoc′ : ∀ a c b xl → a ⊗ ((c ⊗ b) ⊗ xl) ≡ a ⊗ (c ⊗ (b ⊗ xl))
    mult-assoc′ = FS.solve 4 (λ a c b xl → a FS.:* ((c FS.:* b) FS.:* xl) FS.:= a FS.:* (c FS.:* (b FS.:* xl))) refl

    eval-P : ∀ a (i : Fin m) (k : Fin M) (l : Fin L) (j : Fin K) x → eval (a · P i l j k) x ≡ a ⊗ (c i ⊗ (eval (B i (toℕ k) (toℕ j)) x ⊗ (x ^ toℕ l)))
    eval-P a i k l j x = trans (eval-· a (P i l j k) x) (cong (a ⊗_)
      (trans (eval-· (c i) (B i (toℕ k) (toℕ j) *ₚ pow X (toℕ l)) x)
        (cong (c i ⊗_) (trans (eval-* (B i (toℕ k) (toℕ j)) (pow X (toℕ l)) x)
          (cong (eval (B i (toℕ k) (toℕ j)) x ⊗_) (eval-X-pow (toℕ l) x))))))

    clear-eval : ∀ (i : Fin m) (k : Fin M) j x → toℕ k < M → eval f x ^ n i ≡ c i →
      eval (pow f (toℕ k)) x ⊗ eval (hasse (toℕ k) (pow f (n i) *ₚ pow X j)) x ≡ c i ⊗ eval (B i (toℕ k) j) x
    clear-eval i k j x k<M h =
      trans (sym (eval-* (pow f (toℕ k)) (hasse (toℕ k) (pow f (n i) *ₚ pow X j)) x))
        (trans (eval-cong x (clr i (toℕ k) j k<M))
          (trans (eval-* (pow f (n i)) (B i (toℕ k) j) x) (cong (_⊗ eval (B i (toℕ k) j) x) (trans (eval-pow f (n i) x) h))))

    low-n : ∀ (i : Fin m) (w : Fin L → Fin K → Fin q) (k : Fin M) x → eval f x ^ n i ≡ c i →
      eval (pow f (toℕ k)) x ⊗ eval (hasse (toℕ k) (Wn f (n i) w)) x ≡ eval (sumP λ l → sumP λ j → w l j · P i l j k) x
    low-n i w k x h = trans (cong (fk ⊗_) (eval-hasse-sum2 (toℕ k) x T))
      (trans (scale-sum2 fk (λ l j → eval (hasse (toℕ k) (T l j)) x))
        (trans (sum2-cong′ pointwise) (sym (eval-sum2 x (λ l j → w l j · P i l j k)))))
      where
      fk = eval (pow f (toℕ k)) x
      T : Fin L → Fin K → Poly
      T l j = w l j · ((pow f (n i) *ₚ pow X (toℕ j)) *ₚ pow X (toℕ l * q))
      pointwise : ∀ l j → fk ⊗ eval (hasse (toℕ k) (T l j)) x ≡ eval (w l j · P i l j k) x
      pointwise l j = trans (cong (fk ⊗_) (eval-term (toℕ k) x (toℕ l) (w l j) (pow f (n i) *ₚ pow X (toℕ j)) (k<q k)))
        (trans (mult-assoc fk (w l j) (eval (hasse (toℕ k) (pow f (n i) *ₚ pow X (toℕ j))) x) (x ^ toℕ l))
          (trans (cong (λ t → w l j ⊗ (t ⊗ (x ^ toℕ l))) (clear-eval i k (toℕ j) x (toℕ<n k) h))
            (trans (mult-assoc′ (w l j) (c i) (eval (B i (toℕ k) (toℕ j)) x) (x ^ toℕ l))
              (sym (eval-P (w l j) i k l j x)))))

    low-eval : ∀ (w : Fin m → Fin L → Fin K → Fin q) (k : Fin M) x → (∀ i → eval f x ^ n i ≡ c i) →
      eval (pow f (toℕ k) *ₚ hasse (toℕ k) (Wm w)) x ≡
      eval (sumP λ i → sumP λ l → sumP λ j → w i l j · P i l j k) x
    low-eval w k x h =
      trans (eval-* (pow f (toℕ k)) (hasse (toℕ k) (Wm w)) x)
        (trans (cong (eval (pow f (toℕ k)) x ⊗_) (eval-hasse-sum (toℕ k) x (λ i → Wn f (n i) (w i))))
          (trans (scale-sum (eval (pow f (toℕ k)) x) (λ i → eval (hasse (toℕ k) (Wn f (n i) (w i))) x))
            (trans (SF.sum-cong λ i → low-n i (w i) k x (h i))
              (sym (eval-sum x (λ i → sumP λ l → sumP λ j → w i l j · P i l j k))))))
