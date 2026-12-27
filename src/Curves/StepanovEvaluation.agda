{-# OPTIONS --safe --without-K #-}
-- Evaluation of the Stepanov auxiliary polynomial and its Hasse derivatives at points of F_q.
--
-- Setting. F = Fin q, q = 2E + 1, is a field in the form of `LinearAlgebra.WideKernel`; f ∈ F[X] has degree below
-- d + 1 and c ∈ F. For grids of scalars u, v : Fin L → Fin K → F let
--     Wu u = Σ_{l<L} Σ_{j<K} u l j · X^j X^(l q),
--     Wv v = Σ_{l<L} Σ_{j<K} v l j · f^E X^j X^(l q),
--     W = Wu u + Wv v,
-- that is W = Σ_l (U_l + f^E V_l)(X) X^(l q) with U_l = Σ_j u l j X^j and V_l = Σ_j v l j X^j.
--
-- Result (`low-eval`). For k ≤ E and every x ∈ F with f(x)^E = c,
--     f(x)^k · (H_k W)(x) = (low_k)(x),
--     low_k = Σ_l Σ_j u l j · (f^k H_k(X^j)) X^l  +  Σ_l Σ_j v l j · c · B_{k,j} X^l,
-- where f^k H_k(f^E X^j) = f^E B_{k,j} is the clearing identity of `Algebra.Polynomial.HasseClearing`. The right
-- side is linear in (u, v) with polynomial coefficients `Pᵤ`, `Pᵥ` of degree below M d + K + L.
--
-- Proof. H_k is additive and A-homogeneous (`hasse-+`, `hasse-·`), and H_k (g X^(l q)) = H_k g · X^(l q) for
-- k < q (`hasse-mul-X-pow-q`). Evaluation is a ring homomorphism, x^q = x in F, so x^(l q) = x^l. The clearing
-- identity evaluated at x gives f(x)^k (H_k (f^E X^j))(x) = c · B_{k,j}(x).
--
-- Source: Lean `stepanov_auxiliary_poly` and its Hasse derivative evaluation lemmas in google-deepmind/formal-papers,
-- PaperLib/NumberTheory/LegendreSymbol/Stepanov.lean (rev a83cc06f); W. M. Schmidt, Equations over Finite Fields:
-- An Elementary Approach, Chapter I, §3.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Curves.StepanovEvaluation {E : ℕ}
  {_⊕_ _⊗_ : Fin (suc (E + E)) → Fin (suc (E + E)) → Fin (suc (E + E))}
  {⊖_ : Fin (suc (E + E)) → Fin (suc (E + E))} {𝟘 𝟙 : Fin (suc (E + E))}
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
q = suc (E + E)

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
-- The auxiliary polynomial and its low-degree companion.

module _ (f : Poly) {d : ℕ} (Fb : Below f (suc d)) (c : Fin q) where
  open HC.Powers f Fb using (clearing)

  Wu Wv : ∀ {L K} → (Fin L → Fin K → Fin q) → Poly
  Wu u = sumP λ l → sumP λ j → u l j · (pow X (toℕ j) *ₚ pow X (toℕ l * q))
  Wv v = sumP λ l → sumP λ j → v l j · ((pow f E *ₚ pow X (toℕ j)) *ₚ pow X (toℕ l * q))

  -- f^k H_k (f^E X^j) = f^E B for k ≤ E, deg B ≤ k d + j.
  Bk : ∀ k j → k ≤ E → Poly
  Bk k j k≤E = proj₁ (clearing k E j k≤E)

  Bk-below : ∀ k j (k≤E : k ≤ E) → Below (Bk k j k≤E) (suc (k * d + j))
  Bk-below k j k≤E = proj₁ (proj₂ (clearing k E j k≤E))

  clear-eval : ∀ k j (k≤E : k ≤ E) x → eval f x ^ E ≡ c →
    eval (pow f k) x ⊗ eval (hasse k (pow f E *ₚ pow X j)) x ≡ c ⊗ eval (Bk k j k≤E) x
  clear-eval k j k≤E x h =
    trans (sym (eval-* (pow f k) (hasse k (pow f E *ₚ pow X j)) x))
      (trans (eval-cong x (proj₂ (proj₂ (clearing k E j k≤E))))
        (trans (eval-* (pow f E) (Bk k j k≤E) x) (cong (_⊗ eval (Bk k j k≤E) x) (trans (eval-pow f E x) h))))

  module Grids {L K M : ℕ} (M≤E : M ≤ E) where
    k≤E : ∀ (k : Fin M) → toℕ k ≤ E
    k≤E k = ℕP.<⇒≤ (ℕP.<-≤-trans (toℕ<n k) M≤E)

    k<q : ∀ (k : Fin M) → toℕ k < q
    k<q k = ℕP.<-≤-trans (ℕ.s≤s (k≤E k)) (ℕ.s≤s (ℕP.m≤m+n E E))

    Pᵤ Pᵥ : Fin L → Fin K → Fin M → Poly
    Pᵤ l j k = (pow f (toℕ k) *ₚ hasse (toℕ k) (pow X (toℕ j))) *ₚ pow X (toℕ l)
    Pᵥ l j k = c · (Bk (toℕ k) (toℕ j) (k≤E k) *ₚ pow X (toℕ l))

    eval-Pᵤ : ∀ a k l j x → eval (a · Pᵤ l j k) x ≡
      a ⊗ ((eval (pow f (toℕ k)) x ⊗ eval (hasse (toℕ k) (pow X (toℕ j))) x) ⊗ (x ^ toℕ l))
    eval-Pᵤ a k l j x = trans (eval-· a (Pᵤ l j k) x) (cong (a ⊗_)
      (trans (eval-* (pow f (toℕ k) *ₚ hasse (toℕ k) (pow X (toℕ j))) (pow X (toℕ l)) x)
        (cong₂ _⊗_ (eval-* (pow f (toℕ k)) (hasse (toℕ k) (pow X (toℕ j))) x) (eval-X-pow (toℕ l) x))))

    eval-Pᵥ : ∀ a k l j x → eval (a · Pᵥ l j k) x ≡ a ⊗ (c ⊗ (eval (Bk (toℕ k) (toℕ j) (k≤E k)) x ⊗ (x ^ toℕ l)))
    eval-Pᵥ a k l j x = trans (eval-· a (Pᵥ l j k) x) (cong (a ⊗_)
      (trans (eval-· c (Bk (toℕ k) (toℕ j) (k≤E k) *ₚ pow X (toℕ l)) x)
        (cong (c ⊗_) (trans (eval-* (Bk (toℕ k) (toℕ j) (k≤E k)) (pow X (toℕ l)) x)
          (cong (eval (Bk (toℕ k) (toℕ j) (k≤E k)) x ⊗_) (eval-X-pow (toℕ l) x))))))

    sum2-cong′ : ∀ {g h : Fin L → Fin K → Fin q} → (∀ l j → g l j ≡ h l j) → sum2 g ≡ sum2 h
    sum2-cong′ e = SF.sum-cong λ l → SF.sum-cong λ j → e l j

    mult-assoc : ∀ fk a H xl → fk ⊗ (a ⊗ (H ⊗ xl)) ≡ a ⊗ ((fk ⊗ H) ⊗ xl)
    mult-assoc = FS.solve 4 (λ fk a H xl → fk FS.:* (a FS.:* (H FS.:* xl)) FS.:= a FS.:* ((fk FS.:* H) FS.:* xl)) refl

    mult-assoc′ : ∀ a c b xl → a ⊗ ((c ⊗ b) ⊗ xl) ≡ a ⊗ (c ⊗ (b ⊗ xl))
    mult-assoc′ = FS.solve 4 (λ a c b xl → a FS.:* ((c FS.:* b) FS.:* xl) FS.:= a FS.:* (c FS.:* (b FS.:* xl))) refl

    -- f(x)^k (H_k Wu)(x) = (Σ u Pᵤ)(x)
    low-u : ∀ (u : Fin L → Fin K → Fin q) k x →
      eval (pow f (toℕ k)) x ⊗ eval (hasse (toℕ k) (Wu u)) x ≡ eval (sumP λ l → sumP λ j → u l j · Pᵤ l j k) x
    low-u u k x = trans (cong (fk ⊗_) (eval-hasse-sum2 (toℕ k) x T))
      (trans (scale-sum2 fk (λ l j → eval (hasse (toℕ k) (T l j)) x))
        (trans (sum2-cong′ pointwise) (sym (eval-sum2 x (λ l j → u l j · Pᵤ l j k)))))
      where
      fk = eval (pow f (toℕ k)) x
      T : Fin L → Fin K → Poly
      T l j = u l j · (pow X (toℕ j) *ₚ pow X (toℕ l * q))
      pointwise : ∀ l j → fk ⊗ eval (hasse (toℕ k) (T l j)) x ≡ eval (u l j · Pᵤ l j k) x
      pointwise l j = trans (cong (fk ⊗_) (eval-term (toℕ k) x (toℕ l) (u l j) (pow X (toℕ j)) (k<q k)))
        (trans (mult-assoc fk (u l j) (eval (hasse (toℕ k) (pow X (toℕ j))) x) (x ^ toℕ l))
          (sym (eval-Pᵤ (u l j) k l j x)))

    low-v : ∀ (v : Fin L → Fin K → Fin q) k x → eval f x ^ E ≡ c →
      eval (pow f (toℕ k)) x ⊗ eval (hasse (toℕ k) (Wv v)) x ≡ eval (sumP λ l → sumP λ j → v l j · Pᵥ l j k) x
    low-v v k x h = trans (cong (fk ⊗_) (eval-hasse-sum2 (toℕ k) x T))
      (trans (scale-sum2 fk (λ l j → eval (hasse (toℕ k) (T l j)) x))
        (trans (sum2-cong′ pointwise) (sym (eval-sum2 x (λ l j → v l j · Pᵥ l j k)))))
      where
      fk = eval (pow f (toℕ k)) x
      T : Fin L → Fin K → Poly
      T l j = v l j · ((pow f E *ₚ pow X (toℕ j)) *ₚ pow X (toℕ l * q))
      pointwise : ∀ l j → fk ⊗ eval (hasse (toℕ k) (T l j)) x ≡ eval (v l j · Pᵥ l j k) x
      pointwise l j = trans (cong (fk ⊗_) (eval-term (toℕ k) x (toℕ l) (v l j) (pow f E *ₚ pow X (toℕ j)) (k<q k)))
        (trans (mult-assoc fk (v l j) (eval (hasse (toℕ k) (pow f E *ₚ pow X (toℕ j))) x) (x ^ toℕ l))
          (trans (cong (λ t → v l j ⊗ (t ⊗ (x ^ toℕ l))) (clear-eval (toℕ k) (toℕ j) (k≤E k) x h))
            (trans (mult-assoc′ (v l j) c (eval (Bk (toℕ k) (toℕ j) (k≤E k)) x) (x ^ toℕ l))
              (sym (eval-Pᵥ (v l j) k l j x)))))

    low-eval : ∀ (u v : Fin L → Fin K → Fin q) k x → eval f x ^ E ≡ c →
      eval (pow f (toℕ k) *ₚ hasse (toℕ k) (Wu u +ₚ Wv v)) x ≡
      eval ((sumP λ l → sumP λ j → u l j · Pᵤ l j k) +ₚ (sumP λ l → sumP λ j → v l j · Pᵥ l j k)) x
    low-eval u v k x h =
      trans (eval-* (pow f (toℕ k)) (hasse (toℕ k) (Wu u +ₚ Wv v)) x)
        (trans (cong (eval (pow f (toℕ k)) x ⊗_)
            (trans (eval-cong x (hasse-+ (toℕ k) (Wu u) (Wv v))) (eval-+ (hasse (toℕ k) (Wu u)) (hasse (toℕ k) (Wv v)) x)))
          (trans (F.distribˡ (eval (pow f (toℕ k)) x) (eval (hasse (toℕ k) (Wu u)) x) (eval (hasse (toℕ k) (Wv v)) x))
            (trans (cong₂ _⊕_ (low-u u k x) (low-v v k x h))
              (sym (eval-+ (sumP λ l → sumP λ j → u l j · Pᵤ l j k) (sumP λ l → sumP λ j → v l j · Pᵥ l j k) x)))))
