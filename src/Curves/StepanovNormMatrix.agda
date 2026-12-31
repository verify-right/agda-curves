{-# OPTIONS --safe --without-K #-}
-- The norm matrix of a ring element 1, w, …, w^(m−1)-combination, and its vanishing determinant.
--
-- Setting. R is a commutative ring, m = suc n, a_0, …, a_(m−1) ∈ R, and F, G, w ∈ R with w^m · F = G.
-- (Stepanov: R = K[X], F = f, G = f(X^q) = f^q, w = f^E, q = mE + 1, a_i = U_i(X, X^q).)
-- The norm matrix has entries
--     M j k = a_((k − j) mod m) · F   if j ≤ k,
--     M j k = a_((k − j) mod m) · G   if k < j.
-- It is the matrix of multiplication by Σ a_i Z^i on R[Z]/(F Z^m − G) in the basis 1, Z, …, Z^(m−1),
-- scaled by F; its determinant is F^m times the norm of Σ a_i Z^i.
--
-- Results.
--   * `row`: Σ_k M j k · w^k = F · w^j · S, with S = Σ_(i<m) a_i · w^i.
--   * `null-det`: if A · v = 0 and v_0 = 1 for a square A, then det A = 0 (left adjugate,
--     `Matrix.CoAdjugate.left-coadjugate`).
--   * `det-vanishes`: S = 0 gives det M = 0.
-- Proof of `row`. For j ≤ k write k = j + t: the term is a_t F w^j w^t. For k < j the index is
-- i = (m − j) + k ≥ m − j and G w^k = F w^m w^k = F w^j w^i. Splitting Σ_(k<m) at j, the two parts are
-- Σ_(i ≥ m−j) and Σ_(i < m−j) of a_i w^i, scaled by F w^j.
-- Reference: W. M. Schmidt, Equations over Finite Fields: An Elementary Approach, LNM 536, Springer, 1976,
-- Ch. II (Stepanov's method for y^m = f(x)); the norm-matrix formulation is the standard regular
-- representation (S. Lang, Algebra, GTM 211, Ch. VI, §5, norm as determinant).
open import Algebra.Bundles using (CommutativeRing)
module Curves.StepanovNormMatrix {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _≤_; _<_)
open import Data.Nat.Properties using (_≤?_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base as Fin using (Fin; toℕ)
open import Relation.Nullary using (yes; no)
open import Data.Empty using (⊥-elim)
import Data.Fin.Properties
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)
open import Algebra.Properties.Semiring.Exp semiring using (_^_; ^-homo-*)
open import Matrix.Base semiring using (Matrix; _·_; I; delta-left; ·-assoc; ·-cong)
open import Matrix.Determinant R using (det)
open import Matrix.CoAdjugate R using (coadj; left-coadjugate)
open import Ring.IntegerSolver R using (solve; _:=_; _:*_)

------------------------------------------------------------------------
-- Sums over an initial segment of ℕ.

sumℕ : (ℕ → Carrier) → ℕ → Carrier
sumℕ g zero    = 0#
sumℕ g (suc n) = g 0 + sumℕ (λ i → g (suc i)) n

sumℕ-cong : ∀ {g h} n → (∀ i → i < n → g i ≈ h i) → sumℕ g n ≈ sumℕ h n
sumℕ-cong zero    e = refl
sumℕ-cong (suc n) e = +-cong (e 0 (ℕ.s≤s ℕ.z≤n)) (sumℕ-cong n (λ i i<n → e (suc i) (ℕ.s≤s i<n)))

sumℕ-split : ∀ g a b → sumℕ g (a ℕ.+ b) ≈ sumℕ g a + sumℕ (λ t → g (a ℕ.+ t)) b
sumℕ-split g zero    b = sym (+-identityˡ _)
sumℕ-split g (suc a) b = trans (+-congˡ (sumℕ-split (λ i → g (suc i)) a b)) (sym (+-assoc _ _ _))

sumℕ-scale : ∀ s g n → sumℕ (λ i → s * g i) n ≈ s * sumℕ g n
sumℕ-scale s g zero    = sym (zeroʳ s)
sumℕ-scale s g (suc n) = trans (+-congˡ (sumℕ-scale s _ n)) (sym (distribˡ s _ _))

sum-sumℕ : ∀ n (g : ℕ → Carrier) → sum {n} (λ k → g (toℕ k)) ≈ sumℕ g n
sum-sumℕ zero    g = refl
sum-sumℕ (suc n) g = +-congˡ (sum-sumℕ n (λ i → g (suc i)))

------------------------------------------------------------------------
-- A square matrix with a null vector whose first coordinate is 1 has determinant 0.

module _ {n : ℕ} where
  private
    col : (Fin (suc n) → Carrier) → Matrix (suc n) 1
    col v k _ = v k

  null-det : (A : Matrix (suc n) (suc n)) (v : Fin (suc n) → Carrier) →
             (∀ j → sum (λ k → A j k * v k) ≈ 0#) → v Fin.zero ≈ 1# → det A ≈ 0#
  null-det A v Av v0 = begin
    det A                                          ≈⟨ sym (*-identityʳ _) ⟩
    det A * 1#                                     ≈⟨ *-congˡ (sym v0) ⟩
    det A * v Fin.zero                             ≈⟨ *-congˡ (sym (delta-left Fin.zero v)) ⟩
    det A * sum (λ l → I Fin.zero l * v l)         ≈⟨ *-distribˡ-sum {suc n} (det A) (λ l → I Fin.zero l * v l) ⟩
    sum (λ l → det A * (I Fin.zero l * v l))       ≈⟨ sum-cong-≋ {suc n} (λ l → sym (*-assoc (det A) (I Fin.zero l) (v l))) ⟩
    sum (λ l → (det A * I Fin.zero l) * v l)       ≈⟨ sum-cong-≋ {suc n} (λ l → *-congʳ {v l} (sym (left-coadjugate A Fin.zero l))) ⟩
    ((coadj A · A) · col v) Fin.zero Fin.zero      ≈⟨ ·-assoc (coadj A) A (col v) Fin.zero Fin.zero ⟩
    (coadj A · (A · col v)) Fin.zero Fin.zero      ≈⟨ sum-cong-≋ {suc n} (λ l → trans (*-congˡ {coadj A Fin.zero l} (Av l)) (zeroʳ (coadj A Fin.zero l))) ⟩
    sum {suc n} (λ _ → 0#)                         ≈⟨ zero-sum (suc n) ⟩
    0#                                             ∎
    where
    zero-sum : ∀ k → sum {k} (λ _ → 0#) ≈ 0#
    zero-sum zero    = refl
    zero-sum (suc k) = trans (+-identityˡ _) (zero-sum k)

------------------------------------------------------------------------
-- The norm matrix.

module Norm (n : ℕ) (a : ℕ → Carrier) (F G w : Carrier) (wF : w ^ suc n * F ≈ G) where

  m : ℕ
  m = suc n

  -- Entry at (j, k), on natural-number indices.
  entry : ℕ → ℕ → Carrier
  entry j k with j ≤? k
  ... | yes _ = a (k ∸ j) * F
  ... | no  _ = a ((m ∸ j) ℕ.+ k) * G

  M : Matrix m m
  M j k = entry (toℕ j) (toℕ k)

  S : Carrier
  S = sumℕ (λ i → a i * w ^ i) m

  private
    g : ℕ → Carrier
    g i = a i * w ^ i

    ≤-case : ∀ j t → entry j (j ℕ.+ t) * w ^ (j ℕ.+ t) ≈ (F * w ^ j) * g t
    ≤-case j t with j ≤? j ℕ.+ t
    ... | no  j≰ = ⊥-elim (j≰ (ℕP.m≤m+n j t))
    ... | yes _ rewrite ℕP.m+n∸m≡n j t = begin
      a t * F * w ^ (j ℕ.+ t)       ≈⟨ *-congˡ (^-homo-* w j t) ⟩
      a t * F * (w ^ j * w ^ t)     ≈⟨ solve 4 (λ x f u v → x :* f :* (u :* v) := f :* u :* (x :* v)) refl (a t) F (w ^ j) (w ^ t) ⟩
      F * w ^ j * (a t * w ^ t)     ∎

    >-case : ∀ j k → k < j → j ≤ m →
             entry j k * w ^ k ≈ (F * w ^ j) * g ((m ∸ j) ℕ.+ k)
    >-case j k k<j j≤m with j ≤? k
    ... | yes j≤k = ⊥-elim (ℕP.<⇒≱ k<j j≤k)
    ... | no  _ = begin
      a i * G * w ^ k                 ≈⟨ *-congʳ (*-congˡ (sym wF)) ⟩
      a i * (w ^ m * F) * w ^ k       ≈⟨ solve 4 (λ x u f v → x :* (u :* f) :* v := f :* (v :* u) :* x) refl (a i) (w ^ m) F (w ^ k) ⟩
      F * (w ^ k * w ^ m) * a i       ≈⟨ *-congʳ (*-congˡ (sym (^-homo-* w k m))) ⟩
      F * w ^ (k ℕ.+ m) * a i         ≈⟨ *-congʳ (*-congˡ (reflexive (P.cong (w ^_) idx))) ⟩
      F * w ^ (j ℕ.+ i) * a i         ≈⟨ *-congʳ (*-congˡ (^-homo-* w j i)) ⟩
      F * (w ^ j * w ^ i) * a i       ≈⟨ solve 4 (λ f u v x → f :* (u :* v) :* x := f :* u :* (x :* v)) refl F (w ^ j) (w ^ i) (a i) ⟩
      F * w ^ j * (a i * w ^ i)       ∎
      where
      i = (m ∸ j) ℕ.+ k
      idx : k ℕ.+ m ≡ j ℕ.+ i
      idx = P.trans (P.cong (k ℕ.+_) (P.sym (ℕP.m+[n∸m]≡n j≤m)))
              (P.trans (ℕP.+-comm k _) (ℕP.+-assoc j (m ∸ j) k))

  -- Row j of M applied to (w^k)_k is F · w^j · S.
  rowℕ : ∀ j → j ≤ m → sumℕ (λ k → entry j k * w ^ k) m ≈ (F * w ^ j) * S
  rowℕ j j≤m = begin
    sumℕ h m                                              ≡⟨ P.cong (sumℕ h) (P.sym (ℕP.m+[n∸m]≡n j≤m)) ⟩
    sumℕ h (j ℕ.+ (m ∸ j))                                ≈⟨ sumℕ-split h j (m ∸ j) ⟩
    sumℕ h j + sumℕ (λ t → h (j ℕ.+ t)) (m ∸ j)          ≈⟨ +-cong (sumℕ-cong j (λ k k<j → >-case j k k<j j≤m))
                                                                    (sumℕ-cong (m ∸ j) (λ t _ → ≤-case j t)) ⟩
    sumℕ (λ k → s * g ((m ∸ j) ℕ.+ k)) j + sumℕ (λ t → s * g t) (m ∸ j)
                                                          ≈⟨ +-cong (sumℕ-scale s _ j) (sumℕ-scale s g (m ∸ j)) ⟩
    s * sumℕ (λ k → g ((m ∸ j) ℕ.+ k)) j + s * sumℕ g (m ∸ j)
                                                          ≈⟨ trans (+-comm _ _) (sym (distribˡ s _ _)) ⟩
    s * (sumℕ g (m ∸ j) + sumℕ (λ k → g ((m ∸ j) ℕ.+ k)) j)
                                                          ≈⟨ *-congˡ (sym (sumℕ-split g (m ∸ j) j)) ⟩
    s * sumℕ g ((m ∸ j) ℕ.+ j)                            ≡⟨ P.cong (λ e → s * sumℕ g e) (ℕP.m∸n+n≡m j≤m) ⟩
    s * S                                                 ∎
    where
    h : ℕ → Carrier
    h k = entry j k * w ^ k
    s = F * w ^ j

  row : ∀ j → sum (λ k → M j k * w ^ toℕ k) ≈ (F * w ^ toℕ j) * S
  row j = trans (sum-sumℕ m (λ k → entry (toℕ j) k * w ^ k)) (rowℕ (toℕ j) (ℕP.<⇒≤ (Data.Fin.Properties.toℕ<n j)))

  -- If Σ a_i w^i = 0, the norm matrix is singular.
  det-vanishes : S ≈ 0# → det M ≈ 0#
  det-vanishes S0 = null-det M (λ k → w ^ toℕ k)
    (λ j → trans (row j) (trans (*-congˡ S0) (zeroʳ _))) refl
