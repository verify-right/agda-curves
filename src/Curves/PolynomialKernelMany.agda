{-# OPTIONS --safe --without-K #-}
-- A nonzero combination of m grids of polynomials that vanishes (m unknown families).
--
-- Setting and proof as in `Curves.PolynomialKernel`, with m grids P i l j k (i < m, l < L, j < K, k < M), each of degree
-- below N, in place of two.
--
-- Result (`kernel-grids`). If M·N < m·(L·K), there are scalars w i l j, not all zero, with
--     Σ_i Σ_l Σ_j w i l j · P i l j k = 0   for every k < M.
-- The unknowns are indexed by Fin (m·(L·K)) through `combine` and the coefficient system is solved by
-- `kernel-family`, as for two grids.
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer UTM, 1987, Chapter III, Theorem 3.1.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Curves.PolynomialKernelMany {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField using (Poly; _≈ₚ_; coeff; coeffs; at; coeff-+; coeff-·; _·_; _+ₚ_; polyRing)
open import Algebra.Polynomial.DegreeBound isField using (Below; vanish)
open import Data.Nat.Base as ℕ using (ℕ; _*_; _+_; _<_)
open import Data.Fin.Base as Fin using (Fin; toℕ; combine; remQuot; _↑ˡ_; _↑ʳ_; quotient; remainder)
open import Data.Fin.Properties using (_≟_; remQuot-combine; combine-remQuot; splitAt-↑ˡ; splitAt-↑ʳ; join-splitAt; toℕ-fromℕ<)
import Data.Nat.Properties as ℕP
open import Relation.Nullary using (yes; no)
open import Data.List.Base using ([])
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_])
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
import Algebra.FinSumBlocks as FSB
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Kernel; dot)
open import LinearAlgebra.WideKernel isField inverse nontrivial using (wide-kernel)
private
  module F = CommutativeRing (record { isCommutativeRing = isField })
  module PR = CommutativeRing polyRing
import Curves.FinSumHom PR.+-monoid as SP
import Curves.FinSumHom F.+-monoid as SF
open import Algebra.Properties.Monoid.Sum PR.+-monoid using () renaming (sum to sumP)
open import Algebra.Properties.Monoid.Sum F.+-monoid using () renaming (sum to sumF)
open SP.Into F.+-monoid using (sum-hom)

------------------------------------------------------------------------
-- Coefficients of sums of polynomials.

coeff-sum : ∀ {n} (g : Fin n → Poly) i → coeff (sumP g) i ≡ sumF (λ c → coeff (g c) i)
coeff-sum g i = sum-hom (λ p → coeff p i) refl (λ x y → coeff-+ x y i) g

------------------------------------------------------------------------
-- One family of unknowns.

-- Row (k, i) of the system: the coefficient of Xⁱ in P c k, for each unknown c.
private
  mat : ∀ {n M} N → (Fin n → Fin M → Poly) → Matrix (M * N) n
  mat {n} {M} N P r c = coeff (P c (quotient {M} N r)) (toℕ (remainder {M} N r))

  mat-combine : ∀ {n M} N (P : Fin n → Fin M → Poly) (k : Fin M) (i : Fin N) c →
    mat N P (combine k i) c ≡ coeff (P c k) (toℕ i)
  mat-combine {n} {M} N P k i c = cong (λ p → coeff (P c (proj₁ p)) (toℕ (proj₂ p))) (remQuot-combine {M} {N} k i)

-- A kernel vector of the coefficient matrix makes the combination vanish.
vanishing : ∀ {n M} N (P : Fin n → Fin M → Poly) → (∀ c k → Below (P c k) N) → (z : Fin n → Fin q) →
  Kernel {M * N} {n} (mat N P) z → ∀ k → sumP (λ c → z c · P c k) ≈ₚ []
vanishing {n} {M} N P below z ker k = coeffs λ i →
  trans (coeff-sum (λ c → z c · P c k) i) (trans (SF.sum-cong (term i)) (rows i))
  where
  term : ∀ i c → coeff (z c · P c k) i ≡ coeff (P c k) i F.* z c
  term i c = trans (coeff-· (z c) (P c k) i) (F.*-comm (z c) _)

  at-row : ∀ (i : Fin N) c → mat N P (combine k i) c F.* z c ≡ coeff (P c k) (toℕ i) F.* z c
  at-row i c = cong (F._* z c) (mat-combine N P k i c)

  rows : ∀ i → sumF (λ c → coeff (P c k) i F.* z c) ≡ F.0#
  rows i with i ℕP.<? N
  ... | no ¬lt = SF.sum-zero (λ c → trans (cong (F._* z c) (vanish (below c k) i (ℕP.≮⇒≥ ¬lt))) (F.zeroˡ (z c)))
  ... | yes lt′ = trans (SF.sum-cong (λ c → cong (λ t → coeff (P c k) t F.* z c) (sym (toℕ-fromℕ< lt′))))
                 (trans (SF.sum-cong (λ c → sym (at-row (Fin.fromℕ< lt′) c))) (ker (combine k (Fin.fromℕ< lt′))))

kernel-family : ∀ {n M N} (P : Fin n → Fin M → Poly) → (∀ c k → Below (P c k) N) → M * N < n →
  Σ (Fin n → Fin q) λ z → (∀ k → sumP (λ c → z c · P c k) ≈ₚ []) × Σ (Fin n) λ c → z c ≢ F.0#
kernel-family {n} {M} {N} P below lt = finish (wide-kernel (mat N P) lt)
  where
  finish : (Σ (Fin n → Fin q) λ z → Kernel {M * N} {n} (mat N P) z × Σ (Fin n) λ c → z c ≢ F.0#) →
    Σ (Fin n → Fin q) λ z → (∀ k → sumP (λ c → z c · P c k) ≈ₚ []) × Σ (Fin n) λ c → z c ≢ F.0#
  finish (z , ker , c , nz) = z , vanishing N P below z ker , c , nz

------------------------------------------------------------------------
-- m grids of unknowns.

private
  module Grids {m L K M N} (P : Fin m → Fin L → Fin K → Fin M → Poly) where
    n₁ : ℕ
    n₁ = L * K

    idx : Fin (m * n₁) → Fin m × Fin L × Fin K
    idx c = quotient {m} n₁ c , quotient {L} K (remainder {m} n₁ c) , remainder {L} K (remainder {m} n₁ c)

    P′ : Fin (m * n₁) → Fin M → Poly
    P′ c k = P (proj₁ (idx c)) (proj₁ (proj₂ (idx c))) (proj₂ (proj₂ (idx c))) k

    P-below : (∀ i l j k → Below (P i l j k) N) → ∀ c k → Below (P′ c k) N
    P-below b c k = b _ _ _ k

    idx-combine : ∀ i l j → idx (combine {m} {n₁} i (combine {L} {K} l j)) ≡ (i , l , j)
    idx-combine i l j = trans (cong (λ p → proj₁ p , quotient {L} K (proj₂ p) , remainder {L} K (proj₂ p)) (remQuot-combine {m} {n₁} i (combine {L} {K} l j)))
      (cong (λ p → i , proj₁ p , proj₂ p) (remQuot-combine {L} {K} l j))

    P′-combine : ∀ i l j k → P′ (combine {m} {n₁} i (combine {L} {K} l j)) k ≡ P i l j k
    P′-combine i l j k = cong (λ t → P (proj₁ t) (proj₁ (proj₂ t)) (proj₂ (proj₂ t)) k) (idx-combine i l j)

    module _ (z : Fin (m * n₁) → Fin q) where
      w : Fin m → Fin L → Fin K → Fin q
      w i l j = z (combine {m} {n₁} i (combine {L} {K} l j))

      whole : ∀ k → sumP (λ c → z c · P′ c k) ≈ₚ sumP (λ i → sumP (λ l → sumP (λ j → w i l j · P i l j k)))
      whole k = PR.trans (FSB.sum-* PR.+-monoid m n₁ (λ c → z c · P′ c k))
        (SP.sum-cong (λ i → PR.trans (FSB.sum-* PR.+-monoid L K (λ a → z (combine {m} {n₁} i a) · P′ (combine {m} {n₁} i a) k))
          (SP.sum-cong (λ l → SP.sum-cong (λ j → PR.reflexive (cong₂ _·_ refl (P′-combine i l j k)))))))

      locate : ∀ c → z c ≢ F.0# → Σ (Fin m) λ i → Σ (Fin L) λ l → Σ (Fin K) λ j → w i l j ≢ F.0#
      locate c nz = proj₁ (idx c) , proj₁ (proj₂ (idx c)) , proj₂ (proj₂ (idx c)) , λ h → nz (trans (cong z (sym back)) h)
        where
        back : combine {m} {n₁} (quotient {m} n₁ c) (combine {L} {K} (quotient {L} K (remainder {m} n₁ c)) (remainder {L} K (remainder {m} n₁ c))) ≡ c
        back = trans (cong (combine {m} {n₁} (quotient {m} n₁ c)) (combine-remQuot {L} K (remainder {m} n₁ c))) (combine-remQuot {m} n₁ c)

kernel-grids : ∀ {m L K M N} (P : Fin m → Fin L → Fin K → Fin M → Poly) →
  (∀ i l j k → Below (P i l j k) N) → M * N < m * (L * K) →
  Σ (Fin m → Fin L → Fin K → Fin q) λ w →
    (∀ k → sumP (λ i → sumP (λ l → sumP (λ j → w i l j · P i l j k))) ≈ₚ [])
    × Σ (Fin m) λ i → Σ (Fin L) λ l → Σ (Fin K) λ j → w i l j ≢ F.0#
kernel-grids {m} {L} {K} {M} {N} P b lt = finish (kernel-family {m * (L * K)} {M} {N} (Grids.P′ {m} {L} {K} {M} {N} P) (Grids.P-below {m} {L} {K} {M} {N} P b) lt)
  where
  finish : (Σ (Fin (m * (L * K)) → Fin q) λ z → (∀ k → sumP (λ c → z c · Grids.P′ {m} {L} {K} {M} {N} P c k) ≈ₚ [])
             × Σ (Fin (m * (L * K))) λ c → z c ≢ F.0#) →
    Σ (Fin m → Fin L → Fin K → Fin q) λ w →
      (∀ k → sumP (λ i → sumP (λ l → sumP (λ j → w i l j · P i l j k))) ≈ₚ [])
      × Σ (Fin m) λ i → Σ (Fin L) λ l → Σ (Fin K) λ j → w i l j ≢ F.0#
  finish (z , vanishes , c , nz) = Grids.w {m} {L} {K} {M} {N} P z ,
    (λ k → PR.trans (PR.sym (Grids.whole {m} {L} {K} {M} {N} P z k)) (vanishes k)) ,
    Grids.locate {m} {L} {K} {M} {N} P z c nz
