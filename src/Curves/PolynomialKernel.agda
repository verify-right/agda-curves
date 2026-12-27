{-# OPTIONS --safe --without-K #-}
-- A nonzero combination of polynomials that vanishes: linear algebra over F_q applied to coefficients.
--
-- Setting. F = Fin q is a field in the form of `LinearAlgebra.WideKernel`. Polynomials over F are
-- `Algebra.Polynomial.Base`. Let Pᵤ, Pᵥ be two grids of polynomials Pᵤ l j k, Pᵥ l j k (l < L, j < K, k < M), each of
-- degree below N.
--
-- Result (`kernel-grids`). If M·N < 2·L·K, there are scalars u l j, v l j, not all zero, with
--     Σ_l Σ_j u l j · Pᵤ l j k  +  Σ_l Σ_j v l j · Pᵥ l j k  =  0     for every k < M.
--
-- Proof. Coefficient i of the left side is linear in the 2LK unknowns, so the conditions "coefficient i of the k-th
-- sum vanishes" for k < M, i < N are M·N linear equations. `LinearAlgebra.WideKernel.wide-kernel` solves them
-- nontrivially when M·N < 2LK. Coefficients of index ≥ N vanish by the degree bound. Rows are indexed by Fin (M·N)
-- through `remQuot`, unknowns by Fin (LK + LK) through `sum-+` and `sum-*` of `Algebra.FinSumBlocks`.
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer UTM, 1987, Chapter III, Theorem 3.1 (more unknowns than
-- equations), used as in W. M. Schmidt, Equations over Finite Fields: An Elementary Approach, Chapter I, §3
-- (the auxiliary polynomial of Stepanov's method).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Curves.PolynomialKernel {q : ℕ}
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
-- Two grids of unknowns.

private
  module Grids {L K M N} (Pᵤ Pᵥ : Fin L → Fin K → Fin M → Poly) where
    n₁ : ℕ
    n₁ = L * K

    Pᵤ′ Pᵥ′ : Fin n₁ → Fin M → Poly
    Pᵤ′ a k = Pᵤ (quotient {L} K a) (remainder {L} K a) k
    Pᵥ′ a k = Pᵥ (quotient {L} K a) (remainder {L} K a) k

    P : Fin (n₁ + n₁) → Fin M → Poly
    P c k = [ (λ a → Pᵤ′ a k) , (λ a → Pᵥ′ a k) ] (Fin.splitAt n₁ c)

    P-below : (∀ l j k → Below (Pᵤ l j k) N) → (∀ l j k → Below (Pᵥ l j k) N) → ∀ c k → Below (P c k) N
    P-below bᵤ bᵥ c k = go (Fin.splitAt n₁ c)
      where
      go : ∀ s → Below ([ (λ a → Pᵤ′ a k) , (λ a → Pᵥ′ a k) ] s) N
      go (inj₁ a) = bᵤ (quotient {L} K a) (remainder {L} K a) k
      go (inj₂ a) = bᵥ (quotient {L} K a) (remainder {L} K a) k

    Pᵤ′-combine : ∀ l j k → Pᵤ′ (combine {L} {K} l j) k ≡ Pᵤ l j k
    Pᵤ′-combine l j k = cong (λ p → Pᵤ (proj₁ p) (proj₂ p) k) (remQuot-combine {L} {K} l j)

    Pᵥ′-combine : ∀ l j k → Pᵥ′ (combine {L} {K} l j) k ≡ Pᵥ l j k
    Pᵥ′-combine l j k = cong (λ p → Pᵥ (proj₁ p) (proj₂ p) k) (remQuot-combine {L} {K} l j)

    module _ (z : Fin (n₁ + n₁) → Fin q) where
      u v : Fin L → Fin K → Fin q
      u l j = z (combine {L} {K} l j ↑ˡ n₁)
      v l j = z (n₁ ↑ʳ combine {L} {K} l j)

      blockᵤ : ∀ k → sumP (λ a → z (a ↑ˡ n₁) · P (a ↑ˡ n₁) k) ≈ₚ sumP (λ l → sumP (λ j → u l j · Pᵤ l j k))
      blockᵤ k = PR.trans (FSB.sum-* PR.+-monoid L K (λ a → z (a ↑ˡ n₁) · P (a ↑ˡ n₁) k))
        (SP.sum-cong (λ l → SP.sum-cong (λ j → PR.reflexive
          (cong₂ _·_ refl (trans (cong (λ s → [ (λ a → Pᵤ′ a k) , (λ a → Pᵥ′ a k) ] s) (splitAt-↑ˡ n₁ (combine {L} {K} l j) n₁)) (Pᵤ′-combine l j k))))))

      blockᵥ : ∀ k → sumP (λ a → z (n₁ ↑ʳ a) · P (n₁ ↑ʳ a) k) ≈ₚ sumP (λ l → sumP (λ j → v l j · Pᵥ l j k))
      blockᵥ k = PR.trans (FSB.sum-* PR.+-monoid L K (λ a → z (n₁ ↑ʳ a) · P (n₁ ↑ʳ a) k))
        (SP.sum-cong (λ l → SP.sum-cong (λ j → PR.reflexive
          (cong₂ _·_ refl (trans (cong (λ s → [ (λ a → Pᵤ′ a k) , (λ a → Pᵥ′ a k) ] s) (splitAt-↑ʳ n₁ n₁ (combine {L} {K} l j))) (Pᵥ′-combine l j k))))))

      whole : ∀ k → sumP (λ c → z c · P c k) ≈ₚ (sumP (λ l → sumP (λ j → u l j · Pᵤ l j k)) +ₚ sumP (λ l → sumP (λ j → v l j · Pᵥ l j k)))
      whole k = PR.trans (FSB.sum-+ PR.+-monoid n₁ n₁ (λ c → z c · P c k)) (PR.+-cong (blockᵤ k) (blockᵥ k))

      -- a nonzero unknown gives a nonzero grid entry
      locate : ∀ c → z c ≢ F.0# → Σ (Fin L) λ l → Σ (Fin K) λ j → (u l j ≢ F.0# ⊎ v l j ≢ F.0#)
      locate c nz = go (Fin.splitAt n₁ c) (join-splitAt n₁ n₁ c)
        where
        go : ∀ s → Fin.join n₁ n₁ s ≡ c → Σ (Fin L) λ l → Σ (Fin K) λ j → (u l j ≢ F.0# ⊎ v l j ≢ F.0#)
        go (inj₁ a) e = quotient {L} K a , remainder {L} K a , inj₁ (λ h → nz (trans (sym (cong z e))
          (trans (cong (λ t → z (t ↑ˡ n₁)) (sym (combine-remQuot {L} K a))) h)))
        go (inj₂ a) e = quotient {L} K a , remainder {L} K a , inj₂ (λ h → nz (trans (sym (cong z e))
          (trans (cong (λ t → z (n₁ ↑ʳ t)) (sym (combine-remQuot {L} K a))) h)))

kernel-grids : ∀ {L K M N} (Pᵤ Pᵥ : Fin L → Fin K → Fin M → Poly) →
  (∀ l j k → Below (Pᵤ l j k) N) → (∀ l j k → Below (Pᵥ l j k) N) → M * N < L * K + L * K →
  Σ (Fin L → Fin K → Fin q) λ u → Σ (Fin L → Fin K → Fin q) λ v →
    (∀ k → (sumP (λ l → sumP (λ j → u l j · Pᵤ l j k)) +ₚ sumP (λ l → sumP (λ j → v l j · Pᵥ l j k))) ≈ₚ [])
    × Σ (Fin L) λ l → Σ (Fin K) λ j → (u l j ≢ F.0# ⊎ v l j ≢ F.0#)
kernel-grids {L} {K} {M} {N} Pᵤ Pᵥ bᵤ bᵥ lt =
  finish (kernel-family {L * K + L * K} {M} {N} (Grids.P {L} {K} {M} {N} Pᵤ Pᵥ) (Grids.P-below {L} {K} {M} {N} Pᵤ Pᵥ bᵤ bᵥ) lt)
  where
  finish : (Σ (Fin (L * K + L * K) → Fin q) λ z → (∀ k → sumP (λ c → z c · Grids.P {L} {K} {M} {N} Pᵤ Pᵥ c k) ≈ₚ [])
             × Σ (Fin (L * K + L * K)) λ c → z c ≢ F.0#) →
    Σ (Fin L → Fin K → Fin q) λ u → Σ (Fin L → Fin K → Fin q) λ v →
      (∀ k → (sumP (λ l → sumP (λ j → u l j · Pᵤ l j k)) +ₚ sumP (λ l → sumP (λ j → v l j · Pᵥ l j k))) ≈ₚ [])
      × Σ (Fin L) λ l → Σ (Fin K) λ j → (u l j ≢ F.0# ⊎ v l j ≢ F.0#)
  finish (z , vanishes , c , nz) =
    Grids.u {L} {K} {M} {N} Pᵤ Pᵥ z , Grids.v {L} {K} {M} {N} Pᵤ Pᵥ z ,
    (λ k → PR.trans (PR.sym (Grids.whole {L} {K} {M} {N} Pᵤ Pᵥ z k)) (vanishes k)) ,
    Grids.locate {L} {K} {M} {N} Pᵤ Pᵥ z c nz
