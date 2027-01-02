{-# OPTIONS --safe --without-K #-}
-- The L-series of y² = f(x) over F_q as the data `c`, `c0`, `z`, `c1`, `power-sum` of `Curves.SharpTraceHyperelliptic`.
--
-- Setting: F_q on Fin (suc Q) with q = 2h + 1 odd (`odd-F`), f = X^(m+1) + Σ_{i ≤ m} g i Xⁱ with m = 2j, and
-- c = (−1)^(m+1) (the constant of `LinearAlgebra.FiniteFieldQuadraticSumWeight`). The coefficients are those of
-- `Matrix.QuadraticLSeries`, Lcoeff n ∈ ℤ, embedded into ℚ: cq n = fromℤ (Lcoeff n).
-- Hypothesis `count` (closed form of `LinearAlgebra.FiniteFieldQuadraticSum.Count.affine-count≡` in the degree-(r+1)
-- extension, AA r = number of affine points there): AA r = q^(r+1) + Sdiv (r+1), with `Sdiv` that of
-- `LinearAlgebra.FiniteFieldQuadraticSumSeries`, Sdiv n = Σ_{deg π | n} deg π · w(π)^(n/deg π).
-- Conclusion (`power-sum`): for every r, the power sum of series (suc m) cq at r + 1 is ι ((q^(r+1) + 1) ⊖ (AA r + 1)).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc; _+_; _^_)
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FinP
open import Data.Product.Base using (∃)
open import Data.Integer.Base as ℤ using (ℤ; +_; _⊖_)
open import Data.Rational.Base as ℚ using (ℚ; 1ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Rational.IntegerEmbedding using (ι; isRingHomomorphism)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Curves.SharpTraceFromPointCounts using (fromℤ-ι)
open import Matrix.OrderedSymmetricFormRational using (ℚ-field)
import Matrix.OrderedSymmetricForm as OSF
import LinearAlgebra.FiniteFieldUnitsFin as UFmod

module Curves.HasseWeilLSeries (Q : ℕ)
  {_⊕_ _⊗_ : Fin (suc Q) → Fin (suc Q) → Fin (suc Q)} {⊖_ : Fin (suc Q) → Fin (suc Q)} {𝟘 𝟙 : Fin (suc Q)}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (h : ℕ) (h>0 : 0 ℕ.< h) (odd-F : h + h ≡ Q) (neg : (⊖ 𝟙) ≢ 𝟙)
  (m : ℕ) (g : ℕ → Fin (suc Q)) (j : ℕ) (m≡j+j : m ≡ j + j)
  where

open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring (record { isCommutativeRing = isFieldF }))
  using () renaming (_^_ to _^F_)
import LinearAlgebra.FiniteFieldQuadraticSumSeries isFieldF inverseF 1≢0F h h>0 odd-F neg m g j m≡j+j as S

private
  module UF = UFmod {suc Q} isFieldF inverseF 1≢0F
  R = OSF.DiscreteOrderedField.commutativeRing ℚ-field

import Matrix.QuadraticLSeries isFieldF FinP._≟_ inverseF 1≢0F {suc Q} (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
  {UF.units} UF.unitList h h>0 (UF.length-units-odd {h} (cong suc (sym odd-F))) neg m g ((⊖ 𝟙) ^F suc m) j m≡j+j as QLS
open import Arithmetic.IntegerTransport R using (fromℤ)

Lcoeff : ℕ → ℤ
Lcoeff = QLS.Lcoeff

-- Opaque, so that two instances are compared by their parameters and not by unfolding the sums.
opaque
  Sdiv : ℕ → ℤ
  Sdiv = S.Sdiv

  Sdiv-def : ∀ n → Sdiv n ≡ S.Sdiv n
  Sdiv-def n = refl

-- The coefficients over ℚ, and their normalization.
cq : ℕ → ℚ
cq n = fromℤ (Lcoeff n)

cq0 : cq 0 ≡ 1ℚ
cq0 = trans (cong fromℤ QLS.Lcoeff-zero) (trans (fromℤ-ι (+ 1)) (IsRingHomomorphism.1#-homo isRingHomomorphism))

-- L₀ = 1, and L has degree ≤ m.
Lcoeff-zero : Lcoeff 0 ≡ + 1
Lcoeff-zero = QLS.Lcoeff-zero

Lcoeff-vanishes : ∀ n → m ℕ.< n → Lcoeff n ≡ + 0
Lcoeff-vanishes = QLS.Lcoeff-vanishes

module _ (AA : ℕ → ℕ)
  (count : ∀ r → + AA r ≡ + (suc Q ^ suc r) ℤ.+ Sdiv (suc r)) where

  import Matrix.QuadraticPowerSumAll isFieldF FinP._≟_ inverseF 1≢0F {Q} (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
    {UF.units} UF.unitList h h>0 (UF.length-units-odd {h} (cong suc (sym odd-F))) neg m g ((⊖ 𝟙) ^F suc m) j m≡j+j as PSA
  import Polynomial.PowerSumRecursion R as PQ
  import Polynomial.LogDerivative R as LQ

  power-sum : ∀ r → PQ.powerSum (LQ.series (suc m) cq) (suc r) ≡ ι ((suc Q ^ suc r + 1) ⊖ suc (AA r))
  power-sum = PSA.ToℚQ.power-sum-all-ℚ AA
    (λ r → trans (count r) (cong (λ z → + (suc Q ^ suc r) ℤ.+ z) (Sdiv-def (suc r)))) cq (λ n → fromℤ-ι (QLS.Lcoeff n))
