{-# OPTIONS --safe --without-K #-}
-- The sharp trace bound for a superelliptic curve y^m = f(x) with gcd(m, d) = 1, from the
-- point-estimate over the fields F_{q^{2j}}.
--
-- Parameters (the same roles as in `Curves.ZetaSharpBoundDivisors.Divisors`):
--   q = suc Q, h, g, B (closed points of each degree), count (A_n = h·lineCount q (n+1−g) for n ≥ max(0, 2g−1)).
-- Field family: for each j, X j = N₀ + I is the number of rational points (affine and at infinity) of
-- the curve over F_{q^{2 suc j}}. Its window is the output of `Curves.PointEstimateDeltaOne.point-estimate`
-- for that field, with constant suc Cn and s = q^{suc j}, the square root of the field size q^{2 suc j}.
-- `cop : Coprime (suc m′) d` is the hypothesis under which that window is proved (Δ = 1, one point at infinity).
-- `link`: the number of rational points over F_{q^{2j}} is N_{2j} = pointCount B (2j), the Frobenius-orbit count.
-- The euler hypothesis is discharged by `Curves.ZetaSharpBoundDivisors`.
module Curves.ZetaSharpGcdOne where

open import Data.Nat.Base as ℕ using (ℕ; suc; _∸_)
import Data.Nat.Properties as NP
open import Data.Nat.Coprimality using (Coprime)
open import Data.Product.Base using (_×_; proj₁; proj₂)
import Data.Rational.Base as ℚ
open import Relation.Binary.PropositionalEquality using (_≡_; cong; subst; subst₂; sym)
open import Matrix.OrderedSymmetricForm using (DiscreteOrderedField)
open import Matrix.OrderedSymmetricFormRational using (ℚ-field)
open import Algebra.GraeffeGrowthBound ℚ-field using (∣_∣)
open import Matrix.TraceSquareBound ℚ-field using (_^_)
open import Arithmetic.IntegerTransport (DiscreteOrderedField.commutativeRing ℚ-field) using (fromℕ)
open import LinearAlgebra.ProjectiveCount using (lineCount)
open import NumberTheory.FormalEulerProduct (DiscreteOrderedField.commutativeRing ℚ-field) using (pointCount)
import Curves.ZetaSharpBoundDivisors as ZD
open import Curves.EffectiveDivisors using (divisorCount)
open import Curves.ZetaSharpPointEstimate using (fromℕ-pow; abs-window)
open import Algebra.Bundles using (CommutativeRing)

private
  R = DiscreteOrderedField.commutativeRing ℚ-field
  open CommutativeRing R using (_+_; -_; _*_)

module _ (Q h g m′ d : ℕ) (cop : Coprime (suc m′) d) (B : ℕ → ℕ) (Cn : ℕ) (X : ℕ → ℕ)
  (count : ∀ n → 2 ℕ.* g ∸ 1 ℕ.≤ n → divisorCount B n ≡ h ℕ.* lineCount (suc Q) (suc n ∸ g))
  (link : ∀ j → pointCount B (2 ℕ.* suc j) ≡ X j)
  (window : ∀ j → X j ℕ.≤ (suc Q) ℕ.^ (2 ℕ.* suc j) ℕ.+ (suc Cn ℕ.* ((suc Q) ℕ.^ suc j)) ×
                    suc ((suc Q) ℕ.^ (2 ℕ.* suc j)) ℕ.≤ X j ℕ.+ (suc Cn ℕ.* ((suc Q) ℕ.^ suc j))) where
  open ZD.Divisors Q h g B count

  point-estimate : ∀ j → ∣ fromℕ (pointCount B (2 ℕ.* suc j)) + - fromℕ (suc (q ℕ.^ (2 ℕ.* suc j))) ∣
                          ℚ.≤ fromℕ (suc Cn) ℚ.* fromℕ q ^ suc j
  point-estimate j = subst₂ ℚ._≤_ (sym lhs-eq) (cong (fromℕ (suc Cn) *_) (fromℕ-pow q (suc j)))
    (abs-window (X j) (q ℕ.^ (2 ℕ.* suc j)) (suc Cn) (q ℕ.^ suc j) (proj₁ (window j)) (proj₂ (window j)))
    where
    lhs-eq : ∣ fromℕ (pointCount B (2 ℕ.* suc j)) + - fromℕ (suc (q ℕ.^ (2 ℕ.* suc j))) ∣
               ≡ ∣ fromℕ (X j) + - fromℕ (suc (q ℕ.^ (2 ℕ.* suc j))) ∣
    lhs-eq = cong (λ z → ∣ fromℕ z + - fromℕ (suc (q ℕ.^ (2 ℕ.* suc j))) ∣) (link j)

  -- (N₁ − q − 1)² ≤ 4g²q from the divisor count and the point-estimate above.
  gcd-one-sharp-bound : (fromℕ (pointCount B 1) + - fromℕ (suc q)) * (fromℕ (pointCount B 1) + - fromℕ (suc q))
                          ℚ.≤ fromℕ (4 ℕ.* g ℕ.* g ℕ.* q)
  gcd-one-sharp-bound = sharp-bound Cn point-estimate
