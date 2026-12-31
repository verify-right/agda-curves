{-# OPTIONS --safe --without-K #-}
-- Conversion of the ℕ point-estimate window to the ℚ form used by `Curves.ZetaSharpBound.Curve`.
--
-- `fromℕ` is the ring map of `Arithmetic.IntegerTransport` on ℚ; `_^_` is the power of
-- `Matrix.TraceSquareBound` (x ^ zero = 1, x ^ suc k = x * x ^ k), the power in `ZetaSharpBound.Curve`.
module Curves.ZetaSharpPointEstimate where

open import Data.Nat.Base as ℕ using (zero; suc)
import Data.Nat.Properties as NP
import Data.Rational.Base as ℚ
open import Data.Rational.Base using (1ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.OrderedSymmetricForm using (DiscreteOrderedField; module Facts)
open import Matrix.OrderedSymmetricFormRational using (ℚ-field)
open import Matrix.TraceSquareBound ℚ-field using (_^_)
open import Arithmetic.IntegerTransport (DiscreteOrderedField.commutativeRing ℚ-field)
  using (fromℕ; fromℕ-*)
open import Algebra.GraeffeGrowthBound ℚ-field using (∣_∣; abs-le)
open import Curves.PointEstimateRational using (window-two-sided; le-eq)
open import Data.Product.Base using (proj₁; proj₂)

private
  R = DiscreteOrderedField.commutativeRing ℚ-field
  open CommutativeRing R using (_+_; -_; _*_; +-identityʳ)
  open Facts ℚ-field using (neg-neg; neg-antimono)

-- fromℕ (q ^ k) = fromℕ q ^ k.
fromℕ-pow : ∀ q k → fromℕ (q ℕ.^ k) ≡ fromℕ q ^ k
fromℕ-pow q zero = +-identityʳ 1ℚ
fromℕ-pow q (suc k) = trans (fromℕ-* q (q ℕ.^ k)) (cong (fromℕ q *_) (fromℕ-pow q k))

-- The point-estimate of `Curves.PointEstimateDeltaOne` for a field with F elements (in ℕ):
--   X ≤ F + C·s  and  F + 1 ≤ X + C·s,
-- as the rational bound |X − (F + 1)| ≤ C·s with the absolute value of `ZetaSharpBound.Curve`.
abs-window : ∀ X F C s → X ℕ.≤ F ℕ.+ (C ℕ.* s) → suc F ℕ.≤ X ℕ.+ (C ℕ.* s) →
  ∣ fromℕ X + - fromℕ (suc F) ∣ ℚ.≤ fromℕ C * fromℕ s
abs-window X F C s hX hY = abs-le (proj₂ pair) (le-eq refl (neg-neg cs) (neg-antimono (proj₁ pair)))
  where
  cs = fromℕ C * fromℕ s
  pair = window-two-sided X F C s (NP.≤-trans hX (NP.+-mono-≤ (NP.n≤1+n F) NP.≤-refl)) hY
