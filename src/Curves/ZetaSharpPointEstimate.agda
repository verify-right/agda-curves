{-# OPTIONS --safe --without-K #-}
-- Conversion of the ℕ point-estimate window to the ℚ form used by `Curves.ZetaSharpBound.Curve`.
--
-- `fromℕ` is the ring map of `Arithmetic.IntegerTransport` on ℚ; `_^_` is the power of
-- `Matrix.TraceSquareBound` (x ^ zero = 1, x ^ suc k = x * x ^ k), the power in `ZetaSharpBound.Curve`.
module Curves.ZetaSharpPointEstimate where

open import Data.Nat.Base as ℕ using (zero; suc)
open import Data.Rational.Base using (1ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.OrderedSymmetricForm using (DiscreteOrderedField)
open import Matrix.OrderedSymmetricFormRational using (ℚ-field)
open import Matrix.TraceSquareBound ℚ-field using (_^_)
open import Arithmetic.IntegerTransport (DiscreteOrderedField.commutativeRing ℚ-field)
  using (fromℕ; fromℕ-*)

private
  R = DiscreteOrderedField.commutativeRing ℚ-field
  open CommutativeRing R using (_*_; +-identityʳ)

-- fromℕ (q ^ k) = fromℕ q ^ k.
fromℕ-pow : ∀ q k → fromℕ (q ℕ.^ k) ≡ fromℕ q ^ k
fromℕ-pow q zero = +-identityʳ 1ℚ
fromℕ-pow q (suc k) = trans (fromℕ-* q (q ℕ.^ k)) (cong (fromℕ q *_) (fromℕ-pow q k))
