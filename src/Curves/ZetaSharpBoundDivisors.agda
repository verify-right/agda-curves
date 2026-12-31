{-# OPTIONS --safe --without-K #-}
-- The sharp trace bound with A_n defined as the number of effective divisors.
--
-- For point counts B, let A_n = `divisorCount B n` (`Curves.EffectiveDivisors`).
--   `euler-divisorCount`: the hypothesis `euler` of `Curves.ZetaSharpBound.Curve` holds for this A
--                         (`Curves.EulerDivisors.zeta-coeff` over ℚ);
--   `Divisors`:           `ZetaSharpBound.Curve` with that hypothesis discharged. It assumes
--                         A_n = h·lineCount q (n+1−g) for n ≥ max(0, 2g−1), and `sharp-bound` keeps the point estimate.
-- Riemann–Roch, |Picⁿ| = h and the point estimate are not proved here. If B d counts the orbits of size d of a
-- permutation σ of a finite set, then #Fix(σⁿ) = Σ_{d∣n} d·B d (`NumberTheory.FrobeniusSet.fixed-count`).
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., 2009, Theorems 5.1.15 and 5.2.3.
module Curves.ZetaSharpBoundDivisors where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_)
open import Data.Rational.Base as ℚ using (ℚ; 1ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)
open import Matrix.OrderedSymmetricForm using (DiscreteOrderedField)
open import Matrix.OrderedSymmetricFormRational using (ℚ-field)
open import LinearAlgebra.ProjectiveCount using (lineCount)
open import NumberTheory.FormalEulerProduct (DiscreteOrderedField.commutativeRing ℚ-field) using (module Degree)
open import Arithmetic.IntegerTransport (DiscreteOrderedField.commutativeRing ℚ-field) using (fromℕ)
open import Polynomial.ListRing (DiscreteOrderedField.commutativeRing ℚ-field) using (coeff)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.Monoid.Mult (CommutativeRing.+-monoid (DiscreteOrderedField.commutativeRing ℚ-field))
  using (_×_)
open import Curves.EffectiveDivisors using (divisorCount)
open import Curves.EulerDivisors (DiscreteOrderedField.commutativeRing ℚ-field) using (zeta-coeff)
import Curves.ZetaSharpBound as Sharp

private
  ×-fromℕ : ∀ n → n × 1ℚ ≡ fromℕ n
  ×-fromℕ zero = refl
  ×-fromℕ (suc n) = cong (1ℚ ℚ.+_) (×-fromℕ n)

euler-divisorCount : ∀ B M n → n ℕ.≤ M → coeff (Degree.zeta M B) n ≡ fromℕ (divisorCount B n)
euler-divisorCount B M n n≤M = trans (zeta-coeff M B n n≤M) (×-fromℕ (divisorCount B n))

module Divisors (Q h g : ℕ) (B : ℕ → ℕ)
  (count : ∀ n → 2 ℕ.* g ∸ 1 ℕ.≤ n → divisorCount B n ≡ h ℕ.* lineCount (suc Q) (suc n ∸ g)) where

  open Sharp.Curve Q h g B (divisorCount B) (euler-divisorCount B) count public
