{-# OPTIONS --safe --without-K #-}
-- The sharp trace bound of `Curves.ZetaSharpGcdOne` for y^m = f(x) with gcd(m, d) = 1, with its `window`
-- hypothesis discharged by the point-estimate family of `Curves.PointEstimateFamily`.
--
-- Hypotheses that remain (and are not proved here):
--   * `count`: the eventual divisor count A_n = h·lineCount q (n+1−g) of `Curves.ZetaSharpBoundDivisors`,
--     with the genus g of that count. The genus of the curve (`SB.g` in `Curves.TwoMapSuperellipticBound`) is
--     not identified with this g.
--   * `link`: #points over F_{q^(2j)} = pointCount B (2j) is the number of affine points plus I j.
--   * I j ≤ 1 for the points at infinity (`I≤1`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _<_; _≤_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; sym)
open import Curves.RingCharacteristic using (rep)

module Curves.ZetaSharpGcdOneFamily (Q : ℕ)
  {_⊕_ _⊗_ : Fin (suc Q) → Fin (suc Q) → Fin (suc Q)} {⊖_ : Fin (suc Q) → Fin (suc Q)} {𝟘 𝟙 : Fin (suc Q)}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (charF : rep _⊕_ 𝟘 (suc Q) 𝟙 ≡ 𝟘)
  (prime : Prime (suc Q))
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  where

import Data.Nat.Base as ℕ
import Data.Nat.Properties as NP
open import Data.Nat.Base using (_∸_)
import Data.Rational.Base as ℚ
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.OrderedSymmetricForm using (DiscreteOrderedField)
open import Matrix.OrderedSymmetricFormRational using (ℚ-field)
open import Arithmetic.IntegerTransport (DiscreteOrderedField.commutativeRing ℚ-field) using (fromℕ)
open import NumberTheory.FormalEulerProduct (DiscreteOrderedField.commutativeRing ℚ-field) using (pointCount)
open import LinearAlgebra.ProjectiveCount using (lineCount)
open import Curves.EffectiveDivisors using (divisorCount)
import Curves.ZetaSharpGcdOne as ZG
import Curves.PointEstimateFamily Q isFieldF inverseF 1≢0F (suc Q) 1 prime (sym (NP.^-identityʳ (suc Q))) charF m′ d d>0 cop as PF
open import Algebra.Polynomial.Base isFieldF using (Poly)
open import Algebra.Polynomial.DegreeBound isFieldF using (Below)

private
  R = DiscreteOrderedField.commutativeRing ℚ-field
  open CommutativeRing R using (_+_; -_; _*_)

module _ (f₀ : Poly) (f₀-below : Below f₀ d) (I : ℕ → ℕ) (I≤1 : ∀ j → I j ≤ 1) where

  module _ (h g : ℕ) (B : ℕ → ℕ)
    (count : ∀ n → 2 ℕ.* g ∸ 1 ℕ.≤ n → divisorCount B n ≡ h ℕ.* lineCount (suc Q) (suc n ∸ g))
    (link : ∀ j → pointCount B (2 ℕ.* suc j) ≡ PF.X f₀ f₀-below I I≤1 j) where

    gcd-one-sharp : (fromℕ (pointCount B 1) + - fromℕ (suc (suc Q))) * (fromℕ (pointCount B 1) + - fromℕ (suc (suc Q)))
                      ℚ.≤ fromℕ (4 ℕ.* g ℕ.* g ℕ.* suc Q)
    gcd-one-sharp = ZG.gcd-one-sharp-bound Q h g m′ d cop B (PF.Cn f₀ f₀-below I I≤1) (PF.X f₀ f₀-below I I≤1)
      count link (PF.window f₀ f₀-below I I≤1)
