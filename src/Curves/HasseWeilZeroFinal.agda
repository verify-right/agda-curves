{-# OPTIONS --safe --without-K #-}
-- Genus 0: y² = x + a over an odd prime field F_q has N₁ = q + 1 points, i.e. (N₁ − q − 1)² ≤ 0.
--
-- Composition of `Curves.HasseWeilLSeries` (m = 0, j = 0: f = X + g 0) and `Curves.SharpTraceHyperelliptic.hasse-weil-zero`.
-- Hypotheses as in `Curves.HasseWeilOddFinal`, without the comparison `X≡` (no windows are used):
--   * `count`: AA r = q^(r+1) + Sdiv (r+1), the closed form of `LinearAlgebra.FiniteFieldQuadraticSum.Count.affine-count≡`.
-- f = X + coeff f₀ 0 (only the constant coefficient of f₀ enters). N 1 = AA 0 + 1.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _^_)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Data.Integer.Base as ℤ using (ℤ; +_; _⊖_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Curves.RingCharacteristic using (rep)
import Curves.SharpTraceHyperelliptic
import Algebra.Polynomial.Base

module Curves.HasseWeilZeroFinal (Q : ℕ)
  {_⊕_ _⊗_ : Fin (suc Q) → Fin (suc Q) → Fin (suc Q)} {⊖_ : Fin (suc Q) → Fin (suc Q)} {𝟘 𝟙 : Fin (suc Q)}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (charF : rep _⊕_ 𝟘 (suc Q) 𝟙 ≡ 𝟘)
  (prime : Prime (suc Q))
  (h : ℕ) (h>0 : 0 ℕ.< h) (odd-F : h + h ≡ Q) (neg : (⊖ 𝟙) ≢ 𝟙)
  (f₀ : Algebra.Polynomial.Base.Poly isFieldF)
  where

open import Algebra.Polynomial.Base isFieldF using (coeff)
private
  module FR = CommutativeRing (record { isCommutativeRing = isFieldF })
open import Algebra.Properties.Semiring.Exp FR.semiring using () renaming (_^_ to _^F_)
import Curves.HasseWeilLSeries Q isFieldF inverseF 1≢0F h h>0 odd-F neg 0 (coeff f₀) ((⊖ 𝟙) ^F 1) 0 refl as LS
import Curves.SharpTraceHyperelliptic Q isFieldF inverseF 1≢0F charF prime 0 as SH

module _ (AA : ℕ → ℕ)
  (count : ∀ r → + AA r ≡ + (suc Q ^ suc r) ℤ.+ LS.Sdiv (suc r)) where

  hasse-weil-zero-final : (suc (AA 0) ⊖ (suc Q + 1)) ℤ.* (suc (AA 0) ⊖ (suc Q + 1)) ℤ.≤ + 0
  hasse-weil-zero-final = SH.hasse-weil-zero LS.cq LS.cq0 (λ { zero → 1 ; (suc r) → suc (AA r) }) (LS.power-sum AA count)
