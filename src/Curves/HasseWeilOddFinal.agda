{-# OPTIONS --safe --without-K #-}
-- Hasse–Weil bound for y² = x^(2g+1) + f₀(x) over an odd prime field F_q, g = g′ + 1:  (N₁ − q − 1)² ≤ (2g)²·q.
--
-- Composition of
--   * `Curves.HasseWeilLSeries` (L-series of the quadratic character, its power sums at every r from `count`), and
--   * `Curves.SharpTraceHyperelliptic.hasse-weil-odd` (sharp trace bound from the power sums and the point-estimate windows).
-- Data: F_q on Fin (suc Q), q = 2h + 1 (`odd-F`), ⊖𝟙 ≢ 𝟙 (`neg`), f₀ with Below f₀ (2g+1); the curve is
-- y² = X^(2g+1) + f₀(X), i.e. f = X^(m+1) + Σ g_i Xⁱ with g i = coeff f₀ i and m = 2g.
-- Hypotheses (nothing else):
--   * `count`: for every r, AA r = q^(r+1) + Sdiv (r+1), the number AA r of affine points of y² = f(x) over the
--     extension of degree r+1 of `LinearAlgebra.FiniteFieldMonicTower.Ext`. Source: `Count.affine-count≡` of
--     `LinearAlgebra.FiniteFieldQuadraticSum` (with w = `Matrix.QuadraticLSeries.w`, justified by
--     `LinearAlgebra.FiniteFieldQuadraticSumWeight.w-res`), with its hypotheses `norm-res-root`, `res-embed`.
--   * `X≡`: the affine count of `Curves.PointEstimateFamily` over the field of `Curves.ExtensionFieldFamily` of degree
--     2(j+1), plus the point at infinity, equals AA (2j+1) + 1 (two models of F_{q^(2(j+1))} give the same count).
-- N r = AA (r − 1) + 1 (N 0 = 1 is unused).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_; z≤n; s≤s)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Data.Integer.Base as ℤ using (ℤ; +_; _⊖_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym)
import Data.Nat.Properties as NP
open import Curves.RingCharacteristic using (rep)
import Curves.SharpTraceHyperelliptic

module Curves.HasseWeilOddFinal (Q : ℕ)
  {_⊕_ _⊗_ : Fin (suc Q) → Fin (suc Q) → Fin (suc Q)} {⊖_ : Fin (suc Q) → Fin (suc Q)} {𝟘 𝟙 : Fin (suc Q)}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (charF : rep _⊕_ 𝟘 (suc Q) 𝟙 ≡ 𝟘)
  (prime : Prime (suc Q))
  (g′ : ℕ)
  (h : ℕ) (h>0 : 0 ℕ.< h) (odd-F : h + h ≡ Q) (neg : (⊖ 𝟙) ≢ 𝟙)
  where

open import Algebra.Polynomial.Base isFieldF using (Poly; coeff)
open import Algebra.Polynomial.DegreeBound isFieldF using (Below)
private
  module FR = CommutativeRing (record { isCommutativeRing = isFieldF })
open import Algebra.Properties.Semiring.Exp FR.semiring using () renaming (_^_ to _^F_)

private
  -- 2g = m + 1 with g = suc g′, and the constant c = (−1)^(2g+1) of `FiniteFieldQuadraticSumWeight`.
  2g : ℕ
  2g = suc (g′ + suc g′)

module _ (f₀ : Poly) (f₀-below : Below f₀ (suc 2g)) where

  import Curves.HasseWeilLSeries Q isFieldF inverseF 1≢0F h h>0 odd-F neg 2g (coeff f₀) ((⊖ 𝟙) ^F suc 2g) (suc g′) refl as LS
  module SH = Curves.SharpTraceHyperelliptic Q isFieldF inverseF 1≢0F charF prime g′
  module _ (AA : ℕ → ℕ)
    (count : ∀ r → + AA r ≡ + (suc Q ^ suc r) ℤ.+ LS.Sdiv (suc r)) where

    N : ℕ → ℕ
    N zero = 1
    N (suc r) = suc (AA r)

    X : ℕ → ℕ
    X = SH.Xcount f₀ f₀-below N LS.cq LS.cq0 (LS.Lcoeff 1) refl

    module _ (X≡ : ∀ j → X j ≡ suc (AA (j + (suc j + 0)))) where

      N-even : ∀ j → N (2 * suc j) ≡ X j
      N-even j = sym (X≡ j)

      hasse-weil-odd-final : (suc (AA 0) ⊖ (suc Q + 1)) ℤ.* (suc (AA 0) ⊖ (suc Q + 1)) ℤ.≤ + (2g * 2g * suc Q)
      hasse-weil-odd-final = SH.hasse-weil-odd f₀ f₀-below N LS.cq LS.cq0 (LS.Lcoeff 1) refl N-even (LS.power-sum AA count)
