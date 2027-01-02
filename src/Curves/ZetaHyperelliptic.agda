{-# OPTIONS --safe --without-K #-}
-- Rationality of the zeta series of y² = X^(2g+1) + Σ_{i≤2g} f₀ᵢXⁱ over an odd prime field F_q, for every g ≥ 0.
--
-- N r = (number of affine solutions over the extension of degree r + 1) + 1, the added point being the one at infinity.
-- Z = exp(Σ_{r≥1} N_{r−1} Tʳ/r) over ℚ (`Curves.PointCountZeta.zeta`). Results:
--   `zeta-rational`:  (1−T)(1−qT)·Z = L, coefficient by coefficient;
--   `L-degree`:       Lₙ = 0 for n > 2g;
--   `L-zero`:         L₀ = 1.
-- L n : ℤ is the sum of the quadratic character of Res(b, f) over monic b of degree n (`Matrix.QuadraticLSeries`).
-- Proof: `HasseWeilLSeries.power-sum` computes the power sums of L from `HasseWeilBound.count`; the series with given
-- logarithmic derivative and constant coefficient is unique (`Curves.ZetaFromPowerSums`). Riemann–Roch is not used.
-- Assumptions: those of `Curves.HasseWeilBound`. Coefficients of f₀ of degree > 2g do not occur in the equation, so no
-- degree bound on f₀ is needed. Squarefreeness of f is not assumed: Z is the zeta series of the counts N r, and it is
-- the zeta function of the smooth projective model only when f is squarefree. That identification, the functional
-- equation of L and the absolute values of its reciprocal roots are not proved here.
-- Reference: S. Kopparty, The Weil bounds, §4; H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., 2009,
--   Theorem 5.1.15 (there by Riemann–Roch).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc; _+_)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; trans; cong)
open import Curves.RingCharacteristic using (rep)

module Curves.ZetaHyperelliptic (Q : ℕ)
  {_⊕_ _⊗_ : Fin (suc Q) → Fin (suc Q) → Fin (suc Q)} {⊖_ : Fin (suc Q) → Fin (suc Q)} {𝟘 𝟙 : Fin (suc Q)}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (charF : rep _⊕_ 𝟘 (suc Q) 𝟙 ≡ 𝟘)
  (prime : Prime (suc Q))
  (h : ℕ) (h>0 : 0 ℕ.< h) (odd-F : h + h ≡ Q) (neg : (⊖ 𝟙) ≢ 𝟙)
  where

open import Algebra.Polynomial.Base isFieldF using (Poly)
open import Rational.IntegerEmbedding using (ι)
open import Curves.SharpTraceFromPointCounts using (fromℤ-ι)
open import Curves.PointCountZeta using (R; zeta; rational)
open import Polynomial.PowerSumRecursion R using (_⊛_)
open import Curves.ZetaRationality R using (denominator)
import Curves.HasseWeilBound Q isFieldF inverseF 1≢0F charF prime h h>0 odd-F neg as HW

-- Points over the extension of degree r + 1, with the point at infinity.
N : ℕ → Poly → ℕ → ℕ
N g f₀ r = suc (HW.AA g f₀ r)

-- The coefficients of the numerator.
L : ℕ → Poly → ℕ → ℤ
L g f₀ = HW.LS.Lcoeff g f₀

L-zero : ∀ g f₀ → L g f₀ 0 ≡ + 1
L-zero g f₀ = HW.LS.Lcoeff-zero g f₀

L-degree : ∀ g f₀ n → g + g ℕ.< n → L g f₀ n ≡ + 0
L-degree g f₀ = HW.LS.Lcoeff-vanishes g f₀

zeta-rational : ∀ g f₀ n → (denominator (ι (+ suc Q)) ⊛ zeta (N g f₀)) n ≡ ι (L g f₀ n)
zeta-rational g f₀ n = trans
  (rational (suc Q) (g + g) (HW.LS.cq g f₀) (N g f₀) (HW.LS.cq0 g f₀)
    (λ k lt → trans (fromℤ-ι (L g f₀ k)) (cong ι (L-degree g f₀ k lt)))
    (HW.LS.power-sum g f₀ (HW.AA g f₀) (HW.count g f₀)) n)
  (fromℤ-ι (L g f₀ n))
