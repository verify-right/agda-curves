{-# OPTIONS --safe --without-K #-}
-- Hasse–Weil bound for y² = X^(2g+1) + f₀(X) over an odd prime field F_q, for every g: (N₁ − q − 1)² ≤ (2g)²·q.
-- `Curves.HasseWeilFinal.hasse-weil-final` with both hypotheses proved:
--   * `count` by `LinearAlgebra.FiniteFieldQuadraticSumCountAll.count` and `Curves.HasseWeilLSeriesSdiv.Sdiv≡`;
--   * `X≡`, needed for g > 0, by `Curves.HasseWeilOddBound.X≡`.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Data.Unit.Base using (tt)
open import Data.Integer.Base as ℤ using (ℤ; +_; _⊖_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; cong)
open import Curves.RingCharacteristic using (rep; module MultRep)

module Curves.HasseWeilBound (Q : ℕ)
  {_⊕_ _⊗_ : Fin (suc Q) → Fin (suc Q) → Fin (suc Q)} {⊖_ : Fin (suc Q) → Fin (suc Q)} {𝟘 𝟙 : Fin (suc Q)}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (charF : rep _⊕_ 𝟘 (suc Q) 𝟙 ≡ 𝟘)
  (prime : Prime (suc Q))
  (h : ℕ) (h>0 : 0 ℕ.< h) (odd-F : h + h ≡ Q) (neg : (⊖ 𝟙) ≢ 𝟙)
  where

open import Algebra.Polynomial.Base isFieldF using (Poly; coeff)
open import Algebra.Polynomial.DegreeBound isFieldF using (Below)
open MultRep isFieldF using (mult-rep)
import LinearAlgebra.FiniteFieldQuadraticSumCountAll as CountAll
import Curves.HasseWeilLSeriesSdiv as SD
import Curves.HasseWeilOddBound as OB
import Curves.HasseWeilFinal Q isFieldF inverseF 1≢0F charF prime h h>0 odd-F neg as F

-- The number of affine points of y² = X^(2g+1) + f₀(X) over the extension of degree r + 1.
private
  module All (g : ℕ) (f₀ : Poly) =
    CountAll isFieldF inverseF 1≢0F prime (trans (mult-rep (suc Q)) charF) h h>0 odd-F neg (g + g) (coeff f₀) g refl

AA : ℕ → Poly → ℕ → ℕ
AA g f₀ = All.AA g f₀

count : ∀ g f₀ → F.Count g f₀ (AA g f₀)
count g f₀ r = trans (All.count g f₀ r) (cong (λ z → + (suc Q ^ suc r) ℤ.+ z)
  (SD.Sdiv≡ Q isFieldF inverseF 1≢0F h h>0 odd-F neg (g + g) (coeff f₀) g refl (suc r)))

hyp : ∀ g f₀ (b : Below f₀ (suc (g + g))) → F.Hyp g f₀ b (AA g f₀) (count g f₀)
hyp zero f₀ b = tt
hyp (suc g′) f₀ b = OB.X≡ Q isFieldF inverseF 1≢0F charF prime g′ h h>0 odd-F neg f₀ b

-- N₁ = suc (AA g f₀ 0): the affine points over F_q and the point at infinity.
hasse-weil : ∀ g f₀ → Below f₀ (suc (g + g)) →
  (suc (AA g f₀ 0) ⊖ (suc Q + 1)) ℤ.* (suc (AA g f₀ 0) ⊖ (suc Q + 1)) ℤ.≤ + ((g + g) * (g + g) * suc Q)
hasse-weil g f₀ b = F.hasse-weil-final g f₀ b (AA g f₀) (count g f₀) (hyp g f₀ b)
