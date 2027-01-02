{-# OPTIONS --safe --without-K #-}
-- Hasse–Weil bound for y² = x^(2g+1) + f₀(x) over an odd prime field F_q, for every genus g:
--   (N₁ − q − 1)² ≤ (2g)²·q,  N₁ = AA 0 + 1.
-- g = 0: `Curves.HasseWeilZeroFinal`; g = g′ + 1: `Curves.HasseWeilOddFinal`. Hypotheses:
--   * `count` (all g): AA r = q^(r+1) + Sdiv (r+1), the closed form `LinearAlgebra.FiniteFieldQuadraticSum.Count.affine-count≡`;
--   * `X≡` (only g > 0, `Hyp`): the window count over F_{q^(2(j+1))} plus infinity equals AA (2j+1) + 1.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Data.Unit.Base using (⊤)
open import Data.Integer.Base as ℤ using (ℤ; +_; _⊖_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Curves.RingCharacteristic using (rep)

module Curves.HasseWeilFinal (Q : ℕ)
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
private
  module FR = CommutativeRing (record { isCommutativeRing = isFieldF })
open import Algebra.Properties.Semiring.Exp FR.semiring using () renaming (_^_ to _^F_)
import Curves.HasseWeilLSeries
import Curves.HasseWeilZeroFinal
import Curves.HasseWeilOddFinal

module LS (g : ℕ) (f₀ : Poly) =
  Curves.HasseWeilLSeries Q isFieldF inverseF 1≢0F h h>0 odd-F neg (g + g) (coeff f₀) ((⊖ 𝟙) ^F suc (g + g)) g refl
module O (g′ : ℕ) = Curves.HasseWeilOddFinal Q isFieldF inverseF 1≢0F charF prime g′ h h>0 odd-F neg

-- The point-count identity for the extension of degree r + 1.
Count : ∀ g f₀ → (ℕ → ℕ) → Set
Count g f₀ AA = ∀ r → + AA r ≡ + (suc Q ^ suc r) ℤ.+ LS.Sdiv g f₀ (suc r)

-- The window comparison, needed only for g > 0.
Hyp : ∀ g f₀ (b : Below f₀ (suc (g + g))) AA → Count g f₀ AA → Set
Hyp zero f₀ b AA count = ⊤
Hyp (suc g′) f₀ b AA count = ∀ j → O.X g′ f₀ b AA count j ≡ suc (AA (j + (suc j + 0)))

hasse-weil-final : ∀ g f₀ (b : Below f₀ (suc (g + g))) AA (count : Count g f₀ AA) → Hyp g f₀ b AA count →
  (suc (AA 0) ⊖ (suc Q + 1)) ℤ.* (suc (AA 0) ⊖ (suc Q + 1)) ℤ.≤ + ((g + g) * (g + g) * suc Q)
hasse-weil-final zero f₀ b AA count _ =
  Curves.HasseWeilZeroFinal.hasse-weil-zero-final Q isFieldF inverseF 1≢0F charF prime h h>0 odd-F neg f₀ AA count
hasse-weil-final (suc g′) f₀ b AA count X≡ = O.hasse-weil-odd-final g′ f₀ b AA count X≡
