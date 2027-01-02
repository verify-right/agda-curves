{-# OPTIONS --safe --without-K #-}
-- Hasse–Weil bound for y² = X^(2g+1) + f₀(X), g = g′ + 1, over F_q, q = p^a with p an odd prime,: (N₁ − q − 1)² ≤ (2g)²·q,
-- without the hypotheses `count` and `X≡` of `Curves.HasseWeilOddFinal`.
--   * `count` is `Curves.HasseWeilTowerCount.count`;
--   * `X≡` is `Curves.ExtensionAffineCountWindow.X≡` at `Curves.HasseWeilWindowField.AA≡`.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc; _+_; _^_; z≤n; s≤s)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Data.Integer.Base as ℤ using (ℤ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Curves.RingCharacteristic using (rep; module MultRep)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)

module Curves.HasseWeilOddBound (Q : ℕ)
  {_⊕_ _⊗_ : Fin (suc Q) → Fin (suc Q) → Fin (suc Q)} {⊖_ : Fin (suc Q) → Fin (suc Q)} {𝟘 𝟙 : Fin (suc Q)}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (p k a : ℕ) (prime : Prime p) (p≡ : p ≡ suc (k + k)) (card : suc Q ≡ p ^ a)
  (charF : rep _⊕_ 𝟘 p 𝟙 ≡ 𝟘)
  (g′ : ℕ)
  (h : ℕ) (h>0 : 0 ℕ.< h) (odd-F : h + h ≡ Q) (neg : (⊖ 𝟙) ≢ 𝟙)
  (f₀ : Poly isFieldF) (f₀-below : Below isFieldF f₀ (suc (suc g′ + suc g′)))
  where

import Curves.HasseWeilTowerCount Q isFieldF inverseF 1≢0F p k a prime p≡ card charF g′ h h>0 odd-F neg as TC
import Curves.HasseWeilWindowField Q isFieldF inverseF 1≢0F p k a prime p≡ card charF g′ h h>0 odd-F neg f₀ f₀-below as WF
import Curves.SharpTraceHyperelliptic Q isFieldF inverseF 1≢0F p a prime card charF g′ as SH
import Curves.ExtensionAffineCountWindow Q isFieldF inverseF 1≢0F p a prime card charF (suc (suc g′ + suc g′)) (s≤s z≤n) SH.cop f₀ f₀-below as WN
import Curves.HasseWeilOddFinal Q isFieldF inverseF 1≢0F p a prime card charF g′ h h>0 odd-F neg as O

private
  2g : ℕ
  2g = suc (g′ + suc g′)

-- The hypothesis `X≡` of `Curves.HasseWeilOddFinal`.
X≡ : ∀ j → O.X f₀ f₀-below WF.AA (TC.count f₀) j ≡ suc (WF.AA (j + (suc j + 0)))
X≡ = WN.X≡ WF.AA WF.AA≡

-- N₁ = suc (AA 0): the affine points over F_q and the point at infinity.
bound : (suc (WF.AA 0) ℤ.⊖ (suc Q + 1)) ℤ.* (suc (WF.AA 0) ℤ.⊖ (suc Q + 1)) ℤ.≤ ℤ.+ (2g ℕ.* 2g ℕ.* suc Q)
bound = O.hasse-weil-odd-final f₀ f₀-below WF.AA (TC.count f₀) X≡
