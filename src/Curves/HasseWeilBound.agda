{-# OPTIONS --safe --without-K #-}
-- Hasse–Weil bound for y² = X^(2g+1) + f₀(X) over an odd prime field F_q, for every g: (N₁ − q − 1)² ≤ (2g)²·q.
-- This is `Curves.HasseWeilBoundPower.Half` at p = q, a = 1.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Data.Integer.Base as ℤ using (ℤ; +_; _⊖_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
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

import Data.Nat.Properties as NP
import Curves.HasseWeilBoundPower as Power

-- The prime field instance p = q, k = h, a = 1 of `Curves.HasseWeilBoundPower`.
open Power.Half Q isFieldF inverseF 1≢0F (suc Q) h 1 prime (cong suc (sym odd-F)) (sym (NP.^-identityʳ (suc Q))) charF
  h h>0 odd-F neg public
