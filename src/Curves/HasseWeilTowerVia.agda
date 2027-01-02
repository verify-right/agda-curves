{-# OPTIONS --safe --without-K #-}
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

module Curves.HasseWeilTowerVia (Q : ℕ)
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

import Algebra.Polynomial.Base isFieldF as PFB
open PFB using (coeff)
open MultRep isFieldF using (mult-rep)
import Curves.HasseWeilTowerCount Q isFieldF inverseF 1≢0F p k a prime p≡ card charF g′ h h>0 odd-F neg as TC
import LinearAlgebra.FiniteFieldMonicTower isFieldF inverseF 1≢0F as Tower
import LinearAlgebra.FiniteFieldQuadraticSumCountAll isFieldF inverseF 1≢0F p k a prime p≡ card (trans (mult-rep p) charF) h h>0 odd-F neg
  (suc (g′ + suc g′)) (coeff f₀) (suc g′) refl as All
import Curves.SuperellipticMonicForm isFieldF inverseF 1≢0F (suc (g′ + suc g′)) as SM

import Curves.SuperellipticRing
module RFm = Curves.SuperellipticRing isFieldF inverseF 1≢0F 1 (suc (suc g′ + suc g′)) (s≤s z≤n) f₀ f₀-below


open import Data.List.Base using (map)
import Algebra.Polynomial.Base as PBase
import Matrix.Resultant as Res

monic-eq : Res.monic isFieldF (suc (g′ + suc g′)) (coeff f₀) PFB.≈ₚ RFm.f
monic-eq = PFB.≈-sym (SM.f≈monic f₀ f₀-below)

raw : ℕ → ℤ
raw r = All.raw r RFm.f

via : ∀ r → ℤ.+ TC.AA f₀ r ≡ raw r
via r = All.via r RFm.f monic-eq
