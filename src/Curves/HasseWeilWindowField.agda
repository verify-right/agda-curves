{-# OPTIONS --safe --without-K #-}
-- The closed count AA of `Curves.HasseWeilTowerCount` over the extension of degree k j + 1 equals the affine count
-- `Curves.ExtensionAffineCountWindow.countE` of y² = X^(2g+1) + f₀ over the tower field of `Curves.ExtensionFieldFamily`.
--
-- Both are the sum over x of #{y : y² = f(x)} over the same field `FiniteFieldMonicTower.Ext (k j)`. They differ in the
-- polynomial: `AA` uses `Resultant.monic (2g) (coeff f₀)`, `countE` uses X^(2g+1) + f₀. These agree
-- coefficientwise (`Curves.SuperellipticMonicForm.f≈monic`), so their evaluations agree.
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

module Curves.HasseWeilWindowField (Q : ℕ)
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
import Curves.SharpTraceHyperelliptic Q isFieldF inverseF 1≢0F p a prime card charF g′ as SH
import Curves.ExtensionAffineCountWindow Q isFieldF inverseF 1≢0F p a prime card charF (suc (suc g′ + suc g′)) (s≤s z≤n) SH.cop f₀ f₀-below as WN
import Curves.ExtensionFieldFamily Q isFieldF inverseF 1≢0F p charF as EF
import Curves.HasseWeilTowerVia Q isFieldF inverseF 1≢0F p k a prime p≡ card charF g′ h h>0 odd-F neg f₀ f₀-below as V

AA : ℕ → ℕ
AA = TC.AA f₀

open import Data.Product.Base using (proj₂)
open import Data.Fin.Properties using (_≟_)
import LinearAlgebra.FiniteFieldTowerFibreSum isFieldF inverseF 1≢0F as TF
open import Algebra.Polynomial.MonicGauss isFieldF _≟_ inverseF 1≢0F {q = suc Q} (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
  using (monic-irreducible-exists)
import Curves.SuperellipticRing isFieldF inverseF 1≢0F 1 (suc (suc g′ + suc g′)) (s≤s z≤n) f₀ f₀-below as RF

-- The sum over the tower field of degree k j + 1, as an opaque function of the tower data.
sumE : ℕ → ℤ
sumE j = TF.sum _ (EF.k j) (proj₂ (monic-irreducible-exists (EF.k j))) RF.f

sumE≡ : ∀ j → sumE j ≡ WN.countE j
sumE≡ j = TF.sum-def _ (EF.k j) (proj₂ (monic-irreducible-exists (EF.k j))) RF.f

probe : ∀ j → V.raw (EF.k j) ≡ sumE j
probe j = refl

AA≡ : ∀ j → ℤ.+ AA (EF.k j) ≡ WN.countE j
AA≡ j = trans (V.via (EF.k j)) (trans (probe j) (sumE≡ j))
