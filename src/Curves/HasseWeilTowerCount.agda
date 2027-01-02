{-# OPTIONS --safe --without-K #-}
-- The affine points of y² = X^(2g+1) + f₀(X), g = g′ + 1, over the extension `FiniteFieldMonicTower.Ext r` of degree
-- r + 1 of F = F_q, for every r.
--   * `AA r`: the number of pairs (x, y) with y² = Resultant.monic (2g) (coeff f₀) at x;
--   * `count`: AA r = q^(r+1) + Sdiv (r+1), with Sdiv of `Curves.HasseWeilLSeries`. This is
--     `LinearAlgebra.FiniteFieldQuadraticSumCountAll.count` after `Curves.HasseWeilLSeriesSdiv.Sdiv≡`.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc; _+_; _^_)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Data.Integer.Base as ℤ using ()
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; cong)
open import Curves.RingCharacteristic using (rep; module MultRep)

module Curves.HasseWeilTowerCount (Q : ℕ)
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
import LinearAlgebra.FiniteFieldQuadraticSumCountAll as CountAll
private
  module FR = CommutativeRing (record { isCommutativeRing = isFieldF })
open import Algebra.Properties.Semiring.Exp FR.semiring using () renaming (_^_ to _^F_)

open MultRep isFieldF using (mult-rep)

private
  2g : ℕ
  2g = suc (g′ + suc g′)

module _ (f₀ : Poly) where

  import Curves.HasseWeilLSeriesSdiv Q isFieldF inverseF 1≢0F h h>0 odd-F neg 2g (coeff f₀) (suc g′) refl as SD

  import Curves.HasseWeilLSeries Q isFieldF inverseF 1≢0F h h>0 odd-F neg 2g (coeff f₀) ((⊖ 𝟙) ^F suc 2g) (suc g′) refl as LS
  private module All = CountAll isFieldF inverseF 1≢0F prime (trans (mult-rep (suc Q)) charF) h h>0 odd-F neg 2g (coeff f₀) (suc g′) refl

  AA : ℕ → ℕ
  AA = All.AA

  count : ∀ r → ℤ.+ AA r ≡ ℤ.+ (suc Q ^ suc r) ℤ.+ LS.Sdiv (suc r)
  count r = trans (All.count r) (cong (λ z → ℤ.+ (suc Q ^ suc r) ℤ.+ z) (SD.Sdiv≡ (suc r)))
