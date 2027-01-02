{-# OPTIONS --safe --without-K #-}
-- The sums Sdiv of `LinearAlgebra.FiniteFieldQuadraticSumSeries` and of `Curves.HasseWeilLSeries` with
-- c = (−1)^(m+1) agree. Proved for variable m and g: the same comparison at concrete values is expensive.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc; _+_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym)

module Curves.HasseWeilLSeriesSdiv (Q : ℕ)
  {_⊕_ _⊗_ : Fin (suc Q) → Fin (suc Q) → Fin (suc Q)} {⊖_ : Fin (suc Q) → Fin (suc Q)} {𝟘 𝟙 : Fin (suc Q)}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (h : ℕ) (h>0 : 0 ℕ.< h) (odd-F : h + h ≡ Q) (neg : (⊖ 𝟙) ≢ 𝟙)
  (m : ℕ) (g : ℕ → Fin (suc Q)) (j : ℕ) (m≡j+j : m ≡ j + j)
  where

open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring (record { isCommutativeRing = isFieldF })) using () renaming (_^_ to _^F_)
import LinearAlgebra.FiniteFieldQuadraticSumSeries isFieldF inverseF 1≢0F h h>0 odd-F neg m g j m≡j+j as S
import Curves.HasseWeilLSeries Q isFieldF inverseF 1≢0F h h>0 odd-F neg m g ((⊖ 𝟙) ^F suc m) j m≡j+j as LS

Sdiv≡ : ∀ n → S.Sdiv n ≡ LS.Sdiv n
Sdiv≡ n = sym (LS.Sdiv-def n)
