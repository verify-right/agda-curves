{-# OPTIONS --safe --without-K #-}
-- An element of the coordinate ring of y^m = f(x) (f monic of degree d, gcd(m, d) = 1) without a pole at
-- infinity is a constant.
--
-- Result (`constant`). If h = Σ_j h_j y^j has pole order ν∞ h ≤ 0, every coefficient of xᵃ yʲ in h with
-- (j, a) ≠ (0, 0) is zero.
-- Proof. A non-zero coefficient of xᵃ yʲ forces j·d + a·m ≤ ν∞ h (`Curves.DifferentialInfinity.pole-bound`), and
-- j·d + a·m = 0 with d, m > 0 gives j = a = 0. Coefficients lie in a finite field, so ≡ 𝟘 is decidable.
-- This is L(0) ∩ R = F, the coordinate-ring part of L(0) = F; the whole statement needs R = ⋂_P O_P (normality).
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Corollary 1.1.20 and
-- Proposition 6.3.1.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.RegularConstant {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Polynomial.Base isField using (coeff)
open import Curves.TwoMapSuperelliptic isField inverse nontrivial m′ d d>0 cop f₀ f₀-below using (V; valuation)
open import Curves.DifferentialInfinity isField inverse nontrivial m′ d d>0 cop f₀ f₀-below using (pole-bound)
open import Curves.WeightedBasisValuation using (Valuation)
open import Data.Nat.Base using (zero; _+_; _*_; _≤_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (toℕ)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Empty using (⊥-elim)
open import Function.Bundles using (module Equivalence)
open import Relation.Nullary using (¬_; yes; no)
import Relation.Binary.PropositionalEquality as P

private
  module V₀ = Valuation valuation

  -- j·d + a·m ≤ 0 with d, m > 0 forces j = a = 0.
  zero-weight : ∀ j a → j * d + a * suc m′ ≤ 0 → j ≡ 0 × a ≡ 0
  zero-weight zero zero _ = P.refl , P.refl
  zero-weight zero (suc a) ()
  zero-weight (suc j) a le = ⊥-elim (NP.<-irrefl P.refl (NP.<-≤-trans d>0 (NP.≤-trans (NP.m≤m+n d _)
    (NP.≤-trans (NP.m≤m+n (d + j * d) (a * suc m′)) le))))

constant : ∀ h → V₀.ν h ≤ 0 → ∀ j a → ¬ (toℕ j ≡ 0 × a ≡ 0) → coeff (h j) a ≡ 𝟘
constant h le j a ne with coeff (h j) a ≟ 𝟘
... | yes z = z
... | no nz = ⊥-elim (ne (zero-weight (toℕ j) a (Equivalence.to (pole-bound h 0) le j a nz)))
