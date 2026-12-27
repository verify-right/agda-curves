{-# OPTIONS --safe --without-K #-}
-- Coefficients of a polynomial given by a table: `tabulate g` has coefficient g j at index j < n and 0 at indices ≥ n.
-- Generic over the coefficient monoid, so it applies to both F[X] (coefficients in F) and F[X][Y].
open import Algebra.Bundles using (Monoid)
module Curves.TabulatePolynomial {c ℓ} (A : Monoid c ℓ) where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_; s≤s)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.List.Base using (tabulate)
open import Function.Base using (_∘_)
open Monoid A using (Carrier; _≈_; refl; ε)
open import Polynomial.Coefficients A using (coeff)

coeff-tabulate : ∀ {n} (g : Fin n → Carrier) (j : Fin n) → coeff (tabulate g) (toℕ j) ≈ g j
coeff-tabulate g zero = refl
coeff-tabulate g (suc j) = coeff-tabulate (g ∘ suc) j

coeff-tabulate-high : ∀ {n} (g : Fin n → Carrier) i → n ≤ i → coeff (tabulate g) i ≈ ε
coeff-tabulate-high {zero} g i le = refl
coeff-tabulate-high {suc n} g (suc i) (s≤s le) = coeff-tabulate-high (g ∘ suc) i le
