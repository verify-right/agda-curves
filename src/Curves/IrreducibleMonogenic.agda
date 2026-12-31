{-# OPTIONS --safe --without-K #-}
-- From the prime-test `Irr` to the `Irreducible` record of the monogenic field library.
--
-- Setting. A is a field with decidable equality, F = A[X]. `Curves.IrreduciblePrime.Irr f (suc d)` says that every
-- divisor of f of positive degree has degree at least suc d. `Algebra.Polynomial.MonogenicField.Irreducible f d`
-- is the record used by the quotient field F[X]/(f) (`Algebra.Polynomial.MonogenicQuotient`, `FiniteFieldTower`).
--
-- Result (`irreducible`). If f has degree suc d and Irr f (suc d), then Irreducible f d.
--
-- Proof. Let g ∣ f with deg g = e. If e = 0 the second alternative of `divisors` holds. Otherwise Irr gives
-- suc d ≤ e. Conversely, write f = k·g. If k = 0 then f = 0, impossible. If deg k = dk then suc d = dk + e ≥ e.
-- Hence e = suc d.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter IV, §1; the record is
-- `Algebra.Polynomial.MonogenicField.Irreducible` in agda-polynomial-algebra.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)

module Curves.IrreducibleMonogenic {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙) where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
import Algebra.Polynomial.Degree isField _≟_ as PD
import Algebra.Polynomial.MonogenicField isField _≟_ inverse as MF
import Curves.IrreduciblePrime isField _≟_ inverse as IP
import LinearAlgebra.FieldIntegral isField inverse as FI
private module PDD = PD.Domain FI.integral
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; subst)
open import Relation.Nullary using (¬_)
open import Data.Empty using (⊥-elim)

-- A divisor of f with positive degree e has e ≤ deg f.
private
  divisor-degree-≤ : ∀ {f g d e} → PD.Degree f d → g ∣ f → PD.Degree g e → e ≤ d
  divisor-degree-≤ {f} {g} {d} {e} Df dvd Dg with PD.view (_∣_.quotient dvd)
  ... | PD.zero-poly z = ⊥-elim (PD.degree-nonzero Df
    (≈-trans (_∣_.equation dvd) (≈-trans (*-cong z ≈-refl) ≈-refl)))
  ... | PD.degree dk Dk _ with PD.degree-unique (PD.degree-cong (_∣_.equation dvd) Df) (PDD.degree-* Dk Dg)
  ...   | de = subst (λ x → e ≤ x) (sym de) (NP.m≤n+m e dk)

irreducible : ∀ {f d} → PD.Degree f (suc d) → IP.Irr f (suc d) → MF.Irreducible f d
irreducible {f} {d} Df irr = record
  { f-degree = Df
  ; divisors = λ {g} {e} dvd Dg → divisor-case e dvd Dg
  }
  where
  divisor-case : ∀ {g} e → g ∣ f → PD.Degree g e → e ≡ 0 ⊎ e ≡ suc d
  divisor-case zero _ _ = inj₁ refl
  divisor-case (suc e′) dvd Dg = inj₂ (NP.≤-antisym (divisor-degree-≤ Df dvd Dg) (irr _ _ dvd Dg (s≤s′ e′)))
    where
    s≤s′ : ∀ n → 1 ≤ suc n
    s≤s′ n = s≤s z≤n
