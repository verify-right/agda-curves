{-# OPTIONS --safe --without-K #-}
-- The monic irreducible polynomials of each degree over F_q = Fin q, as a finite duplicate-free list of indices.
--
-- For a degree n = suc e, the monic polynomials of degree n are `monicAt n i`, i : Fin (q^n)
-- (`Algebra.Polynomial.MonicFactor.Search`). `irr-indices e` keeps the i with monicAt (suc e) i irreducible.
-- The test is the decision procedure `Search.search`: trial division by every monic polynomial of degree
-- at most e. It returns "no proper monic divisor" exactly when the polynomial is irreducible
-- (`MonicIrreducible.irrInd-true`, `irrInd-irr`).
--
-- Results:
--   irr-indices-sound     : i ∈ irr-indices e → monicAt (suc e) i is irreducible;
--   irr-indices-complete  : monicAt (suc e) i irreducible → i ∈ irr-indices e;
--   irr-indices-nodup     : the list has no repetition.
--   monicAt-inj          : monicAt (suc e) i ≈ₚ monicAt (suc e) j → i ≡ j (distinct indices are distinct classes).
-- Not here: the pairs (p, h) of closed points (see ATG-BLOCKERS.md, "Closed points of y^m = f(x)").
--
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Theorem 3.25 (the number of
-- irreducible monic polynomials of degree n over F_q is (1/n)Σ_{d|n} μ(d) q^{n/d}); the trial-division test
-- is the elementary irreducibility criterion for polynomials over a field (a polynomial of degree n ≥ 2 is
-- reducible iff it has a monic factor of degree ≤ n/2).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans)
open import Data.Product.Base using (_×_; proj₂)
open import Data.Nat.Base using (ℕ; suc; _^_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FP
open import Data.List.Base using (List; filter; allFin)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-filter⁺; ∈-filter⁻; ∈-allFin)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.List.Relation.Unary.AllPairs.Properties using (filter⁺; tabulate⁺-<)
open import Data.Product.Base using (∃)
open import Function.Base using (id)
open import Relation.Unary using (Decidable)

module Curves.MonicIrreducibleList {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.MonicIrreducible isField FP._≟_ inverse nontrivial {q = q} id id (λ _ → refl) (λ _ → refl)
open import Algebra.Polynomial.MonicFactor isField FP._≟_ inverse nontrivial
open import Algebra.Polynomial.MonicCount isField FP._≟_ inverse using (index-respects)
open import Algebra.Polynomial.MonicMultiples isField FP._≟_ inverse nontrivial {q = q} id id (λ _ → refl) (λ _ → refl)
  using (monicAt-of; index-monicAt)
open import Algebra.Polynomial.Base isField using (_≈ₚ_)
open Search {q = q} id id (λ _ → refl)
import Algebra.Polynomial.MonogenicField isField FP._≟_ inverse as MF

-- The irreducibility indicator of degree suc e, index i: 1 if no proper monic divisor, 0 otherwise.
irr-ind : ∀ e → Fin (q ^ suc e) → ℕ
irr-ind e i = not-ind (search (monicAt (suc e) i) e)

-- The decidable predicate "irr-ind e i = 1".
irr-dec : ∀ e → Decidable (λ i → irr-ind e i ≡ 1)
irr-dec e i = irr-ind e i ℕP.≟ 1

-- The indices of the monic irreducible polynomials of degree suc e, in increasing order.
irr-indices : ∀ e → List (Fin (q ^ suc e))
irr-indices e = filter (irr-dec e) (allFin (q ^ suc e))

irr-indices-sound : ∀ e i → i ∈ filter (irr-dec e) (allFin (q ^ suc e)) → MF.Irreducible (monicAt (suc e) i) e
irr-indices-sound e i i∈ = irrInd-irr e i (proj₂ (∈-filter⁻ (irr-dec e) {xs = allFin (q ^ suc e)} i∈))

irr-indices-complete : ∀ e i → MF.Irreducible (monicAt (suc e) i) e → i ∈ irr-indices e
irr-indices-complete e i I = ∈-filter⁺ (irr-dec e) (∈-allFin i) (irrInd-true e i I)

-- allFin is strictly increasing, so the filtered list has no repetition.
irr-indices-nodup : ∀ e → AllPairs _≢_ (irr-indices e)
irr-indices-nodup e = filter⁺ (irr-dec e) (tabulate⁺-< (λ i<j → FP.<⇒≢ i<j))

-- Distinct indices of degree suc e are not ≈ₚ-equivalent: the index of the class of monicAt is recovered.
monicAt-inj : ∀ e i j → monicAt (suc e) i ≈ₚ monicAt (suc e) j → i ≡ j
monicAt-inj e i j eq = trans (sym (index-monicAt (suc e) i))
  (trans (index-respects id id (λ _ → refl) (λ _ → refl) (monicAt-of (suc e) i) (monicAt-of (suc e) j) eq)
         (index-monicAt (suc e) j))
