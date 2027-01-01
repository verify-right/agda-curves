{-# OPTIONS --safe --without-K #-}
-- Closed points of the affine curve y^m = f(x) over F_q, as pairs (p, h), with their residue degrees.
--
-- A closed point (p, h) consists of
--   * p, a monic irreducible polynomial over F_q of degree n = suc e (`monicAt (suc e) i` with i in
--     `Curves.MonicIrreducibleList.irr-indices e`), and
--   * h, a monic irreducible factor over K_p of Y^m − f(X mod p), where K_p = F_q[X]/(p) is the field
--     `LinearAlgebra.FiniteFieldTower.Tower` on Fin (qⁿ), X mod p is the class of X, and f(X mod p) is
--     evaluated by Horner's rule in K_p.
-- The residue field of (p, h) is K_p[Y]/(h) (`Curves.ClosedPointResidueField`) of size q^(deg p · deg h).
--
-- Definitions.
--   * `Fiber.factors e′ i`: the list of indices j : Fin (|K_p|^(suc e′)) such that the monic polynomial
--     `monicAt (suc e′) j` over K_p is irreducible and divides Y^m − f(X mod p). The test is the `Search`
--     decision procedure of `Algebra.Polynomial.MonicFactor` over the field K_p.
--   * `pairs e e′`: the list of pairs (i, j) with i an index of a monic irreducible p of degree suc e and j
--     in `Fiber.factors e′ i`. These are the closed points with deg p = suc e and deg h = suc e′.
--   * `B e e′`: the length of `pairs e e′`, the number of closed points of residue degree (suc e)(suc e′)
--     with these degrees.
--
-- Scope of this module: the definitions, and `Fiber.factor-of`: a monic irreducible divisor of g over K_p has its
-- index in `Fiber.factors`. Not here: that the lists have no repetition, that every closed point occurs, and the
-- identity N_n = Σ_{d|n} d·B_d (see ATG-BLOCKERS.md, "Closed points of y^m = f(x)").
--
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Theorem 1.86 (F[X]/(p) is a field with
-- qⁿ elements for irreducible p) and Chapter 3 (factorization of polynomials over finite fields).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable using (_×?_)
open import Function.Base using (id)

open import Relation.Unary using (Decidable)
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Nat.Base using (ℕ; suc; _^_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FP
open import Data.List.Base using (List; []; _∷_; _++_; map; filter; allFin; concatMap; replicate; length)
import LinearAlgebra.FiniteFieldTower as FT
import Data.List.Relation.Unary.AllPairs as AP
import Data.List.Relation.Unary.AllPairs.Properties as APP
import Curves.MonicIrreducibleList
import Curves.ConcatPairsNodup as CPN
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-filter⁺; ∈-allFin)

module Curves.ClosedPoints {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ : ℕ) (f : Poly isField)
  where

module Base = FT isField inverse nontrivial
import Algebra.Polynomial.MonogenicField isField FP._≟_ inverse as MF
import Algebra.Polynomial.MonicFactor isField FP._≟_ inverse nontrivial as FQ
import Algebra.Polynomial.MonicIrreducible isField FP._≟_ inverse nontrivial {q = q} id id (λ _ → refl) (λ _ → refl) as IQ
open FQ.Search {q = q} id id (λ _ → refl) using (monicAt)
module IL = Curves.MonicIrreducibleList isField inverse nontrivial

------------------------------------------------------------------------
-- The factors over K_p of Y^m − f(X mod p), for an irreducible p of degree suc e.

module Fiber (e : ℕ) (i : Fin (q ^ suc e)) (I : MF.Irreducible (monicAt (suc e) i) e) where

  module Kp = Base.Tower (monicAt (suc e) i) e I

  -- Monic polynomials, irreducibility and divisibility over the field K_p.
  import Algebra.Polynomial.MonicFactor Kp.isField FP._≟_ Kp.inverse Kp.nontrivial as KF
  module KS = KF.Search {q = q ^ suc e} id id (λ _ → refl)
  import Algebra.Polynomial.MonicIrreducible Kp.isField FP._≟_ Kp.inverse Kp.nontrivial {q = q ^ suc e} id id (λ _ → refl) (λ _ → refl) as KI
  import Algebra.Polynomial.MonogenicField Kp.isField FP._≟_ Kp.inverse as KM
  open import Algebra.Polynomial.MonicMultiples Kp.isField FP._≟_ Kp.inverse Kp.nontrivial {q = q ^ suc e} id id (λ _ → refl) (λ _ → refl) using (monicAt-of)
  open import Algebra.Polynomial.Base Kp.isField using (_∣_)

  -- The class of X in K_p: the reduction of X modulo p, encoded in Fin (qⁿ).
  import Algebra.Polynomial.MonogenicQuotient isField FP._≟_ inverse (monicAt (suc e) i) {suc e} as MQ
  xb : Kp.K
  xb = Kp.encode (MQ.norm (MF.Irreducible.f-degree I) (𝟘 ∷ 𝟙 ∷ []))

  -- Horner evaluation of a polynomial over F_q at X mod p.
  evalK : List (Fin q) → Kp.K
  evalK [] = Kp.0K
  evalK (a ∷ as) = Kp._+K_ (Kp.embed a) (Kp._*K_ xb (evalK as))

  -- Y^m − f(X mod p) with m = suc m′, as coefficients from the constant term up.
  g : List Kp.K
  g = (Kp.-K_ (evalK f)) ∷ (replicate m′ Kp.0K ++ (Kp.1K ∷ []))

  irr-K : ∀ e′ → Fin ((q ^ suc e) ^ suc e′) → ℕ
  irr-K e′ j = KI.not-ind (KS.search (KS.monicAt (suc e′) j) e′)

  factor-dec : ∀ e′ → Decidable (λ j → (irr-K e′ j ≡ 1) × (KS.monicAt (suc e′) j ∣ g))
  factor-dec e′ j = (irr-K e′ j ℕP.≟ 1) ×? KM.divides? (KS.monicAt (suc e′) j) g (KF.monic-degree (monicAt-of (suc e′) j))

  -- The indices of the monic irreducible factors over K_p of degree suc e′ of Y^m − f(X mod p).
  factors : ∀ e′ → List (Fin ((q ^ suc e) ^ suc e′))
  factors e′ = filter (factor-dec e′) (allFin ((q ^ suc e) ^ suc e′))

  factors-nodup : ∀ e′ → AP.AllPairs _≢_ (factors e′)
  factors-nodup e′ = APP.filter⁺ (factor-dec e′) (APP.tabulate⁺-< (λ i<j → FP.<⇒≢ i<j))

  -- A monic irreducible divisor of g over K_p, of degree suc e′, has its index among the factors.
  factor-of : ∀ e′ (j : Fin ((q ^ suc e) ^ suc e′)) → KM.Irreducible (KS.monicAt (suc e′) j) e′ →
    KS.monicAt (suc e′) j ∣ g → j ∈ factors e′
  factor-of e′ j I-j d = ∈-filter⁺ (factor-dec e′) (∈-allFin j) (KI.irrInd-true e′ j I-j , d)

------------------------------------------------------------------------
-- Closed points with deg p = suc e and deg h = suc e′.

-- The indices of the closed points over a fixed index i of p (empty unless p = monicAt (suc e) i is irreducible).
fibre : ∀ e e′ (i : Fin (q ^ suc e)) → Dec (IL.irr-ind e i ≡ 1) → List (Fin ((q ^ suc e) ^ suc e′))
fibre e e′ i (yes I) = Fiber.factors e i (IQ.irrInd-irr e i I) e′
fibre e e′ i (no _) = []

fibre-nodup : ∀ e e′ (i : Fin (q ^ suc e)) (d : Dec (IL.irr-ind e i ≡ 1)) → AP.AllPairs _≢_ (fibre e e′ i d)
fibre-nodup e e′ i (yes I) = Fiber.factors-nodup e i (IQ.irrInd-irr e i I) e′
fibre-nodup e e′ i (no _) = AP.[]

pairs : ∀ e e′ → List (Fin (q ^ suc e) × Fin ((q ^ suc e) ^ suc e′))
pairs e e′ = concatMap (λ i → map (i ,_) (fibre e e′ i (IL.irr-dec e i))) (allFin (q ^ suc e))

pairs-nodup : ∀ e e′ → AP.AllPairs _≢_ (pairs e e′)
pairs-nodup e e′ = CPN.concatMap-nodup (λ i → fibre e e′ i (IL.irr-dec e i)) (allFin (q ^ suc e))
  (APP.tabulate⁺-< (λ i<j → FP.<⇒≢ i<j)) (λ i → fibre-nodup e e′ i (IL.irr-dec e i))

-- B_{(suc e)(suc e′)} restricted to deg p = suc e and deg h = suc e′: the number of such closed points.
B : ℕ → ℕ → ℕ
B e e′ = length (pairs e e′)
