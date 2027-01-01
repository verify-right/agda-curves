{-# OPTIONS --safe --without-K #-}
-- L(D) from a simultaneous basis: reduction of the Riemann–Roch count to lattice data.
--
-- Let u₀, …, u_{n−1} be a K[x]-basis of the finite lattice U (the fractional ideal of D at the finite places) such that
-- the x^{dᵢ}uᵢ are an R∞-basis of the infinite lattice V, where R∞ = K[t]_(t) with t = 1/x (Hess, Cor. 4.3–4.4).
-- Then L(D) = U ∩ V. `LatticeModel` records this situation for one divisor:
--   * L(D) as a K-space with K-linear coordinates `ucoords : L → K[x]^n` in the basis uᵢ (injective: the uᵢ are
--     independent) and every coordinate tuple in V comes from L(D) (`from-V`), elements of L(D) lie in V (`in-V`);
--   * the infinity criterion `criterion`: Σ cᵢuᵢ ∈ V exactly when deg cᵢ ≤ dᵢ for all i.
-- `simultaneous-basis` turns this into `Algebra.Polynomial.BoundedDimension.SimultaneousBasis`, and `dimension`
-- gives ℓ(D) = Σ max(0, dᵢ + 1).
--
-- What the criterion needs. In the basis x^{dᵢ}uᵢ the element Σ cᵢuᵢ has coefficients cᵢ·x^{−dᵢ}. For dᵢ ≥ 0 and
-- deg cᵢ ≤ dᵢ this is rev dᵢ cᵢ ∈ K[t] ⊆ R∞ (`LinearAlgebra.WeakPopov.Residue.rows-recovered`), and R∞-coordinates in
-- an R∞-basis are unique (`residue-unique`). The converse (cᵢ·x^{−dᵢ} ∈ R∞ ⇒ deg cᵢ ≤ dᵢ) and the construction of U,
-- V and the reduced basis for y^m = f(x) need K(x)-lattices and the places of the function field; they are the
-- fields of `LatticeModel`, not derived here.
-- Reference: F. Hess, Computing Riemann–Roch spaces in algebraic function fields and related
--   topics, J. Symbolic Comput. 33 (2002) 425–445, doi:10.1006/jsco.2001.0513, §4, Cor. 4.3–4.4.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Curves.SimultaneousBasisModel {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_)
open import Algebra.Bundles using (CommutativeRing)
open import Polynomial.UnitNodeVanishing Ring using (Lt)
open import Algebra.Polynomial.BoundedDimension isField _≟_ inverse 1≢0 using (width; SimultaneousBasis; dimension; module CSL)
import Algebra.Polynomial.DiagonalQuotientCoordinates
open import Matrix.Base (CommutativeRing.semiring polyRing) using (_≋_)
open import Matrix.QuotientRelation polyRing using (Col; _⊞_)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Integer.Base using (ℤ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.Core using (Rel)

private
  module DQ = Algebra.Polynomial.DiagonalQuotientCoordinates Ring (λ a → a ≟ 0#) inverse 1≢0

-- Σ cᵢuᵢ has degree-bounded coefficients.
Bounded : ∀ {n} → (Fin n → ℤ) → Col n → Set
Bounded d c = ∀ i → Lt (width (d i)) (c i Fin.zero)

record LatticeModel (n : ℕ) (d : Fin n → ℤ) : Set₁ where
  field
    -- L(D) as a K-space.
    L : Set
    _≈L_ : Rel L _
    _+L_ : L → L → L
    0L : L
    _∙L_ : A → L → L
    0+0 : (0L +L 0L) ≈L 0L
    -- Coordinates in the K[x]-basis uᵢ of U.
    ucoords : L → Col n
    ucoords-cong : ∀ {x y} → x ≈L y → ucoords x ≋ ucoords y
    ucoords-+ : ∀ x y → ucoords (x +L y) ≋ (ucoords x ⊞ ucoords y)
    ucoords-∙ : ∀ a x → ucoords (a ∙L x) ≋ (a DQ.⋆ ucoords x)
    ucoords-injective : ∀ {x y} → ucoords x ≋ ucoords y → x ≈L y
    -- Membership of Σ cᵢuᵢ in V, and L(D) = U ∩ V.
    InV : Col n → Set
    in-V : ∀ x → InV (ucoords x)
    from-V : ∀ c → InV c → ∃ λ x → ucoords x ≋ c
    -- The infinity criterion in the basis x^{dᵢ}uᵢ over R∞, t = 1/x.
    criterion⇒ : ∀ c → InV c → Bounded d c
    criterion⇐ : ∀ c → Bounded d c → InV c

module _ {n : ℕ} {d : Fin n → ℤ} (M : LatticeModel n d) where
  open LatticeModel M

  simultaneous-basis : SimultaneousBasis n d
  simultaneous-basis = record
    { L = L ; _≈L_ = _≈L_ ; _+L_ = _+L_ ; 0L = 0L ; _∙L_ = _∙L_ ; 0+0 = 0+0
    ; coords = ucoords ; coords-cong = ucoords-cong ; coords-+ = ucoords-+ ; coords-∙ = ucoords-∙
    ; coords-injective = ucoords-injective
    ; bounded = λ x → criterion⇒ (ucoords x) (in-V x)
    ; complete = λ c b → from-V c (criterion⇐ c b) }

  -- ℓ(D) = Σ max(0, dᵢ + 1).
  riemann-roch-space : CSL.Sys simultaneous-basis _≈L_ (DQ.total (λ i → width (d i)))
  riemann-roch-space = dimension simultaneous-basis
