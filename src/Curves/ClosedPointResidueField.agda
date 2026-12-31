{-# OPTIONS --safe --without-K #-}
-- The residue field of a closed point of the affine curve y^m = f(x) over F_q (first step: its size).
--
-- Let K_p = F_q[X]/(p) for a monic irreducible p of degree n = suc e, and let h be a monic irreducible
-- polynomial of degree k = suc e′ over K_p. The residue field of the closed point (p, h) is K_p[Y]/(h).
-- `Curves.ClosedPointResidueField` builds it as a second `LinearAlgebra.FiniteFieldTower` over K_p, so its
-- carrier is Fin ((qⁿ)ᵏ) and it is a field (`Ext.isField`). The main result is the size statement:
--   `residue-iso` : Fin (q^(n·k)) ↔ K_{p,h},   i.e. |K_{p,h}| = q^(deg p · deg h).
-- The irreducibility of p and h is a hypothesis (`I`, `I′`); existence of such polynomials is not used.
--
-- Scope: the residue field is built and its cardinality computed. The bijection between closed points and
-- pairs (p, h), uniqueness and the finite enumeration are not in this module (see ATG-BLOCKERS.md,
-- "Closed points of y^m = f(x)").
--
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Theorem 1.86 (F[X]/(f) is a field
-- with q^deg f elements when f is irreducible) and Theorem 2.14 (subfields of F_{q^n}).
-- Mathlib: `GaloisField`, `AdjoinRoot.instField`, `Polynomial.Monic`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _*_; _^_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Data.List.Base using (List)
open import Function.Bundles using (_↔_; mk↔ₛ′)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; subst; sym; subst-subst-sym; subst-sym-subst)
import Data.Nat.Properties as ℕP

module Curves.ClosedPointResidueField {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  where

import LinearAlgebra.FiniteFieldTower as FT
module Base = FT isFieldF inverseF 1≢0F

module Residue (p : List (Fin q)) (e : ℕ) (I : Base.Irreducible p e)
  where

  -- K_p = F_q[X]/(p), a field on Fin (qⁿ) with n = suc e.
  module Kp = Base.Tower p e I

  -- The base field K_p, as the coefficient field of the second extension.
  module KpField = FT {q ^ suc e} {Kp._+K_} {Kp._*K_} {Kp.-K_} {Kp.0K} {Kp.1K} Kp.isField Kp.inverse Kp.nontrivial

  module _ (h : List (Fin (q ^ suc e))) (e′ : ℕ) (I′ : KpField.Irreducible h e′) where

    -- K_{p,h} = K_p[Y]/(h), a field on Fin ((qⁿ)ᵏ) with k = suc e′.
    module Ext = KpField.Tower h e′ I′

    -- deg p · deg h, as the exponent of q.
    degree : ℕ
    degree = suc e * suc e′

    size-eq : (q ^ suc e) ^ suc e′ ≡ q ^ degree
    size-eq = ℕP.^-*-assoc q (suc e) (suc e′)

    -- The residue field has exactly q^(deg p · deg h) elements.
    residue-iso : Fin (q ^ degree) ↔ Ext.K
    residue-iso = mk↔ₛ′ (subst Fin (sym size-eq)) (subst Fin size-eq)
      (λ x → subst-sym-subst size-eq)
      (λ x → subst-subst-sym size-eq)

    -- The field structure of K_{p,h}, on the carrier Fin ((qⁿ)ᵏ).
    residue-isField = Ext.isField
