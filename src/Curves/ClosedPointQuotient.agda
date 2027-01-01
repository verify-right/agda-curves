{-# OPTIONS --safe --without-K #-}
-- The residue field K_{p,h} of a closed point as a quotient of K_p[Y], evaluated at a point η ∈ L.
--
-- Setting. p is irreducible over F_q of degree suc e, K_p = F_q[X]/(p), and ιK : K_p → L is the embedding
-- of `Curves.ResidueEmbedding.Bridge.Fixed` (it sends X mod p to ξ). For a monic polynomial h ∈ K_p[Y] that is
-- irreducible of degree suc d, and a point η ∈ L with h(η) = 0 such that every a ∈ K_p[Y] with a(η) = 0 is a multiple
-- of h, the evaluation map at η is a ring homomorphism from K_p[Y]/(h) to L with trivial kernel.
--
-- Results (`Map.Fx.Quot`). `QK` is the instance of `Curves.KernelQuotient.Quot` at h and η; `ι-ext` is evaluation at η
-- on the field `Ext.Elem` of `LinearAlgebra.FiniteFieldTower`.
--   * `QK.ι-+`, `QK.ι-*`, `QK.ι-1`, `QK.ι-0`: evaluation at η respects the ring operations of K_p[Y]/(h).
--   * `QK.ι-injective`: evaluation at η sends only 0 to 0 (an injective map for the additive group).
--   * `ι-ext`: the carrier `Ext.Elem` of the field K_{p,h} from `LinearAlgebra.FiniteFieldTower.Tower` (f = h, e = d)
--     is the carrier of the quotient at h. The definition `ι-ext = QK.ι` typechecks, so the identification holds.
--
-- Proof. `Curves.KernelQuotient.Quot` proves the ring laws and kernel triviality from the two hypotheses on η.
-- The size of K_{p,h} is q^(deg p · deg h): see `Curves.ClosedPointResidueField.Residue.residue-iso`.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter IV, §1 and §4 (kernel of
-- evaluation and the residue field of a point); R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997,
-- Theorem 1.86.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Nat.Base using (ℕ; suc; _^_)
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FP
open import Data.Product.Base using (∃)
open import Level using (0ℓ)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)

module Curves.ClosedPointQuotient {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘) where

import Curves.ResidueEmbedding isFieldF inverseF 1≢0F as RE
import Curves.KernelQuotient
import Algebra.Polynomial.Base
import Algebra.Polynomial.MonogenicQuotient
import Algebra.Polynomial.MonogenicField
import LinearAlgebra.FiniteFieldTower
open import Algebra.Polynomial.Base isFieldF using (Poly; Ring)
open import Algebra.Polynomial.MonogenicField isFieldF FP._≟_ inverseF using (Irreducible)
import Polynomial.ListEval

module Map {lc} (L : CommutativeRing lc 0ℓ)
  (ρ : Fin q → CommutativeRing.Carrier L)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing Ring) (CommutativeRing.rawRing L) ρ)
  (ξ : CommutativeRing.Carrier L)
  (nontriv : ¬ (CommutativeRing._≈_ L (CommutativeRing.1# L) (CommutativeRing.0# L)))
  where

  open RE.Bridge L ρ hom ξ
  private module Lr = CommutativeRing L
  open import Polynomial.ListEval Ring L ρ hom using (evalφ)

  module Fx (p : Poly) (e : ℕ) (I : Irreducible p e) (kf : evalφ p ξ Lr.≈ Lr.0#) where
    open Fixed p e I kf nontriv
    open Kp using (isField; inverse; nontrivial)
    module KB = Algebra.Polynomial.Base isField
    module MFK = Algebra.Polynomial.MonogenicField isField FP._≟_ inverse
    module KQ = Curves.KernelQuotient isField FP._≟_ inverse
    module EKE = Polynomial.ListEval Kring L ιK ιK-hom

    module Quot (h : KB.Poly) (d : ℕ) (Ih : MFK.Irreducible h d) (η : Lr.Carrier)
      (kh : EKE.evalφ h η Lr.≈ Lr.0#)
      (gen : ∀ a → EKE.evalφ a η Lr.≈ Lr.0# → ∃ λ w → a KB.≈ₚ (w KB.*ₚ h)) where
      open MFK.Irreducible Ih using (f-degree)
      module QK = KQ.Quot L ιK ιK-hom η h f-degree

      -- The field K_{p,h} = K_p[Y]/(h) of `LinearAlgebra.FiniteFieldTower`, over the field K_p.
      module KpF = LinearAlgebra.FiniteFieldTower {q ^ suc e} {Kp._+K_} {Kp._*K_} {Kp.-K_} {Kp.0K} {Kp.1K}
        Kp.isField Kp.inverse Kp.nontrivial
      module Ext = KpF.Tower h d Ih

      -- Ext.Elem is definitionally the carrier of the quotient at h, so evaluation at η is defined on it.
      ι-ext : Ext.Elem → Lr.Carrier
      ι-ext = QK.ι
