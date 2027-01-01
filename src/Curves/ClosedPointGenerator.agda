{-# OPTIONS --safe --without-K #-}
-- The generator of the kernel of a point over the residue field K_p.
--
-- Setting. As in `Curves.ResidueEmbedding`: p ∈ F_q[X] is irreducible of degree suc e, K_p = F_q[X]/(p) is a
-- field with carrier Fin (q^(suc e)), and ι : K_p → L is the evaluation at ξ ∈ L, with p(ξ) = 0. Let f ∈ F_q[X]
-- and c = red f ∈ K_p. Let η ∈ L satisfy η^m = f(ξ) with m = suc m′.
--
-- Result (`Fx.generator`). Let Y = Y^m − c ∈ K_p[Y], the monic polynomial with coefficient list (−c, 0, …, 0, 1).
-- Then there are d and a monic g of degree suc d in K_p[Y] such that
--   (a) g(η) = 0, where K_p[Y] is evaluated at η through ι;
--   (b) g is irreducible over K_p (`Algebra.Polynomial.MonogenicField.Irreducible`);
--   (c) g divides Y: Y = w·g for some w ∈ K_p[Y].
--
-- Proof. Y(η) = −ι(c) + η^m = −f(ξ) + f(ξ) = 0 (`ιK-red`). Y ≠ 0 since its degree is m. The least-degree
-- generator g of the kernel of evaluation at η is given by `Curves.EvalKernelMinimal.Min.minimal`; it has
-- degree ≥ 1, since the constant 1 is not in the kernel (L is nontrivial). Irreducibility is
-- `Curves.EvalKernelIrreducible.Irr.least-irr` with `Curves.IrreducibleMonogenic.irreducible`. Divisibility is
-- `Curves.EvalKernel.Eval.generated`.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter IV, §1.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_; any?)
open import Data.Vec.Base as Vec using (Vec)
open import Data.Product.Base using (Σ; ∃; _×_; _,_)
open import Data.Sum.Base using (_⊎_)
open import Data.List.Base using ([])
open import Data.Empty using (⊥; ⊥-elim)
open import Level using (0ℓ)
open import Relation.Nullary using (Dec; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)

module Curves.ClosedPointGenerator {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘) where

import Curves.ResidueEmbedding isFieldF inverseF 1≢0F as RE
import Curves.KernelGenerator
import Curves.EvalKernelIrreducible
import Algebra.Polynomial.Euclid
import Algebra.Polynomial.Degree
import Algebra.Polynomial.MonogenicField
import Algebra.Polynomial.Base
import Polynomial.ListEval
open import Algebra.Polynomial.Base isFieldF using (Poly; Ring)
open import Algebra.Polynomial.MonogenicField isFieldF _≟_ inverseF using (Irreducible)

module Gen {lc} (L : CommutativeRing lc 0ℓ)
  (ρ : Fin q → CommutativeRing.Carrier L)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing Ring) (CommutativeRing.rawRing L) ρ)
  (ξ : CommutativeRing.Carrier L)
  (zeroL? : ∀ x → Dec (CommutativeRing._≈_ L x (CommutativeRing.0# L)))
  (noZD : ∀ x y → CommutativeRing._≈_ L (CommutativeRing._*_ L x y) (CommutativeRing.0# L) →
    CommutativeRing._≈_ L x (CommutativeRing.0# L) ⊎ CommutativeRing._≈_ L y (CommutativeRing.0# L))
  (nontriv : ¬ (CommutativeRing._≈_ L (CommutativeRing.1# L) (CommutativeRing.0# L)))
  where

  open import Polynomial.ListEval Ring L ρ hom using (evalφ)
  private module Lr = CommutativeRing L
  open RE.Bridge L ρ hom ξ

  module Fx (p : Poly) (e : ℕ) (I : Irreducible p e)
    (kf : evalφ p ξ Lr.≈ Lr.0#) where

    open Fixed p e I kf nontriv
    open Kp using (K; isField; inverse; nontrivial)

    search : ∀ (P : K → Set) → (∀ a → Dec (P a)) → Dec (Σ K P)
    search P dP = any? dP

    module KG = Curves.KernelGenerator isField _≟_ inverse nontrivial search
    module G = KG.Gen L ιK ιK-hom zeroL? noZD nontriv
    module KI = Curves.EvalKernelIrreducible isField _≟_ inverse nontrivial search
    module EKE = Polynomial.ListEval Kring L ιK ιK-hom
    module KB = Algebra.Polynomial.Base isField
    module E = Algebra.Polynomial.Euclid isField _≟_ inverse
    module PDK = Algebra.Polynomial.Degree isField _≟_
    module MFK = Algebra.Polynomial.MonogenicField isField _≟_ inverse

    powL : ℕ → Lr.Carrier → Lr.Carrier
    powL zero _ = Lr.1#
    powL (suc n) x = x Lr.* powL n x

    zeros : (n : ℕ) → Vec K n
    zeros zero = Vec.[]
    zeros (suc n) = Kp.0K Vec.∷ zeros n

    -- The monic polynomial with coefficient list zeros n is Y^n.
    ev-zeros : ∀ n η → EKE.evalφ (E.monic (zeros n)) η Lr.≈ powL n η
    ev-zeros zero η = Lr.trans (Lr.+-cong ιK-1 (Lr.zeroʳ η)) (Lr.+-identityʳ Lr.1#)
    ev-zeros (suc n) η = Lr.trans (Lr.+-cong ιK-0 (Lr.*-cong Lr.refl (ev-zeros n η))) (Lr.+-identityˡ _)

    -- Y = Y^m − red f with m = suc m′.
    Y : ℕ → Poly → KB.Poly
    Y m′ f = E.monic (Kp.-K (A.red f) Vec.∷ zeros m′)

    Y-kernel : ∀ m′ f η → powL (suc m′) η Lr.≈ evalφ f ξ → EKE.evalφ (Y m′ f) η Lr.≈ Lr.0#
    Y-kernel m′ f η hη = Lr.trans
      (Lr.+-cong (Lr.trans (ιK-neg (A.red f)) (Lr.-‿cong (ιK-red f))) (Lr.*-cong Lr.refl (ev-zeros m′ η)))
      (Lr.trans (Lr.+-cong Lr.refl hη) (Lr.-‿inverseˡ (evalφ f ξ)))

    Y-nonzero : ∀ m′ f → ¬ (Y m′ f KB.≈ₚ [])
    Y-nonzero m′ f = PDK.degree-nonzero (KI.monic-degree (Kp.-K (A.red f) Vec.∷ zeros m′))

    generator : ∀ m′ f η → powL (suc m′) η Lr.≈ evalφ f ξ →
      ∃ λ d → Σ (Vec K (suc d)) λ g → EKE.evalφ (E.monic g) η Lr.≈ Lr.0# ×
        MFK.Irreducible (E.monic g) d × ((a : KB.Poly) → EKE.evalφ a η Lr.≈ Lr.0# → ∃ λ w → a KB.≈ₚ (w KB.*ₚ E.monic g))
    generator m′ f η hη = G.generator η (Y m′ f) (Y-kernel m′ f η hη) (Y-nonzero m′ f)
