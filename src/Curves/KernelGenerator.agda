{-# OPTIONS --safe --without-K #-}
-- Least-degree generator of the kernel of a point, over an arbitrary field A.
--
-- Setting. A is a field with decidable equality and `search` (decidable existence in A). L is a commutative ring
-- with structure map ρ : A → L, decidable zero test, no zero divisors, and 1 ≠ 0. A point η ∈ L and a polynomial
-- Y over A with Y(η) = 0 and Y ≠ 0 are given.
--
-- Result (`Gen.generator`). There are d and a monic g of degree suc d over A such that
--   (a) g(η) = 0;
--   (b) g is irreducible over A (`Algebra.Polynomial.MonogenicField.Irreducible g d`);
--   (c) every a with a(η) = 0 is divisible by g (in particular g divides Y).
--
-- Proof. Take the least-degree monic generator g of the kernel of evaluation at η
-- (`Curves.EvalKernelMinimal.Min.minimal`). If deg g = 0 then g = 1 and 1(η) = 0 forces 1 = 0 in L. Otherwise
-- irreducibility is `Curves.EvalKernelIrreducible.Irr.least-irr` with `Curves.IrreducibleMonogenic.irreducible`,
-- and divisibility is `Curves.EvalKernel.Eval.generated`.
-- Stated over an abstract field so that the argument never unfolds a concrete residue field.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter IV, §1.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base as Vec using (Vec)
open import Data.Product.Base using (Σ; ∃; _×_; _,_)
open import Data.Sum.Base using (_⊎_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using ([])
open import Level using (0ℓ)
open import Relation.Nullary using (Dec; ¬_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.KernelGenerator {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (search : ∀ (P : A → Set) → (∀ a → Dec (P a)) → Dec (Σ A P))
  where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
import Algebra.Polynomial.Euclid isField _≟_ inverse as E
import Algebra.Polynomial.MonogenicField isField _≟_ inverse as MF
import Curves.EvalKernel isField _≟_ inverse as EK
import Curves.EvalKernelMinimal isField _≟_ inverse search as EKM
import Curves.EvalKernelIrreducible isField _≟_ inverse nontrivial search as EKI
import Curves.IrreducibleMonogenic isField _≟_ inverse as IM

module Gen {lc} (L : CommutativeRing lc 0ℓ) (ρ : A → CommutativeRing.Carrier L)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing Ring) (CommutativeRing.rawRing L) ρ)
  (zeroL? : ∀ x → Dec (CommutativeRing._≈_ L x (CommutativeRing.0# L)))
  (noZD : ∀ x y → CommutativeRing._≈_ L (CommutativeRing._*_ L x y) (CommutativeRing.0# L) →
    CommutativeRing._≈_ L x (CommutativeRing.0# L) ⊎ CommutativeRing._≈_ L y (CommutativeRing.0# L))
  (nontriv : ¬ (CommutativeRing._≈_ L (CommutativeRing.1# L) (CommutativeRing.0# L)))
  where

  import Polynomial.ListEval Ring L ρ hom as PE
  private
    module Lr = CommutativeRing L
    module H = IsRingHomomorphism hom
  module EvE = EK.Eval L ρ hom
  module MnL = EKM.Min L ρ hom zeroL?
  module IrL = EKI.Irr L ρ hom zeroL? noZD

  -- The constant polynomial 1 is not in a kernel (L is nontrivial).
  unit-contra : ∀ η → EvE.Kernel η (E.monic Vec.[]) → ⊥
  unit-contra η kh = nontriv (Lr.trans (Lr.sym (Lr.trans (Lr.+-cong H.1#-homo (Lr.zeroʳ η)) (Lr.+-identityʳ Lr.1#))) kh)

  generator : ∀ η (Y : Poly) → EvE.Kernel η Y → ¬ (Y ≈ₚ []) →
    ∃ λ d → Σ (Vec A (suc d)) λ g → EvE.Kernel η (E.monic g) ×
      MF.Irreducible (E.monic g) d × ((a : Poly) → EvE.Kernel η a → ∃ λ w → a ≈ₚ (w *ₚ E.monic g))
  generator η Y kY nz with MnL.minimal kY nz
  ... | zero , Vec.[] , kh , least = ⊥-elim (unit-contra η kh)
  ... | suc d , g , kh , least =
    d , g , kh , IM.irreducible (EKI.monic-degree g) (IrL.least-irr g kh least)
      , EvE.generated g kh least
