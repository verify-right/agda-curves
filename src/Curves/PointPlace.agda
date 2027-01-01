{-# OPTIONS --safe --without-K #-}
-- Every point ξ of a finite field L over F_q has a minimal polynomial over F_q.
--
-- Setting. F_q = Fin q is a field. L is a commutative ring with structure map ρ : F_q → L, decidable zero test,
-- no zero divisors and 1 ≠ 0. M is fixed, and ξ^(suc (suc M)) = ξ for all ξ ∈ L (the Frobenius identity for
-- |L| = suc (suc M); a hypothesis here, see `Curves.FiniteFieldKernel`).
--
-- Result (`Place.place`). For every ξ ∈ L there are d and a monic irreducible p of degree suc d over F_q with
-- p(ξ) = 0, and every a ∈ F_q[X] with a(ξ) = 0 is divisible by p.
--
-- Proof. g = X^N − X (N = suc (suc M)) satisfies g(ξ) = 0 (`Curves.FiniteFieldKernel.g-in-kernel`) and g ≠ 0
-- (`g-nonzero`). Apply `Curves.KernelGenerator.Gen.generator` to η = ξ and Y = g.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Theorem 2.14 (Frobenius).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_; any?)
open import Data.Vec.Base as Vec using (Vec)
open import Data.Product.Base using (Σ; ∃; _×_; _,_)
open import Data.Sum.Base using (_⊎_)
open import Level using (0ℓ)
open import Relation.Nullary using (Dec; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.PointPlace {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘) where

open import Algebra.Polynomial.Base isFieldF using (Poly; _≈ₚ_; _*ₚ_; Ring)
import Algebra.Polynomial.Euclid isFieldF _≟_ inverseF as E
import Algebra.Polynomial.MonogenicField isFieldF _≟_ inverseF as MFF
import Curves.KernelGenerator
import Curves.FiniteFieldKernel

private
  F : CommutativeRing 0ℓ 0ℓ
  F = record { isCommutativeRing = isFieldF }

  searchF : ∀ (P : Fin q → Set) → (∀ a → Dec (P a)) → Dec (Σ (Fin q) P)
  searchF P dP = any? dP

module Place {lc} (L : CommutativeRing lc 0ℓ) (ρ : Fin q → CommutativeRing.Carrier L)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing F) (CommutativeRing.rawRing L) ρ)
  (zeroL? : ∀ x → Dec (CommutativeRing._≈_ L x (CommutativeRing.0# L)))
  (noZD : ∀ x y → CommutativeRing._≈_ L (CommutativeRing._*_ L x y) (CommutativeRing.0# L) →
    CommutativeRing._≈_ L x (CommutativeRing.0# L) ⊎ CommutativeRing._≈_ L y (CommutativeRing.0# L))
  (nontriv : ¬ (CommutativeRing._≈_ L (CommutativeRing.1# L) (CommutativeRing.0# L)))
  (M : ℕ)
  where

  module FK = Curves.FiniteFieldKernel F L ρ hom 1≢0F
  module KG = Curves.KernelGenerator isFieldF _≟_ inverseF 1≢0F searchF
  module G = KG.Gen L ρ hom zeroL? noZD nontriv

  -- A minimal polynomial of ξ: monic irreducible p with p(ξ) = 0 generating the kernel of evaluation at ξ.
  place : (frob : ∀ ξ → CommutativeRing._≈_ L (FK.powL (suc (suc M)) ξ) ξ) (ξ : CommutativeRing.Carrier L) →
    ∃ λ d → Σ (Vec (Fin q) (suc d)) λ p → G.EvE.Kernel ξ (E.monic p) ×
      MFF.Irreducible (E.monic p) d × ((a : Poly) → G.EvE.Kernel ξ a → ∃ λ w → a ≈ₚ (w *ₚ E.monic p))
  place frob ξ = G.generator ξ (FK.g M) (FK.g-in-kernel M frob ξ) (FK.g-nonzero M)
