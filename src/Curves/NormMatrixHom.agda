{-# OPTIONS --safe --without-K #-}
-- The norm matrix commutes with ring homomorphisms.
--
-- For a ring homomorphism h : C → D, h(M_{jk}(U, F₁, F₂)) = M_{jk}(h∘U, h F₁, h F₂), so by `Matrix.Determinant.Hom`
--     h(det M(U, F₁, F₂)) = det M(h∘U, h F₁, h F₂).
-- Together with `Curves.NormMatrix.det-zero` this transports the vanishing of a norm determinant along
-- the substitution Y ↦ X^q and along the specialization X ↦ c.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
module Curves.NormMatrixHom {a b ℓa ℓb} (C : CommutativeRing a ℓa) (D : CommutativeRing b ℓb)
  (h : CommutativeRing.Carrier C → CommutativeRing.Carrier D)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing C) (CommutativeRing.rawRing D) h) where

open import Data.Nat.Base as ℕ using (ℕ; _∸_; _≤_)
open import Data.Fin.Base using (Fin; toℕ)
open import Relation.Nullary using (yes; no; Dec)
open import Data.Nat.Properties using (_≤?_)
import Relation.Binary.PropositionalEquality as P
import Curves.NormMatrix C as NC
import Curves.NormMatrix D as ND
import Matrix.Determinant.Hom C D h hom as H
import Matrix.Determinant C as DC
import Matrix.Determinant D as DD
open IsRingHomomorphism hom using (*-homo)
private
  module C = CommutativeRing C
  module D = CommutativeRing D

entry-hom : ∀ U F₁ F₂ m j k →
  h (NC.entry U F₁ F₂ m j k) D.≈ ND.entry (λ i → h (U i)) (h F₁) (h F₂) m j k
entry-hom U F₁ F₂ m j k = go (k ≤? j)
  where
  go : Dec (k ≤ j) → h (NC.entry U F₁ F₂ m j k) D.≈ ND.entry (λ i → h (U i)) (h F₁) (h F₂) m j k
  go (yes p) = D.trans (D.reflexive (P.cong h (NC.entry-ge U F₁ F₂ m j k p)))
                  (D.trans (*-homo _ _) (D.reflexive (P.sym (ND.entry-ge (λ i → h (U i)) (h F₁) (h F₂) m j k p))))
  go (no ¬p) = D.trans (D.reflexive (P.cong h (NC.entry-lt U F₁ F₂ m j k ¬p)))
                  (D.trans (*-homo _ _) (D.reflexive (P.sym (ND.entry-lt (λ i → h (U i)) (h F₁) (h F₂) m j k ¬p))))

-- h(det M) = det of the image matrix.
det-M-hom : ∀ {m} U F₁ F₂ →
  h (DC.det (NC.M {m} U F₁ F₂)) D.≈ DD.det (ND.M {m} (λ i → h (U i)) (h F₁) (h F₂))
det-M-hom {m} U F₁ F₂ = D.trans (H.det-hom {m} (NC.M {m} U F₁ F₂))
  (DD.det-cong {m} {λ j k → h (NC.M {m} U F₁ F₂ j k)} {ND.M {m} (λ i → h (U i)) (h F₁) (h F₂)} (λ j k → entry-hom U F₁ F₂ m (toℕ j) (toℕ k)))
