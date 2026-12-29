{-# OPTIONS --safe --without-K #-}
-- Grow a nonzero minor one border at a time. If no extension exists,
-- scaled-skeleton expresses every column in the selected columns.
open import Algebra.Bundles using (CommutativeRing)
open import Curves.DecDomain using (DecDomain)
module Curves.SingularImage {c ℓ} (R : CommutativeRing c ℓ) (dom : DecDomain R) where

open CommutativeRing R hiding (zero)
open DecDomain dom
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (any?)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Product.Base using (∃; _,_; _×_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Decidable using (¬?; decidable-stable)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix; _·_)
open import Matrix.Determinant R using (det; det-mul; det-cong; det-identity)
open import Matrix.Selection semiring using (select; rowsAt; colsAt)
open import Matrix.SkeletonReconstruction R using (minor; scaled-skeleton)

module _ {m} (M : Matrix m m) (sing : det M ≈ 0#) where
  private
    full : ∀ (p q : Vec (Fin m) m) → det (minor M p q) ≈ 0#
    full p q = trans (sym (det-cong (select (lookup p) M (lookup q))))
      (trans (det-mul (L · M) B) (trans (*-congʳ (trans (det-mul L M)
        (trans (*-congˡ sing) (zeroʳ _)))) (zeroˡ _)))
      where
      L = rowsAt (lookup p)
      B = colsAt (lookup q)

  module _ (i j : Fin m) (nz : ¬ M i j ≈ 0#) where
    private
      one : ¬ 1# ≈ 0#
      one h = nz (trans (sym (*-identityʳ _)) (trans (*-congˡ h) (zeroʳ _)))

    Image = ∃ λ r → (0 < r) × (r < m) ×
      ∃ λ (p : Vec (Fin m) r) → ∃ λ (q : Vec (Fin m) r) →
      (¬ det (minor M p q) ≈ 0#) × (∀ a b → det (minor M (a ∷ p) (b ∷ q)) ≈ 0#)

    private
      stop : ∀ r → r < m → (p q : Vec (Fin m) r) → ¬ det (minor M p q) ≈ 0# →
        (∀ a b → det (minor M (a ∷ p) (b ∷ q)) ≈ 0#) → Image
      stop zero lt [] [] ne h = ⊥-elim (nz (trans (sym (*-identityˡ _))
        (trans (*-congʳ (sym (det-identity 0))) (sym (scaled-skeleton M [] [] h i j)))))
      stop (suc r) lt p q ne h = suc r , s≤s z≤n , lt , p , q , ne , h

      grow : ∀ fuel r → m ≤ r Data.Nat.Base.+ fuel → r ≤ m →
        (p q : Vec (Fin m) r) → ¬ det (minor M p q) ≈ 0# → Image
      grow fuel r hi le p q ne with r NP.≟ m
      ... | yes P.refl = ⊥-elim (ne (full p q))
      ... | no neq = more fuel hi (NP.≤∧≢⇒< le neq)
        where
        more : ∀ t → m ≤ r Data.Nat.Base.+ t → r < m → Image
        more zero bound less = ⊥-elim (NP.<-irrefl P.refl (NP.≤-trans less (NP.≤-trans bound (NP.≤-reflexive (NP.+-identityʳ r)))))
        more (suc t) bound less with any? (λ a → any? (λ b → ¬? (dec (det (minor M (a ∷ p) (b ∷ q))))))
        ... | yes (a , b , h) = grow t (suc r) (NP.≤-trans bound (NP.≤-reflexive (NP.+-suc r t))) less (a ∷ p) (b ∷ q) h
        ... | no h = stop r less p q ne (λ a b → decidable-stable (dec _) (λ ne′ → h (a , b , ne′)))

    image : Image
    image = grow m 0 NP.≤-refl z≤n [] [] (λ h → one (trans (sym (det-identity 0)) h))
