{-# OPTIONS --safe --without-K #-}
-- Power coordinates for successive binomial quotients. The old generator
-- is z^l in a new degree-l step. Coefficients in the two power bases
-- correspond pointwise, so no function extensionality is required.
module Curves.TowerBasis where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _+_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; combine; remQuot; toℕ)
open import Data.Fin.Properties using (combine-remQuot; remQuot-combine; toℕ-combine)
open import Data.Product.Base using (uncurry)
open import Relation.Binary.PropositionalEquality using (_≡_; cong)
open import Algebra.Bundles using (CommutativeRing)

module Coordinates {c} {C : Set c} (n l : ℕ) where
  flatten : (Fin n → Fin l → C) → Fin (n * l) → C
  flatten x k = uncurry x (remQuot l k)

  nested : (Fin (n * l) → C) → Fin n → Fin l → C
  nested x i j = x (combine i j)

  flatten-nested : ∀ x k → flatten (nested x) k ≡ x k
  flatten-nested x k = cong x (combine-remQuot {n} l k)

  nested-flatten : ∀ x i j → nested (flatten x) i j ≡ x i j
  nested-flatten x i j = cong (uncurry x) (remQuot-combine i j)

module Powers {c ℓ} (R : CommutativeRing c ℓ) where
  open CommutativeRing R using (Carrier; _≈_; refl; trans; sym; reflexive; *-cong) renaming (_*_ to _·_)
  open import Curves.NormMatrix R using (pw; pw-+)

  degree-product : ∀ z l n → pw (pw z l) n ≈ pw z (n * l)
  degree-product z l zero = refl
  degree-product z l (suc n) = trans (*-cong refl (degree-product z l n)) (sym (pw-+ z l (n * l)))

  basis : ∀ z {n l} (i : Fin n) (j : Fin l) →
    pw (pw z l) (toℕ i) · pw z (toℕ j) ≈ pw z (toℕ (combine i j))
  basis z {n} {l} i j = trans (*-cong (degree-product z l (toℕ i)) refl)
    (trans (sym (pw-+ z (toℕ i * l) (toℕ j))) (reflexive (cong (pw z) eq)))
    where
    eq : toℕ i * l + toℕ j ≡ toℕ (combine i j)
    eq rewrite toℕ-combine i j = cong (_+ toℕ j) (NP.*-comm (toℕ i) l)
