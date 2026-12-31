{-# OPTIONS --safe --without-K #-}
-- `lookup` on a list without duplicates is injective.  Used to turn the enumerated list of affine points of a
-- curve into an injective family `Fin (length xs) → A`.
module Curves.UniqueLookup where

open import Data.List.Base using (List; lookup)
open import Data.Fin.Base using (zero; suc)
open import Data.Empty using (⊥-elim)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (_∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Membership.Propositional.Properties using (∈-lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong)

lookup-injective : ∀ {a} {A : Set a} {xs : List A} → Unique xs → ∀ i j → lookup xs i ≡ lookup xs j → i ≡ j
lookup-injective (h ∷ u) zero zero q = refl
lookup-injective (h ∷ u) zero (suc j) q = ⊥-elim (All.lookup h (∈-lookup j) q)
lookup-injective (h ∷ u) (suc i) zero q = ⊥-elim (All.lookup h (∈-lookup i) (sym q))
lookup-injective (h ∷ u) (suc i) (suc j) q = cong suc (lookup-injective u i j q)
