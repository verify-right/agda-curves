{-# OPTIONS --safe --without-K #-}
-- A cover with total capacity at most the size of the input attains
-- every capacity. The sets need not be known disjoint beforehand.
open import Relation.Nullary using (Dec; yes; no)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
module Curves.SaturatedCover {A B : Set} (P : B → A → Set)
  (test : ∀ b x → Dec (P b x)) (cap : B → ℕ) where

open import Data.List.Base using (List; []; _∷_; filter; length)
open import Data.List.Properties using (filter-accept)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (∃; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong)
import Data.Nat.Properties as N

total : List B → (B → ℕ) → ℕ
total [] g = 0
total (b ∷ bs) g = g b + total bs g

count : List A → B → ℕ
count xs b = length (filter (test b) xs)

private
  mono : ∀ x xs b → count xs b ≤ count (x ∷ xs) b
  mono x xs b with test b x
  ... | yes _ = N.n≤1+n _
  ... | no _ = N.≤-refl

  lift : ∀ bs g h → (∀ b → g b ≤ h b) → total bs g ≤ total bs h
  lift [] g h le = z≤n
  lift (b ∷ bs) g h le = N.+-mono-≤ (le b) (lift bs g h le)

  gain : ∀ x xs bs b → b ∈ bs → P b x → suc (total bs (count xs)) ≤ total bs (count (x ∷ xs))
  gain x xs (b ∷ bs) .b (here refl) p = N.+-mono-≤
    (N.≤-reflexive (cong length (sym (filter-accept (test b) {x} {xs} p))))
    (lift bs _ _ (mono x xs))
  gain x xs (a ∷ bs) b (there mem) p = N.≤-trans
    (N.≤-reflexive (sym (N.+-suc (count xs a) (total bs (count xs)))))
    (N.+-mono-≤ (mono x xs a) (gain x xs bs b mem p))

  cover : ∀ bs → (∀ x → ∃ λ b → b ∈ bs × P b x) → ∀ xs → length xs ≤ total bs (count xs)
  cover bs hit [] = z≤n
  cover bs hit (x ∷ xs) with hit x
  ... | b , mem , p = N.≤-trans (s≤s (cover bs hit xs)) (gain x xs bs b mem p)

  exact : ∀ g → (∀ b → g b ≤ cap b) → ∀ bs → total bs cap ≤ total bs g →
    ∀ b → b ∈ bs → g b ≡ cap b
  exact g le (b ∷ bs) h .b (here refl) = N.≤-antisym (le b)
    (N.+-cancelʳ-≤ (total bs cap) _ _ (N.≤-trans h (N.+-monoʳ-≤ (g b) (lift bs g cap le))))
  exact g le (a ∷ bs) h b (there mem) = exact g le bs
    (N.+-cancelˡ-≤ (cap a) _ _ (N.≤-trans h (N.+-monoˡ-≤ (total bs g) (le a)))) b mem

saturated : ∀ xs bs → (∀ x → ∃ λ b → b ∈ bs × P b x) →
  (∀ b → count xs b ≤ cap b) → total bs cap ≤ length xs →
  ∀ b → b ∈ bs → count xs b ≡ cap b
saturated xs bs hit le bound = exact _ le bs (N.≤-trans bound (cover bs hit xs))
