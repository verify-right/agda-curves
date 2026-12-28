{-# OPTIONS --safe --without-K #-}
module Curves.StepanovScale where

open import Data.Nat
open import Relation.Nullary using (yes; no)
open import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (∃; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; cong)

K : ℕ → ℕ
K t = 4 * t * t

L : ℕ → ℕ → ℕ
L t d = t + (2 * d + 2)

-- Search downwards. Zero is the small-field case.
scale : ∀ E d → ∃ λ t → E < K (suc t) + d × (1 ≤ t → K t + d ≤ E)
scale E d = go E (≤-trans (m≤n*m (suc E) 4) (≤-trans (m≤m*n (4 * suc E) (suc E)) (m≤m+n (K (suc E)) d)))
  where
  go : ∀ t → E < K (suc t) + d → ∃ λ u → E < K (suc u) + d × (1 ≤ u → K u + d ≤ E)
  go zero h = zero , h , λ ()
  go (suc t) h with K (suc t) + d ≤? E
  ... | yes fits = suc t , h , λ _ → fits
  ... | no fails = go t (≰⇒> fails)

private
  gap : ∀ u d →
    1 + ((2 * (1 + u)) * ((2 * (1 + u)) * d + (4 * (1 + u) * (1 + u)) + ((1 + u) + (2 * d + 2)))) +
      (8 * d + 9 + (20 * d + 24) * u + (12 * d + 14) * u * u)
      ≡ 2 * ((1 + u) + (2 * d + 2)) * (4 * (1 + u) * (1 + u))
  gap = solve-∀

conditions : ∀ t d E → 1 ≤ t → K t + d ≤ E →
  1 ≤ L t d × 1 ≤ K t × 2 * t ≤ E ×
  2 * t * (2 * t * d + K t + L t d) < 2 * L t d * K t ×
  2 * (K t ∸ 1) + d < suc (E + E)
conditions (suc u) d E p fits =
  s≤s z≤n , s≤s z≤n ,
  ≤-trans (*-monoˡ-≤ (suc u) (≤-trans (s≤s (s≤s z≤n)) (m≤m*n 4 (suc u))))
    (≤-trans (m≤m+n (K (suc u)) d) fits) ,
  ≤-trans (m≤m+n _ (8 * d + 9 + (20 * d + 24) * u + (12 * d + 14) * u * u))
    (≤-reflexive (gap u d)) ,
  s≤s (≤-trans (+-monoˡ-≤ d (*-monoʳ-≤ 2 (m∸n≤m (K (suc u)) 1)))
    (≤-trans (≤-reflexive (twice (K (suc u)) d))
      (+-mono-≤ (≤-trans (m≤m+n (K (suc u)) d) fits) fits)))
  where
  twice : ∀ x y → 2 * x + y ≡ x + (x + y)
  twice = solve-∀
