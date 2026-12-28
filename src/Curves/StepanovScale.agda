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

-- The integer radius is at most √q, even in the small-field case.
radius : ℕ → ℕ
radius zero = 1
radius (suc u) = suc u

constant : ℕ → ℕ
constant d = (3 * d + 3) * (33 + 2 * d)

radius² : ∀ t E d → (1 ≤ t → K t + d ≤ E) → radius t * radius t ≤ suc (E + E)
radius² zero E d fits = s≤s z≤n
radius² t@(suc u) E d fits = ≤-trans (*-monoˡ-≤ t (m≤n*m t 4))
  (≤-trans (m≤m+n (K t) d) (≤-trans (fits (s≤s z≤n))
    (≤-trans (m≤m+n E E) (n≤1+n (E + E)))))

private
  upper : ∀ u d →
    1 + ((4 * (2 + u) * (2 + u) + d) + (4 * (2 + u) * (2 + u) + d)) +
      ((34 + 4 * d) * u + (25 + 2 * d) * u * u) ≡
    (33 + 2 * d) * ((1 + u) * (1 + u))
  upper = solve-∀

  arrange : ∀ t d q →
    (t + (2 * d + 2)) * q + q * d + q ≡ t * q + (3 * d + 3) * q
  arrange = solve-∀

  factor : ∀ t q a b → t * q + a * (b * (t * t)) ≡ t * (q + a * b * t)
  factor = solve-∀

  twice-count : ∀ t n → 2 * t * n ≡ t * (2 * n)
  twice-count = solve-∀

estimate : ∀ t E d n → let q = suc (E + E) in
  E < K (suc t) + d → (1 ≤ t → K t + d ≤ E) → n ≤ q →
  (1 ≤ t → 2 * t * n ≤ (L t d ∸ 1) * q + E * d + K t) →
  2 * n ≤ q + constant d * radius t
estimate zero E d n hi fits trivial step = ≤-trans (*-monoʳ-≤ 2 trivial)
  (≤-trans (≤-reflexive (double q)) (+-monoʳ-≤ q cap))
  where
  q = suc (E + E)
  double : ∀ x → 2 * x ≡ x + x
  double = solve-∀
  small : ∀ x → 1 + ((4 + x) + (4 + x)) + 24 ≡ 33 + 2 * x
  small = solve-∀
  cap : q ≤ constant d * 1
  cap = ≤-trans (s≤s (+-mono-≤ (<⇒≤ hi) (<⇒≤ hi)))
    (≤-trans (m≤m+n _ 24) (≤-trans (≤-reflexive (small d))
    (≤-trans (m≤n*m (33 + 2 * d) (3 * d + 3) {{>-nonZero (≤-trans (s≤s z≤n) (m≤n+m 3 (3 * d)))}})
      (m≤m*n (constant d) 1))))
estimate t@(suc u) E d n hi fits trivial step = *-cancelˡ-≤ t (begin
  t * (2 * n)                       ≡˘⟨ twice-count t n ⟩
  2 * t * n                         ≤⟨ step p ⟩
  (L t d ∸ 1) * q + E * d + K t    ≤⟨ +-mono-≤ (+-mono-≤ (*-monoˡ-≤ q (m∸n≤m (L t d) 1))
                                         (*-monoˡ-≤ d eq)) kq ⟩
  L t d * q + q * d + q             ≡⟨ arrange t d q ⟩
  t * q + (3 * d + 3) * q          ≤⟨ +-monoʳ-≤ (t * q) (*-monoʳ-≤ (3 * d + 3) cap) ⟩
  t * q + (3 * d + 3) * ((33 + 2 * d) * (t * t)) ≡⟨ factor t q (3 * d + 3) (33 + 2 * d) ⟩
  t * (q + constant d * t) ∎)
  where
  open ≤-Reasoning
  q = suc (E + E)
  p : 1 ≤ t
  p = s≤s z≤n
  eq = ≤-trans (m≤m+n E E) (n≤1+n (E + E))
  kq = ≤-trans (m≤m+n (K t) d) (≤-trans (fits p) eq)
  cap : q ≤ (33 + 2 * d) * (t * t)
  cap = ≤-trans (s≤s (+-mono-≤ (<⇒≤ hi) (<⇒≤ hi)))
    (≤-trans (m≤m+n _ ((34 + 4 * d) * u + (25 + 2 * d) * u * u))
      (≤-reflexive (upper u d)))

-- A zero contributes one point. A nonzero square contributes two.
combine : ∀ q d x y z h → q ≤ x + y + d → z ≤ d →
  2 * x ≤ q + h → 2 * y ≤ q + h →
  2 * x + z ≤ q + (h + 2 * d) × q ≤ (2 * x + z) + (h + 2 * d)
combine q d x y z h cover roots hx hy =
  ≤-trans (+-mono-≤ hx (≤-trans roots (m≤n*m d 2))) (≤-reflexive (+-assoc q h (2 * d))) ,
  +-cancelˡ-≤ q q _ (begin
    q + q                        ≡⟨ double q ⟩
    2 * q                        ≤⟨ *-monoʳ-≤ 2 cover ⟩
    2 * (x + y + d)              ≡⟨ expand x y d ⟩
    2 * y + (2 * x + 2 * d)      ≤⟨ +-mono-≤ hy (+-monoˡ-≤ (2 * d) (m≤m+n (2 * x) z)) ⟩
    q + h + (2 * x + z + 2 * d)  ≡⟨ reorder q h (2 * x + z) (2 * d) ⟩
    q + (2 * x + z + (h + 2 * d)) ∎)
  where
  open ≤-Reasoning
  double : ∀ n → n + n ≡ 2 * n
  double = solve-∀
  expand : ∀ a b c → 2 * (a + b + c) ≡ 2 * b + (2 * a + 2 * c)
  expand = solve-∀
  reorder : ∀ a b c d → a + b + (c + d) ≡ a + (c + (b + d))
  reorder = solve-∀
