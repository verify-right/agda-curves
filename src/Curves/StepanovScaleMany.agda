{-# OPTIONS --safe --without-K #-}
-- Parameter choice for the Stepanov bound on y^m = f(x) over F_q, q = mE + 1, m ≥ 1, deg f = d.
-- With multiplicity M = m t, K = 2 m t², L = t + d + 2 the hypotheses of `Curves.StepanovBoundMany.stepanov`
--     M (M d + K + L) < m L K        and        m (K ∸ 1) + m d < q
-- hold whenever K + d ≤ E (`conditions`), and the bound M N ≤ (L ∸ 1) q + (m ∸ 1) E d + K becomes
--     m N ≤ q + constant m d · r,   r = max 1 t,  r² ≤ q                   (`estimate`).
-- A suitable t exists for every E and d (`scale`). Only natural-number arithmetic occurs here.
-- The case m = 2 is `Curves.StepanovScale`.
module Curves.StepanovScaleMany where

open import Data.Nat
open import Relation.Nullary using (yes; no)
open import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (∃; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; cong; trans)

K : ℕ → ℕ → ℕ
K m t = 2 * m * t * t

L : ℕ → ℕ → ℕ
L t d = t + (d + 2)

private
  assoc2 : ∀ m s → 2 * m * s * s ≡ (2 * m) * (s * s)
  assoc2 = solve-∀

-- Search downwards. Zero is the small-field case.
scale : ∀ m E d → 1 ≤ m → ∃ λ t → E < K m (suc t) + d × (1 ≤ t → K m t + d ≤ E)
scale m E d 1≤m = go E start
  where
  start : E < K m (suc E) + d
  start = ≤-trans (≤-trans (m≤m*n (suc E) (suc E)) (≤-trans (≤-reflexive (sym (*-identityˡ (suc E * suc E)))) (*-monoˡ-≤ (suc E * suc E) (≤-trans 1≤m (m≤n*m m 2)))))
    (≤-trans (≤-reflexive (sym (assoc2 m (suc E)))) (m≤m+n _ d))

  go : ∀ t → E < K m (suc t) + d → ∃ λ u → E < K m (suc u) + d × (1 ≤ u → K m u + d ≤ E)
  go zero h = zero , h , λ ()
  go (suc t) h with K m (suc t) + d ≤? E
  ... | yes fits = suc t , h , λ _ → fits
  ... | no fails = go t (≰⇒> fails)

private
  gap : ∀ n u d →
    1 + (((1 + n) * (1 + u)) * (((1 + n) * (1 + u)) * d + 2 * (1 + n) * (1 + u) * (1 + u) + ((1 + u) + (d + 2)))) +
      (4 * n * n * u * u + 8 * n * n * u + 7 * n * u * u + 12 * n * u + 4 * n * n + 5 * n
       + n * n * u * u * d + 2 * n * n * u * d + n * n * d + 2 * n * u * u * d + 3 * n * u * d + n * d
       + 3 * u * u + 4 * u + u * u * d + u * d)
      ≡ (1 + n) * (((1 + u) + (d + 2)) * (2 * (1 + n) * (1 + u) * (1 + u)))
  gap = solve-∀

private
  Kexp : ∀ n u → 2 * (1 + n) * (1 + u) * (1 + u) ≡ (1 + n) * (1 + u) + ((1 + n) * (1 + u) + 2 * ((1 + n) * (1 + u) * u))
  Kexp = solve-∀

conditions : ∀ m t d E → 1 ≤ m → 1 ≤ t → K m t + d ≤ E →
  1 ≤ L t d × 1 ≤ K m t × m * t ≤ E ×
  m * t * (m * t * d + K m t + L t d) < m * (L t d * K m t) ×
  m * (K m t ∸ 1) + m * d < suc (m * E)
conditions (suc n) (suc u) d E _ _ fits =
  s≤s z≤n , s≤s z≤n ,
  ≤-trans (≤-trans (m≤m+n _ _) (≤-trans (≤-reflexive (sym (Kexp n u))) (m≤m+n _ d))) fits ,
  ≤-trans (m≤m+n _ _) (≤-reflexive (gap n u d)) ,
  s≤s (≤-trans (+-monoˡ-≤ _ (*-monoʳ-≤ (suc n) (m∸n≤m (K (suc n) (suc u)) 1)))
    (≤-trans (≤-reflexive (sym (*-distribˡ-+ (suc n) (K (suc n) (suc u)) d))) (*-monoʳ-≤ (suc n) fits)))

-- The integer radius is at most √q, even in the small-field case.
radius : ℕ → ℕ
radius zero = 1
radius (suc u) = suc u

constant : ℕ → ℕ → ℕ
constant m d = (2 * d + 2 + m) * (m * (8 * m + d))

private
  E≤mE : ∀ m E → 1 ≤ m → E ≤ m * E
  E≤mE m E 1≤m = ≤-trans (≤-reflexive (sym (*-identityˡ E))) (*-monoˡ-≤ E 1≤m)

  mE≤q : ∀ m E → m * E ≤ suc (m * E)
  mE≤q m E = n≤1+n (m * E)

  tt≤K : ∀ m t → 1 ≤ m → t * t ≤ K m t
  tt≤K m t 1≤m = ≤-trans (≤-reflexive (sym (*-identityˡ (t * t))))
    (≤-trans (*-monoˡ-≤ (t * t) (≤-trans 1≤m (m≤n*m m 2))) (≤-reflexive (sym (assoc2 m t))))

radius² : ∀ m t E d → 1 ≤ m → (1 ≤ t → K m t + d ≤ E) → radius t * radius t ≤ suc (m * E)
radius² m zero E d 1≤m fits = s≤s z≤n
radius² m t@(suc u) E d 1≤m fits = ≤-trans (tt≤K m t 1≤m)
  (≤-trans (m≤m+n (K m t) d) (≤-trans (fits (s≤s z≤n)) (≤-trans (E≤mE m E 1≤m) (mE≤q m E))))

private
  cap-suc : ∀ m d u → 
    m * (2 * m * (2 + u) * (2 + u) + d) +
      m * (2 * m * (3 * u * u + 4 * u) + d * (u * u + 2 * u))
    ≡ m * (8 * m + d) * ((1 + u) * (1 + u))
  cap-suc = solve-∀

  cap-zero : ∀ m d → m * (2 * m * 1 * 1 + d) + m * (6 * m) ≡ m * (8 * m + d) * 1
  cap-zero = solve-∀

  start-q : ∀ m E x → 1 ≤ m → suc E ≤ x → suc (m * E) ≤ m * x
  start-q m E x 1≤m h = ≤-trans (≤-trans (+-monoˡ-≤ (m * E) 1≤m) (≤-reflexive (sym (*-suc m E)))) (*-monoʳ-≤ m h)

-- q ≤ C r², C = m (8m + d).
cap : ∀ m d E t → 1 ≤ m → E < K m (suc t) + d → suc (m * E) ≤ m * (8 * m + d) * (radius t * radius t)
cap m d E zero 1≤m hi = ≤-trans (start-q m E _ 1≤m hi)
  (≤-trans (m≤m+n _ (m * (6 * m))) (≤-reflexive (cap-zero m d)))
cap m d E (suc u) 1≤m hi = ≤-trans (start-q m E _ 1≤m hi)
  (≤-trans (m≤m+n _ _) (≤-reflexive (cap-suc m d u)))

private
  rearr : ∀ u d q → (u + (d + 2)) * q + q * d + q ≡ (1 + u) * q + (2 * d + 2) * q
  rearr = solve-∀

  factor : ∀ t q a b → t * q + a * (b * (t * t)) ≡ t * (q + a * b * t)
  factor = solve-∀

  zl : ∀ d m b → m * (m * b * 1) + (2 * d + 2) * (m * b) ≡ (2 * d + 2 + m) * (m * b) * 1
  zl = solve-∀

  comm3 : ∀ t m n → t * (m * n) ≡ m * t * n
  comm3 = solve-∀

estimate : ∀ m t E d N → 1 ≤ m → let q = suc (m * E) in
  E < K m (suc t) + d → (1 ≤ t → K m t + d ≤ E) → N ≤ q →
  (1 ≤ t → m * t * N ≤ (L t d ∸ 1) * q + ((m ∸ 1) * E) * d + K m t) →
  m * N ≤ q + constant m d * radius t
estimate m zero E d N 1≤m hi fits trivial step = ≤-trans (*-monoʳ-≤ m trivial)
  (≤-trans (*-monoʳ-≤ m (cap m d E zero 1≤m hi))
  (≤-trans (m≤m+n _ ((2 * d + 2) * (m * (8 * m + d))))
  (≤-trans (≤-reflexive (zl d m (8 * m + d))) (m≤n+m _ (suc (m * E))))))

estimate m t@(suc u) E d N 1≤m hi fits trivial step = *-cancelˡ-≤ t (begin
  t * (m * N)                         ≡⟨ comm3 t m N ⟩
  m * t * N                           ≤⟨ step p ⟩
  (L t d ∸ 1) * q + ((m ∸ 1) * E) * d + K m t
                                      ≤⟨ +-mono-≤ (+-monoʳ-≤ ((L t d ∸ 1) * q) (*-monoˡ-≤ d mE≤)) Kq ⟩
  (u + (d + 2)) * q + q * d + q       ≡⟨ rearr u d q ⟩
  t * q + (2 * d + 2) * q             ≤⟨ +-monoʳ-≤ (t * q) (≤-trans (*-monoˡ-≤ q (m≤m+n (2 * d + 2) m)) (*-monoʳ-≤ (2 * d + 2 + m) (cap m d E t 1≤m hi))) ⟩
  t * q + (2 * d + 2 + m) * (m * (8 * m + d) * (t * t)) ≡⟨ factor t q (2 * d + 2 + m) (m * (8 * m + d)) ⟩
  t * (q + constant m d * t)          ∎)
  where
  open ≤-Reasoning
  q = suc (m * E)
  p : 1 ≤ suc u
  p = s≤s z≤n
  mE≤ : (m ∸ 1) * E ≤ q
  mE≤ = ≤-trans (*-monoˡ-≤ E (m∸n≤m m 1)) (mE≤q m E)
  Kq : K m t ≤ q
  Kq = ≤-trans (m≤m+n (K m t) d) (≤-trans (fits p) (≤-trans (E≤mE m E 1≤m) (mE≤q m E)))

-- Combine the upper bounds m N_c ≤ q + h on the m-th root classes with the covering q ≤ S + d, S = Σ_c N_c,
-- where the class c = 1 has N = x and the sum of the m N_c over the classes is at most m x + (m − 1)(q + h)
-- (hypothesis `sums`, in the form m S + (q + h) ≤ m x + m (q + h)). The affine count is m x + z, z ≤ d.
combine : ∀ m q d h x S z → 1 ≤ m → q ≤ S + d → z ≤ d → m * x ≤ q + h →
  m * S + (q + h) ≤ m * x + m * (q + h) →
  m * x + z ≤ q + m * (h + d) × q ≤ (m * x + z) + m * (h + d)
combine m q d h x S z 1≤m cover roots upper sums =
  ≤-trans (+-mono-≤ upper roots) (≤-trans (≤-reflexive (+-assoc q h d)) (+-monoʳ-≤ q (hd≤mhd m (h + d) 1≤m))) ,
  ≤-trans (m≤m+n q h) (+-cancelˡ-≤ (m * q) _ _ (begin
    m * q + (q + h)                          ≤⟨ +-monoˡ-≤ (q + h) (≤-trans (*-monoʳ-≤ m cover) (≤-reflexive (*-distribˡ-+ m S d))) ⟩
    m * S + m * d + (q + h)                  ≡⟨ shuffle1 m S d q h ⟩
    m * S + (q + h) + m * d                  ≤⟨ +-monoˡ-≤ (m * d) sums ⟩
    m * x + m * (q + h) + m * d              ≡⟨ shuffle2 m x q h d ⟩
    m * q + (m * x + m * (h + d))            ≤⟨ +-monoʳ-≤ (m * q) (+-monoˡ-≤ (m * (h + d)) (m≤m+n (m * x) z)) ⟩
    m * q + ((m * x + z) + m * (h + d))      ∎))
  where
  open ≤-Reasoning
  hd≤mhd : ∀ m x → 1 ≤ m → x ≤ m * x
  hd≤mhd m x 1≤m = ≤-trans (≤-reflexive (sym (*-identityˡ x))) (*-monoˡ-≤ x 1≤m)
  shuffle1 : ∀ m S d q h → m * S + m * d + (q + h) ≡ m * S + (q + h) + m * d
  shuffle1 = solve-∀
  shuffle2 : ∀ m x q h d → m * x + m * (q + h) + m * d ≡ m * q + (m * x + m * (h + d))
  shuffle2 = solve-∀
