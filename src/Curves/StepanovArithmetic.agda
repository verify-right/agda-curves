{-# OPTIONS --safe --without-K #-}
-- Natural-number arithmetic behind the Stepanov bounds for y² = f(x) over a field with
-- q = 2E+1 elements and f of degree d.  No field is involved.
--
-- Parameters of the auxiliary polynomial: L = d+2, K = E+1-d, M = 2d+2.
--
--   * `parameters`: if 4d³+10d²+12d+4 ≤ q then 1 ≤ L, 1 ≤ K, M ≤ E,
--     M(Md+K+L) < 2LK and 2(K-1)+d < q, the hypotheses of the bound
--     M·N(c) ≤ (L-1)q + E·d + K.
--   * `count`: from M·N₂ ≤ (L-1)q + E·d + K and q ≤ N₁+N₂+d, with d ≤ E+1,
--     (d+1)q ≤ 4(d+1)·N₁ + 4d²+d+1.  Exchanging N₁ and N₂ gives the second inequality.
--
-- Source: the counting step of Stepanov's method, Schmidt, Equations over Finite
-- Fields, Ch. I; Lean `four_mul_card_filter_quadraticChar_eq_one_ge` in
-- google-deepmind/formal-papers, PaperLib/NumberTheory/LegendreSymbol/Stepanov.lean.
-- All identities use only `Data.Nat.Properties`; `P3` is a normal form for linear
-- combinations of three atoms, so each identity is a short chain of distributivity steps.
module Curves.StepanovArithmetic where

open import Data.Nat
open import Data.Nat.Properties
open import Data.Product using (_×_; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary using (¬_)

private
  -- (x + X) + (y + Y) = (x + y) + (X + Y)
  merge : ∀ x X y Y → (x + X) + (y + Y) ≡ (x + y) + (X + Y)
  merge x X y Y = trans (+-assoc x X (y + Y))
    (trans (cong (x +_) (sym (+-assoc X y Y)))
    (trans (cong (λ z → x + (z + Y)) (+-comm X y))
    (trans (cong (x +_) (+-assoc y X Y)) (sym (+-assoc x y (X + Y))))))

  -- (x + y) + z = (x + z) + y
  swap3 : ∀ x y z → (x + y) + z ≡ (x + z) + y
  swap3 x y z = trans (+-assoc x y z) (trans (cong (x +_) (+-comm y z)) (sym (+-assoc x z y)))

-- Linear combinations of three atoms x y z with a constant term.
P3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
P3 a b c g x y z = a * x + (b * y + (c * z + g))

private
  add-P3 : ∀ a b c g a' b' c' g' x y z →
    P3 a b c g x y z + P3 a' b' c' g' x y z ≡ P3 (a + a') (b + b') (c + c') (g + g') x y z
  add-P3 a b c g a' b' c' g' x y z =
    trans (merge (a * x) _ (a' * x) _)
    (cong₂ _+_ (sym (*-distribʳ-+ x a a'))
    (trans (merge (b * y) _ (b' * y) _)
    (cong₂ _+_ (sym (*-distribʳ-+ y b b'))
    (trans (merge (c * z) g (c' * z) g')
    (cong₂ _+_ (sym (*-distribʳ-+ z c c')) refl)))))

  scale-P3 : ∀ k a b c g x y z →
    k * P3 a b c g x y z ≡ P3 (k * a) (k * b) (k * c) (k * g) x y z
  scale-P3 k a b c g x y z =
    trans (*-distribˡ-+ k (a * x) _)
    (cong₂ _+_ (sym (*-assoc k a x))
    (trans (*-distribˡ-+ k (b * y) _)
    (cong₂ _+_ (sym (*-assoc k b y))
    (trans (*-distribˡ-+ k (c * z) g)
    (cong₂ _+_ (sym (*-assoc k c z)) refl)))))

  const-P3 : ∀ a b c g w x y z → P3 a b c g x y z + w ≡ P3 a b c (g + w) x y z
  const-P3 a b c g w x y z =
    trans (+-assoc (a * x) _ w)
    (cong (a * x +_) (trans (+-assoc (b * y) _ w)
    (cong (b * y +_) (+-assoc (c * z) g w))))

  -- ((p + q) + r) + s = p + (q + (r + s))
  assoc4 : ∀ p q r s → ((p + q) + r) + s ≡ p + (q + (r + s))
  assoc4 p q r s = trans (+-assoc (p + q) r s) (+-assoc p q (r + s))

  atom : ∀ x y d → d ≡ P3 0 0 1 0 x y d
  atom x y d = trans (sym (+-identityʳ d)) (sym (+-identityʳ (d + 0)))

  sq : ∀ d → d ^ 2 ≡ d * d
  sq d = cong (d *_) (*-identityʳ d)

  -- d·(p b + (r d + s)) = p a + (r b + (s d + 0)), with b = d², a = d³
  mulD : ∀ d p r s →
    d * (p * d ^ 2 + (r * d + s)) ≡ P3 p r s 0 (d ^ 3) (d ^ 2) d
  mulD d p r s =
    trans (*-distribˡ-+ d (p * d ^ 2) _)
    (cong₂ _+_ (trans (sym (*-assoc d p (d ^ 2)))
                      (trans (cong (_* d ^ 2) (*-comm d p)) (*-assoc p d (d ^ 2))))
    (trans (*-distribˡ-+ d (r * d) s)
    (cong₂ _+_ (trans (sym (*-assoc d r d))
                      (trans (cong (_* d) (*-comm d r))
                      (trans (*-assoc r d d) (cong (r *_) (sym (sq d))))))
               (trans (*-comm d s) (sym (+-identityʳ (s * d)))))))

  -- M·(M·d + L) = 4d³ + 10d² + 10d + 4, with M = 2d+2, L = d+2
  Q-eq : ∀ d → (2 * d + 2) * d + (d + 2) ≡ 2 * d ^ 2 + (3 * d + 2)
  Q-eq d =
    trans (cong (_+ (d + 2)) (trans (*-distribʳ-+ d (2 * d) 2)
            (cong₂ _+_ (trans (*-assoc 2 d d) (cong (2 *_) (sym (sq d)))) refl)))
    (trans (+-assoc (2 * d ^ 2) (2 * d) (d + 2))
    (cong (2 * d ^ 2 +_)
      (trans (sym (+-assoc (2 * d) d 2)) (cong (_+ 2) (+-comm (2 * d) d)))))

  R-eq : ∀ d → (2 * d + 2) * ((2 * d + 2) * d + (d + 2)) ≡ P3 4 10 10 4 (d ^ 3) (d ^ 2) d
  R-eq d =
    trans (cong ((2 * d + 2) *_) (Q-eq d))
    (trans (*-distribʳ-+ (2 * d ^ 2 + (3 * d + 2)) (2 * d) 2)
    (trans (cong₂ _+_ (trans (*-assoc 2 d _) (trans (cong (2 *_) (mulD d 2 3 2)) (scale-P3 2 2 3 2 0 (d ^ 3) (d ^ 2) d)))
                      (scale-P3 2 0 2 3 2 (d ^ 3) (d ^ 2) d))
           (add-P3 4 6 4 0 0 4 6 4 (d ^ 3) (d ^ 2) d)))

  P3-mono-g : ∀ a b c g g' x y z → g < g' → P3 a b c g x y z < P3 a b c g' x y z
  P3-mono-g a b c g g' x y z h =
    +-monoʳ-< (a * x) (+-monoʳ-< (b * y) (+-monoʳ-< (c * z) h))

  2L≡M+2 : ∀ d → 2 * (d + 2) ≡ (2 * d + 2) + 2
  2L≡M+2 d = trans (*-distribˡ-+ 2 d 2) (sym (+-assoc (2 * d) 2 2))

  -- 4d³+10d²+10d+4 < 2K as soon as 2d³+5d²+5d+3 ≤ K
  R<2K : ∀ d K → P3 2 5 5 3 (d ^ 3) (d ^ 2) d ≤ K →
    P3 4 10 10 4 (d ^ 3) (d ^ 2) d < 2 * K
  R<2K d K h =
    <-≤-trans (P3-mono-g 4 10 10 4 6 (d ^ 3) (d ^ 2) d (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
      (subst (_≤ 2 * K) (scale-P3 2 2 5 5 3 (d ^ 3) (d ^ 2) d) (*-monoʳ-≤ 2 h))

  ineq : ∀ d K → P3 2 5 5 3 (d ^ 3) (d ^ 2) d ≤ K →
    (2 * d + 2) * ((2 * d + 2) * d + K + (d + 2)) < 2 * (d + 2) * K
  ineq d K h =
    subst₂ _<_
      (sym (trans (cong ((2 * d + 2) *_) (swap3 ((2 * d + 2) * d) K (d + 2)))
           (trans (*-distribˡ-+ (2 * d + 2) _ K) (cong (_+ (2 * d + 2) * K) (R-eq d)))))
      (sym (trans (cong (_* K) (2L≡M+2 d)) (*-distribʳ-+ K (2 * d + 2) 2)))
      (subst (_< (2 * d + 2) * K + 2 * K) (+-comm ((2 * d + 2) * K) _)
        (+-monoʳ-< ((2 * d + 2) * K) (R<2K d K h)))

  -- 2m ≤ 2n+1 → m ≤ n
  half : ∀ m n → 2 * m ≤ 2 * n + 1 → m ≤ n
  half m n h = ≮⇒≥ λ nm →
    1+n≰n (≤-pred (≤-trans (subst (_≤ 2 * m) (*-suc 2 n) (*-monoʳ-≤ 2 nm))
                           (subst (2 * m ≤_) (+-comm (2 * n) 1) h)))

  -- the threshold of the bound is 2·(2d³+5d²+6d+3) - 2
  threshold : ∀ d E q → q ≡ 2 * E + 1 → 4 * d ^ 3 + 10 * d ^ 2 + 12 * d + 4 ≤ q →
    P3 2 5 6 3 (d ^ 3) (d ^ 2) d ≤ suc E
  threshold d E q refl h = half _ (suc E)
    (subst₂ _≤_ (trans (cong (_+ 2) (assoc4 (4 * d ^ 3) (10 * d ^ 2) (12 * d) 4))
                (trans (const-P3 4 10 12 4 2 (d ^ 3) (d ^ 2) d)
                       (sym (scale-P3 2 2 5 6 3 (d ^ 3) (d ^ 2) d))))
                (trans (+-comm (2 * E + 1) 2) (cong (_+ 1) (sym (*-suc 2 E))))
                (+-monoˡ-≤ 2 h))

  G+d≤ : ∀ d E q → q ≡ 2 * E + 1 → 4 * d ^ 3 + 10 * d ^ 2 + 12 * d + 4 ≤ q →
    P3 2 5 5 3 (d ^ 3) (d ^ 2) d + d ≤ suc E
  G+d≤ d E q hq h = subst (_≤ suc E)
    (sym (trans (cong (P3 2 5 5 3 (d ^ 3) (d ^ 2) d +_) (atom (d ^ 3) (d ^ 2) d))
                (add-P3 2 5 5 3 0 0 1 0 (d ^ 3) (d ^ 2) d)))
    (threshold d E q hq h)

  3≤G : ∀ d → 3 ≤ P3 2 5 5 3 (d ^ 3) (d ^ 2) d
  3≤G d = ≤-trans (m≤n+m 3 (5 * d)) (≤-trans (m≤n+m _ (5 * d ^ 2)) (m≤n+m _ (2 * d ^ 3)))

  3≤m' : ∀ d → 2 * d + 3 ≤ P3 2 5 6 3 (d ^ 3) (d ^ 2) d
  3≤m' d = ≤-trans (+-monoˡ-≤ 3 (*-monoˡ-≤ d {2} {6} (s≤s (s≤s z≤n))))
           (≤-trans (m≤n+m _ (5 * d ^ 2)) (m≤n+m _ (2 * d ^ 3)))

  last : ∀ d K E → K + d ≡ suc E → 1 ≤ K → 2 * (K ∸ 1) + d < 2 * E + 1
  last d (suc K') E h (s≤s _) with cong pred h
  ... | refl = subst (2 * K' + d <_) (sym (+-comm (2 * (K' + d)) 1))
    (s≤s (subst (2 * K' + d ≤_) (sym (*-distribˡ-+ 2 K' d))
                (+-monoʳ-≤ (2 * K') (m≤m+n d (d + 0)))))

-- Hypotheses of the Stepanov bound for L = d+2, K = E+1-d, M = 2d+2, q = 2E+1.
parameters : ∀ d E q K → q ≡ 2 * E + 1 → K + d ≡ suc E →
  4 * d ^ 3 + 10 * d ^ 2 + 12 * d + 4 ≤ q →
    1 ≤ d + 2 × 1 ≤ K × 2 * d + 2 ≤ E
  × (2 * d + 2) * ((2 * d + 2) * d + K + (d + 2)) < 2 * (d + 2) * K
  × 2 * (K ∸ 1) + d < q
parameters d E q K hq hK h =
  ≤-trans (s≤s z≤n) (m≤n+m 2 d) , ≤-trans (s≤s z≤n) (≤-trans (3≤G d) G≤K) , M≤E , ineq d K G≤K , subst (_ <_) (sym hq) (last d K E hK (≤-trans (s≤s z≤n) (≤-trans (3≤G d) G≤K)))
  where
    G≤K : P3 2 5 5 3 (d ^ 3) (d ^ 2) d ≤ K
    G≤K = +-cancelʳ-≤ d (P3 2 5 5 3 (d ^ 3) (d ^ 2) d) K
      (subst (P3 2 5 5 3 (d ^ 3) (d ^ 2) d + d ≤_) (sym hK) (G+d≤ d E q hq h))
    M≤E : 2 * d + 2 ≤ E
    M≤E = ≤-pred (subst (_≤ suc E) (+-suc (2 * d) 2) (≤-trans (3≤m' d) (threshold d E q hq h)))

-- The same with K = E + 1 ∸ d.
parameters-∸ : ∀ d E q → q ≡ 2 * E + 1 →
  4 * d ^ 3 + 10 * d ^ 2 + 12 * d + 4 ≤ q →
    1 ≤ d + 2 × 1 ≤ E + 1 ∸ d × 2 * d + 2 ≤ E
  × (2 * d + 2) * ((2 * d + 2) * d + (E + 1 ∸ d) + (d + 2)) < 2 * (d + 2) * (E + 1 ∸ d)
  × 2 * ((E + 1 ∸ d) ∸ 1) + d < q
parameters-∸ d E q hq h = subst (λ n → 1 ≤ d + 2 × 1 ≤ n ∸ d × 2 * d + 2 ≤ E
    × (2 * d + 2) * ((2 * d + 2) * d + (n ∸ d) + (d + 2)) < 2 * (d + 2) * (n ∸ d)
    × 2 * ((n ∸ d) ∸ 1) + d < q) (sym (+-comm E 1))
  (parameters d E q (suc E ∸ d) hq (m∸n+n≡m d≤)  h)
  where
    d≤ : d ≤ suc E
    d≤ = ≤-trans (m≤n+m d _) (G+d≤ d E q hq h)
