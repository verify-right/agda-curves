{-# OPTIONS --safe --without-K #-}
-- Natural-number arithmetic behind the Stepanov bounds for y² = f(x) over a field with
-- q = 2E+1 elements and f of degree d.  No field is involved.
--
-- Parameters of the auxiliary polynomial: L = d+2, K = E+1-d, M = 2d+2.
--
--   * `parameters`: if 4d³+10d²+12d+4 ≤ q then 1 ≤ L, 1 ≤ K, M ≤ E,
--     M(Md+K+L) < 2LK and 2(K-1)+d < q, the hypotheses of the bound
--     M·N(c) ≤ (L-1)q + E·d + K.
--   * `count`, `counts`: from M·N₂ ≤ (L-1)q + E·d + K and q ≤ N₁+N₂+d, with K+d = E+1,
--     (d+1)q ≤ 4(d+1)·N₁ + 4d²+d+1.  `counts` gives the inequalities for N₁ and N₂ from
--     the bounds for both.  K+d = E+1 is K = E+1∸d when d ≤ E+1, which `parameters-∸`
--     derives from the threshold on q.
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
open import Data.Vec.Base using (Vec; []; _∷_; zipWith; map; replicate)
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

-- Counting step.  Fix atoms P = (d+1)q, X = (d+1)A, Y = (d+1)B, W = E·d, K, d, b = d², 1, E.
-- `lin cs xs` is the linear combination Σ cᵢ·xᵢ; sums and multiples of such combinations are
-- again of this form (`lin-add`, `lin-scale`), so the linear steps below are computed
-- on coefficient vectors and checked by `refl`.
private
  lin : ∀ {n} → Vec ℕ n → Vec ℕ n → ℕ
  lin [] [] = 0
  lin (c ∷ cs) (x ∷ xs) = c * x + lin cs xs

  lin-add : ∀ {n} (cs ds xs : Vec ℕ n) → lin cs xs + lin ds xs ≡ lin (zipWith _+_ cs ds) xs
  lin-add [] [] [] = refl
  lin-add (c ∷ cs) (e ∷ ds) (x ∷ xs) =
    trans (merge (c * x) _ (e * x) _)
          (cong₂ _+_ (sym (*-distribʳ-+ x c e)) (lin-add cs ds xs))

  lin-scale : ∀ {n} k (cs xs : Vec ℕ n) → k * lin cs xs ≡ lin (map (k *_) cs) xs
  lin-scale k [] [] = *-zeroʳ k
  lin-scale k (c ∷ cs) (x ∷ xs) =
    trans (*-distribˡ-+ k (c * x) _) (cong₂ _+_ (sym (*-assoc k c x)) (lin-scale k cs xs))

  lin-zero : ∀ {n} (xs : Vec ℕ n) → lin (replicate n 0) xs ≡ 0
  lin-zero [] = refl
  lin-zero (x ∷ xs) = lin-zero xs

  unit : ∀ {n} x (xs : Vec ℕ n) → x ≡ lin (1 ∷ replicate n 0) (x ∷ xs)
  unit x xs = sym (trans (cong ((x + 0) +_) (lin-zero xs)) (trans (+-identityʳ _) (+-identityʳ x)))

  add : ∀ {n} {x y} (xs a b : Vec ℕ n) → x ≡ lin a xs → y ≡ lin b xs →
    x + y ≡ lin (zipWith _+_ a b) xs
  add xs a b p q = trans (cong₂ _+_ p q) (lin-add a b xs)

  scl : ∀ {n} k {x} (xs a : Vec ℕ n) → x ≡ lin a xs → k * x ≡ lin (map (k *_) a) xs
  scl k xs a p = trans (cong (k *_) p) (lin-scale k a xs)

  *-comm-assoc : ∀ x k y → x * (k * y) ≡ k * (x * y)
  *-comm-assoc x k y = trans (sym (*-assoc x k y)) (trans (cong (_* y) (*-comm x k)) (*-assoc k x y))

count : ∀ d E q K A B → q ≡ 2 * E + 1 → K + d ≡ suc E →
  (2 * d + 2) * B ≤ ((d + 2) ∸ 1) * q + E * d + K → q ≤ A + B + d →
  (d + 1) * q ≤ 4 * (d + 1) * A + 4 * d ^ 2 + d + 1
count d E q K A B hq hK h1 h2 = result
  where
    P X Y W b : ℕ
    P = (d + 1) * q
    X = (d + 1) * A
    Y = (d + 1) * B
    W = E * d
    b = d ^ 2

    _⊕_ : Vec ℕ 9 → Vec ℕ 9 → Vec ℕ 9
    _⊕_ = zipWith _+_

    xs : Vec ℕ 9
    xs = P ∷ X ∷ Y ∷ W ∷ K ∷ d ∷ b ∷ 1 ∷ E ∷ []

    record Le (a c : Vec ℕ 9) : Set where
      constructor le
      field un : lin a xs ≤ lin c xs
    open Le

    add≤ : ∀ {a c e g} → Le a c → Le e g → Le (zipWith _+_ a e) (zipWith _+_ c g)
    add≤ {a} {c} {e} {g} p r =
      le (subst₂ _≤_ (lin-add a e xs) (lin-add c g xs) (+-mono-≤ (un p) (un r)))

    cancel≤ : ∀ a c e → Le (zipWith _+_ a e) (zipWith _+_ c e) → Le a c
    cancel≤ a c e p = le (+-cancelʳ-≤ (lin e xs) (lin a xs) (lin c xs)
      (subst₂ _≤_ (sym (lin-add a e xs)) (sym (lin-add c e xs)) (un p)))

    eP : Vec ℕ 9
    eP = 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []
    eX : Vec ℕ 9
    eX = 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []
    eY : Vec ℕ 9
    eY = 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []
    eW : Vec ℕ 9
    eW = 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []
    eK : Vec ℕ 9
    eK = 0 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []
    ed : Vec ℕ 9
    ed = 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ []
    eb : Vec ℕ 9
    eb = 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ []
    eo : Vec ℕ 9
    eo = 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ []
    eE : Vec ℕ 9
    eE = 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ []

    uP : P ≡ lin (1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) xs
    uP = unit P (X ∷ Y ∷ W ∷ K ∷ d ∷ b ∷ 1 ∷ E ∷ [])
    uX : X ≡ lin (0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) xs
    uX = unit X (Y ∷ W ∷ K ∷ d ∷ b ∷ 1 ∷ E ∷ [])
    uY : Y ≡ lin (0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) xs
    uY = unit Y (W ∷ K ∷ d ∷ b ∷ 1 ∷ E ∷ [])
    uW : W ≡ lin (0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) xs
    uW = unit W (K ∷ d ∷ b ∷ 1 ∷ E ∷ [])
    uK : K ≡ lin (0 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) xs
    uK = unit K (d ∷ b ∷ 1 ∷ E ∷ [])
    ud : d ≡ lin (0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ []) xs
    ud = unit d (b ∷ 1 ∷ E ∷ [])
    ub : b ≡ lin (0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ []) xs
    ub = unit b (1 ∷ E ∷ [])
    uo : 1 ≡ lin (0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ []) xs
    uo = unit 1 (E ∷ [])
    uE : E ≡ lin (0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ []) xs
    uE = unit E []

    -- boundary: the hypotheses in terms of the atoms
    m2 : 2 * d + 2 ≡ (d + 1) + (d + 1)
    m2 = trans (cong (2 * d +_) (sym (*-identityʳ 2)))
         (trans (sym (*-distribˡ-+ 2 d 1)) (cong ((d + 1) +_) (+-identityʳ (d + 1))))

    cc : (d + 2) ∸ 1 ≡ d + 1
    cc = +-∸-assoc d {2} {1} (s≤s z≤n)

    h1X : Y + Y ≤ (P + W) + K
    h1X = subst₂ _≤_ (trans (cong (_* B) m2) (*-distribʳ-+ B (d + 1) (d + 1)))
                     (cong (λ z → z * q + E * d + K) cc) h1

    H1 : Le (0 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) (1 ∷ 0 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ [])
    H1 = le (subst₂ _≤_ (add xs eY eY uY uY)
      (add xs (eP ⊕ eW) eK (add xs eP eW uP uW) uK) h1X)

    D≡ : (d + 1) * d ≡ b + d
    D≡ = trans (*-distribʳ-+ d d 1) (cong₂ _+_ (sym (sq d)) (*-identityˡ d))

    h2X : P ≤ (X + Y) + (b + d)
    h2X = subst (P ≤_)
      (trans (*-distribˡ-+ (d + 1) (A + B) d)
             (cong₂ _+_ (*-distribˡ-+ (d + 1) A B) D≡))
      (*-monoʳ-≤ (d + 1) h2)

    H2 : Le (1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) (0 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ [])
    H2 = le (subst₂ _≤_ uP
      (add xs (eX ⊕ eY) (eb ⊕ ed) (add xs eX eY uX uY) (add xs eb ed ub ud)) h2X)

    Z≡ : (d + 1) * E ≡ W + E
    Z≡ = trans (*-distribʳ-+ E d 1) (cong₂ _+_ (*-comm d E) (*-identityˡ E))

    Pe : P ≡ lin (0 ∷ 0 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 2 ∷ []) xs
    Pe = trans (cong ((d + 1) *_) hq)
         (trans (*-distribˡ-+ (d + 1) (2 * E) 1)
         (trans (cong₂ _+_ (*-comm-assoc (d + 1) 2 E) (*-identityʳ (d + 1)))
         (trans (cong (λ z → 2 * z + (d + 1)) Z≡)
                (add xs (map (2 *_) (eW ⊕ eE)) (ed ⊕ eo) (scl 2 xs (eW ⊕ eE) (add xs eW eE uW uE)) (add xs ed eo ud uo)))))

    hK2 : lin (0 ∷ 0 ∷ 0 ∷ 0 ∷ 2 ∷ 2 ∷ 0 ∷ 0 ∷ 0 ∷ []) xs ≡ lin (0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 2 ∷ 2 ∷ []) xs
    hK2 = trans (sym (scl 2 xs (eK ⊕ ed) (add xs eK ed uK ud)))
          (trans (cong (2 *_) (trans hK (sym (+-comm E 1)))) (scl 2 xs (eE ⊕ eo) (add xs eE eo uE uo)))

    -- P + 1 = 2W + 2K + 3d
    idP : lin (0 ∷ 0 ∷ 0 ∷ 2 ∷ 2 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ []) xs ≡ lin (1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ []) xs
    idP = trans (sym (lin-add (0 ∷ 0 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ []) (0 ∷ 0 ∷ 0 ∷ 0 ∷ 2 ∷ 2 ∷ 0 ∷ 0 ∷ 0 ∷ []) xs))
          (trans (cong (lin (0 ∷ 0 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ []) xs +_) hK2)
          (trans (lin-add (0 ∷ 0 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ []) (0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 2 ∷ 2 ∷ []) xs)
          (trans (sym (lin-add (0 ∷ 0 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 2 ∷ []) (0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ []) xs))
          (trans (cong₂ _+_ (trans (sym Pe) uP) refl)
                 (lin-add (1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) (0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ []) xs)))))

    -- derivation
    T1 : Le (2 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) (0 ∷ 2 ∷ 2 ∷ 0 ∷ 0 ∷ 2 ∷ 2 ∷ 0 ∷ 0 ∷ [])
    T1 = add≤ H2 H2
    T2 : Le (2 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) (1 ∷ 2 ∷ 2 ∷ 1 ∷ 1 ∷ 2 ∷ 2 ∷ 0 ∷ 0 ∷ [])
    T2 = add≤ T1 H1
    T3 : Le (2 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) (1 ∷ 2 ∷ 0 ∷ 1 ∷ 1 ∷ 2 ∷ 2 ∷ 0 ∷ 0 ∷ [])
    T3 = cancel≤ _ _ (0 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) T2
    T4 : Le (1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) (0 ∷ 2 ∷ 0 ∷ 1 ∷ 1 ∷ 2 ∷ 2 ∷ 0 ∷ 0 ∷ [])
    T4 = cancel≤ _ _ (1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) T3
    T5 : Le (2 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ []) (0 ∷ 4 ∷ 0 ∷ 2 ∷ 2 ∷ 7 ∷ 4 ∷ 0 ∷ 0 ∷ [])
    T5 = add≤ (add≤ T4 T4) (le ≤-refl)
    T6 : Le (2 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ []) (1 ∷ 4 ∷ 0 ∷ 0 ∷ 0 ∷ 4 ∷ 4 ∷ 1 ∷ 0 ∷ [])
    T6 = le (subst (lin (2 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ []) xs ≤_)
      (trans (sym (lin-add (0 ∷ 4 ∷ 0 ∷ 0 ∷ 0 ∷ 4 ∷ 4 ∷ 0 ∷ 0 ∷ []) (0 ∷ 0 ∷ 0 ∷ 2 ∷ 2 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ []) xs))
      (trans (cong (lin (0 ∷ 4 ∷ 0 ∷ 0 ∷ 0 ∷ 4 ∷ 4 ∷ 0 ∷ 0 ∷ []) xs +_) idP)
             (lin-add (0 ∷ 4 ∷ 0 ∷ 0 ∷ 0 ∷ 4 ∷ 4 ∷ 0 ∷ 0 ∷ []) (1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ []) xs)))
      (un T5))
    T7 : Le (1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ []) (0 ∷ 4 ∷ 0 ∷ 0 ∷ 0 ∷ 4 ∷ 4 ∷ 1 ∷ 0 ∷ [])
    T7 = cancel≤ _ _ (1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) T6
    T8 : Le (1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) (0 ∷ 4 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 4 ∷ 1 ∷ 0 ∷ [])
    T8 = cancel≤ _ _ (0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ []) T7

    gA : 4 * (d + 1) * A ≡ lin (0 ∷ 4 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) xs
    gA = trans (*-assoc 4 (d + 1) A) (scl 4 xs eX uX)
    gb : 4 * d ^ 2 ≡ lin (0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 4 ∷ 0 ∷ 0 ∷ []) xs
    gb = scl 4 xs eb ub
    g1 : 4 * (d + 1) * A + 4 * d ^ 2 ≡ lin (0 ∷ 4 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 4 ∷ 0 ∷ 0 ∷ []) xs
    g1 = add xs (map (4 *_) eX) (map (4 *_) eb) gA gb
    g2 : 4 * (d + 1) * A + 4 * d ^ 2 + d ≡ lin (0 ∷ 4 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 4 ∷ 0 ∷ 0 ∷ []) xs
    g2 = add xs (map (4 *_) eX ⊕ map (4 *_) eb) ed g1 ud
    goal : 4 * (d + 1) * A + 4 * d ^ 2 + d + 1 ≡ lin (0 ∷ 4 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 4 ∷ 1 ∷ 0 ∷ []) xs
    goal = add xs ((map (4 *_) eX ⊕ map (4 *_) eb) ⊕ ed) eo g2 uo

    result : (d + 1) * q ≤ 4 * (d + 1) * A + 4 * d ^ 2 + d + 1
    result = subst₂ _≤_ (sym uP) (sym goal) (un T8)

-- Both counts, from the bounds for c = 1 and c = -1 and the covering q ≤ N₁ + N₂ + d.
counts : ∀ d E q K N₁ N₂ → q ≡ 2 * E + 1 → K + d ≡ suc E →
  (2 * d + 2) * N₁ ≤ ((d + 2) ∸ 1) * q + E * d + K →
  (2 * d + 2) * N₂ ≤ ((d + 2) ∸ 1) * q + E * d + K →
  q ≤ N₁ + N₂ + d →
    (d + 1) * q ≤ 4 * (d + 1) * N₁ + 4 * d ^ 2 + d + 1
  × (d + 1) * q ≤ 4 * (d + 1) * N₂ + 4 * d ^ 2 + d + 1
counts d E q K N₁ N₂ hq hK b₁ b₂ cover =
  count d E q K N₁ N₂ hq hK b₂ cover ,
  count d E q K N₂ N₁ hq hK b₁ (subst (q ≤_) (cong (_+ d) (+-comm N₁ N₂)) cover)
