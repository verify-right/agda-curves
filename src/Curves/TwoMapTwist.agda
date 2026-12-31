{-# OPTIONS --safe --without-K #-}
-- Two-sided estimate for the affine points of y^m = f(x) over F_q, q = s², by twisting:
--
--     N ≤ q + E,    q ≤ N + (m−1)·E,    E = (2g+1)·s − 1.
--
-- Hypotheses as in `Curves.TwoMapSuperellipticBound`; m need not divide q − 1.
--
-- Proof. Let N_c be the number of solutions of y^m = c·f(x), c ≠ 0. Take m′, t with d·m′ + 1 = m·t (Bézout) and
-- λ = c^m′, μ = c^t, so μ^m = c·λ^d: the map (x, y) ↦ (x/λ, y/μ) sends solutions injectively to solutions of
-- Y^m = λ^(−d) f(λX), which is again monic. Hence N_c ≤ q + E for every c. Counting over x gives
-- Σ_c N_c = q(q−1), and N_{a^m} = N_1 by y ↦ a·y. `Curves.TwoMapTwistSlack.two-sided` concludes, since X^m − c
-- has at most m roots.
--
-- The estimate is uniform of order √q for square q with √q > (g+1)², but the constant is not the Weil constant 2g,
-- and nothing about zeta functions is claimed.
--
-- Source: E. Bombieri, Séminaire Bourbaki 1972/73, Exp. 430, §2,
-- https://www.numdam.org/item/SB_1972-1973__15__234_0/ .
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _∸_; _<_; _≤_; _^_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)

module Curves.TwoMapTwist {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; 0#; 1#; Poly; module _∣_; _∣_)
open import Algebra.Polynomial.DegreeBound isField as DB using (below; vanish)
open import Curves.UniqueLookup using (lookup-injective)
open import Curves.RootsOfUnity isField inverse nontrivial using (Z; Z-lead; Z-above; eval-Z)
open import Curves.TwoMapTwistSlack
import Curves.TwoMapSuperellipticBound as SB
import Curves.TwoMapSuperelliptic as SS
open import Curves.SemigroupSum using ([_])
open import Data.Nat.Base using (zero; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Nat.GCD using (module Bézout)
open import Data.Nat.Coprimality using (coprime-Bézout)
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Fin.Base using (zero; suc; punchIn; punchOut)
open import Data.Fin.Properties using (_≟_; punchInᵢ≢i; punchIn-punchOut; punchIn-injective)
open import Data.Fin.Permutation using (permutation; _⟨$⟩ʳ_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Product.Properties using (,-injective)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length; lookup; filter; map; allFin; tabulate; cartesianProduct)
import Data.List.Properties as LP
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.List.Relation.Unary.AllPairs as AP
import Data.List.Relation.Unary.AllPairs.Properties as APP
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.Unique.Propositional.Properties as UP
open import Data.List.Membership.Propositional.Properties using (∈-lookup)
open import Relation.Nullary using (¬_; yes; no; Dec)
open import Relation.Binary.PropositionalEquality as P using (refl; sym; trans; cong; cong₂; subst)

private
  m : ℕ
  m = suc m′
  q : ℕ
  q = suc N
  F : CommutativeRing _ _
  F = record { isCommutativeRing = isField }
  module F = CommutativeRing F
  import LinearAlgebra.FieldIntegral isField inverse as FI
  import Algebra.Polynomial.Roots isField _≟_ as Roots
  import Algebra.Polynomial.Degree isField _≟_ as PD
  module RD = Roots.Domain nontrivial FI.integral

open import Algebra.Properties.Semiring.Exp F.semiring using (^-homo-*; ^-assocʳ) renaming (_^_ to _^ᶠ_)
open import Algebra.Properties.CommutativeSemiring.Exp F.commutativeSemiring using (^-distrib-*)
open import Algebra.Properties.Semiring.Mult F.semiring using () renaming (_×_ to _×ᶠ_)
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using (sum; ∑-comm; sum-cong-≗; sum-permute; sum-remove)

------------------------------------------------------------------------
-- Field facts.

private
  inv : ∀ a → a ≢ 𝟘 → Fin q
  inv a h = proj₁ (inverse a h)

  invˡ : ∀ a h → inv a h ⊗ a ≡ 𝟙
  invˡ a h = trans (F.*-comm _ _) (proj₂ (inverse a h))

  cancel : ∀ a h b → inv a h ⊗ (a ⊗ b) ≡ b
  cancel a h b = trans (sym (F.*-assoc _ _ _)) (trans (cong (_⊗ b) (invˡ a h)) (F.*-identityˡ b))

  cancel′ : ∀ a h b → a ⊗ (inv a h ⊗ b) ≡ b
  cancel′ a h b = trans (sym (F.*-assoc _ _ _)) (trans (cong (_⊗ b) (proj₂ (inverse a h))) (F.*-identityˡ b))

  one^ : ∀ n → 𝟙 ^ᶠ n ≡ 𝟙
  one^ zero = refl
  one^ (suc n) = trans (F.*-identityˡ _) (one^ n)

  pow≢0 : ∀ a → a ≢ 𝟘 → ∀ n → a ^ᶠ n ≢ 𝟘
  pow≢0 a a≢0 zero = nontrivial
  pow≢0 a a≢0 (suc n) = FI.integral a≢0 (pow≢0 a a≢0 n)

  inv≢0 : ∀ a h → inv a h ≢ 𝟘
  inv≢0 a h z = nontrivial (trans (sym (invˡ a h)) (trans (cong (_⊗ a) z) (F.zeroˡ a)))

------------------------------------------------------------------------
-- f(x) = x^d + f₀(x), and its twist λ^(−d) f(λX) = X^d + f₁(X).

private
  module Curve (g₀ : Poly isField) (g₀-below : Below isField g₀ d) where
    module S = SS isField inverse nontrivial m′ d d>0 cop g₀ g₀-below
    module B = SB isField inverse nontrivial m′ d d>0 cop g₀ g₀-below

    value : Fin q → Fin q
    value x = eval S.f x

    eval-sh : ∀ n p x → eval (S.sh n p) x ≡ (x ^ᶠ n) ⊗ eval p x
    eval-sh zero p x = sym (F.*-identityˡ _)
    eval-sh (suc n) p x = trans (F.+-identityˡ _) (trans (cong (x ⊗_) (eval-sh n p x)) (sym (F.*-assoc _ _ _)))

    value≡ : ∀ x → value x ≡ (x ^ᶠ d) ⊕ eval g₀ x
    value≡ x = trans (eval-+ (S.sh d (const 𝟙)) g₀ x)
      (cong (_⊕ eval g₀ x) (trans (eval-sh d (const 𝟙) x) (trans (cong ((x ^ᶠ d) ⊗_) (eval-const 𝟙 x)) (F.*-identityʳ _))))

  -- The coefficients of w·p(λX).
  scale : Fin q → Fin q → Poly isField → Poly isField
  scale l w [] = []
  scale l w (a ∷ p) = (w ⊗ a) ∷ scale l (w ⊗ l) p

  eval-scale : ∀ l p w x → eval (scale l w p) x ≡ w ⊗ eval p (l ⊗ x)
  eval-scale l [] w x = sym (F.zeroʳ w)
  eval-scale l (a ∷ p) w x = trans (cong ((w ⊗ a) ⊕_) (trans (cong (x ⊗_) (eval-scale l p (w ⊗ l) x))
      (trans (sym (F.*-assoc x (w ⊗ l) _)) (trans (cong (_⊗ eval p (l ⊗ x))
        (trans (F.*-comm x (w ⊗ l)) (F.*-assoc w l x))) (F.*-assoc w (l ⊗ x) _)))))
    (sym (F.distribˡ w a _))

  scale-zero : ∀ l p w i → coeff p i ≡ 𝟘 → coeff (scale l w p) i ≡ 𝟘
  scale-zero l [] w i h = refl
  scale-zero l (a ∷ p) w zero h = trans (cong (w ⊗_) h) (F.zeroʳ w)
  scale-zero l (a ∷ p) w (suc i) h = scale-zero l p (w ⊗ l) i h

------------------------------------------------------------------------
-- Indicator sums.

private
  count-tabulate : ∀ {A : Set} {Q : A → Set} (Q? : ∀ z → Dec (Q z)) {n} (h : Fin n → A) →
    length (filter Q? (tabulate h)) ≡ sum (λ i → [ Q? (h i) ])
  count-tabulate Q? {zero} h = refl
  count-tabulate Q? {suc n} h with Q? (h zero)
  ... | yes _ = cong suc (count-tabulate Q? (λ i → h (suc i)))
  ... | no _ = count-tabulate Q? (λ i → h (suc i))

  count-product : ∀ {Q : Fin q × Fin q → Set} (Q? : ∀ z → Dec (Q z)) {n} (h : Fin n → Fin q) →
    length (filter Q? (cartesianProduct (tabulate h) (allFin q))) ≡ sum (λ i → sum (λ y → [ Q? (h i , y) ]))
  count-product Q? {zero} h = refl
  count-product Q? {suc n} h = trans (cong length (LP.filter-++ Q? (map (h zero ,_) (allFin q)) _))
    (trans (LP.length-++ (filter Q? (map (h zero ,_) (allFin q))))
      (cong₂ _+_ (trans (cong (λ l → length (filter Q? l)) (LP.map-tabulate (λ y → y) (h zero ,_))) (count-tabulate Q? (λ y → h zero , y)))
        (count-product Q? (λ i → h (suc i)))))

  []-cong : ∀ {A B : Set} (x : Dec A) (y : Dec B) → (A → B) → (B → A) → [ x ] ≡ [ y ]
  []-cong (yes _) (yes _) _ _ = refl
  []-cong (no _) (no _) _ _ = refl
  []-cong (yes a) (no ¬b) f _ = ⊥-elim (¬b (f a))
  []-cong (no ¬a) (yes b) _ g = ⊥-elim (¬a (g b))

  []-true : ∀ {A : Set} (x : Dec A) → A → [ x ] ≡ 1
  []-true (yes _) _ = refl
  []-true (no ¬a) a = ⊥-elim (¬a a)

  []-false : ∀ {A : Set} (x : Dec A) → ¬ A → [ x ] ≡ 0
  []-false (yes a) ¬a = ⊥-elim (¬a a)
  []-false (no _) _ = refl

  δ≡ : ∀ {n} (i j : Fin n) → δ i j ≡ [ i ≟ j ]
  δ≡ i j with i ≟ j
  ... | yes _ = refl
  ... | no _ = refl

  -- F^× is indexed by Fin N.
  unit : Fin N → Fin q
  unit = punchIn 𝟘
  unit≢0 : ∀ i → unit i ≢ 𝟘
  unit≢0 i = punchInᵢ≢i 𝟘 i
  index : ∀ a → a ≢ 𝟘 → Fin N
  index a h = punchOut {i = 𝟘} {a} (λ z → h (sym z))
  unit-index : ∀ a h → unit (index a h) ≡ a
  unit-index a h = punchIn-punchOut _

  sum-nonzero : ∀ (g : Fin q → ℕ) → sum g ≡ g 𝟘 + sum (λ i → g (unit i))
  sum-nonzero g = sum-remove {i = 𝟘} g

  one-unit : ∀ c → sum (λ i → [ c ≟ unit i ]) + [ c ≟ 𝟘 ] ≡ 1
  one-unit c with c ≟ 𝟘
  ... | yes z = cong (_+ 1) (sum-zero (λ i → [ c ≟ unit i ]) (λ i → []-false (c ≟ unit i) (λ h → unit≢0 i (trans (sym h) z))))
  ... | no c≢0 = trans (NP.+-identityʳ _) (trans (sum-single (λ i → [ c ≟ unit i ]) (index c c≢0)
      (λ i ne → []-false (c ≟ unit i) (λ h → ne (punchIn-injective 𝟘 i (index c c≢0) (trans (sym h) (sym (unit-index c c≢0)))))))
    ([]-true (c ≟ unit (index c c≢0)) (sym (unit-index c c≢0))))

  sum-ones : ∀ n → sum {n} (λ _ → 1) ≡ n
  sum-ones n = trans (sum-const n 1) (NP.*-identityʳ n)

  -- A term is at most the sum; a nonzero sum has a nonzero term; an indicator that is nonzero holds.
  term≤sum : ∀ {n} (g : Fin (suc n) → ℕ) (i : Fin (suc n)) → g i ≤ sum g
  term≤sum {n} g i = subst (g i ≤_) (sym (sum-remove {i = i} g)) (NP.m≤m+n (g i) _)

  sum-witness : ∀ {n} (g : Fin n → ℕ) → sum g ≢ 0 → Σ (Fin n) (λ i → g i ≢ 0)
  sum-witness {zero} g h = ⊥-elim (h refl)
  sum-witness {suc n} g h with NP._≟_ (g zero) 0
  ... | yes g0 = let (i , p) = sum-witness (λ i → g (suc i)) (λ e → h (cong₂ _+_ g0 e)) in suc i , p
  ... | no g0≢0 = zero , g0≢0

  []-nonzero : ∀ {A : Set} (d : Dec A) → [ d ] ≢ 0 → A
  []-nonzero (yes a) _ = a
  []-nonzero (no _) h = ⊥-elim (h refl)

------------------------------------------------------------------------
-- The estimate.

module _ (s p exponent-of-p : ℕ) (prime : Prime p) (char : p ×ᶠ 𝟙 ≡ 𝟘)
  (power : s ≡ p ^ exponent-of-p) (square : q ≡ s * s)
  (large : suc (Curve.B.g f₀ f₀-below) * suc (Curve.B.g f₀ f₀-below) < s) where

  private
    module C = Curve f₀ f₀-below
    g = C.B.g

    E : ℕ
    E = suc (g + g) * s ∸ 1

    s>0 : 0 < s
    s>0 = NP.≤-<-trans z≤n large

    q+E : suc (q + E) ≡ s * s + suc (g + g) * s
    q+E = trans (sym (NP.+-suc q E)) (cong₂ _+_ square (NP.m+[n∸m]≡n (NP.*-mono-≤ (s≤s (z≤n {g + g})) s>0)))

    -- Solutions of y^m = c·f(x).
    Sol : Fin q → Fin q × Fin q → Set
    Sol c (x , y) = y ^ᶠ m ≡ c ⊗ C.value x

    sol? : ∀ c z → Dec (Sol c z)
    sol? c (x , y) = (y ^ᶠ m) ≟ (c ⊗ C.value x)

    solutions : Fin q → List (Fin q × Fin q)
    solutions c = filter (sol? c) (cartesianProduct (allFin q) (allFin q))

    count : Fin q → ℕ
    count c = sum (λ x → sum (λ y → [ sol? c (x , y) ]))

    length-solutions : ∀ c → length (solutions c) ≡ count c
    length-solutions c = count-product (sol? c) (λ x → x)

    -- Bézout: d·M + 1 = m·t.
    bezout : Σ ℕ λ M → Σ ℕ λ t → suc (d * M) ≡ m * t
    bezout with coprime-Bézout cop
    ... | Bézout.+- x y eq = y , x , trans (cong suc (NP.*-comm d y)) (trans eq (NP.*-comm x m))
    ... | Bézout.-+ x y eq = y * m′ , suc (x * m′) , trans (cong suc (trans (sym (NP.*-assoc d y m′)) (cong (_* m′) (trans (NP.*-comm d y) (sym eq)))))
            (solve 2 (λ x n → con 1 :+ (con 1 :+ x :* (con 1 :+ n)) :* n := (con 1 :+ n) :* (con 1 :+ x :* n)) refl x m′)
      where open +-*-Solver

    -- Every twist satisfies the monic upper bound.
    twist-bound : ∀ c → c ≢ 𝟘 → count c ≤ q + E
    twist-bound c c≢0 = NP.≤-pred (subst (suc (count c) ≤_) (sym q+E) (subst (λ n → suc n ≤ s * s + suc (g + g) * s) (length-solutions c)
      (T.B.bound s p exponent-of-p prime char power square large points points-injective on)))
      where
      M = proj₁ bezout
      t = proj₁ (proj₂ bezout)
      l = c ^ᶠ M
      u = c ^ᶠ t
      l≢0 = pow≢0 c c≢0 M
      u≢0 = pow≢0 c c≢0 t
      l′ = inv l l≢0
      u′ = inv u u≢0
      w = l′ ^ᶠ d
      f₁ = scale l w f₀
      f₁-below : Below isField f₁ d
      f₁-below = below λ i le → scale-zero l f₀ w i (vanish f₀-below i le)
      module T = Curve f₁ f₁-below

      μ^m : u ^ᶠ m ≡ c ⊗ (l ^ᶠ d)
      μ^m = trans (^-assocʳ c t m) (trans (cong (c ^ᶠ_) (trans (NP.*-comm t m) (trans (sym (proj₂ (proj₂ bezout))) (cong suc (NP.*-comm d M)))))
              (cong (c ⊗_) (sym (^-assocʳ c M d))))

      inverse-pow : ∀ a a≢0 n → (inv a a≢0 ^ᶠ n) ⊗ (a ^ᶠ n) ≡ 𝟙
      inverse-pow a a≢0 n = trans (sym (^-distrib-* (inv a a≢0) a n)) (trans (cong (_^ᶠ n) (invˡ a a≢0)) (one^ n))

      twist-factor : (u′ ^ᶠ m) ⊗ c ≡ w
      twist-factor = trans (sym (F.*-identityʳ _)) (trans (cong (((u′ ^ᶠ m) ⊗ c) ⊗_) (sym (trans (F.*-comm _ _) (inverse-pow l l≢0 d))))
        (trans (sym (F.*-assoc _ _ _)) (trans (cong (_⊗ w) (trans (F.*-assoc _ _ _) (trans (cong ((u′ ^ᶠ m) ⊗_) (sym μ^m)) (inverse-pow u u≢0 m))))
          (F.*-identityˡ w))))

      value₁ : ∀ x → T.value (l′ ⊗ x) ≡ w ⊗ C.value x
      value₁ x = trans (T.value≡ (l′ ⊗ x)) (trans (cong₂ _⊕_ (^-distrib-* l′ x d)
          (trans (eval-scale l f₀ w (l′ ⊗ x)) (cong (λ z → w ⊗ eval f₀ z) (cancel′ l l≢0 x))))
        (trans (sym (F.distribˡ w _ _)) (cong (w ⊗_) (sym (C.value≡ x)))))

      move : Fin q × Fin q → Fin q × Fin q
      move (x , y) = l′ ⊗ x , u′ ⊗ y

      move-sol : ∀ z → Sol c z → T.B.OnCurve (move z)
      move-sol (x , y) h = trans (^-distrib-* u′ y m) (trans (cong ((u′ ^ᶠ m) ⊗_) h)
        (trans (sym (F.*-assoc _ _ _)) (trans (cong (_⊗ C.value x) twist-factor) (sym (value₁ x)))))

      move-injective : ∀ z z′ → move z ≡ move z′ → z ≡ z′
      move-injective (x , y) (x′ , y′) h = cong₂ _,_ (back l′ (inv≢0 l l≢0) (proj₁ (,-injective h))) (back u′ (inv≢0 u u≢0) (proj₂ (,-injective h)))
        where
        back : ∀ a → a ≢ 𝟘 → ∀ {b b′} → a ⊗ b ≡ a ⊗ b′ → b ≡ b′
        back a a≢0 {b} {b′} e = trans (sym (cancel a a≢0 b)) (trans (cong (inv a a≢0 ⊗_) e) (cancel a a≢0 b′))

      points : Fin (length (solutions c)) → Fin q × Fin q
      points i = move (lookup (solutions c) i)

      on : ∀ i → T.B.OnCurve (points i)
      on i = move-sol _ (All.lookup (AllP.all-filter (sol? c) (cartesianProduct (allFin q) (allFin q))) (∈-lookup i))

      points-injective : ∀ i j → points i ≡ points j → i ≡ j
      points-injective i j e = lookup-injective (UP.filter⁺ (sol? c) (UP.cartesianProduct⁺ (UP.allFin⁺ q) (UP.allFin⁺ q))) i j
        (move-injective _ _ e)

    -- Over all twists, each x contributes q − 1 solutions.
    total : sum (λ i → count (unit i)) ≡ N * q
    total = trans (∑-comm (λ i x → sum (λ y → [ sol? (unit i) (x , y) ])))
      (trans (sum-cong-≗ fibre-x) (trans (sum-const q N) (NP.*-comm q N)))
      where
      fibre-x : ∀ x → sum (λ i → sum (λ y → [ sol? (unit i) (x , y) ])) ≡ N
      fibre-x x with C.value x ≟ 𝟘
      ... | yes z = trans (sum-cong-≗ per-twist) (sum-ones N)
        where
        per-twist : ∀ i → sum (λ y → [ sol? (unit i) (x , y) ]) ≡ 1
        per-twist i = trans (sum-single (λ y → [ sol? (unit i) (x , y) ]) 𝟘
            (λ y y≢0 → []-false (sol? (unit i) (x , y)) (λ h → pow≢0 y y≢0 m (trans h (trans (cong (unit i ⊗_) z) (F.zeroʳ _))))))
          ([]-true (sol? (unit i) (x , 𝟘)) (trans (F.zeroˡ _) (sym (trans (cong (unit i ⊗_) z) (F.zeroʳ _)))))
      ... | no fx≢0 = trans (∑-comm (λ i y → [ sol? (unit i) (x , y) ]))
          (trans (sum-nonzero (λ y → sum (λ i → [ sol? (unit i) (x , y) ])))
          (trans (cong₂ _+_ at-zero (trans (sum-cong-≗ at-unit) (sum-ones N))) refl))
        where
        fx = C.value x
        at-zero : sum (λ i → [ sol? (unit i) (x , 𝟘) ]) ≡ 0
        at-zero = sum-zero (λ i → [ sol? (unit i) (x , 𝟘) ]) (λ i → []-false (sol? (unit i) (x , 𝟘))
          (λ h → FI.integral (unit≢0 i) fx≢0 (trans (sym h) (F.zeroˡ _))))
        at-unit : ∀ j → sum (λ i → [ sol? (unit i) (x , unit j) ]) ≡ 1
        at-unit j = trans (sum-single (λ i → [ sol? (unit i) (x , unit j) ]) (index c₀ c₀≢0)
              (λ i ne → []-false (sol? (unit i) (x , unit j)) (λ h → ne (punchIn-injective 𝟘 i _ (trans (only i h) (sym (unit-index c₀ c₀≢0)))))))
            ([]-true (sol? (unit (index c₀ c₀≢0)) (x , unit j)) (trans (sym c₀-fx) (cong (_⊗ fx) (sym (unit-index c₀ c₀≢0)))))
          where
          v = unit j ^ᶠ m
          c₀ = v ⊗ inv fx fx≢0
          c₀≢0 : c₀ ≢ 𝟘
          c₀≢0 = FI.integral (pow≢0 _ (unit≢0 j) m) (inv≢0 fx fx≢0)
          c₀-fx : c₀ ⊗ fx ≡ v
          c₀-fx = trans (F.*-assoc _ _ _) (trans (cong (v ⊗_) (invˡ fx fx≢0)) (F.*-identityʳ v))
          only : ∀ i → Sol (unit i) (x , unit j) → unit i ≡ c₀
          only i h = sym (trans (cong (_⊗ inv fx fx≢0) h) (trans (F.*-assoc _ _ _) (trans (cong (unit i ⊗_) (proj₂ (inverse fx fx≢0))) (F.*-identityʳ _))))

    -- N_{a^m} = N_1 by y ↦ a·y.
    orbit : ∀ a → a ≢ 𝟘 → count (a ^ᶠ m) ≡ count 𝟙
    orbit a a≢0 = sum-cong-≗ (λ x → trans (sum-permute (λ y → [ sol? (a ^ᶠ m) (x , y) ]) π)
      (sum-cong-≗ (λ y → []-cong (sol? (a ^ᶠ m) (x , a ⊗ y)) (sol? 𝟙 (x , y)) (forth x y) (backward x y))))
      where
      a′ = inv a a≢0
      π = permutation (a ⊗_) (a′ ⊗_) (cancel′ a a≢0) (cancel a a≢0)
      forth : ∀ x y → Sol (a ^ᶠ m) (x , a ⊗ y) → Sol 𝟙 (x , y)
      forth x y h = trans (sym (cancel (a ^ᶠ m) (pow≢0 a a≢0 m) _)) (trans (cong (inv (a ^ᶠ m) (pow≢0 a a≢0 m) ⊗_)
        (trans (sym (^-distrib-* a y m)) h)) (trans (cancel (a ^ᶠ m) (pow≢0 a a≢0 m) _) (sym (F.*-identityˡ _))))
      backward : ∀ x y → Sol 𝟙 (x , y) → Sol (a ^ᶠ m) (x , a ⊗ y)
      backward x y h = trans (^-distrib-* a y m) (cong ((a ^ᶠ m) ⊗_) (trans h (F.*-identityˡ _)))

    -- X^m − c has at most m roots.
    roots : ∀ c (as : List (Fin q)) → AllPairs _≢_ as → All (λ a → a ^ᶠ m ≡ c) as → length as ≤ m
    roots c as distinct zeros = RD.roots-bound as degree distinct (All.map root zeros)
      where
      degree : PD.Degree ((⊖ c) ∷ Z m′) m
      degree = PD.degree-at (λ z → nontrivial (trans (sym (Z-lead m′)) z)) (λ { (suc k) (s≤s lt) → Z-above m′ k lt })
      root : ∀ {a} → a ^ᶠ m ≡ c → eval ((⊖ c) ∷ Z m′) a ≡ 𝟘
      root {a} h = trans (cong (λ z → (⊖ c) ⊕ (a ⊗ z)) (eval-Z m′ a)) (trans (cong ((⊖ c) ⊕_) h) (F.-‿inverseˡ c))

    power-unit : Fin N → Fin N
    power-unit i = index (unit i ^ᶠ m) (pow≢0 _ (unit≢0 i) m)

    -- G c = #{x ∈ F : x^m = c}.  G 𝟙 = r is the number of m-th roots of unity in F.
    G : Fin q → ℕ
    G c = sum (λ x → [ (x ^ᶠ m) ≟ c ])

    cancelP : ∀ b → b ≢ 𝟘 → ∀ v → b ⊗ v ≡ b → v ≡ 𝟙
    cancelP b b≢0 v e = trans (sym (cancel b b≢0 v)) (trans (cong (inv b b≢0 ⊗_) e) (invˡ b b≢0))

    zero-pow : 𝟘 ^ᶠ m ≡ 𝟘
    zero-pow = F.zeroˡ _

    -- Multiplying by a nonzero a permutes F and preserves the solutions of x^m = a^m up to u^m = 1.
    G-power : ∀ a → a ≢ 𝟘 → G (a ^ᶠ m) ≡ G 𝟙
    G-power a a≢0 = trans (sum-permute (λ x → [ (x ^ᶠ m) ≟ (a ^ᶠ m) ]) π) (sum-cong-≗ per)
      where
      a′ = inv a a≢0
      π = permutation (a ⊗_) (a′ ⊗_) (cancel′ a a≢0) (cancel a a≢0)
      forth : ∀ u → (a ⊗ u) ^ᶠ m ≡ a ^ᶠ m → u ^ᶠ m ≡ 𝟙
      forth u h = cancelP (a ^ᶠ m) (pow≢0 a a≢0 m) (u ^ᶠ m) (trans (sym (^-distrib-* a u m)) h)
      backward : ∀ u → u ^ᶠ m ≡ 𝟙 → (a ⊗ u) ^ᶠ m ≡ a ^ᶠ m
      backward u h = trans (^-distrib-* a u m) (trans (cong ((a ^ᶠ m) ⊗_) h) (F.*-identityʳ _))
      per : ∀ u → [ ((a ⊗ u) ^ᶠ m) ≟ (a ^ᶠ m) ] ≡ [ (u ^ᶠ m) ≟ 𝟙 ]
      per u = []-cong (((a ⊗ u) ^ᶠ m) ≟ (a ^ᶠ m)) ((u ^ᶠ m) ≟ 𝟙) (forth u) (backward u)

    -- Every nonzero value c has G c ≤ G 𝟙: either no x has x^m = c, or c = a^m and G c = G 𝟙.
    G-bound : ∀ c → c ≢ 𝟘 → G c ≤ G 𝟙
    G-bound c c≢0 with NP._≟_ (G c) 0
    ... | yes z = subst (_≤ G 𝟙) (sym z) z≤n
    ... | no Gc≢0 = NP.≤-reflexive (trans (cong G (sym hx)) (G-power x x≢0))
      where
      w = sum-witness (λ x → [ (x ^ᶠ m) ≟ c ]) Gc≢0
      x = proj₁ w
      hx : x ^ᶠ m ≡ c
      hx = []-nonzero ((x ^ᶠ m) ≟ c) (proj₂ w)
      x≢0 : x ≢ 𝟘
      x≢0 x≡0 = c≢0 (trans (sym hx) (trans (cong (_^ᶠ m) x≡0) zero-pow))

    -- r = G 𝟙 ≥ 1 (the root 1) and r ≤ m (the roots of X^m − 1 are at most m).
    G𝟙≥1 : 1 ≤ G 𝟙
    G𝟙≥1 = subst (_≤ G 𝟙) ([]-true ((𝟙 ^ᶠ m) ≟ 𝟙) (one^ m)) (term≤sum (λ x → [ (x ^ᶠ m) ≟ 𝟙 ]) 𝟙)

    r′ : ℕ
    r′ = G 𝟙 ∸ 1

    G𝟙-suc : G 𝟙 ≡ suc r′
    G𝟙-suc = sym (NP.m+[n∸m]≡n G𝟙≥1)

    G𝟙≤m : G 𝟙 ≤ m
    G𝟙≤m = subst (_≤ m) (count-tabulate (λ x → (x ^ᶠ m) ≟ 𝟙) (λ x → x))
      (roots 𝟙 (filter (λ x → (x ^ᶠ m) ≟ 𝟙) (allFin q)) (UP.filter⁺ (λ x → (x ^ᶠ m) ≟ 𝟙) (UP.allFin⁺ q))
        (AllP.all-filter (λ x → (x ^ᶠ m) ≟ 𝟙) (allFin q)))

    r′≤m′ : r′ ≤ m′
    r′≤m′ = NP.≤-pred (subst (_≤ suc m′) G𝟙-suc G𝟙≤m)

    -- Σ over units of [x^m = c] equals G c for c ≠ 0.
    G-unit-sum : ∀ c → c ≢ 𝟘 → G c ≡ sum (λ i → [ (unit i ^ᶠ m) ≟ c ])
    G-unit-sum c c≢0 = trans (sum-nonzero (λ x → [ (x ^ᶠ m) ≟ c ]))
      (cong (λ z → z + sum (λ i → [ (unit i ^ᶠ m) ≟ c ])) g0)
      where
      g0 : [ (𝟘 ^ᶠ m) ≟ c ] ≡ 0
      g0 = []-false ((𝟘 ^ᶠ m) ≟ c) (λ h → c≢0 (trans (sym h) zero-pow))

    -- Fibres of the m-th power map on F^× (as in `two-sided`) are counted by G.
    fibre-eq : ∀ c → sum (λ a → δ (power-unit a) c) ≡ G (unit c)
    fibre-eq c = trans (sum-cong-≗ (λ a → trans (δ≡ (power-unit a) c)
        ([]-cong (power-unit a ≟ c) ((unit a ^ᶠ m) ≟ unit c) (fwd a) (bwd a))))
      (sym (G-unit-sum (unit c) (unit≢0 c)))
      where
      fwd : ∀ a → power-unit a ≡ c → unit a ^ᶠ m ≡ unit c
      fwd a e = trans (sym (unit-index (unit a ^ᶠ m) (pow≢0 _ (unit≢0 a) m))) (cong unit e)
      bwd : ∀ a → unit a ^ᶠ m ≡ unit c → power-unit a ≡ c
      bwd a e = punchIn-injective 𝟘 (power-unit a) c (trans (unit-index (unit a ^ᶠ m) (pow≢0 _ (unit≢0 a) m)) e)

    fibre : ∀ c → sum (λ a → δ (power-unit a) c) ≤ suc r′
    fibre c = NP.≤-trans (NP.≤-reflexive (fibre-eq c))
      (NP.≤-trans (G-bound (unit c) (unit≢0 c)) (NP.≤-reflexive G𝟙-suc))

  -- r = #{x ∈ F : x^m = 1} is the number of m-th roots of unity in F; 1 ≤ r ≤ m.  For the solutions of y^m = f(x):
  --     N ≤ q + E   and   q ≤ N + (r − 1) E,      N = length of the affine solutions.
  two-sided-roots : ∃ (λ r → r ≤ m′ × (length C.B.affine ≤ q + E × q ≤ length C.B.affine + r * E))
  two-sided-roots = r′ , r′≤m′ , subst (λ n → n ≤ q + E × q ≤ n + r′ * E) (sym affine≡) result
    where
    one : Fin N
    one = index 𝟙 nontrivial

    unit-one : unit one ≡ 𝟙
    unit-one = unit-index 𝟙 nontrivial

    affine≡ : length C.B.affine ≡ count (unit one)
    affine≡ = trans (count-product C.B.onCurve? (λ x → x)) (sum-cong-≗ (λ x → sum-cong-≗ (λ y →
      []-cong (C.B.onCurve? (x , y)) (sol? (unit one) (x , y))
        (λ h → trans h (sym (trans (cong (_⊗ C.value x) unit-one) (F.*-identityˡ _))))
        (λ h → trans h (trans (cong (_⊗ C.value x) unit-one) (F.*-identityˡ _))))))

    result : count (unit one) ≤ q + E × q ≤ count (unit one) + r′ * E
    result = two-sided r′ q E one power-unit (λ i → count (unit i)) (λ i → twist-bound (unit i) (unit≢0 i)) total
      (λ a → trans (cong count (unit-index (unit a ^ᶠ m) (pow≢0 _ (unit≢0 a) m)))
        (trans (orbit (unit a) (unit≢0 a)) (cong count (sym unit-one))))
      fibre

  -- N ≤ q + E and q ≤ N + (m − 1) E, for the solutions of y^m = f(x) (weaker form of `two-sided-roots`).
  weaken : ∀ r → r ≤ m′ → (length C.B.affine ≤ q + E × q ≤ length C.B.affine + r * E) →
    length C.B.affine ≤ q + E × q ≤ length C.B.affine + m′ * E
  weaken r r≤m′ (h₁ , h₂) = h₁ , NP.≤-trans h₂ (NP.+-monoʳ-≤ (length C.B.affine) (NP.*-mono-≤ r≤m′ NP.≤-refl))

  two-sided-bound : length C.B.affine ≤ q + E × q ≤ length C.B.affine + m′ * E
  two-sided-bound = weaken (proj₁ two-sided-roots) (proj₁ (proj₂ two-sided-roots)) (proj₂ (proj₂ two-sided-roots))
