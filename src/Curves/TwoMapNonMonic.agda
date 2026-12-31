{-# OPTIONS --safe --without-K #-}
-- The estimates of `Curves.TwoMapSuperellipticBound` and `Curves.TwoMapTwist` for y^m = f(x) with f of degree d
-- and arbitrary leading coefficient c ≠ 0:   f = c·X^d + f₀,  deg f₀ < d.
--
-- Results. `count≡` (the solutions of y^m = f(x) are as many as those of a monic equation Y^m = X^d + f₁(X)),
-- `affine-bound` (N + 1 ≤ q + (2g+1)·s) and `two-sided-bound` (N ≤ q + E and q ≤ N + (m−1)·E, E = (2g+1)·s − 1).
-- Hypotheses otherwise as in `Curves.TwoMapSuperellipticBound`: gcd(m, d) = 1, q = s², s = p^e > (g+1)².
--
-- Proof. Take M, t with d·M + 1 = m·t and λ = c^M, μ = c^t, so μ^m = c·λ^d. The bijection (X, Y) ↦ (λX, μY)
-- of F² sends solutions of Y^m = X^d + μ^(−m) f₀(λX) to solutions of y^m = f(x), because
-- f(λX) = μ^m (X^d + μ^(−m) f₀(λX)). The monic results apply to f₁ = μ^(−m) f₀(λX).
--
-- Source: the same scaling is used for twists in E. Bombieri, Séminaire Bourbaki 1972/73, Exp. 430, §2,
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

module Curves.TwoMapNonMonic {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  (c : Fin (suc N)) (c≢0 : c ≢ 𝟘)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; 0#; 1#; Poly; module _∣_; _∣_)
open import Algebra.Polynomial.DegreeBound isField as DB using (below; vanish)
import Curves.TwoMapSuperellipticBound as SB
import Curves.TwoMapSuperelliptic as SS
import Curves.TwoMapTwist as TW
open import Curves.SemigroupSum using ([_])
open import Data.Nat.Base using (zero)
import Data.Nat.Properties as NP
open import Data.Nat.GCD using (module Bézout)
open import Data.Nat.Coprimality using (coprime-Bézout)
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Fin.Properties using (_≟_)
import Data.Fin.Permutation
open Data.Fin.Permutation using (permutation)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; length; filter; map; allFin; tabulate; cartesianProduct)
import Data.List.Properties as LP
open import Relation.Nullary using (yes; no; Dec)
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

open import Algebra.Properties.Semiring.Exp F.semiring using (^-assocʳ) renaming (_^_ to _^ᶠ_)
open import Algebra.Properties.CommutativeSemiring.Exp F.commutativeSemiring using (^-distrib-*)
open import Algebra.Properties.Semiring.Mult F.semiring using () renaming (_×_ to _×ᶠ_)
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using (sum; sum-cong-≗; sum-permute)

------------------------------------------------------------------------
-- The equation y^m = c·x^d + f₀(x).

value : Fin q → Fin q
value x = (c ⊗ (x ^ᶠ d)) ⊕ eval f₀ x

OnCurve : Fin q × Fin q → Set
OnCurve (x , y) = y ^ᶠ m ≡ value x

onCurve? : ∀ z → Dec (OnCurve z)
onCurve? (x , y) = (y ^ᶠ m) ≟ value x

affine : List (Fin q × Fin q)
affine = filter onCurve? (cartesianProduct (allFin q) (allFin q))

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

  back : ∀ a → a ≢ 𝟘 → ∀ {b b′} → a ⊗ b ≡ a ⊗ b′ → b ≡ b′
  back a a≢0 {b} {b′} e = trans (sym (cancel a a≢0 b)) (trans (cong (inv a a≢0 ⊗_) e) (cancel a a≢0 b′))

  pow≢0 : ∀ a → a ≢ 𝟘 → ∀ n → a ^ᶠ n ≢ 𝟘
  pow≢0 a a≢0 zero = nontrivial
  pow≢0 a a≢0 (suc n) = FI.integral a≢0 (pow≢0 a a≢0 n)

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

  count-tabulate : ∀ {A : Set} {Q : A → Set} (Q? : ∀ z → Dec (Q z)) {n} (h : Fin n → A) →
    length (filter Q? (tabulate h)) ≡ sum (λ i → [ Q? (h i) ])
  count-tabulate Q? {zero} h = refl
  count-tabulate Q? {suc n} h with Q? (h Data.Fin.Base.zero)
  ... | yes _ = cong suc (count-tabulate Q? (λ i → h (Data.Fin.Base.suc i)))
  ... | no _ = count-tabulate Q? (λ i → h (Data.Fin.Base.suc i))

  count-product : ∀ {Q : Fin q × Fin q → Set} (Q? : ∀ z → Dec (Q z)) {n} (h : Fin n → Fin q) →
    length (filter Q? (cartesianProduct (tabulate h) (allFin q))) ≡ sum (λ i → sum (λ y → [ Q? (h i , y) ]))
  count-product Q? {zero} h = refl
  count-product Q? {suc n} h = trans (cong length (LP.filter-++ Q? (map (h Data.Fin.Base.zero ,_) (allFin q)) _))
    (trans (LP.length-++ (filter Q? (map (h Data.Fin.Base.zero ,_) (allFin q))))
      (cong₂ _+_ (trans (cong (λ l → length (filter Q? l)) (LP.map-tabulate (λ y → y) (h Data.Fin.Base.zero ,_)))
          (count-tabulate Q? (λ y → h Data.Fin.Base.zero , y)))
        (count-product Q? (λ i → h (Data.Fin.Base.suc i)))))

  []-cong : ∀ {A B : Set} (x : Dec A) (y : Dec B) → (A → B) → (B → A) → [ x ] ≡ [ y ]
  []-cong (yes _) (yes _) _ _ = refl
  []-cong (no _) (no _) _ _ = refl
  []-cong (yes a) (no ¬b) f _ = ⊥-elim (¬b (f a))
  []-cong (no ¬a) (yes b) _ g = ⊥-elim (¬a (g b))

  -- Bézout: d·M + 1 = m·t.
  bezout : Σ ℕ λ M → Σ ℕ λ t → suc (d * M) ≡ m * t
  bezout with coprime-Bézout cop
  ... | Bézout.+- x y eq = y , x , trans (cong suc (NP.*-comm d y)) (trans eq (NP.*-comm x m))
  ... | Bézout.-+ x y eq = y * m′ , suc (x * m′) , trans (cong suc (trans (sym (NP.*-assoc d y m′)) (cong (_* m′) (trans (NP.*-comm d y) (sym eq)))))
          (solve 2 (λ x n → con 1 :+ (con 1 :+ x :* (con 1 :+ n)) :* n := (con 1 :+ n) :* (con 1 :+ x :* n)) refl x m′)
    where open +-*-Solver

------------------------------------------------------------------------
-- The monic equation Y^m = X^d + f₁(X), f₁ = μ^(−m) f₀(λX).

private
  M = proj₁ bezout
  t = proj₁ (proj₂ bezout)
  l = c ^ᶠ M
  u = c ^ᶠ t
  l≢0 = pow≢0 c c≢0 M
  u≢0 = pow≢0 c c≢0 t
  um = u ^ᶠ m
  um≢0 = pow≢0 u u≢0 m
  w = inv um um≢0

  μ^m : um ≡ c ⊗ (l ^ᶠ d)
  μ^m = trans (^-assocʳ c t m) (trans (cong (c ^ᶠ_) (trans (NP.*-comm t m) (trans (sym (proj₂ (proj₂ bezout))) (cong suc (NP.*-comm d M)))))
          (cong (c ⊗_) (sym (^-assocʳ c M d))))

f₁ : Poly isField
f₁ = scale l w f₀

f₁-below : Below isField f₁ d
f₁-below = below λ i le → scale-zero l f₀ w i (vanish f₀-below i le)

private
  module S = SS isField inverse nontrivial m′ d d>0 cop f₁ f₁-below
  module B = SB isField inverse nontrivial m′ d d>0 cop f₁ f₁-below

  eval-sh : ∀ n p x → eval (S.sh n p) x ≡ (x ^ᶠ n) ⊗ eval p x
  eval-sh zero p x = sym (F.*-identityˡ _)
  eval-sh (suc n) p x = trans (F.+-identityˡ _) (trans (cong (x ⊗_) (eval-sh n p x)) (sym (F.*-assoc _ _ _)))

  value₁ : ∀ X → eval S.f X ≡ (X ^ᶠ d) ⊕ (w ⊗ eval f₀ (l ⊗ X))
  value₁ X = trans (eval-+ (S.sh d (const 𝟙)) f₁ X)
    (cong₂ _⊕_ (trans (eval-sh d (const 𝟙) X) (trans (cong ((X ^ᶠ d) ⊗_) (eval-const 𝟙 X)) (F.*-identityʳ _)))
      (eval-scale l f₀ w X))

  -- f(λX) = μ^m · f₁-curve(X).
  rescale : ∀ X → value (l ⊗ X) ≡ um ⊗ eval S.f X
  rescale X = sym (trans (cong (um ⊗_) (value₁ X)) (trans (F.distribˡ um _ _) (cong₂ _⊕_
    (trans (cong (_⊗ (X ^ᶠ d)) μ^m) (trans (F.*-assoc c _ _) (cong (c ⊗_) (sym (^-distrib-* l X d)))))
    (cancel′ um um≢0 _))))

  Q : Fin q × Fin q → Set
  Q (X , Y) = OnCurve (l ⊗ X , u ⊗ Y)

  forth : ∀ X Y → Q (X , Y) → B.OnCurve (X , Y)
  forth X Y h = back um um≢0 (trans (sym (^-distrib-* u Y m)) (trans h (rescale X)))

  backward : ∀ X Y → B.OnCurve (X , Y) → Q (X , Y)
  backward X Y h = trans (^-distrib-* u Y m) (trans (cong (um ⊗_) h) (sym (rescale X)))

  times : ∀ a → a ≢ 𝟘 → Data.Fin.Permutation.Permutation q q
  times a a≢0 = permutation (a ⊗_) (inv a a≢0 ⊗_) (cancel′ a a≢0) (cancel a a≢0)

-- The solutions of y^m = f(x) and of Y^m = X^d + f₁(X) are equinumerous.
count≡ : length affine ≡ length B.affine
count≡ = trans (count-product onCurve? (λ x → x)) (trans (sum-permute outer (times l l≢0))
  (trans (sum-cong-≗ inner) (sym (count-product B.onCurve? (λ x → x)))))
  where
  outer : Fin q → ℕ
  outer x = sum (λ y → [ onCurve? (x , y) ])
  inner : ∀ X → outer (l ⊗ X) ≡ sum (λ Y → [ B.onCurve? (X , Y) ])
  inner X = trans (sum-permute (λ y → [ onCurve? (l ⊗ X , y) ]) (times u u≢0)) (sum-cong-≗ λ Y →
    []-cong (onCurve? (l ⊗ X , u ⊗ Y)) (B.onCurve? (X , Y)) (forth X Y) (backward X Y))

module _ (s p exponent-of-p : ℕ) (prime : Prime p) (char : p ×ᶠ 𝟙 ≡ 𝟘)
  (power : s ≡ p ^ exponent-of-p) (square : q ≡ s * s)
  (large : suc (B.g) * suc (B.g) < s) where

  private
    g = B.g
    E = suc (g + g) * s ∸ 1

  -- N + 1 ≤ q + (2g+1)·s.
  affine-bound : suc (length affine) ≤ s * s + suc (g + g) * s
  affine-bound = subst (λ n → suc n ≤ s * s + suc (g + g) * s) (sym count≡)
    (B.affine-bound s p exponent-of-p prime char power square large)

  -- N ≤ q + E and q ≤ N + (m − 1)·E.
  two-sided-bound : length affine ≤ q + E × q ≤ length affine + m′ * E
  two-sided-bound = subst (λ n → n ≤ q + E × q ≤ n + m′ * E) (sym count≡)
    (TW.two-sided-bound isField inverse nontrivial m′ d d>0 cop f₁ f₁-below s p exponent-of-p prime char power square large)
