{-# OPTIONS --safe --without-K #-}
-- The sharp trace inequality (z)² ≤ (2g)²·q from the coarse even-extension point windows.
--
-- Problem. L = 1 + c₁T + … + c_{2g}T^{2g} has power sums pₖ = powerSum L k. If
--   pᵣ = −(N_r − q^r − 1)    (r = 2(j+1))
-- and the counts satisfy the coarse windows |N_r − q^r − 1| ≤ C·q^(j+1) of
-- `Curves.PointEstimateFamily.window`, then `Matrix.SharpTraceRational.sharp-trace-ℚ`
-- gives c₁² ≤ (2g)²·q. No zeta function, divisor count or root is used.
--
-- The point counts enter only through `Interface`. Connecting its fields to the counts of an actual
-- curve is a separate step: the identity `power-sum` (log-derivative of the weighted monic sum) and
-- the windows (`Curves.PointEstimateFamily.window`, with N r = X (j) at r = 2(j+1), C = suc Cn).
--
-- Reference: Kopparty, The Weil bounds, §4 (the power-sum method); the matrix argument replaces the
-- complex-root step.
module Curves.SharpTraceFromPointCounts where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _≤_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _⊖_)
import Data.Integer.Properties as ℤP
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base as ℚ using (ℚ; 1ℚ; 0ℚ)
import Data.Rational.Properties as QP
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary.Decidable using (yes; no)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.OrderedSymmetricForm using (DiscreteOrderedField)
open import Matrix.OrderedSymmetricFormRational using (ℚ-field)
open import Rational.IntegerEmbedding using (ι; +-homo; *-homo; -‿homo; reflect-≤; injective)
open import Matrix.OrderedSymmetricForm using (module Facts)
open Facts ℚ-field using (_≤?_)
open import Matrix.SharpTraceRational using (sharp-trace-ℚ)

private
  R = DiscreteOrderedField.commutativeRing ℚ-field

open import Arithmetic.IntegerTransport R using (fromℕ; fromℤ; fromℕ-*)
open import Polynomial.PowerSumRecursion R using (powerSum)
open import Polynomial.LogDerivative R using (series)
open import Algebra.GraeffeGrowthBound ℚ-field using (∣_∣)
open import Matrix.TraceSquareBound ℚ-field using (_^_)

------------------------------------------------------------------------
-- ℕ, ℤ and ℚ

fromℕ-ι : ∀ k → fromℕ k ≡ ι (+ k)
fromℕ-ι zero = refl
fromℕ-ι (suc k) = trans (cong (1ℚ ℚ.+_) (fromℕ-ι k)) (sym (+-homo (+ 1) (+ k)))

fromℤ-ι : ∀ z → fromℤ z ≡ ι z
fromℤ-ι (+ k) = fromℕ-ι k
fromℤ-ι -[1+ k ] = trans (cong ℚ.-_ (fromℕ-ι (suc k))) (sym (-‿homo (+ suc k)))

ι-mono : ∀ {x y} → x ℤ.≤ y → ι x ℚ.≤ ι y
ι-mono {x} {y} h with QP.≤-total (ι x) (ι y)
... | inj₁ le = le
... | inj₂ ge = QP.≤-reflexive (cong ι (ℤP.≤-antisym h (reflect-≤ {y} {x} ge)))

fromℕ-^ : ∀ a k → fromℕ a ^ k ≡ fromℕ (a ℕ.^ k)
fromℕ-^ a zero = refl
fromℕ-^ a (suc k) = trans (cong (fromℕ a ℚ.*_) (fromℕ-^ a k)) (sym (fromℕ-* a (a ℕ.^ k)))

-- (n + c) ⊖ n = c.
⊖-add : ∀ n c → (n + c) ⊖ n ≡ + c
⊖-add zero c = refl
⊖-add (suc n) c = trans (ℤP.[1+m]⊖[1+n]≡m⊖n (n + c) n) (⊖-add n c)

-- a ≤ n + c  gives  a − n ≤ c.
⊖-bound : ∀ a n c → a ≤ n + c → a ⊖ n ℤ.≤ + c
⊖-bound a n c h = subst (a ⊖ n ℤ.≤_) (⊖-add n c) (ℤP.⊖-monoˡ-≤ n h)

abs-≤ : ∀ x b → x ℚ.≤ b → ℚ.- x ℚ.≤ b → ∣ x ∣ ℚ.≤ b
abs-≤ x b h₁ h₂ with 0ℚ ≤? x
... | yes _ = h₁
... | no _ = h₂

-- |a − n| ≤ c  from  a ≤ n + c  and  n ≤ a + c.
abs-⊖ : ∀ a n c → a ≤ n + c → n ≤ a + c → ∣ ι (a ⊖ n) ∣ ℚ.≤ ι (+ c)
abs-⊖ a n c h₁ h₂ = abs-≤ (ι (a ⊖ n)) (ι (+ c)) (ι-mono (⊖-bound a n c h₁))
  (subst (ℚ._≤ ι (+ c)) (sym neg-eq) (ι-mono (⊖-bound n a c h₂)))
  where
  neg-eq : ℚ.- ι (a ⊖ n) ≡ ι (n ⊖ a)
  neg-eq = sym (trans (cong ι (ℤP.⊖-swap n a)) (-‿homo (a ⊖ n)))

------------------------------------------------------------------------
-- The interface: power sums of L and coarse windows of the counts.
--
-- n = suc m is the degree bound (n = 2g), q = suc Q, and C = suc Cn.
-- `count r` is N_r, the number of points over the degree-r extension (including infinity).
-- `power-sum` is powerSum L r = −(N_r − q^r − 1) = (q^r + 1) − N_r for even r = 2(j+1).

record Interface (m Q Cn : ℕ) : Set where
  field
    c : ℕ → ℚ
    c0 : c 0 ≡ 1ℚ
    z : ℤ
    c1 : c 1 ≡ fromℤ z
    count : ℕ → ℕ
    power-sum : ∀ j → powerSum (series (suc (suc m)) c) (2 * suc j)
      ≡ ι ((suc Q ℕ.^ (2 * suc j) + 1) ⊖ count (2 * suc j))
    window-up : ∀ j → count (2 * suc j) ≤ suc Q ℕ.^ (2 * suc j) + suc Cn * suc Q ℕ.^ suc j
    window-lo : ∀ j → suc (suc Q ℕ.^ (2 * suc j)) ≤ count (2 * suc j) + suc Cn * suc Q ℕ.^ suc j

  -- |N_r − q^r − 1| ≤ C·q^(j+1), in the form required by `sharp-trace-ℚ`.
  power-sum-bound : ∀ j → ∣ powerSum (series (suc (suc m)) c) (2 * suc j) ∣
    ℚ.≤ fromℕ (suc Cn) ℚ.* fromℕ (suc Q) ^ suc j
  power-sum-bound j = subst₂ ℚ._≤_ (sym (cong ∣_∣ (power-sum j))) rhs-eq (abs-⊖ A N C h₁ h₂)
    where
    r = 2 * suc j
    A = suc Q ℕ.^ r + 1
    N = count r
    C = suc Cn * suc Q ℕ.^ suc j
    h₁ : A ≤ N + C
    h₁ = subst (_≤ N + C) (sym (NP.+-comm (suc Q ℕ.^ r) 1)) (window-lo j)
    h₂ : N ≤ A + C
    h₂ = NP.≤-trans (window-up j) (NP.+-monoˡ-≤ C (NP.m≤m+n (suc Q ℕ.^ r) 1))
    rhs-eq : ι (+ C) ≡ fromℕ (suc Cn) ℚ.* fromℕ (suc Q) ^ suc j
    rhs-eq = trans (sym (fromℕ-ι C)) (trans (fromℕ-* (suc Cn) (suc Q ℕ.^ suc j))
      (cong (fromℕ (suc Cn) ℚ.*_) (sym (fromℕ-^ (suc Q) (suc j)))))

  -- Main theorem for degree bound n = suc m (n = 2g, g ≥ 1): c₁² ≤ n²·q in ℚ.
  sharp-ℚ : c 1 ℚ.* c 1 ℚ.≤ fromℕ (suc m * suc m * suc Q)
  sharp-ℚ = sharp-trace-ℚ m c c0 z c1 Q Cn power-sum-bound

  -- The same in ℤ: z² ≤ n²·q.
  sharp-ℤ : z ℤ.* z ℤ.≤ + (suc m * suc m * suc Q)
  sharp-ℤ = reflect-≤ {z ℤ.* z} {+ (suc m * suc m * suc Q)}
    (subst₂ ℚ._≤_ sq (fromℕ-ι (suc m * suc m * suc Q)) sharp-ℚ)
    where
    e : c 1 ≡ ι z
    e = trans c1 (fromℤ-ι z)
    sq : c 1 ℚ.* c 1 ≡ ι (z ℤ.* z)
    sq = trans (cong₂ ℚ._*_ e e) (sym (*-homo z z))

-- Degree 2g with g ≥ 1: n = 2g = suc m, m = 2g − 1.
-- g = 0: L = 1, so c₁ = 0 and z² = 0 ≤ 0.
degree-zero : ∀ (z : ℤ) → z ≡ + 0 → z ℤ.* z ℤ.≤ + 0
degree-zero z refl = ℤP.≤-refl
