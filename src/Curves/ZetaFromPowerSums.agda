{-# OPTIONS --safe --without-K #-}
-- Rationality of a zeta series from the power sums of its numerator.
--
-- Let R be a commutative ring on which multiplication by each n+1 is injective. Let P be a polynomial with P(0) = 1 and
-- power sums pᵣ(P) (`Polynomial.PowerSumRecursion.powerSum`: Σ αᵢʳ if P = ∏(1 − αᵢT)). Let N₁, N₂, … satisfy
--     Nᵣ = 1 + qʳ − pᵣ(P)   for r ≥ 1,
-- and let Z satisfy Z(0) = 1 and T·Z′ = (Σ_{r≥1} NᵣTʳ)·Z (`Curves.FormalExponential.IsExp`). Then (`rational`)
--     (1−T)(1−qT)·Z = P,   coefficient by coefficient.
-- Proof: both sides have constant coefficient 1 and logarithmic derivative −Σ pᵣ(P)Tʳ, and these two data determine a
-- series (`Polynomial.LogDerivative.logD-determines`).
-- This is the converse of `Polynomial.LogDerivative.logD-rational`.
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., 2009, Corollary 5.1.16.
open import Algebra.Bundles using (CommutativeRing)
module Curves.ZetaFromPowerSums {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (proj₁)
open CommutativeRing R hiding (zero)
open import Algebra.Properties.Monoid.Mult +-monoid using () renaming (_×_ to _·ℕ_)
open import Algebra.Properties.Ring ring using (-0#≈0#)
import Polynomial.ListRing R as L
open import Polynomial.ListRing R using (Poly; coeff; _+ₚ_; _*ₚ_; -ₚ_; hd; at; coeff-+; coeff-neg)
open import Polynomial.ListTruncated R using (_≈[_]_; agree; low; truncated)
open import Polynomial.PowerSumRecursion R using (Series; _⊛_; ⊛-coeff; ⊛-local; powerSum; power)
open import Polynomial.LogDerivative R using (series; coeff-series; module Truncation)
open import Polynomial.LogDerivativeSeries R using (shiftS)
open import Curves.ZetaRationality R using (denominator; powerSum-Q; c-zero)
open import Curves.FormalExponential R using (IsExp; isExp-logD; up)

rational : (∀ n x y → suc n ·ℕ x ≈ suc n ·ℕ y → x ≈ y) →
  ∀ q P → coeff P 0 ≈ 1# → ∀ {a z} → IsExp a z →
  (∀ r → a r ≈ (1# + power q (suc r)) + - powerSum P (suc r)) →
  ∀ n → (denominator q ⊛ z) n ≈ coeff P n
rational torsion-free q P P0 {a} {z} ez count n =
  trans (⊛-local D n (λ m m≤n → sym (coeff-series (suc n) z m (ℕ.s≤s m≤n))))
    (trans (⊛-coeff D s n) (low same n NP.≤-refl))
  where
  open Truncation (suc n)
  module T = CommutativeRing (truncated (suc n))
  D = denominator q
  s = series (suc n) z
  A = series (suc n) (shiftS (up a))

  -- −p(D) + N = −p(P).
  exponents : (-ₚ powerSums D) +ₚ A ≈[ suc n ] -ₚ powerSums P
  exponents = agree λ i i<N → trans (coeff-+ (-ₚ powerSums D) A i)
    (trans (+-cong (trans (coeff-neg (powerSums D) i) (-‿cong (coeff-series (suc n) (powerSum D) i i<N)))
                   (coeff-series (suc n) (shiftS (up a)) i i<N))
      (trans (value i) (sym (trans (coeff-neg (powerSums P) i) (-‿cong (coeff-series (suc n) (powerSum P) i i<N))))))
    where
    value : ∀ i → - powerSum D i + shiftS (up a) i ≈ - powerSum P i
    value zero = +-identityʳ _
    value (suc r) = trans (+-cong (-‿cong (powerSum-Q q r)) (count r))
      (trans (sym (+-assoc _ _ _)) (trans (+-congʳ (-‿inverseˡ _)) (+-identityˡ _)))

  same : D *ₚ s ≈[ suc n ] P
  same = logD-determines torsion-free {D *ₚ s} {P} {(-ₚ powerSums D) +ₚ A} start
    (logD-* {D} {s} { -ₚ powerSums D} {A} (logD-poly D refl) (isExp-logD n {a} {z} ez))
    (logD-cong {P} {P} { -ₚ powerSums P} {(-ₚ powerSums D) +ₚ A} T.refl (T.sym exponents) (logD-poly P (trans (sym (at (L.split P) 0)) P0)))
    (trans (sym (⊛-coeff D s 0)) (trans (c-zero q (coeff s)) (trans (proj₁ ez) (sym P0))))
    where
    start : coeff ((-ₚ powerSums D) +ₚ A) 0 ≈ 0#
    start = trans (+-identityʳ _) -0#≈0#
