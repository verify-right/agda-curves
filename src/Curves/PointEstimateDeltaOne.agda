{-# OPTIONS --safe --without-K #-}
-- The point-estimate window of `Curves.ZetaSharpBound.Curve` for y^m = f(x) with Δ = gcd(m, d) = 1,
-- over one finite field F_q with q = s·s, s = suc t.  The field instance (the family F_{q^{2j}}) is not
-- constructed here: the field data and the square-root data are parameters.
--
-- Let N₀ = #{affine points} = length `SB.affine`, I = #{points at infinity}, Q = q = suc N, g = `SB.g`,
-- B = (g + 1)², and let s = suc t.  Then, with
--     Kt = (2g + 1) + B³,     Lt = m′(2g + 1) + B,     C = Kt + Lt + 1 + 1,
-- and I ≤ 1 (one point at infinity for Δ = 1), for every field of this form:
--     N₀ + I ≤ Q + C·s       and       Q + 1 ≤ N₀ + I + C·s.
--
-- Two cases on B < s:
-- • B < s (large):  `Curves.TwoMapTwist.two-sided-bound` gives N₀ ≤ Q + E and Q ≤ N₀ + m′E with
--   E = (2g+1)s − 1 (no primitivity or irreducibility is used; the Δ = 1 twisting uses only gcd(m, d) = 1).
-- • s ≤ B (small): the trivial count N₀ ≤ q² (`PointEstimateSmall.length-filter-cartesian`) and
--   q = s² ≤ B·s give both one-sided bounds with the constants of `PointEstimateSmall.uniform-upper`.
-- Both one-sided bounds are then combined by `Curves.PointEstimateCombine`.
--
-- The constant C depends on m′ and g only, not on the field.  The lower bound needs Δ = 1; for Δ > 1 there
-- is no lower bound in the library (see `Curves.TwoMapTwist`).
open import Data.Nat.Base using (ℕ; suc; zero; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Data.Nat.Coprimality using (Coprime)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)

module Curves.PointEstimateDeltaOne {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _<_; _≤_; _^_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Nat.Primality using (Prime)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin)
open import Function.Base using (id)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (length; allFin)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; subst; sym; cong₂)
open import Relation.Nullary using (¬_; yes; no)
import Data.List.Properties as LP
import Data.Nat.Properties as NP

import Curves.TwoMapTwist isField inverse nontrivial m′ d d>0 cop f₀ f₀-below as TT
import Curves.TwoMapSuperellipticBound isField inverse nontrivial m′ d d>0 cop f₀ f₀-below as SB
import Curves.PointEstimateSmall as PS
open import Curves.PointEstimateCombine using (upper-bound; lower-bound)

private
  F : CommutativeRing _ _
  F = record { isCommutativeRing = isField }
  module F = CommutativeRing F
  open import Algebra.Properties.Semiring.Mult F.semiring using () renaming (_×_ to _×ᶠ_)

-- Constants of the window; they depend on m′ and on the genus g only, not on the field.
module Window (g : ℕ) where
  B : ℕ
  B = suc g * suc g

  Kt : ℕ
  Kt = suc (g + g) + B * B * B

  Lt : ℕ
  Lt = m′ * suc (g + g) + B

ring-m : ∀ a g s → a * (suc (g + g) * s) ≡ (a * suc (g + g)) * s
ring-m = solve-∀

-- Number of affine points is at most q² (valid for every s).
affine-count : length SB.affine ≤ suc N * suc N
affine-count = NP.≤-trans (PS.length-filter-cartesian SB.onCurve? (allFin (suc N)) (allFin (suc N)))
  (NP.≤-reflexive (cong₂ _*_ (LP.length-tabulate {n = suc N} id) (LP.length-tabulate {n = suc N} id)))

module _ (t p e : ℕ) (prime : Prime p) (char : p ×ᶠ 𝟙 ≡ 𝟘) (power : suc t ≡ p ^ e)
  (square : suc N ≡ suc t * suc t) (I : ℕ) (I≤1 : I ≤ 1) where

  open Window SB.g

  N₀ : ℕ
  N₀ = length SB.affine

  E : ℕ
  E = suc (SB.g + SB.g) * suc t ∸ 1

  E≤Kt : E ≤ Kt * suc t
  E≤Kt = NP.≤-trans (NP.m∸n≤m (suc (SB.g + SB.g) * suc t) 1)
    (NP.*-mono-≤ (NP.m≤m+n (suc (SB.g + SB.g)) (B * B * B)) NP.≤-refl)

  mE≤Lt : m′ * E ≤ Lt * suc t
  mE≤Lt = NP.≤-trans (NP.*-monoʳ-≤ m′ (NP.m∸n≤m (suc (SB.g + SB.g) * suc t) 1))
    (NP.≤-trans (NP.≤-reflexive (ring-m m′ SB.g (suc t)))
      (NP.*-mono-≤ (NP.m≤m+n (m′ * suc (SB.g + SB.g)) B) NP.≤-refl))

  -- Case B < s: the twisting bounds of `Curves.TwoMapTwist` (Δ = 1).
  case-large : B < suc t → N₀ ≤ suc N + Kt * suc t × suc N ≤ N₀ + Lt * suc t
  case-large h = NP.≤-trans (proj₁ pair) (NP.+-monoʳ-≤ (suc N) E≤Kt) ,
                 NP.≤-trans (proj₂ pair) (NP.+-monoʳ-≤ N₀ mE≤Lt)
    where
    pair = TT.two-sided-bound (suc t) p e prime char power square h

  -- Case s ≤ B: the trivial count and q = s·s ≤ B·s.
  case-small : ¬ (B < suc t) → N₀ ≤ suc N + Kt * suc t × suc N ≤ N₀ + Lt * suc t
  case-small h = up , low
    where
    s≤B : suc t ≤ B
    s≤B = NP.≮⇒≥ h
    count' : N₀ ≤ suc t * suc t * (suc t * suc t)
    count' = subst (λ z → N₀ ≤ z * z) square affine-count
    ub : N₀ ≤ suc t * suc t + Kt * suc t
    ub = PS.uniform-upper (suc (SB.g + SB.g)) B (suc t) N₀ (λ h' → ⊥-elim (h h')) count'
    up : N₀ ≤ suc N + Kt * suc t
    up = subst (λ z → N₀ ≤ z + Kt * suc t) (sym square) ub
    q≤Lt : suc t * suc t ≤ Lt * suc t
    q≤Lt = NP.≤-trans (NP.*-mono-≤ s≤B NP.≤-refl)
      (NP.*-mono-≤ (NP.m≤n+m B (m′ * suc (SB.g + SB.g))) NP.≤-refl)
    low : suc N ≤ N₀ + Lt * suc t
    low = subst (λ z → z ≤ N₀ + Lt * suc t) (sym square) (NP.≤-trans q≤Lt (NP.m≤n+m (Lt * suc t) N₀))

  -- Both cases, then the two-sided point-estimate with Δ = 1 and C = Kt + Lt + 1 + 1.
  window : N₀ ≤ suc N + Kt * suc t × suc N ≤ N₀ + Lt * suc t
  window with B NP.<? suc t
  ... | yes h = case-large h
  ... | no h = case-small h

  point-estimate : (N₀ + I ≤ suc N + (Kt + Lt + 1 + 1) * suc t) × (suc (suc N) ≤ N₀ + I + (Kt + Lt + 1 + 1) * suc t)
  point-estimate = upper-bound (suc N) Kt Lt 1 N₀ I t (proj₁ window) (proj₂ window) I≤1 ,
                   lower-bound (suc N) Kt Lt 1 N₀ I t (proj₁ window) (proj₂ window) I≤1
