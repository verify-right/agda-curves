{-# OPTIONS --safe --without-K #-}
-- Two-sided point-count estimate from one-sided bounds on the affine points.
--
-- Data: naturals Q (the field size), s = suc t (the square root of Q in the applications), K, L, Δ,
-- N₀ (affine points) and I (points at infinity).  Hypotheses
--   upper:  N₀ ≤ Q + K·s          (Stepanov-type bound, `Curves.SuperellipticStepanovGcd.Stepanov.affine-bound-size`
--                                  gives suc N₀ ≤ Q + (g + g + Δ)·s, which implies this with K = g + g + Δ),
--   lower:  Q ≤ N₀ + L·s          (twisting lower bound, `Curves.TwoMapTwist.two-sided-bound`, with L = m′·(2g+1)),
--   inf:    I ≤ Δ                 (at most Δ rational points at infinity, one per geometric point at infinity).
-- Conclusion, with N = N₀ + I and C = K + L + Δ + 1:
--   N ≤ (Q + 1) + C·s        and        (Q + 1) ≤ N + C·s.
-- Together: |N − (Q + 1)| ≤ C·s in ℕ.  This is the shape of the hypothesis `point-estimate` of
-- `Curves.ZetaSharpBound.Curve` (with q^(2j) = Q, s = q^j, suc Cn = C), before the conversion to ℚ.
--
-- Proof.  Only ring identities and monotonicity of + are used; no division, no case split.
module Curves.PointEstimateCombine where

open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _≤_; s≤s)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; subst)
import Data.Nat.Properties as NP

-- a ≤ b from a witness c with a + c ≡ b.
≤-by : ∀ {a b} c → a + c ≡ b → a ≤ b
≤-by {a} c e = subst (λ x → a ≤ x) e (NP.m≤m+n a c)

-- Ring identities used below (closed by the ring solver).
ring-up : ∀ Q K L Δ t → (Q + K * suc t + Δ) + (L * suc t + Δ * t + suc t) ≡ Q + (K + L + Δ + 1) * suc t
ring-up = solve-∀

ring-low : ∀ N L K Δ t → suc (N + L * suc t) + ((K + Δ) * suc t + t) ≡ N + (K + L + Δ + 1) * suc t
ring-low = solve-∀

ring-swap : ∀ N X I → N + X + I ≡ N + I + X
ring-swap = solve-∀

module _ (Q K L Δ N₀ I t : ℕ)
  (upper : N₀ ≤ Q + K * suc t) (lower : Q ≤ N₀ + L * suc t) (inf : I ≤ Δ) where

  C : ℕ
  C = K + L + Δ + 1

  -- N ≤ Q + C·s.
  upper-bound : N₀ + I ≤ Q + C * suc t
  upper-bound = NP.≤-trans (NP.+-mono-≤ upper inf)
    (≤-by (L * suc t + Δ * t + suc t) (ring-up Q K L Δ t))

  -- Q + 1 ≤ N + C·s.
  lower-bound : suc Q ≤ N₀ + I + C * suc t
  lower-bound = NP.≤-trans (s≤s lower)
    (NP.≤-trans (≤-by ((K + Δ) * suc t + t) (ring-low N₀ L K Δ t))
      (≤-by I (ring-swap N₀ (C * suc t) I)))
