{-# OPTIONS --safe --without-K #-}
-- Absorbing the small-field case into the point-estimate constant.
--
-- The Stepanov bound `Curves.SuperellipticStepanovGcd.Stepanov.affine-bound-size` needs s > B, where
-- s = √q and B = (g + 1)(g + Δ).  For s ≤ B the trivial count applies: the affine points are a sublist of
-- F_q × F_q, so N₀ ≤ q² = s⁴ ≤ B³·s.  Hence one upper bound with a single constant serves all s:
--
--     N₀ ≤ q + K·s   (s > B, Stepanov with K = 2g + Δ)        and        N₀ ≤ q² ≤ B³·s   (s ≤ B)
--
-- give N₀ ≤ q + (K + B³)·s for every s.  The lower bound is not treated here; `Curves.TwoMapTwist` gives it
-- for Δ = 1 without any size condition.
--
-- Proof.  Length of the filtered cartesian product (`length-filter-cartesian`), then ring identities and
-- monotonicity of ℕ-multiplication.  No choice, no case on the field.
module Curves.PointEstimateSmall where

open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _≤_; _<_)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_)
open import Data.List.Base using (List; _∷_; []; map; filter; cartesianProduct; length)
import Data.List.Properties as LP
open import Relation.Unary using (Decidable)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)
open import Relation.Nullary using (yes; no)
import Data.Nat.Properties as NP

-- a ≤ b from a witness c with a + c ≡ b.
≤-by : ∀ {a b} c → a + c ≡ b → a ≤ b
≤-by {a} c e = subst (λ x → a ≤ x) e (NP.m≤m+n a c)

suc-mul : ∀ a b → suc a * b ≡ b + a * b
suc-mul = solve-∀

------------------------------------------------------------------------
-- Counting the affine points

module _ {A B : Set} where

  length-cartesian : ∀ (xs : List A) (ys : List B) →
    length (cartesianProduct xs ys) ≡ length xs * length ys
  length-cartesian [] ys = refl
  length-cartesian (x ∷ xs) ys =
    trans (LP.length-++ (map (x ,_) ys))
      (trans (cong₂ _+_ (LP.length-map (x ,_) ys) (length-cartesian xs ys))
             (sym (suc-mul (length xs) (length ys))))

  length-filter-cartesian : ∀ {P : A × B → Set} (P? : Decidable P) (xs : List A) (ys : List B) →
    length (filter P? (cartesianProduct xs ys)) ≤ length xs * length ys
  length-filter-cartesian P? xs ys =
    subst (λ n → length (filter P? (cartesianProduct xs ys)) ≤ n) (length-cartesian xs ys)
      (LP.length-filter P? (cartesianProduct xs ys))

------------------------------------------------------------------------
-- Absorption

ring-quartic : ∀ s B → s * s * (s * s) ≡ s * (s * s * s)
ring-quartic = solve-∀

ring-cube : ∀ s B → s * (B * B * B) ≡ (B * B * B) * s
ring-cube = solve-∀

ring-yes : ∀ s B K → (B * B * B) * s + (s * s + K * s) ≡ s * s + (K + B * B * B) * s
ring-yes = solve-∀

ring-no : ∀ s B K → (s * s + K * s) + (B * B * B) * s ≡ s * s + (K + B * B * B) * s
ring-no = solve-∀

-- s ≤ B gives s·s·(s·s) ≤ B·B·B·s.
quartic : ∀ s B → s ≤ B → s * s * (s * s) ≤ (B * B * B) * s
quartic s B s≤B = NP.≤-trans (NP.≤-reflexive (ring-quartic s B))
  (NP.≤-trans (NP.*-monoʳ-≤ s cube) (NP.≤-reflexive (ring-cube s B)))
  where
  cube : s * s * s ≤ B * B * B
  cube = NP.*-mono-≤ (NP.*-mono-≤ s≤B s≤B) s≤B

-- Upper bound for all s, with one constant K + B³.  `large` is the Stepanov bound (valid for B < s),
-- `count` the trivial count q² for the affine points, with q = s·s.
uniform-upper : ∀ K B s N₀ → (B < s → N₀ ≤ s * s + K * s) → N₀ ≤ s * s * (s * s) →
  N₀ ≤ s * s + (K + B * B * B) * s
uniform-upper K B s N₀ large count with s NP.≤? B
... | yes s≤B = NP.≤-trans count (NP.≤-trans (quartic s B s≤B)
        (≤-by (s * s + K * s) (ring-yes s B K)))
... | no s≰B = NP.≤-trans (large (NP.≰⇒> s≰B))
        (≤-by ((B * B * B) * s) (ring-no s B K))
