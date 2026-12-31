{-# OPTIONS --safe --without-K #-}
-- Integer parameters of the Bombieri–Stepanov construction when the pole spaces only have the Riemann–Roch
-- dimension at multiples of Δ (`Curves.PoleSpaceGenus`).
--
-- For g, Δ > 0 and s > (g+1)(g+Δ) put  ℓ = Δ⌊(s−1)/Δ⌋  and  b = Δ⌈(s+2g)/Δ⌉.  Then
--   `Δ∣ℓ`, `Δ∣b`, `ℓ<s`, `s≤ℓ+Δ`, `b-low` (s + 2g ≤ b);
--   `surplus`  if dim ℓ ≥ ℓ + 1 − g, dim b ≥ b + 1 − g and dim (sℓ + b) ≤ sℓ + b + 1 − g, then
--              dim (sℓ + b) < dim ℓ · dim b;
--   `count`    n ≤ ℓ + s·b  ⇒  n + 1 ≤ s² + (2g + Δ)·s.
-- Proof of `surplus`: with ℓ = g + l, (s − Δ)(g + 1) ≤ l(g+1) + g(g+1) and s > (g+1)(g+Δ) give sg < l(g+1);
-- then (l + 1)(s + g + 1) − (sℓ + s + g + 1 − g) = l(g+1) − sg > 0.  The surplus Δ − 1 in (2g+Δ)s comes from
-- rounding ℓ and b to multiples of Δ; for Δ = 1 this is the constant 2g + 1 of `Curves.TwoMapParameters`.
-- Source: E. Bombieri, Séminaire Bourbaki 1972/73, Exp. 430, https://www.numdam.org/item/SB_1972-1973__15__234_0/ .
open import Data.Nat.Base using (ℕ; _<_; suc; _+_; _*_)

module Curves.StepanovParametersGcd (g s Δ : ℕ) (Δ>0 : 0 < Δ) (large : suc g * (g + Δ) < s) where

open import Data.Nat.Base using (zero; _∸_; _≤_; s≤s; z≤n; NonZero; >-nonZero; pred)
open import Data.Nat.DivMod using (_/_; _%_; m≡m%n+[m/n]*n; m%n<n; m/n*n≤m)
open import Data.Nat.Divisibility using (_∣_; divides)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

private
  instance
    Δ≢0 : NonZero Δ
    Δ≢0 = >-nonZero Δ>0

  gΔ≤ : g + Δ ≤ suc g * (g + Δ)
  gΔ≤ = NP.m≤m+n (g + Δ) (g * (g + Δ))

s>0 : 0 < s
s>0 = NP.≤-<-trans z≤n large

ℓ b : ℕ
ℓ = ((s ∸ 1) / Δ) * Δ
b = ((s + (g + g) + pred Δ) / Δ) * Δ

Δ∣ℓ : Δ ∣ ℓ
Δ∣ℓ = divides ((s ∸ 1) / Δ) refl

Δ∣b : Δ ∣ b
Δ∣b = divides ((s + (g + g) + pred Δ) / Δ) refl

private
  s≡ : suc (s ∸ 1) ≡ s
  s≡ = NP.m+[n∸m]≡n s>0

  Δ≡ : suc (pred Δ) ≡ Δ
  Δ≡ = NP.suc-pred Δ

ℓ<s : ℓ < s
ℓ<s = subst (ℓ <_) s≡ (s≤s (m/n*n≤m (s ∸ 1) Δ))

s≤ℓ+Δ : s ≤ ℓ + Δ
s≤ℓ+Δ = subst (_≤ ℓ + Δ) s≡ (subst (_≤ ℓ + Δ) (cong suc (sym (m≡m%n+[m/n]*n (s ∸ 1) Δ)))
  (subst (suc ((s ∸ 1) % Δ) + ℓ ≤_) (NP.+-comm Δ ℓ) (NP.+-monoˡ-≤ ℓ (m%n<n (s ∸ 1) Δ))))

private
  X : ℕ
  X = s + (g + g) + pred Δ

  X≡ : X ≡ X % Δ + b
  X≡ = m≡m%n+[m/n]*n X Δ

b-low : s + (g + g) ≤ b
b-low = NP.+-cancelʳ-≤ (pred Δ) _ _ (
  (NP.≤-trans (NP.≤-reflexive X≡) (subst (X % Δ + b ≤_) (NP.+-comm (pred Δ) b)
    (NP.+-monoˡ-≤ b (NP.≤-pred (subst (suc (X % Δ) ≤_) (sym Δ≡) (m%n<n X Δ)))))))

b-high : b ≤ s + (g + g) + pred Δ
b-high = m/n*n≤m X Δ

------------------------------------------------------------------------
-- The dimension surplus.

private
  g<ℓ : g < ℓ
  g<ℓ = NP.+-cancelʳ-< Δ g ℓ (NP.<-≤-trans (NP.≤-<-trans gΔ≤ large) s≤ℓ+Δ)

  -- s·g < l·(g+1) for ℓ = g + l.
  sg< : ∀ l → ℓ ≡ g + l → s * g < l * suc g
  sg< l ℓ≡ = NP.+-cancelˡ-< s (s * g) (l * suc g) (subst (s + s * g <_) (NP.+-comm (l * suc g) s)
      (NP.≤-<-trans step (NP.+-monoʳ-< (l * suc g) (subst (_< s) (NP.*-comm (suc g) (g + Δ)) large))))
    where
    step : s + s * g ≤ l * suc g + (g + Δ) * suc g
    step = subst (_≤ l * suc g + (g + Δ) * suc g) (NP.*-suc s g)
      (NP.≤-trans (NP.*-monoˡ-≤ (suc g) s≤ℓ+Δ) (NP.≤-reflexive (trans (cong (λ w → (w + Δ) * suc g) ℓ≡) (ring₀ g l Δ))))
      where
      ring₀ : ∀ g l Δ → (g + l + Δ) * suc g ≡ l * suc g + (g + Δ) * suc g
      ring₀ = solve-∀

surplus : ∀ {x y D} → suc ℓ ≤ x + g → suc b ≤ y + g → D + g ≤ suc (s * ℓ + b) → D < x * y
surplus {x} {y} {D} xg yg Dg = NP.≤-trans (s≤s D≤) (NP.≤-trans (NP.≤-reflexive (ring₂ s g l e))
    (NP.≤-trans (NP.+-monoˡ-≤ _ (sg< l ℓ≡)) (NP.≤-trans (NP.m≤m+n _ (l * e)) (NP.≤-trans (NP.≤-reflexive (sym (ring₃ s g l e))) (NP.*-mono-≤ x≥ y≥)))))
  where
  l = ℓ ∸ g
  ℓ≡ : ℓ ≡ g + l
  ℓ≡ = sym (NP.m+[n∸m]≡n (NP.<⇒≤ g<ℓ))
  e = b ∸ (s + (g + g))
  b≡ : b ≡ s + (g + g) + e
  b≡ = sym (NP.m+[n∸m]≡n b-low)
  x≥ : suc l ≤ x
  x≥ = NP.+-cancelʳ-≤ g (suc l) x (subst (_≤ x + g) (trans (cong suc ℓ≡) (sym (trans (NP.+-comm (suc l) g) (NP.+-suc g l)))) xg)
  y≥ : suc (s + g + e) ≤ y
  y≥ = NP.+-cancelʳ-≤ g _ y (subst (_≤ y + g) (trans (cong suc b≡) (ring₄ s g e)) yg)
    where
    ring₄ : ∀ s g e → suc (s + (g + g) + e) ≡ suc (s + g + e) + g
    ring₄ = solve-∀
  D≤ : D ≤ s * g + suc (s * l + s + g + e)
  D≤ = NP.+-cancelʳ-≤ g D _ (subst (D + g ≤_) (trans (cong₂′ ℓ≡ b≡) (ring₅ s g l e)) Dg)
    where
    cong₂′ : ∀ {a a′ c c′} → a ≡ a′ → c ≡ c′ → suc (s * a + c) ≡ suc (s * a′ + c′)
    cong₂′ refl refl = refl
    ring₅ : ∀ s g l e → suc (s * (g + l) + (s + (g + g) + e)) ≡ s * g + suc (s * l + s + g + e) + g
    ring₅ = solve-∀
  ring₂ : ∀ s g l e → suc (s * g + suc (s * l + s + g + e)) ≡ suc (s * g) + suc (s * l + s + g + e)
  ring₂ = solve-∀
  ring₃ : ∀ s g l e → suc l * suc (s + g + e) ≡ l * suc g + suc (s * l + s + g + e) + l * e
  ring₃ = solve-∀

------------------------------------------------------------------------
-- The final count.

count : ∀ n → n ≤ ℓ + s * b → suc n ≤ s * s + (g + g + Δ) * s
count n le = NP.≤-trans (s≤s le) (NP.≤-trans (NP.+-mono-≤ ℓ<s (NP.*-monoʳ-≤ s b-high))
  (NP.≤-reflexive (trans (ring₆ s g (pred Δ)) (cong (λ w → s * s + (g + g + w) * s) Δ≡))))
  where
  ring₆ : ∀ s g r → s + s * (s + (g + g) + r) ≡ s * s + (g + g + suc r) * s
  ring₆ = solve-∀
