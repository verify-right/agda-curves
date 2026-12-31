{-# OPTIONS --safe --without-K #-}
-- Integer parameters of the two-map Bombieri–Stepanov construction (`Curves.TwoMapBound`).
--
-- For genus g and s > (g+1)², put  ℓ = ⌊gs/(g+1)⌋ + g + 1  and  b = s + 2g.  Writing dim k = k + 1 − g:
--
--   `ℓ<s`      ℓ < s;
--   `surplus`  dim(sℓ+b) < dim ℓ · dim b          (the first map has a nonzero kernel);
--   `count`    s·n ≤ s·ℓ + s²·b  ⇒  n + 1 ≤ s² + (2g+1)·s.
--
-- Source: E. Bombieri, "Counting points on curves over finite fields (d'après S. A. Stepanov)", Séminaire
-- Bourbaki 1972/73, Exp. 430, https://www.numdam.org/item/SB_1972-1973__15__234_0/ .
open import Data.Nat.Base using (ℕ; _<_; suc; _+_; _*_)

module Curves.TwoMapParameters (g s : ℕ) (large : suc g * suc g < s) where

open import Data.Nat.Base using (zero; _∸_; _≤_; s≤s; z≤n; NonZero; >-nonZero)
open import Data.Nat.DivMod using (_/_; _%_; m≡m%n+[m/n]*n; m%n<n; m*n/n≡m; /-monoˡ-≤)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_; con)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)

t ℓ b : ℕ
t = g * s / suc g
ℓ = t + suc g
b = s + (g + g)

s>0 : 0 < s
s>0 = NP.≤-<-trans z≤n large

private
  r : ℕ
  r = g * s % suc g

  euclid : g * s ≡ r + t * suc g
  euclid = m≡m%n+[m/n]*n (g * s) (suc g)

  r≤g : r ≤ g
  r≤g = NP.≤-pred (m%n<n (g * s) (suc g))

ℓ<s : ℓ < s
ℓ<s = NP.*-cancelʳ-< (suc g) ℓ s (NP.+-cancelˡ-< (g * s) _ _ lt)
  where
  -- (g s) + ℓ(g+1) ≤ g s + g s + (g+1)² < g s + s(g+1).
  step : ℓ * suc g ≤ g * s + suc g * suc g
  step = NP.≤-trans (NP.≤-reflexive (NP.*-distribʳ-+ (suc g) t (suc g)))
    (NP.+-monoˡ-≤ (suc g * suc g) (subst (t * suc g ≤_) (sym euclid) (NP.m≤n+m (t * suc g) r)))

  lt : g * s + ℓ * suc g < g * s + s * suc g
  lt = NP.+-monoʳ-< (g * s) (NP.≤-<-trans step
         (NP.<-≤-trans (NP.+-monoʳ-< (g * s) large)
           (NP.≤-reflexive (solve 2 (λ g s → g :* s :+ s := s :* (con 1 :+ g)) refl g s))))

-- (g+1) ℓ > g s + g (g+1).
ℓ-big : g * s + g * suc g < suc g * ℓ
ℓ-big = NP.≤-trans (s≤s (NP.+-monoˡ-≤ (g * suc g) (subst (_≤ g + t * suc g) (sym euclid) (NP.+-monoˡ-≤ (t * suc g) r≤g))))
  (NP.≤-reflexive (solve 2 (λ g t → con 1 :+ ((g :+ t :* (con 1 :+ g)) :+ g :* (con 1 :+ g)) := (con 1 :+ g) :* (t :+ (con 1 :+ g))) refl g t))

private
  g≤t : g ≤ t
  g≤t = subst (_≤ t) (m*n/n≡m g (suc g))
    (/-monoˡ-≤ (suc g) (NP.*-monoʳ-≤ g (NP.<⇒≤ (NP.≤-<-trans (NP.m≤m*n (suc g) (suc g)) large))))

2g≤ℓ : g + g ≤ ℓ
2g≤ℓ = NP.+-mono-≤ g≤t (NP.n≤1+n g)

g≤ℓ : g ≤ ℓ
g≤ℓ = NP.≤-trans (NP.m≤m+n g g) 2g≤ℓ

g≤b : g ≤ b
g≤b = NP.≤-trans (NP.m≤m+n g g) (NP.m≤n+m (g + g) s)

2g≤b : g + g ≤ suc b
2g≤b = NP.m≤n⇒m≤1+n (NP.m≤n+m (g + g) s)

2g≤top : g + g ≤ suc (s * ℓ + b)
2g≤top = NP.≤-trans 2g≤b (s≤s (NP.m≤n+m b (s * ℓ)))

-- With x = ℓ − g:  (x+1)(s+g+1) exceeds s ℓ + s + g + 1 by (g+1) ℓ − g s − g (g+1) > 0.
surplus : suc (s * ℓ + b) ∸ g < (suc ℓ ∸ g) * (suc b ∸ g)
surplus = subst₂ _<_ (sym top) (sym (cong₂′ dℓ db)) main
  where
  x = ℓ ∸ g
  ℓ≡ : g + x ≡ ℓ
  ℓ≡ = NP.m+[n∸m]≡n g≤ℓ
  dℓ : suc ℓ ∸ g ≡ suc x
  dℓ = NP.+-∸-assoc 1 g≤ℓ
  db : suc b ∸ g ≡ suc (s + g)
  db = trans (cong (_∸ g) (solve 2 (λ g s → con 1 :+ (s :+ (g :+ g)) := (con 1 :+ (s :+ g)) :+ g) refl g s))
             (NP.m+n∸n≡m (suc (s + g)) g)
  top : suc (s * ℓ + b) ∸ g ≡ suc (s * ℓ + (s + g))
  top = trans (cong (_∸ g) (solve 3 (λ a g s → con 1 :+ (a :+ (s :+ (g :+ g))) := (con 1 :+ (a :+ (s :+ g))) :+ g) refl (s * ℓ) g s))
              (NP.m+n∸n≡m (suc (s * ℓ + (s + g))) g)
  cong₂′ : ∀ {a a′ c c′} → a ≡ a′ → c ≡ c′ → a * c ≡ a′ * c′
  cong₂′ refl refl = refl
  big : g * s + g * suc g < suc g * (g + x)
  big = subst (λ z → g * s + g * suc g < suc g * z) (sym ℓ≡) ℓ-big
  big′ : g * s < suc g * x
  big′ = NP.+-cancelʳ-< (g * suc g) (g * s) (suc g * x)
    (NP.<-≤-trans big (NP.≤-reflexive (solve 2 (λ g x → (con 1 :+ g) :* (g :+ x) := (con 1 :+ g) :* x :+ g :* (con 1 :+ g)) refl g x)))
  main : suc (s * ℓ + (s + g)) < suc x * suc (s + g)
  main = subst (λ z → suc (s * z + (s + g)) < suc x * suc (s + g)) ℓ≡
    (NP.<-≤-trans (s≤s (s≤s (NP.≤-reflexive (solve 3 (λ g s x → s :* (g :+ x) :+ (s :+ g) := g :* s :+ (s :* x :+ (s :+ g))) refl g s x))))
      (NP.≤-trans (s≤s (NP.+-monoˡ-≤ (s * x + (s + g)) big′))
        (NP.≤-reflexive (solve 3 (λ g s x → con 1 :+ ((con 1 :+ g) :* x :+ (s :* x :+ (s :+ g))) := (con 1 :+ x) :* (con 1 :+ (s :+ g))) refl g s x))))

count : ∀ n → s * n ≤ s * ℓ + (s * s) * b → suc n ≤ s * s + suc (g + g) * s
count n h = NP.≤-trans (s≤s n≤) (NP.≤-trans (NP.+-monoˡ-≤ (s * b) ℓ<s)
  (NP.≤-reflexive (solve 2 (λ g s → s :+ s :* (s :+ (g :+ g)) := s :* s :+ (con 1 :+ (g :+ g)) :* s) refl g s)))
  where
  instance
    s≢0 : NonZero s
    s≢0 = >-nonZero s>0
  n≤ : n ≤ ℓ + s * b
  n≤ = NP.*-cancelˡ-≤ s (subst (s * n ≤_)
    (trans (cong (s * ℓ +_) (NP.*-assoc s s b)) (sym (NP.*-distribˡ-+ s ℓ (s * b)))) h)
