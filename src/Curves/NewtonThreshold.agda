{-# OPTIONS --safe --without-K #-}
-- Explicit thresholds for the Newton–Kronecker circle lemma (Lemma 1.5.1).
--
-- For rationals 0 ≤ b < ρ and any K, the inequality K·b^r < ρ^r holds for every
-- r = n + 1 with K·b ≤ (n+1)·(ρ − b).  The proof is Bernoulli's inequality
--   b^(n+1) + (n+1)(ρ − b) b^n ≤ ρ^(n+1),
-- the first two terms of the binomial expansion of (b + (ρ − b))^(n+1).
-- The inequalities are those of Curves.NewtonOrderedThreshold at ℚ.
-- `threshold K b ρ` is an explicit n: the numerator bound of K·b/(ρ − b).
-- Nothing here uses logarithms or real numbers.
module Curves.NewtonThreshold where

open import Data.Nat.Base as N using (ℕ; zero; suc; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (+_; +[1+_]; -[1+_]; +≤+; -≤+)
open import Data.Rational.Base as QB using (ℚ; mkℚ; 0ℚ; 1ℚ; *≤*; 1/_)
  renaming (_+_ to _+ℚ_; _*_ to _*ℚ_; _≤_ to _≤ℚ_; _<_ to _<ℚ_; -_ to -ℚ_)
open import Data.Rational.Properties as QP using (≤-refl)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; subst; subst₂)
open import Curves.NewtonSeries using (qpw; kℚ; kℚ≡nat)
open import Curves.NewtonOrderedRat using (ℚ-ordered; <⇒strict; strict⇒<)
import Curves.NewtonOrderedThreshold ℚ-ordered as G

open import Curves.NewtonSeries public using (kℚ-suc)
open import Curves.NewtonOrderedSeries ℚ-ordered public using (qpw-+; qpw-*)
open import Curves.NewtonOrderedSeries ℚ-ordered using (nat-nonneg)
open G public using (qpw-nonneg; qpw-mono)

-- Powers ---------------------------------------------------------------------

qpw-pos : ∀ {B} → 0ℚ <ℚ B → ∀ k → 0ℚ <ℚ qpw B k
qpw-pos 0<B k = strict⇒< (qpw-nonneg (QP.<⇒≤ 0<B) k ,
  λ e → G.qpw-nonzero (λ B≡0 → QP.<⇒≢ 0<B (sym B≡0)) k (sym e))

qpw-mono-< : ∀ {b ρ} → 0ℚ ≤ℚ b → b <ℚ ρ → ∀ n → qpw b (suc n) <ℚ qpw ρ (suc n)
qpw-mono-< 0≤b b<ρ n = strict⇒< (qpw-mono 0≤b (QP.<⇒≤ b<ρ) (suc n) ,
  G.qpw-strict 0≤b (QP.<⇒≤ b<ρ) (QP.<⇒≢ b<ρ) n)

-- Natural numbers in ℚ --------------------------------------------------------

kℚ-nonneg : ∀ m → 0ℚ ≤ℚ kℚ m
kℚ-nonneg m = subst (0ℚ ≤ℚ_) (sym (kℚ≡nat m)) (nat-nonneg m)

kℚ-mono : ∀ t m → kℚ m ≤ℚ kℚ (t N.+ m)
kℚ-mono t m = subst₂ _≤ℚ_ (sym (kℚ≡nat m)) (sym (kℚ≡nat (t N.+ m))) (G.nat-mono t m)

-- A natural upper bound of a rational: its numerator, or 0.
natBound : ℚ → ℕ
natBound (mkℚ (+ a) _ _) = a
natBound (mkℚ -[1+ _ ] _ _) = 0

natBound-≥ : ∀ x → x ≤ℚ kℚ (natBound x)
natBound-≥ (mkℚ (+ zero) d _) = *≤* (+≤+ z≤n)
natBound-≥ (mkℚ +[1+ a ] d _) = *≤* (+≤+ (s≤s (NP.≤-trans (NP.≤-reflexive (NP.*-identityʳ a))
  (NP.≤-trans (NP.m≤m*n a (suc d)) (NP.m≤n+m (a N.* suc d) d)))))
natBound-≥ (mkℚ -[1+ a ] d _) = *≤* -≤+

ℚ-archimedean : G.Archimedean
ℚ-archimedean x = natBound x , subst (x ≤ℚ_) (kℚ≡nat (natBound x)) (natBound-≥ x)

-- Bernoulli's inequality and the threshold inequality -------------------------

bernoulli : ∀ {b ρ} → 0ℚ ≤ℚ b → b ≤ℚ ρ → ∀ n →
  qpw b (suc n) +ℚ kℚ (suc n) *ℚ (ρ +ℚ -ℚ b) *ℚ qpw b n ≤ℚ qpw ρ (suc n)
bernoulli {b} {ρ} 0≤b b≤ρ n = subst (λ k → qpw b (suc n) +ℚ k *ℚ (ρ +ℚ -ℚ b) *ℚ qpw b n ≤ℚ qpw ρ (suc n))
  (sym (kℚ≡nat (suc n))) (G.bernoulli 0≤b b≤ρ n)

-- If K·b ≤ (n+1)(ρ − b) then K·b^(n+1) < ρ^(n+1).
power-gap : ∀ {K b ρ} → 0ℚ ≤ℚ b → b <ℚ ρ → ∀ n →
  K *ℚ b ≤ℚ kℚ (suc n) *ℚ (ρ +ℚ -ℚ b) → K *ℚ qpw b (suc n) <ℚ qpw ρ (suc n)
power-gap {K} {b} {ρ} 0≤b b<ρ n Kb≤ = strict⇒< (G.power-gap {K} 0≤b (QP.<⇒≤ b<ρ) (QP.<⇒≢ b<ρ) n
  (subst (λ k → K *ℚ b ≤ℚ k *ℚ (ρ +ℚ -ℚ b)) (kℚ≡nat (suc n)) Kb≤))

-- An explicit n: the numerator bound of K·b/δ.
threshold : (K b δ : ℚ) → 0ℚ <ℚ δ → ℕ
threshold K b δ 0<δ = natBound ((K *ℚ b *ℚ (1/ δ) {{QP.pos⇒nonZero δ {{QB.positive 0<δ}}}}))

threshold-ok : ∀ K b δ (0<δ : 0ℚ <ℚ δ) t → K *ℚ b ≤ℚ kℚ (suc (t N.+ threshold K b δ 0<δ)) *ℚ δ
threshold-ok K b δ 0<δ t = subst (λ k → K *ℚ b ≤ℚ k *ℚ δ) (sym (kℚ≡nat (suc (t N.+ threshold K b δ 0<δ))))
  (G.threshold-ok ℚ-archimedean K b δ (QP.<⇒≤ 0<δ) (λ δ≡0 → QP.<⇒≢ 0<δ (sym δ≡0)) t)
