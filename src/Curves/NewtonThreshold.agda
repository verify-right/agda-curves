{-# OPTIONS --safe --without-K #-}
-- Explicit thresholds for the Newton–Kronecker circle lemma (Lemma 1.5.1).
--
-- For rationals 0 ≤ b < ρ and any K, the inequality K·b^r < ρ^r holds for every
-- r = n + 1 with K·b ≤ (n+1)·(ρ − b).  The proof is Bernoulli's inequality
--   b^(n+1) + (n+1)(ρ − b) b^n ≤ ρ^(n+1),
-- the first two terms of the binomial expansion of (b + (ρ − b))^(n+1).
-- `threshold K b ρ` is an explicit n: the numerator bound of K·b/(ρ − b).
-- Nothing here uses logarithms or real numbers.
module Curves.NewtonThreshold where

open import Data.Nat.Base as N using (ℕ; zero; suc; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Integer.Base as Z using (+_; +[1+_]; -[1+_]; +≤+; -≤+)
import Data.Integer.Properties as ZP
open import Data.Rational.Base as QB using (ℚ; mkℚ; 0ℚ; 1ℚ; *≤*; 1/_)
  renaming (_+_ to _+ℚ_; _*_ to _*ℚ_; _≤_ to _≤ℚ_; _<_ to _<ℚ_; -_ to -ℚ_)
open import Data.Rational.Properties as QP using (≤-trans; ≤-refl; ≤-reflexive)
import Data.Rational.Unnormalised.Base as U
import Data.Rational.Unnormalised.Properties as UP
open import Data.Empty using (⊥-elim)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
import Ring.IntegerSolver QP.+-*-commutativeRing as Q
open QP.≤-Reasoning
open import Curves.NewtonSeries using (qpw; kℚ)

private
  mulˡ : ∀ {r p q} → 0ℚ ≤ℚ r → p ≤ℚ q → r *ℚ p ≤ℚ r *ℚ q
  mulˡ {r} 0≤r = QP.*-monoˡ-≤-nonNeg r {{QB.nonNegative 0≤r}}

  mulʳ : ∀ {r p q} → 0ℚ ≤ℚ r → p ≤ℚ q → p *ℚ r ≤ℚ q *ℚ r
  mulʳ {r} 0≤r = QP.*-monoʳ-≤-nonNeg r {{QB.nonNegative 0≤r}}

  mul-nonneg : ∀ {x y} → 0ℚ ≤ℚ x → 0ℚ ≤ℚ y → 0ℚ ≤ℚ x *ℚ y
  mul-nonneg {x} {y} 0≤x 0≤y = ≤-trans (≤-reflexive (sym (QP.*-zeroʳ x))) (mulˡ 0≤x 0≤y)

  grow : ∀ {x y} → 0ℚ ≤ℚ y → x ≤ℚ x +ℚ y
  grow {x} {y} 0≤y = ≤-trans (≤-reflexive (sym (QP.+-identityʳ x))) (QP.+-monoʳ-≤ x 0≤y)

  0≤1 : 0ℚ ≤ℚ 1ℚ
  0≤1 = QP.nonNegative⁻¹ 1ℚ

-- Powers ---------------------------------------------------------------------

qpw-nonneg : ∀ {B} → 0ℚ ≤ℚ B → ∀ k → 0ℚ ≤ℚ qpw B k
qpw-nonneg 0≤B zero = 0≤1
qpw-nonneg 0≤B (suc k) = mul-nonneg 0≤B (qpw-nonneg 0≤B k)

qpw-+ : ∀ B a b → qpw B (a N.+ b) ≡ qpw B a *ℚ qpw B b
qpw-+ B zero b = sym (QP.*-identityˡ (qpw B b))
qpw-+ B (suc a) b = trans (cong (B *ℚ_) (qpw-+ B a b)) (sym (QP.*-assoc B (qpw B a) (qpw B b)))

-- (B^a)^b = B^(a·b)
qpw-* : ∀ B a b → qpw (qpw B a) b ≡ qpw B (a N.* b)
qpw-* B a zero = cong (qpw B) (sym (NP.*-zeroʳ a))
qpw-* B a (suc b) = trans (cong (qpw B a *ℚ_) (qpw-* B a b))
  (trans (sym (qpw-+ B a (a N.* b))) (cong (qpw B) (sym (NP.*-suc a b))))

qpw-pos : ∀ {B} → 0ℚ <ℚ B → ∀ k → 0ℚ <ℚ qpw B k
qpw-pos 0<B zero = QP.positive⁻¹ 1ℚ
qpw-pos {B} 0<B (suc k) = QP.≤-<-trans (≤-reflexive (sym (QP.*-zeroʳ B)))
  (QP.*-monoʳ-<-pos B {{QB.positive 0<B}} (qpw-pos 0<B k))

qpw-mono : ∀ {b ρ} → 0ℚ ≤ℚ b → b ≤ℚ ρ → ∀ n → qpw b n ≤ℚ qpw ρ n
qpw-mono 0≤b b≤ρ zero = ≤-refl
qpw-mono {b} {ρ} 0≤b b≤ρ (suc n) = ≤-trans (mulˡ 0≤b (qpw-mono 0≤b b≤ρ n)) (mulʳ (qpw-nonneg (≤-trans 0≤b b≤ρ) n) b≤ρ)

qpw-mono-< : ∀ {b ρ} → 0ℚ ≤ℚ b → b <ℚ ρ → ∀ n → qpw b (suc n) <ℚ qpw ρ (suc n)
qpw-mono-< {b} {ρ} 0≤b b<ρ n = QP.≤-<-trans (mulˡ 0≤b (qpw-mono 0≤b (QP.<⇒≤ b<ρ) n))
  (QP.*-monoˡ-<-pos (qpw ρ n) {{QB.positive (qpw-pos (QP.≤-<-trans 0≤b b<ρ) n)}} b<ρ)

-- Natural numbers in ℚ --------------------------------------------------------

kℚ-suc : ∀ m → kℚ (suc m) ≡ 1ℚ +ℚ kℚ m
kℚ-suc m = QP.toℚᵘ-injective (UP.≃-trans (U.*≡* eq) (UP.≃-sym (QP.toℚᵘ-homo-+ 1ℚ (kℚ m))))
  where
  eq : + suc m Z.* + 1 ≡ (+ 1 Z.* + 1 Z.+ + m Z.* + 1) Z.* + 1
  eq = trans (ZP.*-identityʳ (+ suc m)) (trans (ZP.pos-+ 1 m)
    (sym (trans (ZP.*-identityʳ _) (cong (λ z → + 1 Z.+ z) (ZP.*-identityʳ (+ m))))))

kℚ-nonneg : ∀ m → 0ℚ ≤ℚ kℚ m
kℚ-nonneg m = *≤* (subst (+ 0 Z.≤_) (sym (ZP.*-identityʳ (+ m))) (+≤+ z≤n))

kℚ-mono : ∀ t m → kℚ m ≤ℚ kℚ (t N.+ m)
kℚ-mono zero m = ≤-refl
kℚ-mono (suc t) m = ≤-trans (kℚ-mono t m)
  (≤-trans (≤-trans (grow 0≤1) (≤-reflexive (QP.+-comm (kℚ (t N.+ m)) 1ℚ))) (≤-reflexive (sym (kℚ-suc (t N.+ m)))))

-- A natural upper bound of a rational: its numerator, or 0.
natBound : ℚ → ℕ
natBound (mkℚ (+ a) _ _) = a
natBound (mkℚ -[1+ _ ] _ _) = 0

natBound-≥ : ∀ x → x ≤ℚ kℚ (natBound x)
natBound-≥ (mkℚ (+ zero) d _) = *≤* (+≤+ z≤n)
natBound-≥ (mkℚ +[1+ a ] d _) = *≤* (+≤+ (s≤s (NP.≤-trans (NP.≤-reflexive (NP.*-identityʳ a))
  (NP.≤-trans (NP.m≤m*n a (suc d)) (NP.m≤n+m (a N.* suc d) d)))))
natBound-≥ (mkℚ -[1+ a ] d _) = *≤* -≤+

-- Bernoulli's inequality -------------------------------------------------------

bernoulli : ∀ {b ρ} → 0ℚ ≤ℚ b → b ≤ℚ ρ → ∀ n →
  qpw b (suc n) +ℚ kℚ (suc n) *ℚ (ρ +ℚ -ℚ b) *ℚ qpw b n ≤ℚ qpw ρ (suc n)
bernoulli {b} {ρ} 0≤b b≤ρ zero = ≤-reflexive
  (Q.solve 2 (λ b ρ → b Q.:* Q.con (+ 1) Q.:+ Q.con (+ 1) Q.:* (ρ Q.:+ Q.:- b) Q.:* Q.con (+ 1) Q.:= ρ Q.:* Q.con (+ 1)) refl b ρ)
bernoulli {b} {ρ} 0≤b b≤ρ (suc n) = begin
  b *ℚ (b *ℚ P) +ℚ kℚ (suc (suc n)) *ℚ δ *ℚ (b *ℚ P)
    ≡⟨ cong (λ t → b *ℚ (b *ℚ P) +ℚ t *ℚ δ *ℚ (b *ℚ P)) (kℚ-suc (suc n)) ⟩
  b *ℚ (b *ℚ P) +ℚ (1ℚ +ℚ k) *ℚ δ *ℚ (b *ℚ P)
    ≤⟨ grow (mul-nonneg (mul-nonneg (mul-nonneg (kℚ-nonneg (suc n)) 0≤δ) 0≤δ) (qpw-nonneg 0≤b n)) ⟩
  b *ℚ (b *ℚ P) +ℚ (1ℚ +ℚ k) *ℚ δ *ℚ (b *ℚ P) +ℚ k *ℚ δ *ℚ δ *ℚ P
    ≡⟨ Q.solve 4 (λ b ρ P k → b Q.:* (b Q.:* P) Q.:+ (Q.con (+ 1) Q.:+ k) Q.:* (ρ Q.:+ Q.:- b) Q.:* (b Q.:* P)
          Q.:+ k Q.:* (ρ Q.:+ Q.:- b) Q.:* (ρ Q.:+ Q.:- b) Q.:* P
        Q.:= ρ Q.:* (b Q.:* P Q.:+ k Q.:* (ρ Q.:+ Q.:- b) Q.:* P)) refl b ρ P k ⟩
  ρ *ℚ (b *ℚ P +ℚ k *ℚ δ *ℚ P)
    ≤⟨ mulˡ (≤-trans 0≤b b≤ρ) (bernoulli 0≤b b≤ρ n) ⟩
  ρ *ℚ qpw ρ (suc n) ∎
  where
  P = qpw b n
  k = kℚ (suc n)
  δ = ρ +ℚ -ℚ b
  0≤δ : 0ℚ ≤ℚ δ
  0≤δ = ≤-trans (≤-reflexive (sym (QP.+-inverseʳ b))) (QP.+-monoˡ-≤ (-ℚ b) b≤ρ)

-- The threshold inequality ---------------------------------------------------

-- If K·b ≤ (n+1)(ρ − b) then K·b^(n+1) < ρ^(n+1).
power-gap : ∀ {K b ρ} → 0ℚ ≤ℚ b → b <ℚ ρ → ∀ n →
  K *ℚ b ≤ℚ kℚ (suc n) *ℚ (ρ +ℚ -ℚ b) → K *ℚ qpw b (suc n) <ℚ qpw ρ (suc n)
power-gap {K} {b} {ρ} 0≤b b<ρ n Kb≤ with QP.<-cmp 0ℚ (qpw b (suc n))
... | tri< 0<bⁿ _ _ = begin-strict
  K *ℚ qpw b (suc n)
    ≡⟨ sym (QP.+-identityʳ _) ⟩
  K *ℚ qpw b (suc n) +ℚ 0ℚ
    <⟨ QP.+-monoʳ-< (K *ℚ qpw b (suc n)) 0<bⁿ ⟩
  K *ℚ qpw b (suc n) +ℚ qpw b (suc n)
    ≡⟨ trans (QP.+-comm (K *ℚ qpw b (suc n)) (qpw b (suc n))) (cong (qpw b (suc n) +ℚ_) (sym (QP.*-assoc K b (qpw b n)))) ⟩
  qpw b (suc n) +ℚ K *ℚ b *ℚ qpw b n
    ≤⟨ QP.+-monoʳ-≤ (qpw b (suc n)) (mulʳ (qpw-nonneg 0≤b n) Kb≤) ⟩
  qpw b (suc n) +ℚ kℚ (suc n) *ℚ (ρ +ℚ -ℚ b) *ℚ qpw b n
    ≤⟨ bernoulli 0≤b (QP.<⇒≤ b<ρ) n ⟩
  qpw ρ (suc n) ∎
... | tri≈ _ 0≡bⁿ _ = begin-strict
  K *ℚ qpw b (suc n) ≡⟨ trans (cong (K *ℚ_) (sym 0≡bⁿ)) (QP.*-zeroʳ K) ⟩
  0ℚ <⟨ qpw-pos (QP.≤-<-trans 0≤b b<ρ) (suc n) ⟩
  qpw ρ (suc n) ∎
... | tri> _ _ bⁿ<0 = ⊥-elim (QP.<-irrefl refl (QP.<-≤-trans bⁿ<0 (qpw-nonneg 0≤b (suc n))))

-- An explicit n: the numerator bound of K·b/δ.
threshold : (K b δ : ℚ) → 0ℚ <ℚ δ → ℕ
threshold K b δ 0<δ = natBound ((K *ℚ b *ℚ (1/ δ) {{QP.pos⇒nonZero δ {{QB.positive 0<δ}}}}))

threshold-ok : ∀ K b δ (0<δ : 0ℚ <ℚ δ) t → K *ℚ b ≤ℚ kℚ (suc (t N.+ threshold K b δ 0<δ)) *ℚ δ
threshold-ok K b δ 0<δ t = begin
  K *ℚ b ≡⟨ sym (trans (QP.*-assoc (K *ℚ b) iδ δ) (trans (cong (K *ℚ b *ℚ_) (QP.*-inverseˡ δ {{nz}})) (QP.*-identityʳ (K *ℚ b)))) ⟩
  K *ℚ b *ℚ iδ *ℚ δ ≤⟨ mulʳ (QP.<⇒≤ 0<δ) (≤-trans (natBound-≥ (K *ℚ b *ℚ iδ))
    (kℚ-mono (suc t) N0)) ⟩
  kℚ (suc (t N.+ N0)) *ℚ δ ∎
  where
  nz = QP.pos⇒nonZero δ {{QB.positive 0<δ}}
  iδ = (1/ δ) {{nz}}
  N0 = threshold K b δ 0<δ
