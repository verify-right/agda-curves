{-# OPTIONS --safe --without-K #-}
-- Explicit thresholds for the Newton–Kronecker circle lemma (Lemma 1.5.1) over an
-- ordered field F (Curves.NewtonOrderedField).  Generic form of Curves.NewtonThreshold.
--
-- For 0 ≤ b < ρ and any K, the inequality K·b^(n+1) < ρ^(n+1) holds whenever
-- K·b ≤ (n+1)(ρ − b).  The proof is Bernoulli's inequality
--   b^(n+1) + (n+1)(ρ − b) b^n ≤ ρ^(n+1).
-- The strict inequality needs no trichotomy: equality would force b^(n+1) = 0,
-- hence K·b^(n+1) = 0 and ρ^(n+1) = 0, which contradicts ρ ≠ 0.
--
-- The threshold n is an explicit natural number, given by an Archimedean bound
-- of K·b/δ.  Archimedean order is a hypothesis of the threshold, not of the
-- inequality power-gap.
open import Curves.NewtonOrderedField
module Curves.NewtonOrderedThreshold (F : OrderedField) where

open OrderedField F
open Lemmas F
import Data.Nat.Base as N
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ; proj₁; proj₂; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Ring.IntegerSolver commutativeRing using (solve; con; _:=_; _:+_; _:*_; :-_)
open import Curves.NewtonIdentities commutativeRing using (nat)
open import Curves.NewtonOrderedSeries F using (qpw; nat-nonneg; nat≢0)
open import Data.Integer.Base using (+_)

-- Every element lies below a natural number.
Archimedean : Set
Archimedean = ∀ x → Σ ℕ (λ n → x ≤ nat n)

-- Natural numbers ------------------------------------------------------------

nat-mono : ∀ t m → nat m ≤ nat (t N.+ m)
nat-mono zero m = ≤-refl
nat-mono (suc t) m = ≤-trans (nat-mono t m)
  (≤-trans (≤-reflexive (sym (+-identityˡ (nat (t N.+ m)))))
    (+-mono-≤ 0≤1 ≤-refl))

-- Powers ---------------------------------------------------------------------

qpw-nonneg : ∀ {B} → 0# ≤ B → ∀ k → 0# ≤ qpw B k
qpw-nonneg 0≤B zero = 0≤1
qpw-nonneg 0≤B (suc k) = mul⁺ 0≤B (qpw-nonneg 0≤B k)

-- ρ ≠ 0 gives ρ^k ≠ 0, using ρ^k · (ρ⁻¹)^k = 1.
qpw-inv : ∀ {ρ} (ρ≢0 : ρ ≢ 0#) k → qpw ρ k * qpw (inv ρ ρ≢0) k ≡ 1#
qpw-inv ρ≢0 zero = *-identityˡ 1#
qpw-inv {ρ} ρ≢0 (suc k) = trans (solve 4 (λ r s P Q → (r :* P) :* (s :* Q) := (r :* s) :* (P :* Q))
    refl ρ (inv ρ ρ≢0) (qpw ρ k) (qpw (inv ρ ρ≢0) k))
  (trans (cong (_* (qpw ρ k * qpw (inv ρ ρ≢0) k)) (inv-spec ρ ρ≢0))
    (trans (*-identityˡ _) (qpw-inv ρ≢0 k)))

qpw-nonzero : ∀ {ρ} → ρ ≢ 0# → ∀ k → qpw ρ k ≢ 0#
qpw-nonzero {ρ} ρ≢0 k e = 1≢0 (trans (sym (qpw-inv ρ≢0 k))
  (trans (cong (_* qpw (inv ρ ρ≢0) k) e) (zeroˡ _)))

-- Bernoulli's inequality -----------------------------------------------------

bernoulli : ∀ {b ρ} → 0# ≤ b → b ≤ ρ → ∀ n →
  qpw b (suc n) + nat (suc n) * (ρ + - b) * qpw b n ≤ qpw ρ (suc n)
bernoulli {b} {ρ} 0≤b b≤ρ zero = ≤-reflexive (solve 2
  (λ b ρ → b :* con (+ 1) :+ (con (+ 1) :+ con (+ 0)) :* (ρ :+ :- b) :* con (+ 1) := ρ :* con (+ 1))
  refl b ρ)
bernoulli {b} {ρ} 0≤b b≤ρ (suc n) = ≤-trans (≤-reflexive (sym (+-identityʳ _)))
  (≤-trans (+-mono-≤ ≤-refl (nonneg-term))
    (≤-trans (≤-reflexive (solve 4 (λ b ρ P k →
        b :* (b :* P) :+ (con (+ 1) :+ k) :* (ρ :+ :- b) :* (b :* P) :+ k :* (ρ :+ :- b) :* (ρ :+ :- b) :* P
          := ρ :* (b :* P :+ k :* (ρ :+ :- b) :* P))
        refl b ρ (qpw b n) (nat (suc n))))
      (≤-trans (mulˡ (≤-trans 0≤b b≤ρ) (bernoulli 0≤b b≤ρ n))
        (≤-reflexive refl))))
  where
  nonneg-term = mul⁺ (mul⁺ (mul⁺ (nat-nonneg (suc n)) (sub-nonneg b≤ρ)) (sub-nonneg b≤ρ)) (qpw-nonneg 0≤b n)

-- The strict threshold inequality --------------------------------------------

-- If K·b ≤ (n+1)(ρ − b) then K·b^(n+1) < ρ^(n+1).
power-gap : ∀ {K b ρ} → 0# ≤ b → b ≤ ρ → b ≢ ρ → ∀ n →
  K * b ≤ nat (suc n) * (ρ + - b) → K * qpw b (suc n) < qpw ρ (suc n)
power-gap {K} {b} {ρ} 0≤b b≤ρ b≢ρ n Kb≤ = X≤R , X≢R
  where
  P = qpw b n
  Y = qpw b (suc n)
  X = K * Y
  R = qpw ρ (suc n)
  0≤P : 0# ≤ P
  0≤P = qpw-nonneg 0≤b n
  0≤Y : 0# ≤ Y
  0≤Y = mul⁺ 0≤b 0≤P
  XY≤R : X + Y ≤ R
  XY≤R = ≤-trans (+-mono-≤ (≤-trans (≤-reflexive (solve 3 (λ K b P → K :* (b :* P) := (K :* b) :* P) refl K b P))
                              (mulʳ 0≤P Kb≤)) ≤-refl)
    (≤-trans (≤-reflexive (+-comm (nat (suc n) * (ρ + - b) * P) Y)) (bernoulli 0≤b b≤ρ n))
  X≤R : X ≤ R
  X≤R = ≤-trans (≤-reflexive (sym (+-identityʳ X))) (≤-trans (+-mono-≤ ≤-refl 0≤Y) XY≤R)
  ρ≢0 : ρ ≢ 0#
  ρ≢0 ρ0 = b≢ρ (trans (≤-antisym (≤-trans b≤ρ (≤-reflexive ρ0)) 0≤b) (sym ρ0))
  -- X = R would force Y ≤ 0, so Y = 0, X = 0 and R = 0.
  X≢R : X ≢ R
  X≢R e = qpw-nonzero ρ≢0 (suc n) (trans (sym e) (trans (cong (K *_) Y0) (zeroʳ K)))
    where
    h : R + Y ≤ R
    h = ≤-trans (≤-reflexive (sym (cong (_+ Y) e))) XY≤R
    Y≤0 : Y ≤ 0#
    Y≤0 = ≤-trans (≤-reflexive (sym (solve 2 (λ r y → (r :+ y) :+ (:- r) := y) refl R Y)))
      (≤-trans (+-mono-≤ h ≤-refl) (≤-reflexive (-‿inverseʳ R)))
    Y0 : Y ≡ 0#
    Y0 = ≤-antisym Y≤0 0≤Y

-- The explicit threshold -------------------------------------------------------

scale-inv : ∀ x δ (δ≢0 : δ ≢ 0#) → (x * inv δ δ≢0) * δ ≡ x
scale-inv x δ δ≢0 = trans (solve 3 (λ x i d → (x :* i) :* d := x :* (d :* i)) refl x (inv δ δ≢0) δ)
  (trans (cong (x *_) (inv-spec δ δ≢0)) (*-identityʳ x))

-- A natural number n with K·b/δ ≤ n, taken from the Archimedean bound.
threshold : Archimedean → (K b δ : Carrier) → δ ≢ 0# → ℕ
threshold arch K b δ δ≢0 = proj₁ (arch (K * b * inv δ δ≢0))

-- K·b ≤ (t + n + 1)·δ for every t, with n the threshold.
threshold-ok : (arch : Archimedean) → ∀ K b δ → 0# ≤ δ → (δ≢0 : δ ≢ 0#) → ∀ t →
  K * b ≤ nat (suc (t N.+ threshold arch K b δ δ≢0)) * δ
threshold-ok arch K b δ 0≤δ δ≢0 t = ≤-trans (≤-reflexive (sym (scale-inv (K * b) δ δ≢0)))
  (≤-trans (mulʳ 0≤δ (proj₂ (arch (K * b * inv δ δ≢0))))
    (mulʳ 0≤δ (nat-mono (suc t) (threshold arch K b δ δ≢0))))

-- Strict monotonicity of powers ------------------------------------------------

diff-pos : ∀ {x y} → x < y → 0# < y + - x
diff-pos {x} {y} (x≤y , x≢y) = sub-nonneg x≤y , λ e → x≢y (sym (trans (sym (solve 2 (λ y x → (y :+ :- x) :+ x := y) refl y x))
  (trans (cong (_+ x) (sym e)) (+-identityˡ x))))

qpw-mono : ∀ {b ρ} → 0# ≤ b → b ≤ ρ → ∀ n → qpw b n ≤ qpw ρ n
qpw-mono 0≤b b≤ρ zero = ≤-refl
qpw-mono {b} {ρ} 0≤b b≤ρ (suc n) = ≤-trans (mulˡ 0≤b (qpw-mono 0≤b b≤ρ n))
  (mulʳ (qpw-nonneg (≤-trans 0≤b b≤ρ) n) b≤ρ)

-- b < ρ gives b^(n+1) ≠ ρ^(n+1).  Write ρ^(n+1) = b^(n+1) + (ρ − b)ρ^n + b(ρ^n − b^n).
-- Equality forces (ρ − b)ρ^n = 0 with ρ − b ≠ 0 and ρ^n ≠ 0.
qpw-strict : ∀ {b ρ} → 0# ≤ b → b ≤ ρ → b ≢ ρ → ∀ n → qpw b (suc n) ≢ qpw ρ (suc n)
qpw-strict {b} {ρ} 0≤b b≤ρ b≢ρ n e = qpw-nonzero ρ≢0 n Pρ≡0
  where
  Pb = qpw b n
  Pρ = qpw ρ n
  ρ≢0 : ρ ≢ 0#
  ρ≢0 ρ0 = b≢ρ (trans (≤-antisym (≤-trans b≤ρ (≤-reflexive ρ0)) 0≤b) (sym ρ0))
  δ≢0 : ρ + - b ≢ 0#
  δ≢0 δ0 = b≢ρ (trans (sym (+-identityˡ b))
    (trans (sym (cong (_+ b) δ0)) (solve 2 (λ ρ b → (ρ :+ :- b) :+ b := ρ) refl ρ b)))
  Z = (ρ + - b) * Pρ
  W = b * (Pρ + - Pb)
  ident : ρ * Pρ ≡ b * Pb + (Z + W)
  ident = solve 4 (λ ρ b Pr Pb → ρ :* Pr := b :* Pb :+ ((ρ :+ :- b) :* Pr :+ b :* (Pr :+ :- Pb)))
    refl ρ b Pρ Pb
  W≥0 : 0# ≤ W
  W≥0 = mul⁺ 0≤b (sub-nonneg (qpw-mono 0≤b b≤ρ n))
  Z≥0 : 0# ≤ Z
  Z≥0 = mul⁺ (sub-nonneg b≤ρ) (qpw-nonneg (≤-trans 0≤b b≤ρ) n)
  ZW≡0 : Z + W ≡ 0#
  ZW≡0 = +-cancelˡ-zero (b * Pb) (Z + W) (trans (sym ident) (sym e))
  Z≡0 : Z ≡ 0#
  Z≡0 = ≤-antisym (≤-trans (≤-reflexive (sym (+-identityʳ Z)))
    (≤-trans (+-mono-≤ ≤-refl W≥0) (≤-reflexive ZW≡0))) Z≥0
  Pρ≡0 : Pρ ≡ 0#
  Pρ≡0 = mul-zero-factor Pρ δ≢0 Z≡0
