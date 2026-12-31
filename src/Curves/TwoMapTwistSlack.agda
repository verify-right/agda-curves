{-# OPTIONS --safe --without-K #-}
-- A two-sided estimate from upper bounds on all twists, by counting.
--
-- Data. n > 0 twists with counts N c ≤ q + E, total Σ N c = n·q, and a map pm (the m-th power on F^×) whose
-- fibres have at most m′+1 = m elements, with N (pm a) = N one for every a.
--
-- Result (`two-sided`).  N one ≤ q + E  and  q ≤ N one + (m − 1)·E.
--
-- Proof. The slacks D c = q + E − N c are non-negative with Σ D = n·E. Then
-- n·D one = Σ_a D (pm a) ≤ m·Σ_c D c = m·n·E; cancel n. No assumption that m divides n is made.
--
-- Source: E. Bombieri, Séminaire Bourbaki 1972/73, Exp. 430, §2 (lower bound from upper bounds for twists),
-- https://www.numdam.org/item/SB_1972-1973__15__234_0/ .
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; z≤n; NonZero)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

module Curves.TwoMapTwistSlack where

open import Data.Fin.Properties using (_≟_; suc-injective)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_×_; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using (sum; ∑-comm; ∑-distrib-+; sum-cong-≗)
open import Algebra.Properties.Semiring.Sum NP.+-*-semiring using (*-distribˡ-sum; *-distribʳ-sum)

δ : ∀ {n} → Fin n → Fin n → ℕ
δ i j with i ≟ j
... | yes _ = 1
... | no _ = 0

sum-const : ∀ n k → sum {n} (λ _ → k) ≡ n * k
sum-const zero k = refl
sum-const (suc n) k = cong (k +_) (sum-const n k)

sum-mono : ∀ {n} (f g : Fin n → ℕ) → (∀ i → f i ≤ g i) → sum f ≤ sum g
sum-mono {zero} f g h = z≤n
sum-mono {suc n} f g h = NP.+-mono-≤ (h zero) (sum-mono (λ i → f (suc i)) (λ i → g (suc i)) (λ i → h (suc i)))

sum-zero : ∀ {n} (f : Fin n → ℕ) → (∀ i → f i ≡ 0) → sum f ≡ 0
sum-zero {zero} f h = refl
sum-zero {suc n} f h = cong₂ _+_ (h zero) (sum-zero (λ i → f (suc i)) (λ i → h (suc i)))

sum-single : ∀ {n} (f : Fin n → ℕ) j → (∀ i → i ≢ j → f i ≡ 0) → sum f ≡ f j
sum-single {suc n} f zero h = trans (cong (f zero +_) (sum-zero (λ i → f (suc i)) (λ i → h (suc i) (λ ())))) (NP.+-identityʳ _)
sum-single {suc n} f (suc j) h = cong₂ _+_ (h zero (λ ()))
  (sum-single (λ i → f (suc i)) j (λ i ne → h (suc i) (λ q → ne (suc-injective q))))

sum-δ : ∀ {n} (i : Fin n) (D : Fin n → ℕ) → sum (λ c → δ i c * D c) ≡ D i
sum-δ i D = trans (sum-single (λ c → δ i c * D c) i other) same
  where
  other : ∀ c → c ≢ i → δ i c * D c ≡ 0
  other c ne with i ≟ c
  ... | yes q = ⊥-elim (ne (sym q))
  ... | no _ = refl
  same : δ i i * D i ≡ D i
  same with i ≟ i
  ... | yes _ = NP.+-identityʳ _
  ... | no ne = ⊥-elim (ne refl)

two-sided : ∀ {n} m′ q E (one : Fin n) (pm : Fin n → Fin n) (N : Fin n → ℕ) →
  (∀ c → N c ≤ q + E) → sum N ≡ n * q → (∀ a → N (pm a) ≡ N one) →
  (∀ c → sum (λ a → δ (pm a) c) ≤ suc m′) →
  N one ≤ q + E × q ≤ N one + m′ * E
two-sided {suc n′} m′ q E one pm N bounded total orbit fibre = bounded one , lower
  where
  n = suc n′
  D : Fin n → ℕ
  D c = (q + E) ∸ N c
  N+D : ∀ c → N c + D c ≡ q + E
  N+D c = NP.m+[n∸m]≡n (bounded c)
  ΣD : sum D ≡ n * E
  ΣD = NP.+-cancelˡ-≡ (n * q) _ _ (trans (cong (_+ sum D) (sym total))
    (trans (sym (∑-distrib-+ N D)) (trans (sum-cong-≗ N+D) (trans (sum-const n (q + E)) (NP.*-distribˡ-+ n q E)))))
  orbit-sum : sum (λ a → D (pm a)) ≡ n * D one
  orbit-sum = trans (sum-cong-≗ (λ a → cong ((q + E) ∸_) (orbit a))) (sum-const n (D one))
  fibres : sum (λ a → D (pm a)) ≡ sum (λ c → sum (λ a → δ (pm a) c) * D c)
  fibres = trans (sum-cong-≗ (λ a → sym (sum-δ (pm a) D)))
    (trans (∑-comm (λ a c → δ (pm a) c * D c)) (sum-cong-≗ (λ c → sym (*-distribʳ-sum (D c) (λ a → δ (pm a) c)))))
  slack : D one ≤ suc m′ * E
  slack = NP.*-cancelˡ-≤ n (subst (_≤ n * (suc m′ * E)) (trans (sym fibres) orbit-sum)
    (NP.≤-trans (sum-mono (λ c → sum (λ a → δ (pm a) c) * D c) (λ c → suc m′ * D c) (λ c → NP.*-monoˡ-≤ (D c) (fibre c)))
      (NP.≤-reflexive (trans (sym (*-distribˡ-sum (suc m′) D)) (trans (cong (suc m′ *_) ΣD) (swap (suc m′) n E))))))
    where
    swap : ∀ a b c → a * (b * c) ≡ b * (a * c)
    swap a b c = trans (sym (NP.*-assoc a b c)) (trans (cong (_* c) (NP.*-comm a b)) (NP.*-assoc b a c))
  lower : q ≤ N one + m′ * E
  lower = NP.+-cancelʳ-≤ E q _ (subst (_≤ N one + m′ * E + E) (N+D one)
    (NP.≤-trans (NP.+-monoʳ-≤ (N one) slack) (NP.≤-reflexive (trans (cong (N one +_) (NP.+-comm E (m′ * E))) (sym (NP.+-assoc (N one) (m′ * E) E))))))
