{-# OPTIONS --safe --without-K #-}
-- Natural-number facts for the valuation argument.
--
--   `separated`: if gcd(a, m) = 1 then wᵢ = m·vᵢ + a·i is injective on i < m (the residues a·i mod m are distinct).
--   `minimum`: a function on {0, …, n} attains its minimum at some i ≤ n.
module Curves.ResidueSeparation where

open import Data.Nat.Base as ℕ using (ℕ; >-nonZero; zero; suc; _+_; _*_; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; ∣m+n∣m⇒∣n; m∣m*n; ∣⇒≤)
open import Data.Nat.Coprimality using (Coprime; coprime-divisor)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)

private
  rearr : ∀ x a i k → x + a * (i + k) ≡ (x + a * k) + a * i
  rearr = solve-∀

  lt : ∀ m a (v : ℕ → ℕ) i k → Coprime m a → 0 < k → i + k < m →
    m * v i + a * i ≡ m * v (i + k) + a * (i + k) → ⊥
  lt m a v i k cop 0<k ik<m eq = NP.<⇒≱ k<m (∣⇒≤ ⦃ >-nonZero 0<k ⦄ mk)
    where
    k<m : k < m
    k<m = NP.≤-<-trans (NP.m≤n+m k i) ik<m
    e1 : m * v i ≡ m * v (i + k) + a * k
    e1 = NP.+-cancelʳ-≡ (a * i) (m * v i) (m * v (i + k) + a * k)
      (P.trans eq (rearr (m * v (i + k)) a i k))
    mk : m ∣ k
    mk = coprime-divisor cop (∣m+n∣m⇒∣n (P.subst (m ∣_) e1 (m∣m*n (v i))) (m∣m*n (v (i + k))))

split : ∀ {i i′} → i < i′ → Σ ℕ λ k → 0 < k × i′ ≡ i + k
split {i} lt′ with NP.m≤n⇒∃[o]m+o≡n lt′
... | k , e = suc k , s≤s z≤n , P.trans (P.sym e) (P.sym (NP.+-suc i k))

separated : ∀ m a (v : ℕ → ℕ) → Coprime m a → ∀ i i′ → i < m → i′ < m →
  m * v i + a * i ≡ m * v i′ + a * i′ → i ≡ i′
separated m a v cop i i′ i<m i′<m eq with NP.<-cmp i i′
... | tri≈ _ e _ = e
... | tri< lt′ _ _ with split lt′
...   | k , 0<k , P.refl = ⊥-elim (lt m a v i k cop 0<k i′<m eq)
separated m a v cop i i′ i<m i′<m eq | tri> _ _ gt′ with split gt′
...   | k , 0<k , P.refl = ⊥-elim (lt m a v i′ k cop 0<k i<m (P.sym eq))

minimum : ∀ n (w : ℕ → ℕ) → Σ ℕ λ i → i < suc n × ∀ j → j < suc n → w i ≤ w j
minimum zero w = 0 , s≤s z≤n , λ { zero _ → NP.≤-refl ; (suc j) (s≤s ()) }
minimum (suc n) w with minimum n w
... | i , i<n , best with NP.≤-total (w i) (w (suc n))
...   | inj₁ le = i , NP.m<n⇒m<1+n i<n , λ { j j<n → go j j<n }
  where
  go : ∀ j → j < suc (suc n) → w i ≤ w j
  go j j<n with NP.<-cmp j (suc n)
  ... | tri< lt′ _ _ = best j lt′
  ... | tri≈ _ P.refl _ = le
  ... | tri> _ _ gt′ = ⊥-elim (NP.<⇒≱ j<n gt′)
...   | inj₂ ge = suc n , s≤s (s≤s (NP.≤-refl)) , λ { j j<n → go j j<n }
  where
  go : ∀ j → j < suc (suc n) → w (suc n) ≤ w j
  go j j<n with NP.<-cmp j (suc n)
  ... | tri< lt′ _ _ = NP.≤-trans ge (best j lt′)
  ... | tri≈ _ P.refl _ = NP.≤-refl
  ... | tri> _ _ gt′ = ⊥-elim (NP.<⇒≱ j<n gt′)
