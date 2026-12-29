{-# OPTIONS --safe --without-K #-}
-- A different valuation e may witness each prime. Strip one factor from
-- both m and the rank, preserving every witness for the next step.
module Curves.RankDivisibility where

open import Data.Nat.Base using (ℕ; suc; _*_)
open import Data.Nat.Properties using (*-comm; *-assoc)
open import Data.Nat.Primality using (Prime; euclidsLemma; prime⇒nonZero)
open import Data.Nat.Primality.Factorisation using (factorise; PrimeFactorisation)
open PrimeFactorisation
open import Data.Nat.Divisibility
open import Data.Nat.ListAction using (product)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (sym; trans; subst)

Tests : ℕ → ℕ → Set
Tests m r = ∀ p → Prime p → p ∣ m → ∃ λ e → p ∤ e × m ∣ r * e

private
  strip : ∀ p m r → Prime p → Tests (p * m) (p * r) → Tests m r
  strip p m r pr h l pl lm with h l pl (∣-trans lm (n∣m*n p))
  ... | e , ne , d = e , ne , *-cancelˡ-∣ {m} {r * e} p ⦃ prime⇒nonZero pr ⦄
    (subst ((p * m) ∣_) (*-assoc p r e) d)

  step : ∀ p m r → Prime p → Tests (p * m) r → p ∣ r
  step p m r pr h with h p pr (m∣m*n m)
  ... | e , ne , d with euclidsLemma r e pr (∣-trans (m∣m*n m) d)
  ...   | inj₁ yes = yes
  ...   | inj₂ no = ⊥-elim (ne no)

  go : ∀ (ps : List ℕ) → All Prime ps → ∀ r → Tests (product ps) r → product ps ∣ r
  go [] [] r h = 1∣ r
  go (p ∷ ps) (pr ∷ rest) r h with step p (product ps) r pr h
  ... | divides v eq = subst ((p * product ps) ∣_) (sym e)
    (*-monoʳ-∣ p (go ps rest v (strip p (product ps) v pr (subst (Tests (p * product ps)) e h))))
    where e = trans eq (*-comm v p)

rank-multiple : ∀ m r → Tests (suc m) r → suc m ∣ r
rank-multiple m r h = subst (_∣ r) (sym eq)
  (go (factors f) (factorsPrime f) r (subst (λ n → Tests n r) eq h))
  where
  f = factorise (suc m)
  eq = isFactorisation f
