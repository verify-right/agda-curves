{-# OPTIONS --safe --without-K #-}
-- Finite sums over an initial segment of ℕ, used to count lattice points.
--
-- `sumTo f K = f 0 + ⋯ + f (K-1)`.  Laws: pointwise congruence, additivity, interchange of
-- two sums (Fubini), reversal of the index, and the counting laws
--   [x < K] = Σ_{n<K} [x = n]                                       (`lt-sum`)
--   Σ_{j<M} [P j] = [∃ j<M. P j]  if P has at most one solution below M   (`unique-sum`).
module Curves.SemigroupSum where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _∸_; _<_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:=_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Function.Base using (case_of_)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary using (Dec; yes; no; does; ¬_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; cong; cong₂; sym; trans)

sumTo : (ℕ → ℕ) → ℕ → ℕ
sumTo f zero = 0
sumTo f (suc K) = sumTo f K + f K

-- 0/1 indicator of a decision.
[_] : ∀ {A : Set} → Dec A → ℕ
[ yes _ ] = 1
[ no _ ] = 0

sumTo-cong : ∀ {f g} K → (∀ n → n < K → f n ≡ g n) → sumTo f K ≡ sumTo g K
sumTo-cong zero h = refl
sumTo-cong (suc K) h =
  cong₂ _+_ (sumTo-cong K (λ n n<K → h n (NP.<-trans n<K (NP.n<1+n K)))) (h K (NP.n<1+n K))

private
  swap4 : ∀ a b c d → a + b + (c + d) ≡ a + c + (b + d)
  swap4 = solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) refl

sumTo-+ : ∀ (f g : ℕ → ℕ) K → sumTo (λ n → f n + g n) K ≡ sumTo f K + sumTo g K
sumTo-+ f g zero = refl
sumTo-+ f g (suc K) = trans (cong (_+ (f K + g K)) (sumTo-+ f g K)) (swap4 (sumTo f K) (sumTo g K) (f K) (g K))

-- Fubini: the order of two sums does not matter.
sumTo-swap : ∀ (f : ℕ → ℕ → ℕ) A B → sumTo (λ a → sumTo (f a) B) A ≡ sumTo (λ b → sumTo (λ a → f a b) A) B
sumTo-swap f zero B = sym (go B)
  where
  go : ∀ B → sumTo (λ b → 0) B ≡ 0
  go zero = refl
  go (suc B) = trans (NP.+-identityʳ _) (go B)
sumTo-swap f (suc A) B =
  trans (cong (_+ sumTo (f A) B) (sumTo-swap f A B))
    (sym (sumTo-+ (λ b → sumTo (λ a → f a b) A) (f A) B))

sumTo-head : ∀ (f : ℕ → ℕ) K → sumTo f (suc K) ≡ f 0 + sumTo (λ n → f (suc n)) K
sumTo-head f zero = sym (NP.+-identityʳ _)
sumTo-head f (suc K) = trans (cong (_+ f (suc K)) (sumTo-head f K)) (NP.+-assoc (f 0) _ _)

-- Reversal of the index.
sumTo-rev : ∀ (f : ℕ → ℕ) K → sumTo f K ≡ sumTo (λ n → f (K ∸ suc n)) K
sumTo-rev f zero = refl
sumTo-rev f (suc K) =
  trans (sumTo-head f K)
    (trans (cong₂ _+_ (cong f (sym (NP.n∸n≡0 K))) (trans (sumTo-rev (λ n → f (suc n)) K) (sumTo-cong K step)))
           (NP.+-comm (f (K ∸ K)) _))
  where
  step : ∀ n → n < K → f (suc (K ∸ suc n)) ≡ f (K ∸ n)
  step n n<K = cong f (sym (NP.+-∸-assoc 1 {K} {suc n} n<K))

-- [x < K] = Σ_{n<K} [x = n].
δ : ℕ → ℕ → ℕ
δ x n = [ x NP.≟ n ]

private
  lt-step : ∀ x K → [ x NP.<? suc K ] ≡ [ x NP.<? K ] + [ x NP.≟ K ]
  lt-step x K with x NP.<? K | x NP.≟ K | x NP.<? suc K
  ... | yes a | yes b | _ = ⊥-elim (NP.<-irrefl b a)
  ... | yes a | no b | yes _ = refl
  ... | yes a | _ | no c = ⊥-elim (c (NP.<-trans a (NP.n<1+n K)))
  ... | no a | yes b | yes _ = refl
  ... | no a | yes b | no c = ⊥-elim (c (NP.≤-reflexive (cong suc b)))
  ... | no a | no b | yes c with NP.m≤n⇒m<n∨m≡n (NP.≤-pred c)
  ...   | inj₁ x<K = ⊥-elim (a x<K)
  ...   | inj₂ x≡K = ⊥-elim (b x≡K)
  lt-step x K | no a | no b | no c = refl

lt-sum : ∀ x K → [ x NP.<? K ] ≡ sumTo (δ x) K
lt-sum x zero = refl
lt-sum x (suc K) = trans (lt-step x K) (cong (_+ δ x K) (lt-sum x K))

-- Bounded search and counting solutions.
Σ< : ℕ → (ℕ → Set) → Set
Σ< M P = Σ ℕ λ j → j < M × P j

module _ (P : ℕ → Set) (p? : ∀ j → Dec (P j)) where

  private
    extend : ∀ {M} → Dec (Σ< M P) → Dec (P M) → Dec (Σ< (suc M) P)
    extend (yes (j , j<M , pj)) _ = yes (j , NP.<-trans j<M (NP.n<1+n _) , pj)
    extend {M} (no ¬s) (yes pM) = yes (M , NP.n<1+n M , pM)
    extend {M} (no ¬s) (no ¬pM) = no λ { (j , j<sM , pj) → case NP.m≤n⇒m<n∨m≡n (NP.≤-pred j<sM) of λ
      { (inj₁ j<M) → ¬s (j , j<M , pj) ; (inj₂ j≡M) → ¬pM (P.subst P j≡M pj) } }

  search : ∀ M → Dec (Σ< M P)
  search zero = no λ { (_ , () , _) }
  search (suc M) = extend (search M) (p? M)

  private
    step : ∀ {M n} (s : Dec (Σ< M P)) (p : Dec (P M)) → n ≡ [ s ] →
           (∀ j → j < M → P j → P M → ⊥) → n + [ p ] ≡ [ extend s p ]
    step (yes (j , j<M , pj)) (yes pM) e u = ⊥-elim (u j j<M pj pM)
    step (yes s) (no _) e u = trans (NP.+-identityʳ _) e
    step (no _) (yes pM) e u = cong (_+ 1) e
    step (no _) (no _) e u = trans (NP.+-identityʳ _) e

  unique-sum : ∀ M → (∀ j j′ → j < M → j′ < M → P j → P j′ → j ≡ j′) →
               sumTo (λ j → [ p? j ]) M ≡ [ search M ]
  unique-sum zero u = refl
  unique-sum (suc M) u =
    step (search M) (p? M)
      (unique-sum M (λ j j′ a b → u j j′ (NP.<-trans a (NP.n<1+n M)) (NP.<-trans b (NP.n<1+n M))))
      (λ j j<M pj pM → NP.<-irrefl (u j M (NP.<-trans j<M (NP.n<1+n M)) (NP.n<1+n M) pj pM) j<M)
