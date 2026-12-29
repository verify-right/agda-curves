{-# OPTIONS --safe --without-K #-}
-- Multiplication by Z commutes with the norm matrix. The last column
-- wraps to the first with coefficient a, where a F₁ = F₂.
open import Algebra.Bundles using (CommutativeRing)
module Curves.NormShift {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as N using (ℕ; zero; suc; _≤_; _<_; _∸_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base as F using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n; toℕ-fromℕ<)
import Level
open import Data.Product.Base using (Σ; _,_; _×_)
open import Relation.Nullary using (yes; no)
import Relation.Binary.PropositionalEquality as P
open import Curves.NormMatrix R using (entry; entry-ge; entry-lt)
open import Ring.IntegerSolver R using (solve; _:=_; _:*_)

module _ (n : ℕ) (U : ℕ → Carrier) (g f a : Carrier) (ag : a * g ≈ f) where
  E = entry U g f (suc n)

  private
    cross : ∀ i → a * (U i * g) ≈ U i * f
    cross i = trans (solve 3 (λ x y z → x :* (y :* z) := y :* (x :* z)) refl a (U i) g) (*-congˡ ag)

    diag : ∀ i k → E (suc i) (suc k) ≈ E i k
    diag i k with k NP.≤? i
    ... | yes le = reflexive (entry-ge U g f (suc n) (suc i) (suc k) (s≤s le))
    ... | no lt = reflexive (entry-lt U g f (suc n) (suc i) (suc k) (λ { (s≤s e) → lt e }))

    top : ∀ k → k < n → E 0 (suc k) ≈ a * E n k
    top k lt = trans (reflexive (entry-lt U g f (suc n) 0 (suc k) λ ()))
      (trans (sym (cross (n ∸ k))) (*-congˡ (reflexive (P.sym (entry-ge U g f (suc n) n k (NP.<⇒≤ lt))))))

    last : ∀ i → i < n → a * E (suc i) 0 ≈ E i n
    last i lt = trans (*-congˡ (reflexive (entry-ge U g f (suc n) (suc i) 0 z≤n)))
      (trans (cross (suc i)) (reflexive (P.sym (P.trans (entry-lt U g f (suc n) i n (NP.<⇒≱ lt))
        (P.cong (λ b → U b * f) (P.trans (P.cong (N._∸ n) (NP.+-suc i n)) (NP.m+n∸n≡m (suc i) n)))))))

    corner : E 0 0 ≈ E n n
    corner = reflexive (P.trans (entry-ge U g f (suc n) 0 0 z≤n) (P.sym (P.trans (entry-ge U g f (suc n) n n NP.≤-refl)
      (P.cong (λ b → U b * g) (NP.n∸n≡0 n)))))

  Shift : ℕ → Set (Level._⊔_ c ℓ)
  Shift k = Σ (Fin (suc n)) λ l → Σ Carrier λ s →
    (∀ i → i < n → s * E (suc i) (toℕ l) ≈ E i k) × (s * E 0 (toℕ l) ≈ a * E n k)

  shift : ∀ k → k ≤ n → Shift k
  shift k le with k NP.≟ n
  ... | yes P.refl = F.zero , a , last , *-congˡ corner
  ... | no ne = F.fromℕ< (s≤s lt) , 1# ,
    (λ i h → trans (drop (suc i)) (diag i k)) , trans (drop 0) (top k lt)
    where
    lt = NP.≤∧≢⇒< le ne
    drop : ∀ i → 1# * E i (toℕ (F.fromℕ< (s≤s lt))) ≈ E i (suc k)
    drop i = trans (*-identityˡ _) (reflexive (P.cong (E i) (toℕ-fromℕ< (s≤s lt))))
