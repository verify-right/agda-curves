{-# OPTIONS --safe --without-K #-}
-- A row vector killed by a square matrix A is killed by det A.
--
-- Result (`row-null`).  Over a commutative ring, if Σ_j r_j A_jl = 0 for every l, then r_k · det A = 0 for every k.
-- Proof: r_k det A = Σ_j r_j (A·adj A)_jk (`Matrix.Adjugate.adjugate-diagonal`, `adjugate-off`)
--        = Σ_l (Σ_j r_j A_jl) adj_lk = 0.
-- `row-adj` is the identity behind it: Σ_l (r·A)_l adj(A)_lk = r_k · det A.
-- `Curves.NormMatrix.det-zero` is the case r_0 = 1. `row-eigen`: r·A = g·r implies g·(r·adj A)_k = r_k·det A.
-- Reference: S. Lang, Algebra, GTM 211, Ch. XIII, §4, Proposition 4.16 (A · adj A = det A · I).
open import Algebra.Bundles using (CommutativeRing)
module Curves.RowNullDet {c ℓ} (C : CommutativeRing c ℓ) where

open CommutativeRing C
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; sum-replicate-zero; ∑-comm)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum; *-distribʳ-sum)
open import Matrix.Base semiring using (Matrix; _·_)
open import Matrix.Adjugate C using (adj; adjugate-diagonal; adjugate-off)
open import Matrix.Determinant C using (det)

sum-single : ∀ {n} (g : Fin n → Carrier) k → (∀ j → j ≢ k → g j ≈ 0#) → sum g ≈ g k
sum-single {ℕ.suc n} g Fin.zero z =
  trans (+-congˡ (trans (sum-cong-≋ {n} (λ j → z (Fin.suc j) (λ ()))) (sum-replicate-zero n))) (+-identityʳ _)
sum-single {ℕ.suc n} g (Fin.suc k) z =
  trans (+-congʳ (z Fin.zero (λ ()))) (trans (+-identityˡ _)
    (sum-single (λ j → g (Fin.suc j)) k (λ j ne → z (Fin.suc j) (λ e → ne (Data.Fin.Properties.suc-injective e)))))
  where import Data.Fin.Properties

-- Σ_l (Σ_j r_j A_jl)·adj(A)_lk = r_k · det A.
row-adj : ∀ {n} (A : Matrix n n) (r : Fin n → Carrier) k →
          sum (λ l → sum (λ j → r j * A j l) * adj A l k) ≈ r k * det A
row-adj {n} A r k = begin
  sum (λ l → sum (λ j → r j * A j l) * adj A l k)   ≈⟨ sum-cong-≋ {n} (λ l → *-distribʳ-sum {n} (adj A l k) (λ j → r j * A j l)) ⟩
  sum (λ l → sum (λ j → (r j * A j l) * adj A l k))  ≈⟨ sum-cong-≋ {n} (λ l → sum-cong-≋ {n} (λ j → *-assoc (r j) (A j l) (adj A l k))) ⟩
  sum (λ l → sum (λ j → r j * (A j l * adj A l k)))  ≈⟨ ∑-comm {n} {n} (λ l j → r j * (A j l * adj A l k)) ⟩
  sum (λ j → sum (λ l → r j * (A j l * adj A l k)))  ≈⟨ sum-cong-≋ {n} (λ j → sym (*-distribˡ-sum {n} (r j) (λ l → A j l * adj A l k))) ⟩
  sum (λ j → r j * (A · adj A) j k)                 ≈⟨ sum-single (λ j → r j * (A · adj A) j k) k off ⟩
  r k * (A · adj A) k k                             ≈⟨ *-congˡ (adjugate-diagonal A k) ⟩
  r k * det A                                       ∎
  where
  off : ∀ j → j ≢ k → r j * (A · adj A) j k ≈ 0#
  off j ne = trans (*-congˡ (adjugate-off A j k ne)) (zeroʳ _)

row-null : ∀ {n} (A : Matrix n n) (r : Fin n → Carrier) → (∀ l → sum (λ j → r j * A j l) ≈ 0#) →
           ∀ k → r k * det A ≈ 0#
row-null {n} A r col k = begin
  r k * det A                                        ≈⟨ sym (row-adj A r k) ⟩
  sum (λ l → sum (λ j → r j * A j l) * adj A l k)    ≈⟨ sum-cong-≋ {n} (λ l → trans (*-congʳ (col l)) (zeroˡ _)) ⟩
  sum {n} (λ _ → 0#)                                 ≈⟨ sum-replicate-zero n ⟩
  0#                                                 ∎

-- A row eigenvector: if r·A = g·r then g·(r·adj A)_k = r_k·det A.
-- For the norm matrix of g this is g·g* = N(g), with g* = (r·adj A)_0 (`Curves.SuperellipticDomain.norm-conj`).
row-eigen : ∀ {n} (A : Matrix n n) (r : Fin n → Carrier) g → (∀ l → sum (λ j → r j * A j l) ≈ g * r l) →
            ∀ k → g * sum (λ l → r l * adj A l k) ≈ r k * det A
row-eigen {n} A r g col k = trans (*-distribˡ-sum {n} g (λ l → r l * adj A l k))
  (trans (sum-cong-≋ {n} (λ l → trans (sym (*-assoc g (r l) (adj A l k))) (*-congʳ (sym (col l))))) (row-adj A r k))
