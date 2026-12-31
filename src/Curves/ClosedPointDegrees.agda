{-# OPTIONS --safe --without-K #-}
-- Closed points of y^m = f(x) by residue degree, and the identity N_n = Σ_{d∣n} d·B_d.
--
-- Closed points of degree d are the pairs (p, h) with deg p = suc e and deg h = suc e′, where
-- (suc e)(suc e′) = d. `Curves.ClosedPoints.B e e′` counts them for fixed e, e′. Here
--   Bd d = Σ_{e,e′ < d, (suc e)(suc e′) = d} B e e′
-- is the number of closed points of degree d. The sums run over Fin d, which contains every e with
-- suc e ≤ d.
--
-- Transport of the Frobenius identity. For a permutation σ of Fin m, `NumberTheory.FrobeniusSet` proves
-- fixed-count : N n = Σ_{d∣n} d·B d (N n: fixed points of σ^n; B d: orbits of size d). Here the hypotheses are
--   (H1) for each n, the count NF n of F_q-algebra maps R → F_{qⁿ} equals the fixed points of σ^n;
--   (H2) for each d, the number of σ-orbits of size d equals Bd d (the closed points of degree d).
-- Under (H1) and (H2): NF n = Σ_{d∣n} d·Bd d for n ≥ 1. The hypotheses (H1) and (H2) are not proved here:
-- (H2) needs the bijection of closed points with Frobenius orbits (completeness, ATG-BLOCKERS.md, closed points),
-- and (H1) needs the count of embeddings F_{q^d} → F_{q^n}.
--
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Theorem 3.25 (N_n = Σ_{d∣n} d·B_d
-- for monic irreducible polynomials of degree dividing n).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; sym; trans; cong)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Data.Product.Base using (∃)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Permutation using (Permutation)
open import Data.Nat.Base using (ℕ; suc; _*_; _≤_)
open import Data.Nat.Divisibility using (_∣_; _∣?_)
import Data.Nat.Properties as ℕP
open import Algebra.Properties.Semiring.Sum ℕP.+-*-semiring using (sum)
open import NumberTheory.DivisorMobius
  using (divisorSum; restrict; restrict-yes; restrict-no; Σ≤-cong)
import NumberTheory.FrobeniusSet as FS

module Curves.ClosedPointDegrees {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ : ℕ) (f : Poly isField)
  where

open import Curves.ClosedPoints isField inverse nontrivial m′ f using (B)

private
  ι : ∀ {a} {A : Set a} → Dec A → ℕ
  ι (yes _) = 1
  ι (no  _) = 0

------------------------------------------------------------------------
-- Closed points of degree d.

-- Number of closed points (p, h) with deg p · deg h = d.
Bd : ℕ → ℕ
Bd d = sum {d} (λ e → sum {d} (λ e′ → ι ((suc (toℕ e) * suc (toℕ e′)) ℕP.≟ d) * B (toℕ e) (toℕ e′)))

------------------------------------------------------------------------
-- N_n = Σ_{d∣n} d·B_d, transported from the Frobenius set.

restrict-cong : ∀ n {g h : ℕ → ℕ} → (∀ d → g d ≡ h d) → ∀ d → restrict n g d ≡ restrict n h d
restrict-cong n {g} {h} eq d = aux (d ∣? n)
  where
  aux : Dec (d ∣ n) → restrict n g d ≡ restrict n h d
  aux (yes d∣n) = trans (restrict-yes n g d∣n) (trans (eq d) (sym (restrict-yes n h d∣n)))
  aux (no d∤n) = trans (restrict-no n g d∤n) (sym (restrict-no n h d∤n))

divisorSum-cong : ∀ n {g h : ℕ → ℕ} → (∀ d → g d ≡ h d) → divisorSum n g ≡ divisorSum n h
divisorSum-cong n eq = Σ≤-cong n (λ d _ _ → restrict-cong n eq d)

-- For a permutation σ of Fin m: the fixed-point counts NF and the orbit counts Bd give N_n = Σ_{d∣n} d·B_d.
module Transport {m : ℕ} (σ : Permutation m m)
  (NF : ℕ → ℕ) (H1 : ∀ n → FS.N σ n ≡ NF n) (H2 : ∀ d → FS.B σ d ≡ Bd d) where

  count : ∀ n → 1 ≤ n → NF n ≡ divisorSum n (λ d → d * Bd d)
  count n 1≤n = trans (sym (H1 n)) (trans (FS.fixed-count σ n 1≤n)
    (divisorSum-cong n (λ d → cong (d *_) (H2 d))))
