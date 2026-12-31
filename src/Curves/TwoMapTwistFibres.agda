{-# OPTIONS --safe --without-K #-}
-- A lower bound for one twist from upper bounds for all twists, by a fibre count.
--
-- Data. n nonzero coefficients c : Fin n and a class map cls : Fin n → Fin (suc r′) (the classes of F^× modulo
-- m-th powers). Every class has the same fibre size k > 0; N is constant on each fibre; N c ≤ q + E for all c;
-- and Σ_c N c = n·q.
--
-- Result (`lower`). For every c₁ : Fin n,  q ≤ N c₁ + r′·E.  With r = suc r′ this reads N c₁ ≥ q − (r−1)·E.
--
-- Proof. Put D c = (q + E) − N c, so N c + D c = q + E. Then Σ_c D c = n·E, because Σ_c N c = n·q.
-- The fibre of cls c₁ has k elements, on which D is constant, so k·D c₁ ≤ Σ_c D c = n·E. Counting the fibres
-- gives n = r·k, hence D c₁ ≤ r·E and q + E ≤ N c₁ + r·E.
--
-- Use. For the twists N c = #{(x, y) ∈ F_q² : y^m = c·f(x)} with c ∈ F^×, take the fibres to be the cosets of
-- (F^×)^m; N is constant on a coset since y ↦ a·y maps solutions for c to solutions for c·a^m. Σ_c N c = q·(q−1)
-- by counting over x. The input N c ≤ q + E for all c is proved in `Curves.TwoMapTwist` only when gcd(m, d) = 1.
--
-- Source: the slack argument of `Curves.TwoMapTwistSlack`, with the classes of F^×/(F^×)^m in place of the orbit
-- of the m-th power map. The twist-counting setup is in E. Bombieri, Séminaire Bourbaki 1972/73, Exp. 430, §2,
-- https://www.numdam.org/item/SB_1972-1973__15__234_0/ .

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; z≤n; NonZero)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Negation using (¬_)
import Data.Nat.Properties as NP
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using (sum; ∑-comm; ∑-distrib-+; sum-cong-≗)
open import Algebra.Properties.Semiring.Sum NP.+-*-semiring using (*-distribʳ-sum)
open import Curves.TwoMapTwistSlack using (sum-const; sum-mono; sum-single)

module Curves.TwoMapTwistFibres where

-- The indicator 1 or 0 of a decidable proposition.
dec-ℕ : ∀ {A : Set} → Dec A → ℕ
dec-ℕ (yes _) = 1
dec-ℕ (no _) = 0

dec-yes : ∀ {A : Set} (d : Dec A) → A → dec-ℕ d ≡ 1
dec-yes (yes _) _ = refl
dec-yes (no ne) a = ⊥-elim (ne a)

dec-no : ∀ {A : Set} (d : Dec A) → ¬ A → dec-ℕ d ≡ 0
dec-no (yes a) ne = ⊥-elim (ne a)
dec-no (no _) _ = refl

dec-≤1 : ∀ {A : Set} (d : Dec A) → dec-ℕ d ≤ 1
dec-≤1 (yes _) = NP.≤-refl
dec-≤1 (no _) = z≤n

-- The indicator of the class j for the element i.
ind : ∀ {r} → Fin r → Fin r → ℕ
ind i j = dec-ℕ (i ≟ j)

ind≤1 : ∀ {r} (i j : Fin r) → ind i j ≤ 1
ind≤1 i j = dec-≤1 (i ≟ j)

ind-self : ∀ {r} (i : Fin r) → ind i i ≡ 1
ind-self i = dec-yes (i ≟ i) refl

ind-yes : ∀ {r} (i j : Fin r) → i ≡ j → ind i j ≡ 1
ind-yes i j eq = dec-yes (i ≟ j) eq

ind-no : ∀ {r} (i j : Fin r) → i ≢ j → ind i j ≡ 0
ind-no i j ne = dec-no (i ≟ j) ne

-- If i and j are in the same class, the weights x and y agree, so the weighted indicators agree.
ind-pt : ∀ {r} (i j : Fin r) (x y : ℕ) → (i ≡ j → x ≡ y) → ind i j * x ≡ ind i j * y
ind-pt i j x y f = pt (i ≟ j) x y f
  where
  pt : ∀ {A : Set} (d : Dec A) (x y : ℕ) → (A → x ≡ y) → dec-ℕ d * x ≡ dec-ℕ d * y
  pt (yes a) x y f = cong (1 *_) (f a)
  pt (no _) x y f = refl

-- Each element lies in exactly one class.
ind-sum : ∀ {r} (i : Fin r) → sum (λ j → ind i j) ≡ 1
ind-sum i = trans (sum-single (λ j → ind i j) i other) (ind-self i)
  where
  other : ∀ j → j ≢ i → ind i j ≡ 0
  other j ne = ind-no i j (λ eq → ne (sym eq))

module _ {n r′ k q E : ℕ} ⦃ k≠0 : NonZero k ⦄ (cls : Fin n → Fin (suc r′)) (N : Fin n → ℕ)
  (fibre : ∀ j → sum (λ c → ind (cls c) j) ≡ k)
  (constant : ∀ c c′ → cls c ≡ cls c′ → N c ≡ N c′)
  (bounded : ∀ c → N c ≤ q + E)
  (total : sum N ≡ n * q) where

  private
    D : Fin n → ℕ
    D c = (q + E) ∸ N c

    N+D : ∀ c → N c + D c ≡ q + E
    N+D c = NP.m+[n∸m]≡n (bounded c)

    -- Σ_c D c = n·E.
    sumD : sum D ≡ n * E
    sumD = NP.+-cancelˡ-≡ (n * q) _ _ (trans (cong (_+ sum D) (sym total))
      (trans (sym (∑-distrib-+ N D)) (trans (sum-cong-≗ N+D)
        (trans (sum-const n (q + E)) (NP.*-distribˡ-+ n q E)))))

    -- n = r·k, by counting the fibres.
    count : n ≡ suc r′ * k
    count = trans (sym (NP.*-identityʳ n)) (trans (sym (sum-const n 1))
      (trans (sum-cong-≗ (λ c → sym (ind-sum (cls c))))
        (trans (∑-comm (λ c j → ind (cls c) j))
          (trans (sum-cong-≗ fibre) (sum-const (suc r′) k)))))

    nE : n * E ≡ k * (suc r′ * E)
    nE = trans (cong (_* E) count) (trans (cong (_* E) (NP.*-comm (suc r′) k)) (NP.*-assoc k (suc r′) E))

  -- Σ_{c ∈ fibre of c₁} D c = k·D c₁, since D is constant on the fibre.
  fibre-sum : ∀ c₁ → sum (λ c → ind (cls c) (cls c₁) * D c) ≡ k * D c₁
  fibre-sum c₁ = trans (sum-cong-≗ pt) (trans (sym (*-distribʳ-sum (D c₁) (λ c → ind (cls c) (cls c₁))))
      (cong (_* D c₁) (fibre (cls c₁))))
    where
    pt : ∀ c → ind (cls c) (cls c₁) * D c ≡ ind (cls c) (cls c₁) * D c₁
    pt c = ind-pt (cls c) (cls c₁) (D c) (D c₁) (λ eq → cong ((q + E) ∸_) (constant c c₁ eq))

  lower : ∀ c₁ → q ≤ N c₁ + r′ * E
  lower c₁ = NP.+-cancelʳ-≤ E q (N c₁ + r′ * E) (NP.≤-trans le1 (NP.≤-reflexive (sym le2)))
    where
    h1 : k * D c₁ ≤ k * (suc r′ * E)
    h1 = NP.≤-trans (NP.≤-reflexive (sym (fibre-sum c₁)))
      (NP.≤-trans (sum-mono (λ c → ind (cls c) (cls c₁) * D c) D
          (λ c → NP.≤-trans (NP.*-monoˡ-≤ (D c) (ind≤1 (cls c) (cls c₁))) (NP.≤-reflexive (NP.*-identityˡ (D c)))))
        (NP.≤-reflexive (trans sumD nE)))
    h2 : D c₁ ≤ suc r′ * E
    h2 = NP.*-cancelˡ-≤ k h1
    le1 : q + E ≤ N c₁ + suc r′ * E
    le1 = NP.≤-trans (NP.≤-reflexive (sym (N+D c₁))) (NP.+-monoʳ-≤ (N c₁) h2)
    le2 : (N c₁ + r′ * E) + E ≡ N c₁ + (E + r′ * E)
    le2 = trans (NP.+-assoc (N c₁) (r′ * E) E) (cong (N c₁ +_) (NP.+-comm (r′ * E) E))
