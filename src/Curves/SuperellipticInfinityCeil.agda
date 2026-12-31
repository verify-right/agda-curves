{-# OPTIONS --safe --without-K #-}
-- Closure of the basis bⱼ = y^j / x^⌈jd/m⌉ at infinity of y^m = f(x), as exponent arithmetic.
--
-- With c j = ⌈jd/m⌉ (`Curves.SuperellipticDifferentInfinity.ceil`) and y^m = f, deg f = d:
--   bᵢ·bⱼ = b_(i+j) · (1/x)^(cᵢ + cⱼ − c_(i+j))                       if i + j < m,
--   bᵢ·bⱼ = (f/x^d) · b_k · (1/x)^(cᵢ + cⱼ − d − c_k),  k = i + j − m,  if i + j ≥ m.
-- Both factors 1/x and f/x^d lie in k[1/x], so B = ⊕ k[1/x]_(1/x) bⱼ is closed under multiplication once the
-- exponents are non-negative.  This module proves that:
--   `ceil-least`     n·d ≤ m·c ⇒ ⌈nd/m⌉ ≤ c (minimality of the rounded-up quotient);
--   `ceil-subadd`    c_(i+j) ≤ cᵢ + cⱼ;
--   `ceil-shift`     c_(k+m) = c_k + d;
--   `ceil-wrap`      i + j ≡ m + k ⇒ c_k + d ≤ cᵢ + cⱼ.
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Prop. 3.7.3.
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_)
open import Data.Nat.Coprimality using (Coprime)

module Curves.SuperellipticInfinityCeil (m′ d : ℕ) (cop : Coprime (suc (suc m′)) d) where

import Data.Nat.Properties as NP
import Data.Nat.DivMod as DM
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Data.Nat.Solver using (module +-*-Solver)
open import Curves.SuperellipticDifferentInfinity m′ d cop using (m; r; δ; ceil; defect; ceil-eq; defect-<)

private
  module S = +-*-Solver

ceil-least : ∀ n c → n * d ≤ m * c → ceil n ≤ c
ceil-least n c le with ceil n NP.≤? c
... | yes ok = ok
... | no ¬ok = ⊥-elim (NP.<-irrefl refl (NP.≤-<-trans lhs rhs))
  where
  -- m·(c+1) ≤ m·⌈nd/m⌉ = nd + δ < m·c + m.
  lhs : m * suc c ≤ n * d + defect n
  lhs = subst (m * suc c ≤_) (ceil-eq n) (NP.*-monoʳ-≤ m (NP.≰⇒> ¬ok))
  rhs : n * d + defect n < m * suc c
  rhs = subst (n * d + defect n <_) (trans (NP.+-comm (m * c) m) (sym (NP.*-suc m c)))
          (NP.+-mono-≤-< le (defect-< n))

ceil-subadd : ∀ i j → ceil (i + j) ≤ ceil i + ceil j
ceil-subadd i j = ceil-least (i + j) (ceil i + ceil j)
  (subst ((i + j) * d ≤_) (sym (trans (NP.*-distribˡ-+ m (ceil i) (ceil j)) (cong₂ _+_ (ceil-eq i) (ceil-eq j))))
    (subst (_≤ (i * d + defect i) + (j * d + defect j)) (sym (NP.*-distribʳ-+ d i j))
      (NP.+-mono-≤ (NP.m≤m+n (i * d) (defect i)) (NP.m≤m+n (j * d) (defect j)))))

ceil-shift : ∀ k → ceil (k + m) ≡ ceil k + d
ceil-shift k = NP.*-cancelˡ-≡ (ceil (k + m)) (ceil k + d) m (begin-eq)
  where
  dist : (k + m) * d ≡ k * d + d * m
  dist = S.solve 3 (λ k m d → (k S.:+ m) S.:* d S.:= k S.:* d S.:+ d S.:* m) refl k m d
  same-defect : defect (k + m) ≡ defect k
  same-defect = cong δ
    (trans (cong (DM._% m) dist) (DM.[m+kn]%n≡m%n (k * d) d m))
  begin-eq : m * ceil (k + m) ≡ m * (ceil k + d)
  begin-eq = trans (ceil-eq (k + m)) (trans (cong₂ _+_ dist same-defect)
    (trans (S.solve 4 (λ K M D E → (K S.:* D S.:+ D S.:* M) S.:+ E S.:= (K S.:* D S.:+ E) S.:+ M S.:* D) refl
             k m d (defect k))
    (trans (cong (_+ m * d) (sym (ceil-eq k))) (sym (NP.*-distribˡ-+ m (ceil k) d)))))

ceil-wrap : ∀ i j k → i + j ≡ m + k → ceil k + d ≤ ceil i + ceil j
ceil-wrap i j k e = subst (_≤ ceil i + ceil j) (trans (cong ceil (trans e (NP.+-comm m k))) (ceil-shift k))
  (ceil-subadd i j)
