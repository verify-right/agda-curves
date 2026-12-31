{-# OPTIONS --safe --without-K #-}
-- Division by X − c in R[X] with the remainder at c:   p ≈ p(c) + (X − c)·quot c p,
-- for a commutative ring R with setoid equality (R may itself be a polynomial ring).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter IV, Theorem 1.1.
open import Algebra.Bundles using (CommutativeRing)

module Curves.SuperellipticRegularDivision {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (zero; suc)
open import Polynomial.ListRing R
open CommutativeRing R using (Carrier; 1#)
private module PR = CommutativeRing polyRing
open import Polynomial.IntegerSolver polyRing using (solve; _:=_; _:+_; _:*_; :-_)

lin : Carrier → Poly
lin x = X +ₚ (-ₚ const x)

quot : Carrier → Poly → Poly
quot x [] = []
quot x (a ∷ p) = eval p x ∷ quot x p

divide : ∀ x p → p ≈ₚ const (eval p x) +ₚ lin x *ₚ quot x p
divide x [] = PR.sym (PR.trans (PR.+-cong zero-const (PR.zeroʳ (lin x))) (PR.+-identityʳ []))
  where
  zero-const : const (CommutativeRing.0# R) ≈ₚ []
  zero-const = coeffs λ { zero → CommutativeRing.refl R ; (suc _) → CommutativeRing.refl R }
divide x (a ∷ p) = PR.trans (cons-decompose a p) (PR.trans step1 (PR.trans algebra (PR.+-cong head tail)))
  where
  C = const x
  V = const (eval p x)
  Q = quot x p
  L = lin x
  step1 : const a +ₚ X *ₚ p ≈ₚ const a +ₚ X *ₚ (V +ₚ L *ₚ Q)
  step1 = PR.+-congˡ {const a} {X *ₚ p} {X *ₚ (V +ₚ L *ₚ Q)} (PR.*-congˡ {X} {p} {V +ₚ L *ₚ Q} (divide x p))
  algebra : const a +ₚ X *ₚ (V +ₚ L *ₚ Q) ≈ₚ (const a +ₚ C *ₚ V) +ₚ L *ₚ (V +ₚ X *ₚ Q)
  algebra = solve 5 (λ A X V C Q → A :+ X :* (V :+ (X :+ (:- C)) :* Q) := (A :+ C :* V) :+ (X :+ (:- C)) :* (V :+ X :* Q))
    PR.refl (const a) X V C Q
  head : const a +ₚ C *ₚ V ≈ₚ const (eval (a ∷ p) x)
  head = PR.+-congˡ {const a} {C *ₚ V} {const (CommutativeRing._*_ R x (eval p x))}
    (PR.trans (*-const C (eval p x)) (coeffs λ { zero → CommutativeRing.*-comm R (eval p x) x ; (suc n) → CommutativeRing.refl R }))
  tail : L *ₚ (V +ₚ X *ₚ Q) ≈ₚ lin x *ₚ quot x (a ∷ p)
  tail = PR.*-congˡ {L} {V +ₚ X *ₚ Q} {quot x (a ∷ p)} (PR.sym (cons-decompose (eval p x) Q))
