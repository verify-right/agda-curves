{-# OPTIONS --safe --without-K #-}
-- Matching the closed points of y^m = f(x) with the pairs of `Curves.ClosedPoints`.
--
-- Step 1 (this module, `Horner`): the Horner evaluation `ClosedPoints.Fiber.evalK` of a polynomial over F_q at the
-- class X mod p equals the reduction `Curves.PlaceReduction.At.red` modulo p. Hence the constant term c = red f of
-- the generator (`Curves.ClosedPointGenerator`) is the constant term −evalK f of `ClosedPoints.g`.
--
-- Result (`Horner.red-evalK`): for every a : List (Fin q), red a ≡ evalK a in K_p.
--
-- Proof. Induction on a. The empty list reduces to 0 by definition of 0K = encode(0ₖ) and 0ₖ = norm []. For a cons,
-- a ∷ as ≈ₚ const a +ₚ X *ₚ as (`Polynomial.ListRing.cons-decompose`), red is a ring homomorphism (`red-+`,
-- `red-*`, `red-cong`), red (const a) = embed a by definition, and red X = xb since X = 0 ∷ 1 ∷ [].
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter IV, §1 (evaluation of polynomials
-- in a quotient ring F[X]/(p)); R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Theorem 1.86.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _^_)
open import Function.Base using (id)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; trans; sym)
open import Relation.Nullary using (¬_)

module Curves.ClosedPointMatch {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (m′ : ℕ) (f : List (Fin q)) where

import Data.Fin.Properties as FP
import Curves.ClosedPoints isFieldF inverseF 1≢0F m′ f as CP
import Curves.PlaceReduction isFieldF inverseF 1≢0F as PR
import Algebra.Polynomial.MonicFactor isFieldF FP._≟_ inverseF 1≢0F as FQ
open import Algebra.Polynomial.Base isFieldF using (Poly; Ring; const; X; _+ₚ_; _*ₚ_; _≈ₚ_)
open import Polynomial.ListRing Ring using (cons-decompose)
open import Algebra.Polynomial.MonogenicField isFieldF _≟_ inverseF using (Irreducible)

open FQ.Search {q = q} id id (λ _ → refl) using (monicAt)

module Horner (e : ℕ) (i : Fin (q ^ suc e)) (I : Irreducible (monicAt (suc e) i) e) where
  module A = PR.At (monicAt (suc e) i) e I
  module FB = CP.Fiber e i I

  red-evalK : ∀ a → A.red a ≡ FB.evalK a
  red-evalK [] = A.red-zero
  red-evalK (a ∷ as) = trans (A.red-cong (cons-decompose a as))
    (trans (A.red-+ (const a) (X *ₚ as))
      (cong₂ A.Kp._+K_ (A.red-encode (const a)) (trans (A.red-* X as) (cong₂ A.Kp._*K_ (A.red-encode X) (red-evalK as)))))
