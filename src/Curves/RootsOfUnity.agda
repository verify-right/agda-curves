{-# OPTIONS --safe --without-K #-}
-- The m-th roots of unity in a finite field F = Fin q: the list `μ m` of all c with c^m = 1 has at most m entries when m ≥ 1
-- (`μ-bound`), without repetition (`μ-unique`). Roots of X^m − 1, a polynomial of degree m (`xm1-degree`), are
-- counted by `Algebra.Polynomial.Roots.Domain.roots-bound`.
--
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter IV, Corollary 1.6.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Curves.RootsOfUnity {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Properties using (_≟_)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
import Algebra.Polynomial.Roots isField _≟_ as Roots
import LinearAlgebra.FieldIntegral isField inverse as FI
import Algebra.Polynomial.Degree isField _≟_ as PD
open import Polynomial.ListTaylor Ring using (pow)
open import Polynomial.ListRing Ring using (X-shift)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Ring) using (_^_)
open import Data.Nat.Base as ℕ using (_≤_; _<_; z≤n; s≤s)
open import Data.List.Base using (List; []; _∷_; filter; allFin; length)
import Data.List.Relation.Unary.All.Properties as AllP
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.AllPairs.Properties as APP
import Data.List.Relation.Unary.Unique.Propositional.Properties as UP
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
private
  module F = CommutativeRing Ring
  module RD = Roots.Domain nontrivial FI.integral

-- X^n as a list of coefficients.
Z : ℕ → Poly
Z ℕ.zero = 𝟙 ∷ []
Z (suc n) = 𝟘 ∷ Z n

Z≈pow : ∀ n → pow X n ≈ₚ Z n
Z≈pow ℕ.zero = ≈-refl
Z≈pow (suc n) = ≈-trans (X-shift (pow X n)) (cons-cong F.refl (Z≈pow n))

-- X^(n+1) − 1.
xm1 : ℕ → Poly
xm1 n = (⊖ 𝟙) ∷ Z n

Z-lead : ∀ n → coeff (Z n) n ≡ 𝟙
Z-lead ℕ.zero = refl
Z-lead (suc n) = Z-lead n

Z-above : ∀ n k → n < k → coeff (Z n) k ≡ 𝟘
Z-above ℕ.zero (suc k) _ = refl
Z-above (suc n) (suc k) (s≤s lt) = Z-above n k lt

xm1-degree : ∀ n → PD.Degree (xm1 n) (suc n)
xm1-degree n = PD.degree-at (λ z → nontrivial (trans (sym (Z-lead n)) z))
  (λ { (suc k) (s≤s lt) → Z-above n k lt })

eval-Z : ∀ n x → eval (Z n) x ≡ x ^ n
eval-Z ℕ.zero x = trans (cong (𝟙 ⊕_) (F.zeroʳ x)) (F.+-identityʳ 𝟙)
eval-Z (suc n) x = trans (F.+-identityˡ (x ⊗ eval (Z n) x)) (cong (x ⊗_) (eval-Z n x))

-- The roots of X^(n+1) − 1 are the c with c^(n+1) = 1.
eval-xm1 : ∀ n c → c ^ suc n ≡ 𝟙 → eval (xm1 n) c ≡ 𝟘
eval-xm1 n c h = trans (cong (λ t → (⊖ 𝟙) ⊕ t) (trans (cong (c ⊗_) (eval-Z n c)) h)) (F.-‿inverseˡ 𝟙)

-- The m-th roots of unity, without repetition.
μ : ℕ → List (Fin q)
μ m = filter (λ c → c ^ m ≟ 𝟙) (allFin q)

μ-unique : ∀ m → AllPairs _≢_ (μ m)
μ-unique m = APP.filter⁺ (λ c → c ^ m ≟ 𝟙) (UP.allFin⁺ q)

μ-all : ∀ m → All (λ c → c ^ m ≡ 𝟙) (μ m)
μ-all m = AllP.all-filter (λ c → c ^ m ≟ 𝟙) (allFin q)

μ-bound : ∀ m → 1 ≤ m → length (μ m) ≤ m
μ-bound (suc n) _ = RD.roots-bound {xm1 n} {suc n} (μ (suc n)) (xm1-degree n) (μ-unique (suc n))
  (All.map (λ {c} h → eval-xm1 n c h) (μ-all (suc n)))
