{-# OPTIONS --safe --without-K #-}
-- A polynomial of degree d prime to m is primitive in the sense of `Curves.CompositeRank.Primitive`.
--
-- Result (`coprime-primitive`). If deg f = d and gcd(m, d) = 1, then f ≉ c·gˡ for every prime l ∣ m.
-- Proof. c·gˡ is zero or has degree l·deg g, so d = l·deg g; then l divides m and d, so l = 1, which is not prime.
--
-- Use: `Curves.SuperellipticDomain` and `CompositeRank.at-point` need `Primitive`; the function field of
-- `Curves.SuperellipticFunctionField` assumes gcd(m, d) = 1 instead.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.CoprimePrimitive {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (zero; _*_; _<_; nonTrivial⇒n>1)
import Data.Nat.Properties as NP
open NP using (<-irrefl)
open import Relation.Nullary using (Dec)
open import Data.Empty using (⊥)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Nat.Primality using (Prime; prime⇒nonTrivial)
open import Data.Nat.Divisibility using (_∣_; divides)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality as P using (refl)
open import Algebra.Polynomial.Base isField using (Poly; Ring; polyRing; _≈ₚ_; _·_; coeff; coeff-·; ·-cong; coeffs; at)
import Curves.OddPlace {N} isField inverse nontrivial as OP
import LinearAlgebra.FieldIntegral isField inverse as FI
import Curves.CompositeRank {N} isField inverse nontrivial as CR
import Curves.PolynomialDegree Ring OP.dom as D1
open import Curves.NormMatrix polyRing using (pw)

private
  module PR = CommutativeRing polyRing
  module F = CommutativeRing Ring

  one-degree : D1.Degree PR.1# 0
  one-degree = D1.degree-at nontrivial (λ { (suc n) _ → refl })

  pw-degree : ∀ {g e} → D1.Degree g e → ∀ l → D1.Degree (pw g l) (l * e)
  pw-degree D zero = one-degree
  pw-degree D (suc l) = D1.degree-* D (pw-degree D l)

  pw-zero : ∀ {g} → D1.Zero g → ∀ l → D1.Zero (pw g (suc l))
  pw-zero {g} z l = PR.trans (PR.*-congʳ z) (PR.zeroˡ (pw g l))

  scale-degree : ∀ {c p e} → c ≢ 𝟘 → D1.Degree p e → D1.Degree (c · p) e
  scale-degree {c} {p} {e} nc D = D1.degree-at
    (λ z → FI.integral nc (D1.leading D) (P.trans (P.sym (coeff-· c p e)) z))
    (λ n lt → P.trans (coeff-· c p n) (P.trans (P.cong (c ⊗_) (D1.above D n lt)) (F.zeroʳ c)))

coprime-primitive : ∀ m {f d} → D1.Degree f d → Coprime m d → CR.Primitive m f
coprime-primitive m Df cop zero pl l∣m c g eq = ⊥-elim (one-lt (nonTrivial⇒n>1 0 {{prime⇒nonTrivial pl}}))
  where
  one-lt : ¬ (1 < 0)
  one-lt ()
coprime-primitive m {f} {d} Df cop (suc l) pl l∣m c g eq = go (D1.view g) (c ≟ 𝟘)
  where
  go : D1.View g → Dec (c ≡ 𝟘) → ⊥
  go (D1.zero-poly z) _ = D1.degree-nonzero Df (PR.trans eq (·-cong {c} refl (pw-zero z l)))
  go (D1.degree e E) (yes c0) = D1.degree-nonzero Df (PR.trans eq (coeffs λ n →
    P.trans (coeff-· c (pw g (suc l)) n) (P.trans (P.cong (_⊗ coeff (pw g (suc l)) n) c0) (F.zeroˡ _))))
  go (D1.degree e E) (no nc) = <-irrefl (P.sym l≡1) (nonTrivial⇒n>1 (suc l) {{prime⇒nonTrivial pl}})
    where
    dl : d ≡ suc l * e
    dl = D1.degree-unique Df (D1.degree-cong (PR.sym eq) (scale-degree nc (pw-degree E (suc l))))
    l≡1 : suc l ≡ 1
    l≡1 = cop (l∣m , divides e (P.trans dl (NP.*-comm (suc l) e)))
