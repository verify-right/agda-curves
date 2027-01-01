{-# OPTIONS --safe --without-K #-}
-- Elements whose norm is a unit at a place have order zero there.
--
-- Setting as in `Curves.IdempotentPlaceOrder.Place`: π ∈ R a non-zero-divisor, e an idempotent modulo π with
-- e·R/πR a domain, and ν the order at the place cut out by e.
-- Results.
--   `unit-order`      e·u ∉ πR ⇒ ν u = 0;
--   `factor-order`    g·g* = u and e·u ∉ πR ⇒ ν g = 0 (ν g + ν g* = ν u = 0);
--   `positive-order`  ν g > 0 and g·g* = u ⇒ e·u ∈ πR. Membership in πR is decidable, so the contrapositive of
--                     `factor-order` is constructive.
-- For y^m = f(x) take g* the adjugate cofactor, u = N(g) (`Curves.SuperellipticDomain.norm-conj`): the zeros of g lie
-- over primes dividing N(g) (`Curves.SuperellipticNormSupport`).
-- Reference: J. Neukirch, Algebraic Number Theory, GTM 322, Ch. I, Proposition 8.2 and Ch. III, §1.
open import Algebra.Bundles using (CommutativeRing)
module Curves.IdempotentPlaceUnit {c ℓ} (R : CommutativeRing c ℓ) (π : CommutativeRing.Carrier R)
  (cancel : ∀ {a b} → CommutativeRing._≈_ R (CommutativeRing._*_ R π a) (CommutativeRing._*_ R π b) →
                       CommutativeRing._≈_ R a b)
  where

open CommutativeRing R
open import Curves.IdempotentPlaceOrder R π cancel using (D; dv; π^; module Place)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; z≤n)
import Data.Nat.Properties as NP
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
import Relation.Binary.PropositionalEquality as P

module _ (e : Carrier) (idem : D 1 (e * e - e))
  (prime : ∀ a b → D 1 (e * (a * b)) → D 1 (e * a) ⊎ D 1 (e * b))
  (dec-D : ∀ j v → Dec (D j v))
  (dec0 : ∀ a → Dec (a ≈ 0#))
  (bound : ∀ g → ¬ g ≈ 0# → Σ ℕ λ c → Σ Carrier λ g* → Σ Carrier λ u → (g * g* ≈ π^ c * u) × ¬ D 1 (e * u))
  where

  open Place e idem prime dec-D dec0 bound using (ν; ν-unique; ν-cong; ν-*)

  unit-nonzero : ∀ {u} → ¬ D 1 (e * u) → ¬ u ≈ 0#
  unit-nonzero {u} nd z = nd (dv 0# (trans (trans (*-congˡ z) (zeroʳ e)) (sym (zeroʳ (π^ 1)))))

  unit-order : ∀ {u} → ¬ D 1 (e * u) → ν u P.≡ 0
  unit-order {u} nd = ν-unique {N = 0} (z≤n , dv (e * u) (sym (*-identityˡ (e * u))) , nd)

  factor-order : ∀ g g* {u} → g * g* ≈ u → ¬ D 1 (e * u) → ν g P.≡ 0
  factor-order g g* {u} h nd =
    NP.m+n≡0⇒m≡0 (ν g) (P.trans (P.sym (ν-* ng ng*)) (P.trans (ν-cong h) (unit-order nd)))
    where
    ng : ¬ g ≈ 0#
    ng z = unit-nonzero nd (trans (sym h) (trans (*-congʳ z) (zeroˡ g*)))
    ng* : ¬ g* ≈ 0#
    ng* z = unit-nonzero nd (trans (sym h) (trans (*-congˡ z) (zeroʳ g)))

  positive-order : ∀ g g* {u} → g * g* ≈ u → 0 < ν g → D 1 (e * u)
  positive-order g g* {u} h pos with dec-D 1 (e * u)
  ... | yes d = d
  ... | no nd = ⊥-elim (NP.<-irrefl (P.sym (factor-order g g* h nd)) pos)
