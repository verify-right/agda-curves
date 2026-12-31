{-# OPTIONS --safe --without-K #-}
-- The canonical divisor of y^m = f(x) produced by trace duality, as coefficient data.
--
-- Setting: f squarefree of degree d, char k ∤ m, gcd(m, d) = 1, g the genus with 2g = (m − 1)(d − 1).  Every
-- place over a root of f is totally ramified, P∞ is the unique place at infinity, and the places over a monic
-- irreducible p ∣ f have total degree Σ deg p = d.  The divisors below are constant on the ramified finite
-- places, so they are recorded by three coefficients (`Coeffs`): at ramified finite places, at the other finite
-- places, and at P∞.
--   W       = (m − 1)·Σ_{p∣f} P − (m + 1)·P∞     (different m − 1, and the x^(−2) shift at P∞);
--   div y   = Σ_{p∣f} P − d·P∞                   (assumed: proved at place level elsewhere).
-- Results:
--   `canonical-shift`   W − (m − 1)·div y = (2g − 2)·P∞;
--   `deg-W`             deg W = 2g − 2;      `deg-div-y`: deg (div y) = 0.
-- Here deg D = d·D(ram) + D(∞), since the ramified places have total degree d and P∞ has degree 1.
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Prop. 3.7.3 (Kummer
-- extensions: ramification, genus) and Prop. 4.3.2 / Ex. 4.3 (canonical divisors of Kummer extensions).

open import Data.Nat.Base as ℕ using (ℕ; suc)
import Relation.Binary.PropositionalEquality as P

module Curves.SuperellipticCanonicalDivisor (m′ d′ g : ℕ) (genus : g ℕ.+ g P.≡ m′ ℕ.* d′) where
  -- m = m′ + 1, d = d′ + 1.

open import Data.Integer.Base using (ℤ; +_; -_; _+_; _-_; _*_)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver
open P using (_≡_; refl; cong; trans)

m d : ℕ
m = suc m′
d = suc d′

data Supp : Set where
  ram other inf : Supp

Coeffs : Set
Coeffs = Supp → ℤ

W : Coeffs
W ram   = + m′
W other = + 0
W inf   = - (+ suc m)

div-y : Coeffs
div-y ram   = + 1
div-y other = + 0
div-y inf   = - (+ d)

deg : Coeffs → ℤ
deg D = + d * D ram + D inf

two-g-2 : ℤ
two-g-2 = (+ g + + g) - + 2

-- (m − 1)·D.
scale : ℤ → Coeffs → Coeffs
scale a D s = a * D s

_⊖_ : Coeffs → Coeffs → Coeffs
(D ⊖ E) s = D s - E s

point∞ : ℤ → Coeffs
point∞ a ram   = + 0
point∞ a other = + 0
point∞ a inf   = a

private
  2g : + g + + g ≡ + m′ * + d′
  2g = trans (P.sym (ℤP.pos-+ g g)) (trans (cong +_ genus) (ℤP.pos-* m′ d′))

  two-g-2-eq : two-g-2 ≡ + m′ * + d′ - + 2
  two-g-2-eq = cong (_- + 2) 2g

  ram-eq : ∀ a → a - a * + 1 ≡ + 0
  ram-eq = solve 1 (λ a → a :- a :* con (+ 1) := con (+ 0)) refl

  inf-eq : ∀ a b → (- (+ 2 + a)) - a * (- (+ 1 + b)) ≡ a * b - + 2
  inf-eq = solve 2 (λ a b → (:- (con (+ 2) :+ a)) :- a :* (:- (con (+ 1) :+ b)) := a :* b :- con (+ 2)) refl

canonical-shift : ∀ s → (W ⊖ scale (+ m′) div-y) s ≡ point∞ two-g-2 s
canonical-shift ram   = ram-eq (+ m′)
canonical-shift other = cong (λ t → + 0 - t) (ℤP.*-zeroʳ (+ m′))
canonical-shift inf   = trans (inf-eq (+ m′) (+ d′)) (P.sym two-g-2-eq)

deg-W : deg W ≡ two-g-2
deg-W = trans (eq (+ m′) (+ d′)) (P.sym two-g-2-eq)
  where
  eq : ∀ a b → (+ 1 + b) * a + - (+ 2 + a) ≡ a * b - + 2
  eq = solve 2 (λ a b → (con (+ 1) :+ b) :* a :+ (:- (con (+ 2) :+ a)) := a :* b :- con (+ 2)) refl

deg-div-y : deg div-y ≡ + 0
deg-div-y = eq (+ d)
  where
  eq : ∀ a → a * + 1 + - a ≡ + 0
  eq = solve 1 (λ a → a :* con (+ 1) :+ (:- a) := con (+ 0)) refl
