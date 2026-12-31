{-# OPTIONS --safe --without-K #-}
-- The function field of y^m = f(x), f monic of degree d, gcd(m, d) = 1, and its order at infinity.
--
-- R = F[x, y]/(y^m − f) is the ring of `Curves.TwoMapSuperelliptic`; ν is its pole order, ν(x) = m, ν(y) = d.
-- `Curves.SuperellipticFunctionFieldFraction` gives the fraction field K of R and ord (a/b) = ν b − ν a ∈ ℤ, with
-- ord (zw) = ord z + ord w and ord (z + w) ≥ min (ord z) (ord w). K, its laws and `ord` are re-exported here.
--
-- Results.
--   `dec-zero`        a ≈ 0 is decidable in R.
--   `ord-x`, `ord-y`  ord x = −m and ord y = −d.
--   `ord-monomial`    ord (x^i y^j) = −(i·m + j·d).
--   `uniformizer`     there is t ∈ K with ord t = 1: t = y^M / x^t where d·M + 1 = m·t. So ord is surjective onto ℤ
--                     (`ord-surjective`) and x = ∞ is totally ramified with index m.
--   `unique-place`    every pole order W on R with W(x) > 0 has ord_W = k·ord on K, for one k > 0.
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Proposition 6.3.1.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Curves.WeightedBasisValuation using (Valuation)

module Curves.SuperellipticFunctionField {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Data.Nat.Base using (zero; _+_; _*_)
import Data.Nat.Properties as NP
open import Data.Nat.GCD using (module Bézout)
open import Data.Nat.Coprimality using (coprime-Bézout)
open import Data.Nat.Solver using () renaming (module +-*-Solver to ℕ-Solver)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Fin.Properties using (_≟_; all?)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using ([])
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality as P using (refl)
open import Algebra.Polynomial.Base isField using (_≈ₚ_; coeffs; at; polyRing)
open import Algebra.Polynomial.Degree isField _≟_ using (view; zero-poly; degree; leading)
import Curves.TwoMapSuperelliptic as SS
import Curves.TwoMapInfinity as TI
open SS isField inverse nontrivial m′ d d>0 cop f₀ f₀-below using (V; _≋_; 0v; 1v; act; R; valuation; Nm; ν-degree)
open TI isField inverse nontrivial m′ d d>0 cop f₀ f₀-below public using (x̂; ŷ; ν₀-x; ν₀-y; unique-pole)

private
  m : ℕ
  m = suc m′
  module R = CommutativeRing R
  module PR = CommutativeRing polyRing
  module V₀ = Valuation valuation

dec-zeroₚ : (p : Poly isField) → Dec (p ≈ₚ [])
dec-zeroₚ p with view p
... | zero-poly z = yes z
... | degree n D _ = no λ z → leading D (at z n)

dec-zero : (a : V) → Dec (a ≋ 0v)
dec-zero a = all? (λ j → dec-zeroₚ (a j))

one≉0 : ¬ (1v ≋ 0v)
one≉0 h = nontrivial (at (h Data.Fin.Base.zero) zero)

open import Curves.SuperellipticFunctionFieldFraction R valuation dec-zero one≉0 public

-- ν 0 = 0, so an element of positive order of pole is not zero.
private
  Nm-zero : Nm 0v ≈ₚ []
  Nm-zero = SS.sumP-zero isField inverse nontrivial m′ d d>0 cop f₀ f₀-below
    (SS.term isField inverse nontrivial m′ d d>0 cop f₀ f₀-below 0v)
    (λ j → SS.sh-[] isField inverse nontrivial m′ d d>0 cop f₀ f₀-below (Data.Fin.Base.toℕ j * d))

ν-zero : V₀.ν 0v ≡ 0
ν-zero with view (Nm 0v)
... | zero-poly _ = refl
... | degree n D _ = ⊥-elim (leading D (at Nm-zero n))

private
  nz-of-ν : ∀ a {n} → V₀.ν a ≡ suc n → ¬ (a ≋ 0v)
  nz-of-ν a e h = NP.0≢1+n (P.trans (P.sym ν-zero) (P.trans (P.sym (V₀.ν-cong h)) e))

x≉0 : ¬ (x̂ ≋ 0v)
x≉0 = nz-of-ν x̂ ν₀-x

y≉0 : ¬ (ŷ ≋ 0v)
y≉0 = nz-of-ν ŷ (P.trans ν₀-y (P.sym (NP.suc-pred d {{Data.Nat.Base.>-nonZero d>0}})))

x y : Frac
x = ι x̂
y = ι ŷ

ord-x : ord x ≡ ℤ.- (+ m)
ord-x = P.trans (ord-ι x̂) (P.cong (λ n → ℤ.- (+ n)) ν₀-x)

ord-y : ord y ≡ ℤ.- (+ d)
ord-y = P.trans (ord-ι ŷ) (P.cong (λ n → ℤ.- (+ n)) ν₀-y)

pow : Frac → ℕ → Frac
pow z zero = 1ᶠ
pow z (suc n) = z *ᶠ pow z n

pow-NonZero : ∀ {z} → NonZero z → ∀ n → NonZero (pow z n)
pow-NonZero nz zero = one≉0
pow-NonZero {z} nz (suc n) = *-NonZero {z} {pow z n} nz (pow-NonZero {z} nz n)

ord-pow : ∀ z → NonZero z → ∀ n → ord (pow z n) ≡ + n ℤ.* ord z
ord-pow z nz zero = ord-one
ord-pow z nz (suc n) = P.trans (ord-* z (pow z n) nz (pow-NonZero {z} nz n))
  (P.trans (P.cong (λ w → ord z ℤ.+ w) (ord-pow z nz n)) (P.sym (ℤP.suc-* (+ n) (ord z))))

ord-monomial : ∀ i j → ord (pow x i *ᶠ pow y j) ≡ ℤ.- (+ (i * m + j * d))
ord-monomial i j = P.trans (ord-* (pow x i) (pow y j) (pow-NonZero {x} x≉0 i) (pow-NonZero {y} y≉0 j))
  (P.trans (P.cong₂ ℤ._+_ (P.trans (ord-pow x x≉0 i) (P.cong (λ w → + i ℤ.* w) ord-x))
                          (P.trans (ord-pow y y≉0 j) (P.cong (λ w → + j ℤ.* w) ord-y)))
  (P.trans (S.solve 4 (λ i m j d → i S.:* (S.:- m) S.:+ j S.:* (S.:- d) S.:= S.:- (i S.:* m S.:+ j S.:* d)) refl
              (+ i) (+ m) (+ j) (+ d))
    (P.cong ℤ.-_ (P.cong₂ ℤ._+_ (P.sym (ℤP.pos-* i m)) (P.sym (ℤP.pos-* j d))))))
  where module S = +-*-Solver

------------------------------------------------------------------------
-- A uniformizer.

private
  bezout : Σ ℕ λ M → Σ ℕ λ t → suc (d * M) ≡ m * t
  bezout with coprime-Bézout cop
  ... | Bézout.+- a b eq = b , a , P.trans (P.cong suc (NP.*-comm d b)) (P.trans eq (NP.*-comm a m))
  ... | Bézout.-+ a b eq = b * m′ , suc (a * m′) ,
          P.trans (P.cong suc (P.trans (P.sym (NP.*-assoc d b m′)) (P.cong (_* m′) (P.trans (NP.*-comm d b) (P.sym eq)))))
          (solve 2 (λ a n → con 1 :+ (con 1 :+ a :* (con 1 :+ n)) :* n := (con 1 :+ n) :* (con 1 :+ a :* n)) refl a m′)
    where open ℕ-Solver

private
  uniformizer′ : Σ Frac λ t → NonZero t × ord t ≡ + 1
  uniformizer′ with bezout
  ... | M , t , eq = pow y M *ᶠ w , *-NonZero {pow y M} {w} (pow-NonZero {y} y≉0 M) (inv-NonZero (pow x t) xt) ,
      P.trans (ord-* (pow y M) w (pow-NonZero {y} y≉0 M) (inv-NonZero (pow x t) xt))
      (P.trans (P.cong₂ ℤ._+_ (P.trans (ord-pow y y≉0 M) (P.cong (λ w → + M ℤ.* w) ord-y))
        (P.trans (ord-inv (pow x t) xt) (P.cong ℤ.-_ (P.trans (ord-pow x x≉0 t) (P.cong (λ w → + t ℤ.* w) ord-x)))))
      value)
    where
    xt : NonZero (pow x t)
    xt = pow-NonZero {x} x≉0 t
    w : Frac
    w = inv (pow x t) xt
    module S = +-*-Solver
    cast : + 1 ℤ.+ + d ℤ.* + M ≡ + m ℤ.* + t
    cast = P.trans (P.cong (λ z → + 1 ℤ.+ z) (P.sym (ℤP.pos-* d M))) (P.trans (P.cong +_ eq) (ℤP.pos-* m t))
    value : + M ℤ.* (ℤ.- (+ d)) ℤ.+ ℤ.- (+ t ℤ.* (ℤ.- (+ m))) ≡ + 1
    value = P.trans (S.solve 4 (λ M d t m → M S.:* (S.:- d) S.:+ S.:- (t S.:* (S.:- m)) S.:= m S.:* t S.:- d S.:* M) refl
        (+ M) (+ d) (+ t) (+ m))
      (P.trans (P.cong (ℤ._- + d ℤ.* + M) (P.sym cast))
        (S.solve 1 (λ a → (S.con (+ 1) S.:+ a) S.:- a S.:= S.con (+ 1)) refl (+ d ℤ.* + M)))

uniformizer : Frac
uniformizer = proj₁ uniformizer′

uniformizer-NonZero : NonZero uniformizer
uniformizer-NonZero = proj₁ (proj₂ uniformizer′)

ord-uniformizer : ord uniformizer ≡ + 1
ord-uniformizer = proj₂ (proj₂ uniformizer′)

ord-surjective : (k : ℤ) → Σ Frac λ z → NonZero z × ord z ≡ k
ord-surjective (+ n) = pow uniformizer n , pow-NonZero {uniformizer} uniformizer-NonZero n ,
  P.trans (ord-pow uniformizer uniformizer-NonZero n)
    (P.trans (P.cong (λ w → + n ℤ.* w) ord-uniformizer) (ℤP.*-identityʳ (+ n)))
ord-surjective -[1+ n ] = inv p nz , inv-NonZero p nz ,
  P.trans (ord-inv p nz) (P.cong ℤ.-_ (P.trans (ord-pow uniformizer uniformizer-NonZero (suc n))
    (P.trans (P.cong (λ w → + suc n ℤ.* w) ord-uniformizer) (ℤP.*-identityʳ (+ suc n)))))
  where
  p = pow uniformizer (suc n)
  nz : NonZero p
  nz = pow-NonZero {uniformizer} uniformizer-NonZero (suc n)

------------------------------------------------------------------------
-- One place over x = ∞.

private
  place-of : (W : Valuation R) →
    (Σ ℕ λ k → 0 < k × Valuation.ν W x̂ ≡ k * m × Valuation.ν W ŷ ≡ k * d ×
      (∀ v → ¬ (v ≋ 0v) → Valuation.ν W v ≡ k * V₀.ν v)) →
    Σ ℕ λ k → 0 < k × (∀ z → NonZero z → + Valuation.ν W (den z) ℤ.- + Valuation.ν W (num z) ≡ + k ℤ.* ord z)
  place-of W (k , k>0 , _ , _ , main) = k , k>0 , ord-scale W k main

unique-place : (W : Valuation R) → 0 < Valuation.ν W x̂ →
  Σ ℕ λ k → 0 < k × (∀ z → NonZero z → + Valuation.ν W (den z) ℤ.- + Valuation.ν W (num z) ≡ + k ℤ.* ord z)
unique-place W pos = place-of W (unique-pole W pos)
