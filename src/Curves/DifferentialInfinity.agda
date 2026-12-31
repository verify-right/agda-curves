{-# OPTIONS --safe --without-K #-}
-- Orders at infinity of the differentials of y^m = f(x), f monic of degree d, gcd(m, d) = 1.
--
-- Model. A differential is g·dx with g in the function field (`Curves.SuperellipticFunctionField`), and
-- ord∞(g dx) = ord∞ g + ord∞ dx.  The value ord∞ dx = −m − 1 is part of the model: it is ord∞ x − 1, valid when
-- char F ∤ m (tame ramification at the single place over x = ∞).  Derivations are not constructed.
--
-- Results.  Indices: k : Fin (m − 1) stands for j = k + 1.
--   `ord-ω`             ord∞(xⁱ dx / yʲ) = j·d − m(i + 1) − 1;
--   `regular-ω⇔`        this is ≥ 0 exactly when m(i + 1) < j·d, the condition of `Curves.DifferentialBasisCount`
--                       with Δ = 1 (`admissible⇔`);
--   `pole-bound`        for h = Σ_j h_j y^j, the pole order ν h is ≤ B exactly when every monomial xᵃ yʲ occurring
--                       in h has j·d + a·m ≤ B;
--   `regular-η⇔`        h·η, η = dx / y^(m−1), h ≠ 0, is regular at infinity exactly when every monomial xᵃ yʲ of h
--                       satisfies m(a + 1) < (m − 1 − j)·d.
-- So the differentials h·η with h in the coordinate ring that are regular at infinity are the combinations of
-- the admissible xᵃ dx / y^(m−1−j).
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Proposition 6.3.1 and
-- Corollary 4.1.14 (basis of the holomorphic differentials).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.DifferentialInfinity {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Polynomial.Base isField using (coeff; coeffs; at; _≈ₚ_)
open import Algebra.Polynomial.DegreeBound isField as DB using (vanish)
open import Data.Fin.Properties using (_≟_)
open import Algebra.Polynomial.Degree isField _≟_ using (leading)
open DB.Decidable _≟_ using (degree-below)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Nat.Base as ℕ using (zero; _+_; _*_; _∸_; _≤_; s≤s)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; 0ℤ; 1ℤ)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Fin.Base using (toℕ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Empty using (⊥-elim)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality as P using (refl)
open import Curves.TwoMapSuperelliptic isField inverse nontrivial m′ d d>0 cop f₀ f₀-below
  using (V; _≋_; 0v; valuation; Nm; Nm-at; Nm-support; Nm-degree)
open import Curves.SuperellipticFunctionField isField inverse nontrivial m′ d d>0 cop f₀ f₀-below
open import Curves.WeightedBasisValuation using (Valuation)

private
  m : ℕ
  m = suc m′
  module V₀ = Valuation valuation
  module S = +-*-Solver

ord-dx : ℤ
ord-dx = ℤ.- (+ suc m)

-- ord∞(g dx).
ordΩ : Frac → ℤ
ordΩ g = ord g ℤ.+ ord-dx

private
  -- 0 ≤ a − b ⇔ b ≤ a.
  diff : ∀ a b → (0ℤ ℤ.≤ + a ℤ.- + b) ⇔ (b ≤ a)
  diff a b = mk⇔ (λ h → ℤP.drop‿+≤+ (ℤP.0≤i-j⇒j≤i h)) (λ h → ℤP.i≤j⇒0≤j-i (ℤ.+≤+ h))

  y^≉0 : ∀ j → NonZero (pow y j)
  y^≉0 = pow-NonZero {y} y≉0

-- The coefficient of dx in xⁱ dx / yʲ.
ω : ℕ → ℕ → Frac
ω i j = pow x i *ᶠ inv (pow y j) (y^≉0 j)

ω-NonZero : ∀ i j → NonZero (ω i j)
ω-NonZero i j = *-NonZero {pow x i} {inv (pow y j) (y^≉0 j)} (pow-NonZero {x} x≉0 i) (inv-NonZero (pow y j) (y^≉0 j))

ord-ω : ∀ i j → ordΩ (ω i j) ≡ + (j * d) ℤ.- + suc (m * suc i)
ord-ω i j = P.trans (P.cong (ℤ._+ ord-dx) (P.trans (ord-* (pow x i) (inv (pow y j) (y^≉0 j)) (pow-NonZero {x} x≉0 i)
      (inv-NonZero (pow y j) (y^≉0 j)))
    (P.cong₂ ℤ._+_ (P.trans (ord-pow x x≉0 i) (P.cong (λ w → + i ℤ.* w) ord-x))
      (P.trans (ord-inv (pow y j) (y^≉0 j)) (P.cong ℤ.-_ (P.trans (ord-pow y y≉0 j) (P.cong (λ w → + j ℤ.* w) ord-y)))))))
  (P.trans (S.solve 4 (λ i m j d → (i S.:* (S.:- m) S.:+ S.:- (j S.:* (S.:- d))) S.:+ S.:- (S.con 1ℤ S.:+ m)
       S.:= j S.:* d S.:- (S.con 1ℤ S.:+ m S.:* (S.con 1ℤ S.:+ i))) refl (+ i) (+ m) (+ j) (+ d))
    (P.cong₂ ℤ._-_ (P.sym (ℤP.pos-* j d)) (P.cong (ℤ._+_ 1ℤ) (P.sym (ℤP.pos-* m (suc i))))))

regular-ω⇔ : ∀ i j → (0ℤ ℤ.≤ ordΩ (ω i j)) ⇔ (m * suc i < j * d)
regular-ω⇔ i j = mk⇔ (λ h → Equivalence.to (diff (j * d) (suc (m * suc i))) (P.subst (0ℤ ℤ.≤_) (ord-ω i j) h))
  (λ h → P.subst (0ℤ ℤ.≤_) (P.sym (ord-ω i j)) (Equivalence.from (diff (j * d) (suc (m * suc i))) h))
  where open import Function.Bundles using (module Equivalence)

-- The condition m(i + 1) ≤ jd − Δ of `Curves.DifferentialBasisCount`, Δ = 1.
admissible⇔ : ∀ i j → (m * suc i ≤ j * d ∸ 1) ⇔ (m * suc i < j * d)
admissible⇔ i j = mk⇔ (to (j * d)) (NP.∸-monoˡ-≤ 1)
  where
  to : ∀ n → m * suc i ≤ n ∸ 1 → m * suc i < n
  to (suc n) h = s≤s h

pole-bound : ∀ h B → (V₀.ν h ≤ B) ⇔ (∀ j a → coeff (h j) a ≢ 𝟘 → toℕ j * d + a * m ≤ B)
pole-bound h B = mk⇔ to from
  where
  to : V₀.ν h ≤ B → ∀ j a → coeff (h j) a ≢ 𝟘 → toℕ j * d + a * m ≤ B
  to le j a nz = NP.≤-trans (NP.≮⇒≥ λ lt → nz (P.trans (P.sym (Nm-at h j a))
      (vanish (degree-below (Nm-degree h h≉0)) _ lt))) le
    where
    h≉0 : ¬ (h ≋ 0v)
    h≉0 z = nz (at (z j) a)
  from : (∀ j a → coeff (h j) a ≢ 𝟘 → toℕ j * d + a * m ≤ B) → V₀.ν h ≤ B
  from all with dec-zero h
  ... | yes z = P.subst (_≤ B) (P.sym (P.trans (V₀.ν-cong z) ν-zero)) ℕ.z≤n
  ... | no nz with Nm-support h (V₀.ν h) (leading (Nm-degree h nz))
  ...   | j , a , e = P.subst (_≤ B) (P.sym e) (all j a λ z →
        leading (Nm-degree h nz) (P.trans (P.cong (coeff (Nm h)) e) (P.trans (Nm-at h j a) z)))

-- h·η = (h / y^(m−1)) dx.
η : (h : V) → Frac
η h = ι h *ᶠ inv (pow y m′) (y^≉0 m′)

ord-η : ∀ h → ¬ (h ≋ 0v) → ordΩ (η h) ≡ + (m′ * d) ℤ.- + (V₀.ν h + suc m)
ord-η h nz = P.trans (P.cong (ℤ._+ ord-dx) (P.trans (ord-* (ι h) (inv (pow y m′) (y^≉0 m′)) nz (inv-NonZero (pow y m′) (y^≉0 m′)))
    (P.cong₂ ℤ._+_ (ord-ι h) (P.trans (ord-inv (pow y m′) (y^≉0 m′))
      (P.cong ℤ.-_ (P.trans (ord-pow y y≉0 m′) (P.cong (λ w → + m′ ℤ.* w) ord-y)))))))
  (P.trans (S.solve 4 (λ v k d s → (S.:- v S.:+ S.:- (k S.:* (S.:- d))) S.:+ S.:- s S.:= k S.:* d S.:- (v S.:+ s))
       refl (+ V₀.ν h) (+ m′) (+ d) (+ suc m))
    (P.cong (ℤ._- + (V₀.ν h + suc m)) (P.sym (ℤP.pos-* m′ d))))

private
  -- m(a+1) < (m−1−j)d is j·d + a·m + m + 1 ≤ (m−1)d.
  shape : ∀ j a → j ≤ m′ → (m * suc a < (m′ ∸ j) * d) ⇔ ((j * d + a * m) + suc m ≤ m′ * d)
  shape j a j≤ = mk⇔
    (λ h → P.subst₂ _≤_ (P.sym left) (P.sym right) (NP.+-monoʳ-≤ (j * d) h))
    (λ h → NP.+-cancelˡ-≤ (j * d) _ _ (P.subst₂ _≤_ left right h))
    where
    left : (j * d + a * m) + suc m ≡ j * d + suc (m * suc a)
    left = r (j * d) a m
      where
      r : ∀ x a m → (x + a * m) + suc m ≡ x + suc (m * suc a)
      r = solve-∀
    right : m′ * d ≡ j * d + (m′ ∸ j) * d
    right = P.trans (P.cong (_* d) (P.sym (NP.m+[n∸m]≡n j≤))) (NP.*-distribʳ-+ d j (m′ ∸ j))

regular-η⇔ : ∀ h → ¬ (h ≋ 0v) →
  (0ℤ ℤ.≤ ordΩ (η h)) ⇔ (∀ j a → coeff (h j) a ≢ 𝟘 → m * suc a < (m′ ∸ toℕ j) * d)
regular-η⇔ h nz = mk⇔ to from
  where
  open import Function.Bundles using (module Equivalence)
  open import Data.Fin.Properties using (toℕ≤pred[n])
  s : ℕ
  s = suc m
  to : 0ℤ ℤ.≤ ordΩ (η h) → ∀ j a → coeff (h j) a ≢ 𝟘 → m * suc a < (m′ ∸ toℕ j) * d
  to r j a c = Equivalence.from (shape (toℕ j) a (toℕ≤pred[n] j)) (NP.≤-trans (NP.+-monoˡ-≤ s
      (Equivalence.to (pole-bound h (V₀.ν h)) NP.≤-refl j a c)) total)
    where
    total : V₀.ν h + s ≤ m′ * d
    total = Equivalence.to (diff (m′ * d) (V₀.ν h + s)) (P.subst (0ℤ ℤ.≤_) (ord-η h nz) r)
  from : (∀ j a → coeff (h j) a ≢ 𝟘 → m * suc a < (m′ ∸ toℕ j) * d) → 0ℤ ℤ.≤ ordΩ (η h)
  from all = P.subst (0ℤ ℤ.≤_) (P.sym (ord-η h nz)) (Equivalence.from (diff (m′ * d) (V₀.ν h + s)) total)
    where
    term : ∀ j a → coeff (h j) a ≢ 𝟘 → (toℕ j * d + a * m) + s ≤ m′ * d
    term j a c = Equivalence.to (shape (toℕ j) a (toℕ≤pred[n] j)) (all j a c)
    total : V₀.ν h + s ≤ m′ * d
    total with Nm-support h (V₀.ν h) (leading (Nm-degree h nz))
    ... | j , a , e = P.subst (λ v → v + s ≤ m′ * d) (P.sym e) (term j a λ z →
          leading (Nm-degree h nz) (P.trans (P.cong (coeff (Nm h)) e) (P.trans (Nm-at h j a) z)))
