{-# OPTIONS --safe --without-K #-}
-- Spanning of the regular differentials of y^m = f(x), conditional on the unramified divisibility step.
--
-- Setting. F = Fin (suc N) a finite field, f = x^d + f₀ monic of degree d, R = F[x][y]/(y^m − f) with elements
-- h = Σ_{j<m} h_j y^j (`Curves.SuperellipticRing`). A differential g·dx with g·dx regular at every affine place is
-- written g = u / y^(m−1) with u = h / D, h ∈ R, D ∈ F[x] monic (`DifferentialFinite.η-unit`: dx / y^(m−1) has
-- order 0 at every affine place, so regularity of g·dx means u is integral at every affine place).
--
-- `AffineIntegrality` lists what the argument needs from the affine places; its field `Good D h` reads
-- "h / D is integral at every affine place".
--   `good-div`    the predicate depends on the fraction only: Good (D₁·p) (h₁·p) ⇒ Good D₁ h₁;
--   `ramified`    for a monic irreducible p ∣ D with p ∣ f: the data of `Curves.RamifiedPlaceOrder` at p and
--                 ord_P h ≥ m at the place P over p (since ord_P D ≥ ord_P p = m), or h = 0 coordinatewise;
--   `unramified`  REMAINING HYPOTHESIS (c2): for a monic irreducible p ∣ D with p ∤ f, p divides every h_j.
--                 Mathematically: ord_P h ≥ 1 at every place P over p, and the places over p are the irreducible
--                 factors of Y^m − f̄ over F[x]/(p), which is separable since char F ∤ m and p ∤ f.  Not yet
--                 constructed: it needs the unramified places and their orders on Frac R.
--
-- Results.
--   `ramified-step`  from `ramified`, p divides every h_j (`RamifiedIntegrality.Ord≥m-Div`);
--   `integral`       Good D h, D monic ⇒ D divides every h_j, so u = h / D lies in R (`DenominatorClearing.clear`);
--   `regular-basis`  hence g = h₀ / y^(m−1) with h₀ ∈ R, and for h₀ ≠ 0 the differential h₀·dx / y^(m−1) is regular
--                    at infinity iff every monomial xᵃ yʲ of h₀ has m(a + 1) < (m − 1 − j)·d
--                    (`DifferentialInfinity.regular-η⇔`).  The admissible monomials are independent
--                    (`DifferentialIndependence.independent`) and their number is `DifferentialBasisCount.count`,
--                    which equals the genus g (`DifferentialBasisCount.count≡g`, Δ = 1 when gcd(m, d) = 1).
-- So, given `unramified`, the admissible xᵃ dx / y^(m−1−j) are a basis of the regular differentials and
-- dim H⁰(Ω) = g, for f squarefree, char F ∤ m, gcd(m, d) = 1.
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Proposition 3.7.3 and
-- Corollary 4.1.14; Proposition 6.3.1 for infinity.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Curves.DecDomain using (DecDomain)

module Curves.DifferentialSpanning {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  (Dom : DecDomain (Algebra.Polynomial.Base.polyRing isField))
  where

open import Data.Nat.Base using (_≤_; _*_; _∸_)
open import Data.Fin.Base using (toℕ)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Function.Bundles using (_⇔_)
open import Relation.Nullary using (¬_; yes; no)
open import Algebra.Polynomial.Base isField using (_≈ₚ_; _*ₚ_; coeff; polyRing; ≈-trans; ≈-sym; ≈-refl; _∣_; divides)
open import Data.List.Base using ([])
import Algebra.Polynomial.Degree isField _≟_ as PD
open import Data.Integer.Base as ℤ using (0ℤ)
private module PR = CommutativeRing polyRing
open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below using (P; V; _≋_; 0v; f)
import Curves.DenominatorClearing isField inverse nontrivial (suc m′) as DC
open DC using (PrimeFactor)
import Curves.PlaceValuation polyRing Dom as PV
import Curves.RamifiedPlaceOrder isField inverse nontrivial m′ d d>0 f₀ f₀-below Dom as RPO
import Curves.RamifiedIntegrality isField inverse nontrivial m′ d d>0 f₀ f₀-below Dom as RI
import Curves.PolynomialDivision isField _≟_ inverse as PDiv
open import Curves.SuperellipticFunctionField isField inverse nontrivial m′ d d>0 cop f₀ f₀-below using (ι)
open import Curves.DifferentialInfinity isField inverse nontrivial m′ d d>0 cop f₀ f₀-below
  using (ordΩ; η; regular-η⇔)

private
  m : ℕ
  m = suc m′

  p≉0 : ∀ {p D} → PrimeFactor p D → ¬ (p ≈ₚ [])
  p≉0 (_ , _ , Dp , _ , _ , _) = PD.degree-nonzero Dp

-- The data of `Curves.RamifiedPlaceOrder` at p, and ord_P h ≥ m at the place over p (or h = 0).
record RamifiedOrder (p : P) (nz : ¬ (p ≈ₚ [])) (h : V) : Set where
  field
    euclid : ∀ x y → PV.Div p nz (PR._*_ x y) → PV.Div p nz x ⊎ PV.Div p nz y
    u : P
    f≈ : f PR.≈ PR._*_ u p
    u-prime : ¬ PV.Div p nz u
    val : ∀ x → ¬ x PR.≈ PR.0# → Σ ℕ λ e → PV.Ex p nz e x
    order : (h ≋ 0v) ⊎ Σ ℕ λ w → RPO.At.Ord p nz euclid u f≈ u-prime val w h × m ≤ w

record AffineIntegrality : Set₁ where
  field
    Good : P → V → Set
    good-div : ∀ {D h D₁ h₁ p} → Good D h → D ≈ₚ D₁ *ₚ p → (∀ j → h j ≈ₚ h₁ j *ₚ p) → Good D₁ h₁
    ramified : ∀ {D h p} → Good D h → (pf : PrimeFactor p D) → p ∣ f → RamifiedOrder p (p≉0 pf) h
    -- (c2), the remaining hypothesis.
    unramified : ∀ {D h p} → Good D h → PrimeFactor p D → ¬ (p ∣ f) → ∀ j → p ∣ h j

module _ (A : AffineIntegrality) where
  open AffineIntegrality A

  ramified-step : ∀ {D h p} → Good D h → PrimeFactor p D → p ∣ f → ∀ j → p ∣ h j
  ramified-step {h = h} {p} g pf pf∣ j with ramified g pf pf∣
  ... | record { euclid = e ; u = u ; f≈ = fe ; u-prime = up ; val = v ; order = inj₁ z } =
        divides PR.0# (≈-trans (z j) (≈-sym (PR.zeroˡ p)))
  ... | record { euclid = e ; u = u ; f≈ = fe ; u-prime = up ; val = v ; order = inj₂ (w , o , m≤w) }
        with RI.Ord≥m-Div p (p≉0 pf) e u fe up v o m≤w j
  ...   | c , eq = divides c eq

  step : ∀ {D h p} → Good D h → PrimeFactor p D → ∀ j → p ∣ h j
  step g pf with PDiv.dec∣ _ f (p≉0 pf)
  ... | yes p∣f = ramified-step g pf p∣f
  ... | no p∤f = unramified g pf p∤f

  -- h / D lies in R.
  integral : ∀ k D → PD.Degree D k → coeff D k ≡ 𝟙 → ∀ h → Good D h → ∀ j → D ∣ h j
  integral = DC.Clear.clear Good step good-div

  -- g = h₀ / y^(m−1) with h₀ ∈ R, D·h₀ = h, and the criterion for regularity at infinity.
  regular-basis : ∀ k D → PD.Degree D k → coeff D k ≡ 𝟙 → ∀ h → Good D h →
    Σ V λ h₀ → (∀ j → h j ≈ₚ h₀ j *ₚ D) ×
      (¬ (h₀ ≋ 0v) → (0ℤ ℤ.≤ ordΩ (η h₀)) ⇔ (∀ j a → coeff (h₀ j) a ≢ 𝟘 → m * suc a < (m′ ∸ toℕ j) * d))
  regular-basis k D DD mon h g =
    (λ j → _∣_.quotient (integral k D DD mon h g j)) ,
    (λ j → _∣_.equation (integral k D DD mon h g j)) ,
    regular-η⇔ _
