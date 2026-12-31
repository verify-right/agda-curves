{-# OPTIONS --safe --without-K #-}
-- A principal divisor of the coordinate ring has degree 0, given the local norm identities.
--
-- Setting. R = F[x][y]/(y^m − f), f = X^d + f₀ monic of degree d, gcd(m, d) = 1, f primitive; F = Fin (suc N) a
-- finite field. For g ≠ 0 in R, N(g) ≈ c·q₁⋯q_r with monic primes qᵢ (`Curves.PrimeFactorList.factor`).
-- Results.
--   `degree-balance`  N(g) ≈ c·q₁⋯q_r and ν∞ g = Σ deg qᵢ (from `Curves.SuperellipticNormDegree.norm-degree`).
--   `degree-zero`     for a list ps of monic primes such that each qᵢ is divided by exactly one p ∈ ps, and numbers
--                     L p with #{i : p ∣ qᵢ} = L p (the local norm identity, hypothesis `local`):
--                         Σ_{p ∈ ps} deg p · L p = ν∞ g.
--                     With L p = Σ_{P ∣ p} f(P∣p)·ord_P g this is deg div(g) = 0 for g ∈ R:
--                     Σ_P deg P · ord_P g = ν∞ g, since deg P = f(P∣p)·deg p.
--   `Ramified.local`  the hypothesis holds at a totally ramified prime p ∣ f, with L p = ord_P g
--                     (`Curves.RamifiedNormValuation` and `Curves.PrimeFactorValuation`).
-- Not proved here: the local identity at primes p ∤ f, #{i : p ∣ qᵢ} = Σ_{P ∣ p} deg h_P · ord_P g, which needs the
-- decomposition R/p^r ≅ Π_P R/P^r; it is the hypothesis `local` at those primes.
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Theorem 1.4.11 (deg div(g) = 0)
-- and Proposition 3.1.11 (norm of a divisor); J. Neukirch, Algebraic Number Theory, GTM 322, Ch. I, Prop. 8.2.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; Σ)
open import Data.Sum.Base using (_⊎_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Curves.DecDomain using (DecDomain)

module Curves.PrincipalDivisorDegree {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Polynomial.Base isField using (polyRing; const; _*ₚ_; _≈ₚ_; Ring)
private module PR = CommutativeRing polyRing
open import Curves.TwoMapSuperelliptic isField inverse nontrivial m′ d d>0 cop f₀ f₀-below using (V; _≋_; 0v; f; ν; P)
open import Curves.SuperellipticDomain isField inverse nontrivial m′ d d>0 f₀ f₀-below using (Norm)
open import Curves.SuperellipticNormDegree isField inverse nontrivial m′ d d>0 cop f₀ f₀-below using (norm-degree)
open import Curves.PrimeFactorList isField inverse nontrivial using (MonicPrime; prod; degSum; factor; factored-degree; Factored)
open import Curves.PrimeFactorCount isField inverse nontrivial using (count; hits; weighted; regroup)
open import Data.Fin.Properties using (_≟_)
import Algebra.Polynomial.Degree isField _≟_ as PD
import Curves.CompositeRank {N} isField inverse nontrivial as CR
import Curves.OddPlace {N} isField inverse nontrivial as OP
import Curves.PolynomialDegree Ring OP.dom as D1
open import Data.Nat.Base using (_+_; _*_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as Eq

private
  m : ℕ
  m = suc m′

module _ {d′} (df : D1.Degree f d′) (prim : CR.Primitive m f) where

  -- N(g) ≈ c·∏ qs with ν∞ g = Σ deg qᵢ.
  Balance : V → Set
  Balance g = Σ (List MonicPrime) λ qs → Σ (Fin (suc N)) λ c → c ≢ 𝟘 × Norm df prim g ≈ₚ const c *ₚ prod qs × ν g ≡ degSum qs

  private
    balance : ∀ g → PD.Degree (Norm df prim g) (ν g) → Factored (Norm df prim g) → Balance g
    balance g D (qs , c , c≢0 , eq) = qs , c , c≢0 , eq ,
      PD.degree-unique D (PD.degree-cong (PR.sym eq) (factored-degree c c≢0 qs))

  degree-balance : ∀ g → ¬ g ≋ 0v → Balance g
  degree-balance g g≉0 = balance g D (factor (ν g) (Norm df prim g) D)
    where D = norm-degree df prim g g≉0

  private
    weighted-cong : ∀ ps (L K : MonicPrime → ℕ) → (∀ p → p ∈ ps → L p ≡ K p) → weighted ps L ≡ weighted ps K
    weighted-cong [] L K h = Eq.refl
    weighted-cong (p ∷ ps) L K h = Eq.cong₂ (λ a b → deg′ p * a + b) (h p (here Eq.refl))
      (weighted-cong ps L K (λ p′ mem → h p′ (there mem)))
      where open import Curves.PrimeFactorList isField inverse nontrivial using () renaming (deg to deg′)

  -- Σ_{p ∈ ps} deg p · L p = ν∞ g, given exact covering and the local norm identities.
  degree-zero : ∀ g (g≉0 : ¬ g ≋ 0v) → let qs = proj₁ (degree-balance g g≉0) in
    ∀ ps (L : MonicPrime → ℕ) →
    (cover : ∀ q → q ∈ qs → hits q ps ≡ 1) →
    (local : ∀ p → p ∈ ps → count p qs ≡ L p) →
    weighted ps L ≡ ν g
  degree-zero g g≉0 ps L cover local = Eq.trans (Eq.sym (weighted-cong ps (λ p → count p qs) L local))
    (Eq.trans (regroup ps qs cover) (Eq.sym (proj₂ (proj₂ (proj₂ (proj₂ (degree-balance g g≉0)))))))
    where qs = proj₁ (degree-balance g g≉0)

  ----------------------------------------------------------------------
  -- The local identity at a totally ramified prime.

  module Ramified (Dom : DecDomain polyRing) (Pr : MonicPrime) where

    open import Curves.PrimeFactorList isField inverse nontrivial using (poly; degree)
    private
      p = poly Pr
      p≉0 : ¬ p PR.≈ PR.0#
      p≉0 = PD.degree-nonzero (degree Pr)

    open import Curves.PlaceValuation polyRing Dom p p≉0 using (Div; Ex)
    open import Curves.PlaceValuationStrict polyRing Dom p p≉0 using (Ex-unique)
    open import Curves.RamifiedPlaceOrder isField inverse nontrivial m′ d d>0 f₀ f₀-below Dom p p≉0 using (module At)
    open import Curves.RamifiedNormValuation isField inverse nontrivial m′ d d>0 f₀ f₀-below Dom p p≉0 using (norm-valuation)
    open import Curves.PrimeFactorValuation isField inverse nontrivial Dom using (factored-valuation)

    module _ (euclid : ∀ x y → Div (PR._*_ x y) → Div x ⊎ Div y)
             (u : P) (f≈ : f PR.≈ PR._*_ u p) (u-prime : ¬ Div u)
             (val : ∀ x → ¬ x PR.≈ PR.0# → Σ ℕ λ e → Ex e x) where

      open At euclid u f≈ u-prime val using (Ord)

      -- #{i : p ∣ qᵢ} = ord_P g for any factorization N(g) ≈ c·∏ qs.
      local : ∀ g {n} → Ord n g → ∀ qs c → c ≢ 𝟘 → Norm df prim g ≈ₚ const c *ₚ prod qs → count Pr qs ≡ n
      local g {n} o qs c c≢0 eq = Ex-unique euclid (count Pr qs) n (factored-valuation Pr euclid c c≢0 qs)
        (let (y , ey , ny) = norm-valuation euclid u f≈ u-prime val df prim g o in y , PR.trans (PR.sym eq) ey , ny)
