{-# OPTIONS --safe --without-K #-}
-- Every non-zero polynomial over a finite field is a constant times a finite product of monic irreducibles.
--
-- Setting. A = Fin (suc n) is a finite field, F = A[X]. A `MonicPrime` is a monic polynomial of positive degree d
-- with `Curves.IrreduciblePrime.Irr` (every divisor of positive degree has degree ≥ d).
-- Results.
--   `factor`  f of degree k gives c ≠ 0 and a list p₁, …, p_r of monic primes with f ≈ c·p₁⋯p_r;
--   `factored-degree`  deg (c·p₁⋯p_r) = Σ deg pᵢ;
--   `member`  a polynomial p with the Euclid property and p ∤ 1 that divides p₁⋯p_r divides some pᵢ.
-- So the primes p of F[x] dividing f are, up to units, among the finitely many pᵢ: this is the finite list of
-- places over which a function g with f = N(g) can have zeros (`Curves.SuperellipticNormSupport`).
-- Proof of `factor`. Strong induction on k. Write f = c·m with m monic (`Algebra.Polynomial.Euclid.Normal`). For
-- k ≥ 1, `Curves.MonicDivisor.exists-irr` gives a monic prime p with m = q·p; q has degree k − deg p < k.
-- Existence only: uniqueness of the factorization is not needed here.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. IV, §1 and Ch. II, §5 (F[x] is factorial).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Curves.PrimeFactorList {n : ℕ}
  {_⊕_ _⊗_ : Fin (suc n) → Fin (suc n) → Fin (suc n)} {⊖_ : Fin (suc n) → Fin (suc n)} {𝟘 𝟙 : Fin (suc n)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
import Algebra.Polynomial.Degree isField _≟_ as PD
import Algebra.Polynomial.DegreeBound isField as DB
open DB.Decidable _≟_ using (module Field)
open Field inverse using (integral)
open PD.Domain integral using (degree-*)
import Algebra.Polynomial.Euclid isField _≟_ inverse as E
import Curves.IrreduciblePrime isField _≟_ inverse as IP
open import Curves.MonicDivisor isField inverse nontrivial using (exists-irr; monic-degree; monic-top)
open import Algebra.Bundles using (CommutativeRing)
import Polynomial.IntegerSolver polyRing as S
import Data.Nat.Properties as NP
open import Data.Nat.Induction using (<-rec)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid polyRing)
private module F = CommutativeRing Ring

-- A monic irreducible polynomial of positive degree.
record MonicPrime : Set where
  constructor monicPrime
  field
    poly : Poly
    deg : ℕ
    degree : PD.Degree poly deg
    monic : coeff poly deg ≡ 𝟙
    positive : 1 ≤ deg
    irr : IP.Irr poly deg

open MonicPrime public

prod : List MonicPrime → Poly
prod [] = const 𝟙
prod (q ∷ qs) = poly q *ₚ prod qs

-- The sum of the degrees.
degSum : List MonicPrime → ℕ
degSum [] = 0
degSum (q ∷ qs) = deg q ℕ.+ degSum qs

prod-degree : ∀ qs → PD.Degree (prod qs) (degSum qs)
prod-degree [] = PD.degree-at nontrivial (λ { (suc k) _ → refl })
prod-degree (q ∷ qs) = degree-* (degree q) (prod-degree qs)

-- deg (c·∏ qs) = Σ deg qᵢ for c ≠ 0.
factored-degree : ∀ c → c ≢ 𝟘 → ∀ qs → PD.Degree (const c *ₚ prod qs) (degSum qs)
factored-degree c c≢0 qs = degree-* {p = const c} {q = prod qs} {d = 0} (PD.degree-at c≢0 (λ { (suc k) _ → refl })) (prod-degree qs)

-- f ≈ c·∏ qs with c ≠ 0.
Factored : Poly → Set
Factored f = Σ (List MonicPrime) λ qs → Σ (Fin (suc n)) λ c → c ≢ 𝟘 × f ≈ₚ const c *ₚ prod qs

private
  const-1 : ∀ a → const a ≈ₚ const a *ₚ const 𝟙
  const-1 a = ≈-sym (*-identityʳ (const a))

factor : ∀ k f → PD.Degree f k → Factored f
factor = <-rec (λ k → ∀ f → PD.Degree f k → Factored f) step
  where
  step : ∀ k → (∀ {j} → j < k → ∀ f → PD.Degree f j → Factored f) → ∀ f → PD.Degree f k → Factored f
  step zero rec f Df = [] , coeff f 0 , PD.leading Df , ≈-trans (IP.degree0-const Df) (const-1 (coeff f 0))
  step (suc k) rec f Df = go (exists-irr (suc k) N.m (monic-degree N.g) (monic-top N.g) (s≤s z≤n))
    where
    module N = E.Normal Df
    f≈ : f ≈ₚ const N.c *ₚ N.m
    f≈ = ≈-trans N.b≈ (≈-sym (≈-trans (*-comm (const N.c) N.m) (*-const N.m N.c)))
    go : (Σ Poly λ p → Σ ℕ λ d → p ∣ N.m × PD.Degree p d × coeff p d ≡ 𝟙 × 1 ≤ d × IP.Irr p d) → Factored f
    go (p , d , divides q eq , Dp , mp , 1≤d , irr) = continue (PD.view q)
      where
      continue : PD.View q → Factored f
      continue (PD.zero-poly z) = ⊥-elim (PD.degree-nonzero (monic-degree N.g) (≈-trans eq (≈-trans (*-cong z ≈-refl) ≈-refl)))
      continue (PD.degree j Dq _) = sub (rec j<k q Dq)
        where
        jd : j ℕ.+ d ≡ suc k
        jd = PD.degree-unique (PD.degree-cong (≈-sym eq) (degree-* Dq Dp)) (monic-degree N.g)
        j<k : j < suc k
        j<k = subst (j <_) jd (NP.≤-trans (NP.≤-reflexive (NP.+-comm 1 j)) (NP.+-monoʳ-≤ j 1≤d))
        sub : Factored q → Factored f
        sub (qs , c′ , c′≢0 , q≈) = monicPrime p d Dp mp 1≤d irr ∷ qs , N.c F.* c′ , integral (PD.leading Df) c′≢0 , (begin
          f                                          ≈⟨ f≈ ⟩
          const N.c *ₚ N.m                           ≈⟨ *-cong (≈-refl {const N.c}) eq ⟩
          const N.c *ₚ (q *ₚ p)                      ≈⟨ *-cong (≈-refl {const N.c}) (*-cong q≈ (≈-refl {p})) ⟩
          const N.c *ₚ ((const c′ *ₚ prod qs) *ₚ p)  ≈⟨ S.solve 4 (λ a b x y → a S.:* ((b S.:* x) S.:* y) S.:= (a S.:* b) S.:* (y S.:* x)) ≈-refl (const N.c) (const c′) (prod qs) p ⟩
          (const N.c *ₚ const c′) *ₚ (p *ₚ prod qs)  ≈⟨ *-cong (IP.const-mul N.c c′) ≈-refl ⟩
          const (N.c F.* c′) *ₚ (p *ₚ prod qs)       ∎)

-- A prime element dividing the product divides one of the factors.
member : ∀ p → (∀ x y → p ∣ x *ₚ y → p ∣ x ⊎ p ∣ y) → ¬ p ∣ const 𝟙 →
  ∀ qs → p ∣ prod qs → Any (λ q → p ∣ poly q) qs
member p euc p∤1 [] h = ⊥-elim (p∤1 h)
member p euc p∤1 (q ∷ qs) h with euc (poly q) (prod qs) h
... | inj₁ a = here a
... | inj₂ b = there (member p euc p∤1 qs b)
