{-# OPTIONS --safe --without-K #-}
-- Non-vanishing of the Stepanov auxiliary polynomial.
--
-- Setting. R is a commutative ring with decidable zero test and no zero divisors (`DecDomain`), for instance the
-- field F_q in the form of `LinearAlgebra.WideKernel`. R[X] is `Polynomial.ListRing R` and R[X][Y] is
-- `Polynomial.ListRing` of that ring. f ∈ R[X] is monic of degree d. For U, V ∈ R[X][Y], U(X, X^q) is
-- `Polynomial.XqDigits.subst q U`.
--
-- Hypotheses.
--   q = 2E + 1.
--   NonSquare f : ∀ u v → u ≠ 0 → f·u² ≠ v² in R[X].
--   frob        : f^q = f(X^q), that is pow q f ≈ₚ subst q (lift f). This holds over F_q because (a + b)^q = a^q + b^q
--                 there; it is taken as a hypothesis here.
--   (d + K) + K < q, that is 2K + d < q, where K + 1 bounds the X-degrees of U and V.
--
-- Result (`nonvanishing`). If all X-degrees of U and V are at most K and U, V are not both zero, then
--     U(X, X^q) + f^E · V(X, X^q) ≠ 0  in R[X].
--
-- Proof (Stepanov's method, e.g. W. M. Schmidt, Equations over Finite Fields: An Elementary Approach, Ch. I).
-- If the sum is 0 then U(X, X^q) = −f^E V(X, X^q). Squaring and multiplying by f gives
--     f·U(X, X^q)² = f^q·V(X, X^q)² = f(X^q)·V(X, X^q)².
-- Both sides are images of polynomials in R[X][Y] with X-degrees ≤ 2K + d < q, so `Polynomial.XqDigits.digits-unique`
-- gives f(X)·U² = f(Y)·V² in R[X][Y]. Neither U nor V is zero, since R[X][Y] has no zero divisors. The
-- coefficients of the highest powers of Y in both sides give f·u² = v² with u ≠ 0, contradicting NonSquare f.
--
-- Also proved: odd degree implies NonSquare (`odd⇒NonSquare`), by comparing the parities of the degrees of f·u² and v².
--
-- Source: Lean `stepanov_two_var_ne_zero`, `stepanov_aux_poly_ne_zero` in google-deepmind/formal-papers,
-- PaperLib/NumberTheory/LegendreSymbol/Stepanov.lean (rev a83cc06f).
open import Algebra.Bundles using (CommutativeRing)
open import Curves.DecDomain using (DecDomain)
module Curves.StepanovNonvanishing {c ℓ} (R : CommutativeRing c ℓ) (Dom : DecDomain R) where

open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
import Data.Nat.Solver as NatSolver
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning
import Algebra.Properties.Ring as RingProperties
import Algebra.Properties.CommutativeSemigroup as CSG
import Polynomial.ListRing R as X
import Polynomial.ListRing X.polyRing as Y
import Polynomial.XqDigits R as D
import Curves.PolynomialDegree R Dom as D1
import Curves.PolynomialDegree X.polyRing D1.polyDomain as D2
private module R = CommutativeRing R
private module RG = CommutativeRing X.polyRing

------------------------------------------------------------------------
-- Definitions.

pow : ℕ → X.Poly → X.Poly
pow zero p = X.const R.1#
pow (suc n) p = p X.*ₚ pow n p

NonSquare : X.Poly → Set (c ⊔ ℓ)
NonSquare f = ∀ u v → ¬ D1.Zero u → ¬ (f X.*ₚ (u X.*ₚ u) X.≈ₚ v X.*ₚ v)

------------------------------------------------------------------------
-- Algebra in R[X]: squaring A + g·B = 0.

open SetoidReasoning RG.setoid
open CSG RG.*-commutativeSemigroup using (medial)
open RingProperties RG.ring using ([-x][-y]≈xy)

-- From A + g·B = 0: f·A² = (f·g²)·B².
square-step : ∀ f g A B → A X.+ₚ (g X.*ₚ B) X.≈ₚ [] → f X.*ₚ (A X.*ₚ A) X.≈ₚ (f X.*ₚ (g X.*ₚ g)) X.*ₚ (B X.*ₚ B)
square-step f g A B h = begin
  f X.*ₚ (A X.*ₚ A)                         ≈⟨ RG.*-cong (RG.refl {f}) AA ⟩
  f X.*ₚ ((g X.*ₚ g) X.*ₚ (B X.*ₚ B))       ≈⟨ RG.sym (RG.*-assoc f _ _) ⟩
  (f X.*ₚ (g X.*ₚ g)) X.*ₚ (B X.*ₚ B)       ∎
  where
  T = g X.*ₚ B
  A≈-T : A X.≈ₚ X.-ₚ T
  A≈-T = begin
    A                          ≈⟨ RG.sym (RG.+-identityʳ A) ⟩
    A X.+ₚ []                  ≈⟨ RG.+-cong RG.refl (RG.sym (RG.-‿inverseʳ T)) ⟩
    A X.+ₚ (T X.+ₚ X.-ₚ T)     ≈⟨ RG.sym (RG.+-assoc A T _) ⟩
    (A X.+ₚ T) X.+ₚ X.-ₚ T     ≈⟨ RG.+-cong h RG.refl ⟩
    [] X.+ₚ X.-ₚ T             ≈⟨ RG.+-identityˡ _ ⟩
    X.-ₚ T                     ∎
  AA : A X.*ₚ A X.≈ₚ (g X.*ₚ g) X.*ₚ (B X.*ₚ B)
  AA = begin
    A X.*ₚ A                   ≈⟨ RG.*-cong A≈-T A≈-T ⟩
    X.-ₚ T X.*ₚ X.-ₚ T         ≈⟨ [-x][-y]≈xy T T ⟩
    T X.*ₚ T                   ≈⟨ medial g B g B ⟩
    (g X.*ₚ g) X.*ₚ (B X.*ₚ B) ∎

-- f · (f^E)² = f^(2E+1).
pow-+ : ∀ m n p → pow (m + n) p X.≈ₚ pow m p X.*ₚ pow n p
pow-+ zero n p = RG.sym (RG.*-identityˡ _)
pow-+ (suc m) n p = begin
  p X.*ₚ pow (m + n) p                ≈⟨ RG.*-cong (RG.refl {p}) (pow-+ m n p) ⟩
  p X.*ₚ (pow m p X.*ₚ pow n p)       ≈⟨ RG.sym (RG.*-assoc p _ _) ⟩
  (p X.*ₚ pow m p) X.*ₚ pow n p       ∎

pow-odd : ∀ E f → pow (suc (E + E)) f X.≈ₚ f X.*ₚ (pow E f X.*ₚ pow E f)
pow-odd E f = RG.*-cong (RG.refl {f}) (pow-+ E E f)

------------------------------------------------------------------------
-- X-degree bounds of products in R[X][Y].

Below-* : ∀ {a b} P Q → D.Below (suc a) P → D.Below (suc b) Q → D.Below (suc (a + b)) (P Y.*ₚ Q)
Below-* [] Q bp bq j i le = R.refl
Below-* {a} {b} (p ∷ P) Q bp bq j i le =
  R.trans (X.at (Y.coeff-*-cons p P Q j) i)
  (R.trans (X.coeff-+ (p X.*ₚ Y.coeff Q j) (Y.coeff ([] ∷ P Y.*ₚ Q) j) i)
  (R.trans (R.+-cong (D1.above-* p (Y.coeff Q j) (λ n lt → bp zero n lt) (λ n lt → bq j n lt) i le) (rest j))
           (R.+-identityˡ _)))
  where
  rest : ∀ j → X.coeff (Y.coeff ([] ∷ P Y.*ₚ Q) j) i R.≈ R.0#
  rest zero = R.refl
  rest (suc j) = Below-* P Q (D.Below-tail {suc a} {p} bp) bq j i le

Below-const : ∀ f d → D1.Bound f d → D.Below (suc d) (Y.const f)
Below-const f d bf zero i le = bf i le
Below-const f d bf (suc j) i le = R.refl

Below-lift : ∀ f → D.Below 1 (D.lift f)
Below-lift [] j i le = R.refl
Below-lift (a ∷ f) zero zero ()
Below-lift (a ∷ f) zero (suc i) le = R.refl
Below-lift (a ∷ f) (suc j) i le = Below-lift f j i le

-- The Y-coefficients of lift f are the constants f_j.
coeff-lift : ∀ f j → Y.coeff (D.lift f) j X.≈ₚ X.const (X.coeff f j)
coeff-lift [] j = X.coeffs λ { zero → R.refl ; (suc n) → R.refl }
coeff-lift (a ∷ f) zero = X.≈-refl
coeff-lift (a ∷ f) (suc j) = coeff-lift f j

------------------------------------------------------------------------
-- Degrees in R[X][Y].

const-degree : ∀ {f d} → D1.Degree f d → D2.Degree (Y.const f) 0
const-degree Df = D2.degree-at (D1.degree-nonzero Df) λ { (suc k) _ → X.≈-refl }

lift-degree : ∀ {f d} → D1.Degree f d → D2.Degree (D.lift f) d
lift-degree {f} {d} Df = D2.degree-at lead high
  where
  lead : ¬ (Y.coeff (D.lift f) d X.≈ₚ [])
  lead z = D1.leading Df (X.at (X.≈-trans (X.≈-sym (coeff-lift f d)) z) 0)
  high : ∀ n → d ℕ.< n → Y.coeff (D.lift f) n X.≈ₚ []
  high n lt = X.≈-trans (coeff-lift f n) (X.coeffs λ { zero → D1.above Df n lt ; (suc k) → R.refl })

-- c·P·P = 0 forces P = 0 when c ≠ 0, and conversely.
sq-zero : ∀ c P → ¬ D2.Zero c → D2.Zero ((c Y.*ₚ P) Y.*ₚ P) → D2.Zero P
sq-zero c P nc z with D2.zero-product (c Y.*ₚ P) P z
... | inj₂ zP = zP
... | inj₁ z1 with D2.zero-product c P z1
...   | inj₁ zc = ⊥-elim (nc zc)
...   | inj₂ zP = zP

zero-sq : ∀ c P → D2.Zero P → D2.Zero ((c Y.*ₚ P) Y.*ₚ P)
zero-sq c P zP = Y.≈-trans (Y.*-cong {c Y.*ₚ P} Y.≈-refl zP) (Y.*-zeroʳ (c Y.*ₚ P))

coeff-≡ : ∀ P {i j} → i ≡ j → Y.coeff P i X.≈ₚ Y.coeff P j
coeff-≡ P ≡.refl = X.≈-refl

------------------------------------------------------------------------
-- The two images of f·U² and f(Y)·V² under Y ↦ X^q.

subst-lhs : ∀ q f U → D.subst q ((Y.const f Y.*ₚ U) Y.*ₚ U) X.≈ₚ (f X.*ₚ D.subst q U) X.*ₚ D.subst q U
subst-lhs q f U = X.≈-trans (D.subst-* q (Y.const f Y.*ₚ U) U)
  (X.*-cong (X.≈-trans (D.subst-* q (Y.const f) U) (X.*-cong (D.subst-const q f) X.≈-refl)) X.≈-refl)

subst-rhs : ∀ q f V → D.subst q ((D.lift f Y.*ₚ V) Y.*ₚ V) X.≈ₚ (D.subst q (D.lift f) X.*ₚ D.subst q V) X.*ₚ D.subst q V
subst-rhs q f V = X.≈-trans (D.subst-* q (D.lift f Y.*ₚ V) V)
  (X.*-cong (D.subst-* q (D.lift f) V) X.≈-refl)

------------------------------------------------------------------------
-- The theorem.

module _ (f : X.Poly) (d : ℕ) (Df : D1.Degree f d) (mon : X.coeff f d R.≈ R.1#) (E q K : ℕ)
         (q≡ : q ≡ suc (E + E)) (frob : pow q f X.≈ₚ D.subst q (D.lift f))
         (NS : NonSquare f) (small : (d + K) + K < q) where

  -- The identity f·U² = f(Y)·V² in R[X][Y] is impossible for U, V not both zero.
  leading-step : ∀ U V → ¬ D2.Zero U → ¬ D2.Zero V → ((Y.const f Y.*ₚ U) Y.*ₚ U) Y.≈ₚ ((D.lift f Y.*ₚ V) Y.*ₚ V) → ⊥
  leading-step U V nU nV eq with D2.view U | D2.view V
  ... | D2.zero-poly z | _ = nU z
  ... | D2.degree _ _ | D2.zero-poly z = nV z
  ... | D2.degree n DU | D2.degree m DV = NS u v (D2.leading DU) final
    where
    u = Y.coeff U n
    v = Y.coeff V m
    Dc = const-degree Df
    Dl = lift-degree Df
    DL : D2.Degree ((Y.const f Y.*ₚ U) Y.*ₚ U) (n + n)
    DL = D2.degree-* (D2.degree-* Dc DU) DU
    DR : D2.Degree ((D.lift f Y.*ₚ V) Y.*ₚ V) ((d + m) + m)
    DR = D2.degree-* (D2.degree-* Dl DV) DV
    idx : n + n ≡ (d + m) + m
    idx = D2.degree-unique (D2.degree-cong eq DL) DR
    lcL : Y.coeff ((Y.const f Y.*ₚ U) Y.*ₚ U) (n + n) X.≈ₚ (f X.*ₚ u) X.*ₚ u
    lcL = X.≈-trans (D2.lead-* (D2.degree-* Dc DU) DU) (X.*-cong (D2.lead-* Dc DU) X.≈-refl)
    cf1 : Y.coeff (D.lift f) d X.≈ₚ X.const R.1#
    cf1 = X.≈-trans (coeff-lift f d) (X.cons-cong mon X.≈-refl)
    lcR : Y.coeff ((D.lift f Y.*ₚ V) Y.*ₚ V) ((d + m) + m) X.≈ₚ (X.const R.1# X.*ₚ v) X.*ₚ v
    lcR = X.≈-trans (D2.lead-* (D2.degree-* Dl DV) DV) (X.*-cong (X.≈-trans (D2.lead-* Dl DV) (X.*-cong cf1 X.≈-refl)) X.≈-refl)
    final : f X.*ₚ (u X.*ₚ u) X.≈ₚ v X.*ₚ v
    final = X.≈-trans (X.≈-sym (X.*-assoc f u u))
      (X.≈-trans (X.≈-sym lcL)
      (X.≈-trans (Y.at eq (n + n))
      (X.≈-trans (coeff-≡ ((D.lift f Y.*ₚ V) Y.*ₚ V) idx)
      (X.≈-trans lcR (X.*-cong (X.*-identityˡ v) X.≈-refl)))))

  nonvanishing : ∀ U V → D.Below (suc K) U → D.Below (suc K) V → ¬ (D2.Zero U × D2.Zero V) →
    ¬ (D.subst q U X.+ₚ (pow E f X.*ₚ D.subst q V) X.≈ₚ [])
  nonvanishing U V bU bV nz h = leading-step U V nU nV eqY
    where
    A = D.subst q U
    B = D.subst q V
    g = pow E f
    pow-q : pow q f X.≈ₚ f X.*ₚ (g X.*ₚ g)
    pow-q = ≡.subst (λ n → pow n f X.≈ₚ f X.*ₚ (g X.*ₚ g)) (≡.sym q≡) (pow-odd E f)
    L = (Y.const f Y.*ₚ U) Y.*ₚ U
    Rr = (D.lift f Y.*ₚ V) Y.*ₚ V
    eqS : D.subst q L X.≈ₚ D.subst q Rr
    eqS = begin
      D.subst q L                                   ≈⟨ subst-lhs q f U ⟩
      (f X.*ₚ A) X.*ₚ A                             ≈⟨ RG.*-assoc f A A ⟩
      f X.*ₚ (A X.*ₚ A)                             ≈⟨ square-step f g A B h ⟩
      (f X.*ₚ (g X.*ₚ g)) X.*ₚ (B X.*ₚ B)           ≈⟨ RG.sym (RG.*-cong pow-q RG.refl) ⟩
      pow q f X.*ₚ (B X.*ₚ B)                       ≈⟨ RG.*-cong frob RG.refl ⟩
      D.subst q (D.lift f) X.*ₚ (B X.*ₚ B)          ≈⟨ RG.sym (RG.*-assoc (D.subst q (D.lift f)) B B) ⟩
      (D.subst q (D.lift f) X.*ₚ B) X.*ₚ B          ≈⟨ RG.sym (subst-rhs q f V) ⟩
      D.subst q Rr                                  ∎
    bL : D.Below q L
    bL = D.Below-mono {suc ((d + K) + K)} {q} {L} small
           (Below-* {d + K} {K} (Y.const f Y.*ₚ U) U (Below-* {d} {K} (Y.const f) U (Below-const f d (D1.above Df)) bU) bU)
    bR : D.Below q Rr
    bR = D.Below-mono {suc (K + K)} {q} {Rr} (ℕP.≤-trans (s≤s (ℕP.+-monoˡ-≤ K (ℕP.m≤n+m K d))) small)
           (Below-* {K} {K} (D.lift f Y.*ₚ V) V (Below-* {0} {K} (D.lift f) V (Below-lift f) bV) bV)
    eqY : L Y.≈ₚ Rr
    eqY = D.digits-unique {q} {L} {Rr} bL bR eqS
    nU : ¬ D2.Zero U
    nU zU = nz (zU , sq-zero (D.lift f) V (D2.degree-nonzero (lift-degree Df)) (Y.≈-trans (Y.≈-sym eqY) (zero-sq (Y.const f) U zU)))
    nV : ¬ D2.Zero V
    nV zV = nz (sq-zero (Y.const f) U (D2.degree-nonzero (const-degree Df)) (Y.≈-trans eqY (zero-sq (D.lift f) V zV)) , zV)

------------------------------------------------------------------------
-- Odd degree implies NonSquare.

private
  dbl : ∀ n → suc n + suc n ≡ suc (suc (n + n))
  dbl n = ≡.cong suc (ℕP.+-suc n n)

  odd≢even : ∀ m n → ¬ (suc (m + m) ≡ n + n)
  odd≢even m zero ()
  odd≢even zero (suc n) e = bot (ℕP.suc-injective (≡.trans e (dbl n)))
    where bot : ∀ {x} → ¬ (0 ≡ suc x)
          bot ()
  odd≢even (suc m) (suc n) e = odd≢even m n
    (ℕP.suc-injective (ℕP.suc-injective (≡.trans (≡.sym (≡.cong suc (dbl m))) (≡.trans e (dbl n)))))

  sumsq : ∀ k a → (k + k) + (a + a) ≡ (k + a) + (k + a)
  sumsq = NatSolver.+-*-Solver.solve 2 (λ k a → (k :+ k) :+ (a :+ a) := (k :+ a) :+ (k :+ a)) ≡.refl
    where open NatSolver.+-*-Solver

-- Odd d: comparing the degrees d + 2a and 2b of f·u² and v².
odd⇒NonSquare : ∀ f d k → D1.Degree f d → d ≡ suc (k + k) → NonSquare f
odd⇒NonSquare f d k Df dk u v nu eq with D1.view u | D1.view v
... | D1.zero-poly z | _ = nu z
... | D1.degree a Du | D1.zero-poly zv =
  D1.degree-nonzero (D1.degree-* Df (D1.degree-* Du Du)) (X.≈-trans eq (X.zero-* v zv))
... | D1.degree a Du | D1.degree b Dv = odd≢even (k + a) b (≡.trans par eqd)
  where
  eqd : d + (a + a) ≡ b + b
  eqd = ≡.sym (D1.degree-unique (D1.degree-* Dv Dv) (D1.degree-cong eq (D1.degree-* Df (D1.degree-* Du Du))))
  par : suc ((k + a) + (k + a)) ≡ d + (a + a)
  par = ≡.sym (≡.trans (≡.cong (λ x → x + (a + a)) dk) (≡.cong suc (sumsq k a)))
