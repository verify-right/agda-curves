{-# OPTIONS --safe --without-K #-}
-- A polynomial that is not a square satisfies `NonSquare`.
--
-- Setting. R is a commutative ring with decidable `a ≈ 0`, no zero divisors (`DecDomain`) and inverses of nonzero
-- elements, for instance a finite field. R[X] is `Polynomial.ListRing R`.
--
-- Result (`nonSquare`). If f ∈ R[X] is not g·g for any g, then f·u² = v² has no solution with u ≠ 0, which is
-- `Curves.StepanovNonvanishing.NonSquare f`. Neither monicity nor squarefreeness of f is needed. For f = h²s with s
-- squarefree, f·u² = v² gives s·(hu)² = v² and so s·w² = z², which forces s to be a square; the argument below
-- proves the general case directly.
--
-- Proof. Let f·u² = v² with u of degree m. Divide with remainder, v = q·u + r, deg r < m (`quotient-remainder`).
-- Put s = f·u − q·v. Then
--     s² − f·r² = (f − q²)·(f·u² − v²) = 0,
-- so (r, s) is again a solution (`descent`). If r = 0, then f·u² = q²·u² and cancelling u² gives f = q². Otherwise
-- deg r < deg u and strong induction on the degree of u applies. This is Euclid's algorithm run on the pair (u, v)
-- and avoids greatest common divisors, Bezout coefficients and unique factorisation.
--
-- Related: the classical statement that a polynomial whose square divides a square divides it, in
-- W. M. Schmidt, Equations over Finite Fields: An Elementary Approach, Ch. I.
open import Level using (_⊔_)
open import Algebra.Bundles using (CommutativeRing)
open import Curves.DecDomain using (DecDomain)
module Curves.MonicNonSquare {c ℓ} (R : CommutativeRing c ℓ) (Dom : DecDomain R) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Nat.Induction using (<-rec)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Product.Base using (Σ; _,_; ∃)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
import Polynomial.ListRing R as P
import Curves.PolynomialDegree R Dom as D
open import Curves.StepanovNonvanishing R Dom using (NonSquare)
open P using (Poly; coeff; _≈ₚ_; _+ₚ_; _*ₚ_; -ₚ_; _·_; at; coeffs)
private module R = CommutativeRing R
private module G = CommutativeRing P.polyRing
open import Relation.Binary.Reasoning.Setoid G.setoid
open R using (_≈_; 0#; 1#)
open import Polynomial.IntegerSolver P.polyRing using (solve; _:=_; _:+_; _:*_; :-_)

------------------------------------------------------------------------
-- Monomials.

-- e·X^k.
mono : ℕ → R.Carrier → Poly
mono zero e = e ∷ []
mono (suc k) e = 0# ∷ mono k e

mono-above : ∀ k e → D.Bound (mono k e) k
mono-above zero e (suc n) _ = R.refl
mono-above (suc k) e zero ()
mono-above (suc k) e (suc n) (s≤s lt) = mono-above k e n lt

-- Coefficient k + j of e·X^k·u is e·(coefficient j of u).
coeff-mono* : ∀ k e u j → coeff (mono k e *ₚ u) (k + j) ≈ e R.* coeff u j
coeff-mono* zero e u j = R.trans (P.coeff-+ (e · u) (0# ∷ []) j)
  (R.trans (R.+-cong (P.coeff-· e u j) (z j)) (R.+-identityʳ _))
  where
  z : ∀ j → coeff (0# ∷ []) j ≈ 0#
  z zero = R.refl
  z (suc j) = R.refl
coeff-mono* (suc k) e u j = R.trans (at (P.shift-* (mono k e) u) (suc (k + j))) (coeff-mono* k e u j)

------------------------------------------------------------------------
-- Division with remainder by a polynomial of degree m, over a field.

Below : Poly → ℕ → Set ℓ
Below p m = ∀ k → m ≤ k → coeff p k ≈ 0#

record Division (u v : Poly) (m : ℕ) : Set (c ⊔ ℓ) where
  constructor division
  field
    quotient remainder : Poly
    equation : v ≈ₚ quotient *ₚ u +ₚ remainder
    small : Below remainder m

-- One step. With a·b = 1 for the leading coefficient a of u, subtracting (c·b)·X^o·u, where c is the coefficient
-- o + m of v, removes that coefficient.
subtract : ∀ u m b → D.Bound u m → coeff u m R.* b ≈ 1# → ∀ o v → Below v (suc (o + m)) →
           Below (v +ₚ -ₚ (mono o (coeff v (o + m) R.* b) *ₚ u)) (o + m)
subtract u m b bu ab o v bv j le with ℕP.m≤n⇒m<n∨m≡n le
... | inj₁ lt = R.trans (P.coeff-+ v (-ₚ T*u) j)
  (R.trans (R.+-cong (bv j lt) (R.trans (P.coeff-neg T*u j) (R.-‿cong (D.above-* T u (mono-above o e) bu j lt))))
    (R.trans (R.+-identityˡ _) -0≈0))
  where
  e = coeff v (o + m) R.* b
  T = mono o e
  T*u = T *ₚ u
  -0≈0 : R.- 0# ≈ 0#
  -0≈0 = R.trans (R.sym (R.+-identityˡ _)) (R.-‿inverseʳ 0#)
... | inj₂ eq = ≡.subst (λ j → coeff (v +ₚ -ₚ (mono o (coeff v (o + m) R.* b) *ₚ u)) j ≈ 0#) eq
  (R.trans (P.coeff-+ v (-ₚ T*u) (o + m))
    (R.trans (R.+-cong R.refl (R.trans (P.coeff-neg T*u (o + m)) (R.-‿cong lead)))
             (R.-‿inverseʳ cv)))
  where
  cv = coeff v (o + m)
  T = mono o (cv R.* b)
  T*u = T *ₚ u
  lead : coeff T*u (o + m) ≈ cv
  lead = R.trans (coeff-mono* o (cv R.* b) u m)
    (R.trans (R.*-assoc cv b _)
      (R.trans (R.*-cong R.refl (R.trans (R.*-comm b _) ab)) (R.*-identityʳ cv)))

-- Division with remainder, by induction on the number o of steps.
quotRem : ∀ u m b → D.Bound u m → coeff u m R.* b ≈ 1# → ∀ o v → Below v (o + m) → Division u v m
quotRem u m b bu ab zero v bv = division [] v P.≈-refl bv
quotRem u m b bu ab (suc o) v bv = division (T +ₚ quotient d) (remainder d) eq (small d)
  where
  T = mono o (coeff v (o + m) R.* b)
  v′ = v +ₚ -ₚ (T *ₚ u)
  d = quotRem u m b bu ab o v′ (subtract u m b bu ab o v bv)
  open Division
  eq : v ≈ₚ (T +ₚ quotient d) *ₚ u +ₚ remainder d
  eq = G.trans (solve 2 (λ x y → x := (x :+ (:- y)) :+ y) G.refl v (T *ₚ u))
      (G.trans (P.+-cong (equation d) G.refl)
        (solve 4 (λ q u′ r t → (q :* u′ :+ r) :+ t :* u′ := (t :+ q) :* u′ :+ r) G.refl (quotient d) u (remainder d) T))

-- Every coefficient of a list beyond its length vanishes.
below-length : ∀ v → Below v (length v)
below-length [] k _ = R.refl
below-length (a ∷ v) zero ()
below-length (a ∷ v) (suc k) (s≤s le) = below-length v k le

-- Division by u of degree m over a field.
quotient-remainder : (∀ {a} → ¬ a ≈ 0# → ∃ λ b → a R.* b ≈ 1#) → ∀ {u m} → D.Degree u m → ∀ v → Division u v m
quotient-remainder inv {u} {m} Du v with inv (D.leading Du)
... | b , ab = quotRem u m b (D.above Du) ab (length v) v
  (λ k le → below-length v k (ℕP.≤-trans (ℕP.m≤m+n (length v) m) le))

------------------------------------------------------------------------
-- The descent step.

-- (u, v) ↦ (r, f·u − q·v) maps solutions of f·u² = v² to solutions.
descent : ∀ f q u v r → v ≈ₚ q *ₚ u +ₚ r → f *ₚ (u *ₚ u) ≈ₚ v *ₚ v →
          f *ₚ (r *ₚ r) ≈ₚ (f *ₚ u +ₚ -ₚ (q *ₚ v)) *ₚ (f *ₚ u +ₚ -ₚ (q *ₚ v))
descent f q u v r E H = G.sym (P.sub-zero (s *ₚ s) (f *ₚ (r *ₚ r)) zero′)
  where
  V = q *ₚ u +ₚ r
  s = f *ₚ u +ₚ -ₚ (q *ₚ v)
  W : f *ₚ (u *ₚ u) +ₚ -ₚ (V *ₚ V) ≈ₚ []
  W = G.trans (P.+-cong (G.trans H (G.*-cong E E)) G.refl) (P.sub-self (V *ₚ V))
  sV : s ≈ₚ f *ₚ u +ₚ -ₚ (q *ₚ V)
  sV = P.+-cong {f *ₚ u} G.refl (P.neg-cong {q *ₚ v} (G.*-cong {q} G.refl E))
  -- s² − f·r² = (f − q²)·(f·u² − V²) when v = V = q·u + r.
  zero′ : s *ₚ s +ₚ -ₚ (f *ₚ (r *ₚ r)) ≈ₚ []
  zero′ = begin
    s *ₚ s +ₚ -ₚ (f *ₚ (r *ₚ r))
      ≈⟨ P.+-cong (G.*-cong sV sV) G.refl ⟩
    sV₂ +ₚ -ₚ (f *ₚ (r *ₚ r))
      ≈⟨ solve 4 (λ f′ q′ u′ r′ →
           (f′ :* u′ :+ (:- (q′ :* (q′ :* u′ :+ r′)))) :* (f′ :* u′ :+ (:- (q′ :* (q′ :* u′ :+ r′))))
             :+ (:- (f′ :* (r′ :* r′)))
           := (f′ :+ (:- (q′ :* q′))) :* (f′ :* (u′ :* u′) :+ (:- ((q′ :* u′ :+ r′) :* (q′ :* u′ :+ r′)))))
           G.refl f q u r ⟩
    (f +ₚ -ₚ (q *ₚ q)) *ₚ (f *ₚ (u *ₚ u) +ₚ -ₚ (V *ₚ V))
      ≈⟨ G.*-cong {f +ₚ -ₚ (q *ₚ q)} G.refl W ⟩
    (f +ₚ -ₚ (q *ₚ q)) *ₚ []
      ≈⟨ G.zeroʳ (f +ₚ -ₚ (q *ₚ q)) ⟩
    [] ∎
    where
    sV₂ = (f *ₚ u +ₚ -ₚ (q *ₚ V)) *ₚ (f *ₚ u +ₚ -ₚ (q *ₚ V))

------------------------------------------------------------------------
-- Cancelling a nonzero factor.

cancel : ∀ a b c → ¬ D.Zero a → a *ₚ b ≈ₚ a *ₚ c → b ≈ₚ c
cancel a b c na e with D.zero-product a (b +ₚ -ₚ c) zp
  where
  zp : a *ₚ (b +ₚ -ₚ c) ≈ₚ []
  zp = begin
    a *ₚ (b +ₚ -ₚ c)       ≈⟨ P.*-sub a b c ⟩
    a *ₚ b +ₚ -ₚ (a *ₚ c)  ≈⟨ P.+-cong e G.refl ⟩
    a *ₚ c +ₚ -ₚ (a *ₚ c)  ≈⟨ P.sub-self (a *ₚ c) ⟩
    [] ∎
... | inj₁ za = ⊥-elim (na za)
... | inj₂ z = P.sub-zero b c z

------------------------------------------------------------------------
-- Main result.

Square : Poly → Set (c ⊔ ℓ)
Square f = Σ Poly λ g → f ≈ₚ g *ₚ g

-- Strong induction on the degree of u.
solution⇒square : (∀ {a} → ¬ a ≈ 0# → ∃ λ b → a R.* b ≈ 1#) → ∀ f m → ∀ u → D.Degree u m → ∀ v →
                  f *ₚ (u *ₚ u) ≈ₚ v *ₚ v → Square f
solution⇒square inv f m = <-rec (λ m → ∀ u → D.Degree u m → ∀ v → f *ₚ (u *ₚ u) ≈ₚ v *ₚ v → Square f) go m
  where
  go : ∀ m → (∀ {e} → e < m → ∀ u → D.Degree u e → ∀ v → f *ₚ (u *ₚ u) ≈ₚ v *ₚ v → Square f) →
       ∀ u → D.Degree u m → ∀ v → f *ₚ (u *ₚ u) ≈ₚ v *ₚ v → Square f
  go m IH u Du v H = finish (quotient-remainder inv Du v)
    where
    open Division
    finish : Division u v m → Square f
    finish Dv with D.view (remainder Dv)
    ... | D.zero-poly z = quotient Dv , (cancel (u *ₚ u) f (quotient Dv *ₚ quotient Dv)
          (D.integralₚ (D.degree-nonzero Du) (D.degree-nonzero Du)) eq)
      where
      q = quotient Dv
      vq : v ≈ₚ q *ₚ u
      vq = G.trans (equation Dv) (G.trans (P.+-cong G.refl z) (P.+-identityʳₚ _))
      eq : (u *ₚ u) *ₚ f ≈ₚ (u *ₚ u) *ₚ (q *ₚ q)
      eq = begin
        (u *ₚ u) *ₚ f             ≈⟨ G.*-comm (u *ₚ u) f ⟩
        f *ₚ (u *ₚ u)             ≈⟨ H ⟩
        v *ₚ v                    ≈⟨ G.*-cong vq vq ⟩
        (q *ₚ u) *ₚ (q *ₚ u)     ≈⟨ solve 2 (λ q′ u′ → (q′ :* u′) :* (q′ :* u′) := (u′ :* u′) :* (q′ :* q′)) G.refl q u ⟩
        (u *ₚ u) *ₚ (q *ₚ q)     ∎
    ... | D.degree e De = IH e<m (remainder Dv) De (f *ₚ u +ₚ -ₚ (quotient Dv *ₚ v)) (descent f (quotient Dv) u v (remainder Dv) (equation Dv) H)
      where
      e<m : e < m
      e<m with e ℕP.<? m
      ... | yes lt = lt
      ... | no ¬lt = ⊥-elim (D.leading De (small Dv e (ℕP.≮⇒≥ ¬lt)))

-- If f is not a square, f·u² = v² has no solution with u ≠ 0.
nonSquare : (∀ {a} → ¬ a ≈ 0# → ∃ λ b → a R.* b ≈ 1#) → ∀ f → (∀ g → ¬ (f ≈ₚ g *ₚ g)) → NonSquare f
nonSquare inv f nsq u v nz H with D.view u
... | D.zero-poly z = nz z
... | D.degree m Du with solution⇒square inv f m u Du v H
...   | g , eq = nsq g eq
