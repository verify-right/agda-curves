{-# OPTIONS --safe --without-K #-}
-- X-degree bounds of polynomials in R[X][Y] form a grading.
--
-- Setting. As in `Polynomial.XqDigits`: R[X] = `Polynomial.ListRing R` and R[X][Y] is `Polynomial.ListRing` of that
-- ring. `Bd t P` says that every coefficient Pⱼ ∈ R[X] has X-degree at most t, i.e. `Below (suc t) P`.
--
-- Result. Bd is closed under ≈ₚ, 0, +, −, products (the bounds add: `Bd-*`) and contains 1, so it is a
-- `Curves.GradedDeterminant.Grading` of R[X][Y]. Hence the determinant of an n × n matrix over R[X][Y] whose entries
-- have X-degree at most t has X-degree at most n·t (`det-Bd`), and `digits-unique` applies to it when n·t < q.
open import Algebra.Bundles using (CommutativeRing)
open import Curves.DecDomain using (DecDomain)
module Curves.XqBelow {c ℓ} (R : CommutativeRing c ℓ) (Dom : DecDomain R) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.List.Base using ([]; _∷_)
open import Data.Fin.Base using (Fin)
import Polynomial.ListRing R as X
import Polynomial.ListRing X.polyRing as Y
import Polynomial.XqDigits R as D
open import Matrix.Base (CommutativeRing.semiring (Y.polyRing)) using (Matrix)
import Curves.PolynomialDegree R Dom as D1
private module R = CommutativeRing R
private module S = CommutativeRing Y.polyRing
import Curves.GradedDeterminant Y.polyRing as G
open import Matrix.Determinant.Base Y.polyRing using (det)

-- Every coefficient has X-degree at most t.
Bd : ℕ → Y.Poly → Set ℓ
Bd t P = ∀ j → D1.Bound (Y.coeff P j) t

Bd-below : ∀ {t P} → Bd t P → D.Below (suc t) P
Bd-below b j i t<i = b j i t<i

Below-bd : ∀ {t P} → D.Below (suc t) P → Bd t P
Below-bd b j i t<i = b j i t<i

private
  bound-cong : ∀ {p q t} → p X.≈ₚ q → D1.Bound p t → D1.Bound q t
  bound-cong e b n lt = R.trans (R.sym (X.at e n)) (b n lt)

Bd-cong : ∀ {t P Q} → P Y.≈ₚ Q → Bd t P → Bd t Q
Bd-cong e b j = bound-cong (Y.at e j) (b j)

Bd-zero : ∀ {t} → Bd t []
Bd-zero j n lt = R.refl

Bd-+ : ∀ {t P Q} → Bd t P → Bd t Q → Bd t (P Y.+ₚ Q)
Bd-+ {P = P} {Q} bp bq j = bound-cong (X.≈-sym (Y.coeff-+ P Q j)) (λ n lt → R.trans (X.coeff-+ (Y.coeff P j) (Y.coeff Q j) n)
  (R.trans (R.+-cong (bp j n lt) (bq j n lt)) (R.+-identityˡ _)))

Bd-neg : ∀ {t P} → Bd t P → Bd t (Y.-ₚ P)
Bd-neg {P = P} b j = bound-cong (X.≈-sym (Y.coeff-neg P j)) (λ n lt → R.trans (X.coeff-neg (Y.coeff P j) n)
  (R.trans (R.-‿cong (b j n lt)) (R.trans (R.-‿cong R.refl) (neg0))))
  where
  neg0 : R.- R.0# R.≈ R.0#
  neg0 = R.trans (R.sym (R.+-identityˡ _)) (R.-‿inverseʳ R.0#)

-- Coefficients of the product are sums of products of coefficients.
Bd-· : ∀ {s t} a Q → D1.Bound a s → Bd t Q → Bd (s ℕ.+ t) (a Y.· Q)
Bd-· {s} {t} a Q ba bq j = bound-cong (X.≈-sym (Y.coeff-· a Q j)) (D1.above-* a (Y.coeff Q j) ba (bq j))

Bd-* : ∀ {s t} {P Q} → Bd s P → Bd t Q → Bd (s ℕ.+ t) (P Y.*ₚ Q)
Bd-* {s} {t} {[]} {Q} bp bq = Bd-zero
Bd-* {s} {t} {a ∷ P} {Q} bp bq = Bd-+ {P = a Y.· Q} {Q = [] ∷ P Y.*ₚ Q} (Bd-· a Q (bp zero) bq) rest
  where
  rest : Bd (s ℕ.+ t) ([] ∷ P Y.*ₚ Q)
  rest zero n lt = R.refl
  rest (suc j) = Bd-* {P = P} (λ i → bp (suc i)) bq j

Bd-mono : ∀ {s t P} → s ℕ.≤ t → Bd s P → Bd t P
Bd-mono s≤t b j n lt = b j n (ℕP.≤-<-trans s≤t lt)
  where import Data.Nat.Properties as ℕP

-- A constant a ∈ R[X] has the X-degree bound of a.
Bd-const : ∀ {t a} → D1.Bound a t → Bd t (Y.const a)
Bd-const b zero = b
Bd-const b (suc j) n lt = R.refl

Bd-one : Bd 0 S.1#
Bd-one = Bd-const (λ { zero () ; (suc n) _ → R.refl })

-- f ∈ R[X] as a polynomial in Y with constant coefficients has X-degree 0.
Bd-lift : ∀ f → Bd 0 (D.lift f)
Bd-lift [] j n lt = R.refl
Bd-lift (a ∷ f) zero (suc n) lt = R.refl
Bd-lift (a ∷ f) (suc j) = Bd-lift f j

grading : G.Grading ℓ
grading = record
  { B = Bd ; B-cong = λ {t} {P} {Q} e → Bd-cong {t} {P} {Q} e ; B-zero = λ {t} → Bd-zero {t}
  ; B-+ = λ {t} {P} {Q} → Bd-+ {t} {P} {Q} ; B-neg = λ {t} {P} → Bd-neg {t} {P}
  ; B-* = λ {s} {t} {P} {Q} → Bd-* {s} {t} {P} {Q} ; B-one = Bd-one }

-- A matrix over R[X][Y] with entries of X-degree at most t has determinant of X-degree at most n·t.
det-Bd : ∀ {n} t (A : Matrix n n) → (∀ i j → Bd t (A i j)) → Bd (n ℕ.* t) (det A)
det-Bd = G.det-graded grading
