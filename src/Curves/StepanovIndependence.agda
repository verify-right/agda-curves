{-# OPTIONS --safe --without-K #-}
-- Independence of the powers f^(iE), 0 ≤ i < m, over the substituted polynomials, for q = mE + 1.
--
-- Setting. R is a commutative ring with decidable zero test and no zero divisors (`DecDomain`). R[X] is
-- `Polynomial.ListRing R`, R[X][Y] is `Polynomial.ListRing` of that ring, and for P ∈ R[X][Y],
-- P(X, X^q) is `Polynomial.XqDigits.subst q P`.
--
-- This module: the degree of a substituted polynomial. If P ∈ R[X][Y] has Y-degree l, its leading coefficient has
-- X-degree j < q, and all X-degrees are below q, then P(X, X^q) has degree l·q + j (`subst-degree`).
--
-- Source: the leading-term comparison used in Stepanov's method for y^m = f(x), W. M. Schmidt, Equations over
-- Finite Fields: An Elementary Approach, LNM 536, Ch. II.
open import Algebra.Bundles using (CommutativeRing)
open import Curves.DecDomain using (DecDomain)
module Curves.StepanovIndependence {c ℓ} (R : CommutativeRing c ℓ) (Dom : DecDomain R) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Nat.DivMod using (_divMod_; result)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Properties
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
import Polynomial.ListRing R as X
import Polynomial.ListRing X.polyRing as Y
import Polynomial.XqDigits R as D
import Curves.PolynomialDegree R Dom as D1
import Curves.PolynomialDegree X.polyRing D1.polyDomain as D2
private module R = CommutativeRing R

private
  below-lemma : ∀ quot l q r → r < q → quot < l → r + quot * q < l * q
  below-lemma quot l q r r<q q<l =
    ℕP.<-≤-trans (ℕP.+-monoˡ-< (quot * q) r<q) (ℕP.*-monoˡ-≤ q q<l)

  coeff-≡ : ∀ (p : X.Poly) {m n} → m ≡ n → X.coeff p m R.≈ X.coeff p n
  coeff-≡ p ≡.refl = R.refl

-- Leading term of P(X, X^q).
subst-degree : ∀ q P l j → j < q → D.Below q P → D2.Degree P l → D1.Degree (Y.coeff P l) j →
  D1.Degree (D.subst q P) (l * q + j)
subst-degree (suc q′) P l j j<q b DP DC = D1.degree-at lead above
  where
  q = suc q′
  lead : ¬ (X.coeff (D.subst q P) (l * q + j) R.≈ R.0#)
  lead z = D1.leading DC (R.trans (R.sym (D.digit q P l j j<q b)) z)

  digit-at : ∀ n quot r → r < q → n ≡ quot * q + r → X.coeff (D.subst q P) n R.≈ X.coeff (Y.coeff P quot) r
  digit-at n quot r r<q ≡.refl = D.digit q P quot r r<q b

  go : ∀ n quot r → r < q → n ≡ quot * q + r → l * q + j < n → X.coeff (D.subst q P) n R.≈ R.0#
  go n quot r r<q n≡ lt with ℕP.<-cmp quot l
  ... | tri> _ _ l<quot = R.trans (digit-at n quot r r<q n≡) (X.at (D2.above DP quot l<quot) r)
  ... | tri≈ _ ≡.refl _ = R.trans (digit-at n quot r r<q n≡) (D1.above DC r (ℕP.+-cancelˡ-< (l * q) j r (≡.subst (l * q + j <_) n≡ lt)))
  ... | tri< quot<l _ _ = ⊥-elim (ℕP.<-irrefl ≡.refl (ℕP.<-≤-trans (≡.subst (_< l * q) (≡.sym (≡.trans n≡ (ℕP.+-comm (quot * q) r))) (below-lemma quot l q r r<q quot<l)) (ℕP.≤-trans (ℕP.m≤m+n (l * q) j) (ℕP.<⇒≤ lt)) ))

  above : D1.Bound (D.subst q P) (l * q + j)
  above n lt with n divMod q
  ... | result quot rem eq = go n quot (toℕ rem) (Data.Fin.Properties.toℕ<n rem) (≡.trans eq (ℕP.+-comm (toℕ rem) (quot * q))) lt
