{-# OPTIONS --safe --without-K #-}
-- Leading terms of a finite family in a fraction field, with zero terms allowed.
--
-- Setting: the fraction field K and `ord` of `Curves.SuperellipticFunctionFieldFraction`.  For g : Fin k → K:
--   `zero-sum`   if every g j = 0 then Σ g = 0;
--   `min-sum`    if some g j ≠ 0 and the non-zero g j have pairwise distinct `ord` (`Distinct`), then Σ g ≠ 0,
--                ord (Σ g) ≤ ord (g j) for every non-zero g j, and equality holds for one of them:
--                ord (Σ g) = min {ord (g j) : g j ≠ 0}.
-- `Curves.FractionLeadingTerm.leading` is the same statement for lists of non-zero terms; this version indexes by
-- Fin k and drops the zero terms itself, which is the form needed for coordinates in a basis.
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Lemma 1.1.11.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Curves.WeightedBasisValuation using (Valuation)

module Curves.FractionLeadingFin {c ℓ} (R : CommutativeRing c ℓ) (V : Valuation R)
  (dec : ∀ a → Dec (CommutativeRing._≈_ R a (CommutativeRing.0# R)))
  (1≉0 : ¬ CommutativeRing._≈_ R (CommutativeRing.1# R) (CommutativeRing.0# R))
  where

open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (any?; suc-injective)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ℤP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬?)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_; _≢_)
open import Curves.SuperellipticFunctionFieldFraction R V dec 1≉0
open Valuation V using (*-nonzero)

private
  module R = CommutativeRing R
  module KR = CommutativeRing K

open import Algebra.Properties.Monoid.Sum KR.+-monoid using () renaming (sum to sumK)

-- Non-zero is invariant under ≈.
nz-transfer : ∀ {z w} → z ≈ᶠ w → NonZero z → NonZero w
nz-transfer {z} {w} e nz h = *-nonzero nz (den≉0 w) (R.trans (cross e) (R.trans (R.*-congʳ h) (R.zeroˡ (den z))))

zero-sum : ∀ {k} (g : Fin k → Frac) → (∀ j → num (g j) R.≈ R.0#) → sumK g ≈ᶠ 0ᶠ
zero-sum {zero} g h = KR.refl
zero-sum {suc k} g h = KR.trans (KR.+-cong (zero-num {g zero} (h zero)) (zero-sum (λ j → g (suc j)) (λ j → h (suc j)))) (KR.+-identityʳ 0ᶠ)

Distinct : ∀ {k} → (Fin k → Frac) → Set ℓ
Distinct g = ∀ i j → i ≢ j → NonZero (g i) → NonZero (g j) → ord (g i) ≢ ord (g j)

MinOf : ∀ {k} → (Fin k → Frac) → Frac → Set ℓ
MinOf {k} g S = NonZero S × (∀ j → NonZero (g j) → ord S ℤ.≤ ord (g j)) × Σ (Fin k) λ j → NonZero (g j) × ord (g j) ≡ ord S

private
  -- Transport a MinOf along S ≈ S′.
  move : ∀ {k} (g : Fin k → Frac) {S S′} → S ≈ᶠ S′ → MinOf g S → MinOf g S′
  move g {S} e (nz , le , j , nj , eq) = nz-transfer e nz ,
    (λ i ni → ℤP.≤-trans (ℤP.≤-reflexive (P.sym (ord-cong e nz))) (le i ni)) ,
    j , nj , P.trans eq (ord-cong e nz)

min-sum : ∀ {k} (g : Fin k → Frac) → Distinct g → Σ (Fin k) (λ j → NonZero (g j)) → MinOf g (sumK g)
min-sum {zero} g _ (() , _)
min-sum {suc k} g dist wit with any? (λ j → ¬? (dec (num (g (suc j)))))
... | no none = move g (KR.sym (KR.trans (KR.+-congˡ {g zero} (zero-sum t tz)) (KR.+-identityʳ (g zero))))
        (nz0 , le , zero , nz0 , P.refl)
  where
  t = λ j → g (suc j)
  tz : ∀ j → num (t j) R.≈ R.0#
  tz j with dec (num (t j))
  ... | yes z = z
  ... | no nz = ⊥-elim (none (j , nz))
  pick : Σ (Fin (suc k)) (λ j → NonZero (g j)) → NonZero (g zero)
  pick (zero , nz) = nz
  pick (suc j , nz) = ⊥-elim (nz (tz j))
  nz0 : NonZero (g zero)
  nz0 = pick wit
  le : ∀ j → NonZero (g j) → ord (g zero) ℤ.≤ ord (g j)
  le zero _ = ℤP.≤-refl
  le (suc j) nj = ⊥-elim (nj (tz j))
... | yes some with min-sum (λ j → g (suc j)) (λ i j i≢j → dist (suc i) (suc j) (λ q → i≢j (suc-injective q))) some
...   | nzT , leT , j′ , nj′ , eqT with dec (num (g zero))
...     | yes z0 = move g (KR.sym (KR.trans (KR.+-congʳ {T} (zero-num {g zero} z0)) (KR.+-identityˡ T)))
            (nzT , le , suc j′ , nj′ , eqT)
  where
  T = sumK (λ j → g (suc j))
  le : ∀ j → NonZero (g j) → ord T ℤ.≤ ord (g j)
  le zero n0 = ⊥-elim (n0 z0)
  le (suc j) nj = leT j nj
...     | no n0 with ℤP.<-cmp (ord (g zero)) (ord (sumK (λ j → g (suc j))))
...       | tri≈ _ eq _ = ⊥-elim (dist zero (suc j′) (λ ()) n0 nj′ (P.trans eq (P.sym eqT)))
...       | tri< lt _ _ with ord-strict (g zero) (sumK (λ j → g (suc j))) n0 nzT lt
...         | nzS , oS = nzS , le , zero , n0 , P.sym oS
  where
  le : ∀ j → NonZero (g j) → ord (g zero +ᶠ sumK (λ j → g (suc j))) ℤ.≤ ord (g j)
  le zero _ = ℤP.≤-reflexive oS
  le (suc j) nj = ℤP.≤-trans (ℤP.≤-reflexive oS) (ℤP.≤-trans (ℤP.<⇒≤ lt) (leT j nj))
min-sum {suc k} g dist wit | yes some | nzT , leT , j′ , nj′ , eqT | no n0 | tri> _ _ gt
  with ord-strict (sumK (λ j → g (suc j))) (g zero) nzT n0 gt
... | nzS , oS = move g (KR.+-comm T (g zero)) (nzS , le , suc j′ , nj′ , P.trans eqT (P.sym oS))
  where
  T = sumK (λ j → g (suc j))
  le : ∀ j → NonZero (g j) → ord (T +ᶠ g zero) ℤ.≤ ord (g j)
  le zero _ = ℤP.≤-trans (ℤP.≤-reflexive oS) (ℤP.<⇒≤ gt)
  le (suc j) nj = ℤP.≤-trans (ℤP.≤-reflexive oS) (leT j nj)
