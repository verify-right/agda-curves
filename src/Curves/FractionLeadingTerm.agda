{-# OPTIONS --safe --without-K #-}
-- Leading terms for the ℤ-valued order of a fraction field: no cancellation among terms of distinct order.
--
-- Setting: the fraction field K and `ord` of `Curves.SuperellipticFunctionFieldFraction`.
-- Result (`leading`): if s₁, …, sₙ ∈ K (n ≥ 1) are non-zero with pairwise distinct `ord`, then Σ sᵢ ≠ 0,
-- ord (Σ sᵢ) ≤ ord sᵢ for all i, and ord (Σ sᵢ) = ord sᵢ for some i; that is, ord (Σ sᵢ) = minᵢ ord sᵢ.
-- This is the ℤ-valued, min-type counterpart of `Curves.WeightedBasisValuation.Leading.leading-term`, with the
-- same proof by induction on the list, using the strict triangle law `ord-strict`.
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Lemma 1.1.11.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (¬_; Dec)
open import Curves.WeightedBasisValuation using (Valuation)

module Curves.FractionLeadingTerm {c ℓ} (R : CommutativeRing c ℓ) (V : Valuation R)
  (dec : ∀ a → Dec (CommutativeRing._≈_ R a (CommutativeRing.0# R)))
  (1≉0 : ¬ CommutativeRing._≈_ R (CommutativeRing.1# R) (CommutativeRing.0# R))
  where

open import Level using (_⊔_)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ℤP
open import Data.Product.Base using (_×_; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_; _≢_)
open import Curves.SuperellipticFunctionFieldFraction R V dec 1≉0

private
  module R = CommutativeRing R
  module KR = CommutativeRing K

-- Σ_{s ∈ xs} v s in K.
sumBy : ∀ {a} {X : Set a} → (X → Frac) → List X → Frac
sumBy v [] = 0ᶠ
sumBy v (s ∷ ss) = v s +ᶠ sumBy v ss

Lead : ∀ {a} {X : Set a} → (X → Frac) → Frac → List X → Set (a ⊔ ℓ)
Lead v T xs = NonZero T × All (λ s → ord T ℤ.≤ ord (v s)) xs × Any (λ s → ord (v s) ≡ ord T) xs

private
  clash : ∀ {a} {X : Set a} (v : X → Frac) {k T xs} → All (λ e → k ≢ ord (v e)) xs → k ≡ T →
          Any (λ e → ord (v e) ≡ T) xs → ⊥
  clash v (p ∷ _) kT (here q) = p (P.trans kT (P.sym q))
  clash v (_ ∷ ps) kT (there a) = clash v ps kT a

  all-map : ∀ {a b} {X : Set a} {P Q : X → Set b} {xs} → (∀ {e} → P e → Q e) → All P xs → All Q xs
  all-map f [] = []
  all-map f (p ∷ ps) = f p ∷ all-map f ps

  any-map : ∀ {a b} {X : Set a} {P Q : X → Set b} {xs} → (∀ {e} → P e → Q e) → Any P xs → Any Q xs
  any-map f (here p) = here (f p)
  any-map f (there a) = there (any-map f a)

  -- z + 0 ≠ 0 and ord (z + 0) = ord z.
  plus-zero : ∀ z → NonZero z → NonZero (z +ᶠ 0ᶠ) × ord (z +ᶠ 0ᶠ) ≡ ord z
  plus-zero z nz = nz′ , P.sym (ord-cong (KR.sym (KR.+-identityʳ z)) nz)
    where
    nz′ : NonZero (z +ᶠ 0ᶠ)
    nz′ h = nz (R.trans (R.sym (R.trans (R.+-cong (R.*-identityʳ (num z)) (R.zeroˡ (den z))) (R.+-identityʳ (num z)))) h)

  -- Addition is commutative on non-zero elements and orders.
  swap : ∀ z w → NonZero (w +ᶠ z) → NonZero (z +ᶠ w) × ord (z +ᶠ w) ≡ ord (w +ᶠ z)
  swap z w nz = (λ h → nz (R.trans (R.+-comm _ _) h)) , P.sym (ord-cong (KR.+-comm w z) nz)

leading : ∀ {a} {X : Set a} (v : X → Frac) s ss → All (λ e → NonZero (v e)) (s ∷ ss) →
          AllPairs (λ a b → ord (v a) ≢ ord (v b)) (s ∷ ss) → Lead v (sumBy v (s ∷ ss)) (s ∷ ss)
leading v s [] (nzs ∷ []) _ with plus-zero (v s) nzs
... | nz , eq = nz , (ℤP.≤-reflexive eq ∷ []) , here (P.sym eq)
leading v s (t ∷ ts) (nzs ∷ nzt) (dist ∷ distt) with leading v t ts nzt distt
... | nzS′ , all≤ , any≡ with ℤP.<-cmp (ord (v s)) (ord (sumBy v (t ∷ ts)))
...   | tri< lt _ _ with ord-strict (v s) (sumBy v (t ∷ ts)) nzs nzS′ lt
...     | nzS , oS = nzS ,
          (ℤP.≤-reflexive oS ∷ all-map (λ le → ℤP.≤-trans (ℤP.≤-reflexive oS) (ℤP.≤-trans (ℤP.<⇒≤ lt) le)) all≤) ,
          here (P.sym oS)
leading v s (t ∷ ts) (nzs ∷ nzt) (dist ∷ distt) | nzS′ , all≤ , any≡ | tri≈ _ eq _ = ⊥-elim (clash v dist eq any≡)
leading v s (t ∷ ts) (nzs ∷ nzt) (dist ∷ distt) | nzS′ , all≤ , any≡ | tri> _ _ gt
  with ord-strict (sumBy v (t ∷ ts)) (v s) nzS′ nzs gt
... | nzS , oS with swap (v s) (sumBy v (t ∷ ts)) nzS
...   | nz , oeq = nz ,
          (ℤP.≤-trans (ℤP.≤-reflexive (P.trans oeq oS)) (ℤP.<⇒≤ gt) ∷
           all-map (λ le → ℤP.≤-trans (ℤP.≤-reflexive (P.trans oeq oS)) le) all≤) ,
          there (any-map (λ q → P.trans q (P.sym (P.trans oeq oS))) any≡)
