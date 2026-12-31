{-# OPTIONS --safe --without-K #-}
-- Leading terms in a ring with a pole-order function: no cancellation among terms of distinct order.
--
-- Interface.  `Valuation R` is an additive (negative) strict ultrametric order function ν on an integral domain R:
--   ν(a·b) = ν a + ν b   and   ν a < ν b  ⇒  a + b ≠ 0 and ν(a + b) = ν b      (a, b ≠ 0).
-- Pole orders of functions on a curve at a fixed point are an example (ν f = −ord_P f).  Nothing about monomials
-- or about ⟨m, d⟩ is assumed.
--
-- Result (`leading-term`).  If s₁,…,s_n ∈ R (n ≥ 1) are non-zero with pairwise distinct ν, then
-- Σ sᵢ ≠ 0, ν(Σ sᵢ) = max ν sᵢ, and the maximum is attained.  This is the usual argument that a linear
-- combination of elements of distinct pole order has the largest of these orders (e.g. Stichtenoth,
-- "Algebraic Function Fields and Codes", 2nd ed., GTM 254, Lemma 1.1.11 / Prop. 1.1.10(b),(c), strict triangle inequality).
module Curves.WeightedBasisValuation where

open import Level using (Level; _⊔_; suc)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.Bundles using (Setoid)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _<_; _≤_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_; _≢_; refl)

record Valuation {c ℓ} (R : CommutativeRing c ℓ) : Set (c ⊔ ℓ) where
  open CommutativeRing R renaming (_+_ to _⊞_; _*_ to _⊠_)
  field
    ν : Carrier → ℕ
    ν-cong : ∀ {a b} → a ≈ b → ν a ≡ ν b
    *-nonzero : ∀ {a b} → ¬ (a ≈ 0#) → ¬ (b ≈ 0#) → ¬ (a ⊠ b ≈ 0#)
    ν-* : ∀ {a b} → ¬ (a ≈ 0#) → ¬ (b ≈ 0#) → ν (a ⊠ b) ≡ ν a + ν b
    +-strict : ∀ {a b} → ¬ (a ≈ 0#) → ¬ (b ≈ 0#) → ν a < ν b → ¬ (a ⊞ b ≈ 0#) × ν (a ⊞ b) ≡ ν b

module Leading {c ℓ} (R : CommutativeRing c ℓ) (V : Valuation R) where
  open CommutativeRing R renaming (_+_ to _⊞_; _*_ to _⊠_)
  open Valuation V
  private
    nz : Carrier → Set ℓ
    nz a = ¬ (a ≈ 0#)

  -- Σ_{s ∈ xs} v s.
  sumBy : ∀ {a} {X : Set a} → (X → Carrier) → List X → Carrier
  sumBy v [] = 0#
  sumBy v (s ∷ ss) = v s ⊞ sumBy v ss

  -- The conclusion of the induction: Σ ≠ 0, every term has order ≤ ν Σ, and some term attains it.
  Lead : ∀ {a} {X : Set a} → (X → Carrier) → Carrier → List X → Set (a ⊔ ℓ)
  Lead v T xs = nz T × All (λ s → ν (v s) ≤ ν T) xs × Any (λ s → ν (v s) ≡ ν T) xs

  private
    ≉-cong : ∀ {a b} → a ≈ b → nz a → nz b
    ≉-cong a≈b na b≈0 = na (trans a≈b b≈0)

    clash : ∀ {a} {X : Set a} (v : X → Carrier) {k T xs} → All (λ e → k ≢ ν (v e)) xs → k ≡ T →
            Any (λ e → ν (v e) ≡ T) xs → ⊥
    clash v (p ∷ _) kT (here q) = p (P.trans kT (P.sym q))
    clash v (_ ∷ ps) kT (there a) = clash v ps kT a

    all-≤ : ∀ {a b} {X : Set a} {P Q : X → Set b} {xs} → (∀ {e} → P e → Q e) → All P xs → All Q xs
    all-≤ f [] = []
    all-≤ f (p ∷ ps) = f p ∷ all-≤ f ps

    any-≡ : ∀ {a b} {X : Set a} {P Q : X → Set b} {xs} → (∀ {e} → P e → Q e) → Any P xs → Any Q xs
    any-≡ f (here p) = here (f p)
    any-≡ f (there a) = there (any-≡ f a)

  leading-term : ∀ {a} {X : Set a} (v : X → Carrier) s ss → All (λ e → nz (v e)) (s ∷ ss) →
                 AllPairs (λ a b → ν (v a) ≢ ν (v b)) (s ∷ ss) → Lead v (sumBy v (s ∷ ss)) (s ∷ ss)
  leading-term v s [] (nzs ∷ []) _ =
    ≉-cong (sym (+-identityʳ (v s))) nzs ,
    (≤-reflexive′ ∷ []) , here ν≡
    where
    ν≡ : ν (v s) ≡ ν (v s ⊞ 0#)
    ν≡ = P.sym (ν-cong (+-identityʳ (v s)))
    ≤-reflexive′ = NP.≤-reflexive ν≡
  leading-term v s (t ∷ ts) (nzs ∷ nzt) (dist ∷ distt) with leading-term v t ts nzt distt
  ... | nzS′ , all≤ , any≡ with NP.<-cmp (ν (v s)) (ν (sumBy v (t ∷ ts)))
  ...   | tri< lt _ _ = case-< lt
    where
    S′ = sumBy v (t ∷ ts)
    case-< : ν (v s) < ν S′ → Lead v (v s ⊞ S′) (s ∷ t ∷ ts)
    case-< lt with +-strict nzs nzS′ lt
    ... | nzS , νS =
      nzS ,
      (P.subst (ν (v s) ≤_) (P.sym νS) (NP.<⇒≤ lt) ∷
        all-≤ {P = λ e → ν (v e) ≤ ν S′} {Q = λ e → ν (v e) ≤ ν (v s ⊞ S′)} (λ {e} le → P.subst (ν (v e) ≤_) (P.sym νS) le) all≤) ,
      there (any-≡ {P = λ e → ν (v e) ≡ ν S′} {Q = λ e → ν (v e) ≡ ν (v s ⊞ S′)} (λ {e} q → P.trans q (P.sym νS)) any≡)
  ...   | tri≈ _ eq _ = ⊥-elim (clash v dist eq any≡)
  ...   | tri> _ _ gt = case-> gt
    where
    S′ = sumBy v (t ∷ ts)
    case-> : ν S′ < ν (v s) → Lead v (v s ⊞ S′) (s ∷ t ∷ ts)
    case-> gt with +-strict nzS′ nzs gt
    ... | nzS , νS =
      ≉-cong (sym comm) nzS ,
      (NP.≤-reflexive (P.sym νS″) ∷
        all-≤ {P = λ e → ν (v e) ≤ ν S′} {Q = λ e → ν (v e) ≤ ν (v s ⊞ S′)}
          (λ {e} le → P.subst (ν (v e) ≤_) (P.sym νS″) (NP.≤-trans le (NP.<⇒≤ gt))) all≤) ,
      here (P.sym νS″)
      where
      comm = +-comm (v s) S′
      νS″ : ν (v s ⊞ S′) ≡ ν (v s)
      νS″ = P.trans (ν-cong comm) νS
