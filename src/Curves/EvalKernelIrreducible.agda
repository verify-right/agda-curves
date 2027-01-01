{-# OPTIONS --safe --without-K #-}
-- The least-degree generator of a nonzero kernel of evaluation is irreducible.
--
-- Setting. As in `Curves.EvalKernelMinimal` (field A with `search`, decidable zero test `zeroL?` in L, evaluation
-- ρ : A → L at ξ). In addition L has no zero divisors (`noZD`: x·y = 0 implies x = 0 or y = 0), so that
-- evaluation at ξ is a homomorphism into a domain. `nontrivial` : 1 ≠ 0 in A.
--
-- Result (`irreducible`). For a nonzero p₀ ∈ K_ξ there are d and g of length d such that monic g ∈ K_ξ and
-- `Curves.IrreduciblePrime.Irr (monic g) d`: every factor g′ of monic g of degree e ≥ 1 has e ≥ d.
--
-- Proof. Let monic g = k·g′ with deg g′ = e < d. Then deg k = d − e < d, and evalφ(monic g) ξ = 0 gives
-- evalφ k ξ = 0 or evalφ g′ ξ = 0 (no zero divisors). Each of k, g′ is then a nonzero element of K_ξ with
-- all coefficients of index ≥ d zero, contradicting the least-degree property of `Curves.EvalKernelMinimal`.
--
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter IV, §1 (a polynomial over a field
-- that generates a prime ideal of minimal degree is irreducible).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Vec.Base as Vec using (Vec)
open import Data.List.Base using ([])
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; subst)
open import Relation.Binary.Definitions using (DecidableEquality; tri<; tri≈; tri>)
open import Level using (0ℓ)

module Curves.EvalKernelIrreducible {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (search : ∀ (P : A → Set) → (∀ a → Dec (P a)) → Dec (Σ A P))
  where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
import Algebra.Polynomial.Degree isField _≟_ as PD
import Algebra.Polynomial.Euclid isField _≟_ inverse as E
import Curves.IrreduciblePrime isField _≟_ inverse as IP
import Curves.EvalKernel isField _≟_ inverse as EK
import Curves.EvalKernelMinimal isField _≟_ inverse search as EKM
import LinearAlgebra.FieldIntegral isField inverse as FI
private module PDD = PD.Domain FI.integral

-- The monic polynomial of a vector of length d has degree d.
monic-degree : ∀ {d} (v : Vec A d) → PD.Degree (E.monic v) d
monic-degree Vec.[] = PD.degree-at nontrivial (λ { (suc m) _ → refl })
monic-degree (a Vec.∷ v) = PD.shift (monic-degree v)

module Irr {lc} (L : CommutativeRing lc 0ℓ) (ρ : A → CommutativeRing.Carrier L)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing Ring) (CommutativeRing.rawRing L) ρ)
  (zeroL? : ∀ x → Dec (CommutativeRing._≈_ L x (CommutativeRing.0# L)))
  (noZD : ∀ x y → CommutativeRing._≈_ L (CommutativeRing._*_ L x y) (CommutativeRing.0# L) →
    CommutativeRing._≈_ L x (CommutativeRing.0# L) ⊎ CommutativeRing._≈_ L y (CommutativeRing.0# L))
  where

  open import Polynomial.ListEval Ring L ρ hom using (evalφ; evalφ-*; evalφ-cong)
  open EK.Eval L ρ hom using (Kernel)
  open EKM.Min L ρ hom zeroL? using (minimal)
  private module Lr = CommutativeRing L

  -- A factor of a product in K_ξ lies in K_ξ (L has no zero divisors).
  factor-in-K : ∀ {ξ} p q → Kernel ξ (p *ₚ q) → Kernel ξ p ⊎ Kernel ξ q
  factor-in-K {ξ} p q kpq = noZD (evalφ p ξ) (evalφ q ξ) (Lr.trans (Lr.sym (evalφ-* p q ξ)) kpq)

  -- A nonzero element of K_ξ with degree below d contradicts the least-degree property.
  below-contra : ∀ {ξ d r e} → ((s : Poly) → Kernel ξ s → ((i : ℕ) → d ≤ i → coeff s i ≡ 𝟘) → s ≈ₚ []) →
    Kernel ξ r → PD.Degree r e → e < d → ⊥
  below-contra {ξ} {d} {r} {e} least kr Dr e<d =
    PD.degree-nonzero Dr (least r kr (λ i d≤i → PD.Degree.above Dr i (NP.<-≤-trans e<d d≤i)))

  -- If monic g = k·g′ with deg g′ = e < d and 1 ≤ e, then k or g′ is a nonzero kernel element of degree below d.
  cofactor-contra : ∀ {ξ d e h g′} → Kernel ξ h →
    ((s : Poly) → Kernel ξ s → ((i : ℕ) → d ≤ i → coeff s i ≡ 𝟘) → s ≈ₚ []) →
    PD.Degree h d → g′ ∣ h → PD.Degree g′ e → 1 ≤ e → e < d → ⊥
  cofactor-contra {ξ} {d} {e} {h} {g′} kh least Dh dvd Dg′ 1≤e e<d with PD.view (_∣_.quotient dvd)
  ... | PD.zero-poly z = PD.degree-nonzero Dh (≈-trans (_∣_.equation dvd) (≈-trans (*-cong z ≈-refl) ≈-refl))
  ... | PD.degree dk Dk _ with PD.degree-unique (PD.degree-cong (_∣_.equation dvd) Dh) (PDD.degree-* Dk Dg′)
  ...   | de with factor-in-K (_∣_.quotient dvd) g′ (Lr.trans (Lr.sym (evalφ-cong ξ (_∣_.equation dvd))) kh)
  ...     | inj₁ kk = below-contra least kk Dk dk<d
    where
    dk<d : dk < d
    dk<d = subst (λ x → dk < x) (sym de) (NP.m<m+n dk 1≤e)
  ...     | inj₂ kg = below-contra least kg Dg′ e<d

  -- The least-degree generator of K_ξ is irreducible.
  least-irr : ∀ {ξ d} (g : Vec A d) → Kernel ξ (E.monic g) →
    ((r : Poly) → Kernel ξ r → ((i : ℕ) → d ≤ i → coeff r i ≡ 𝟘) → r ≈ₚ []) →
    IP.Irr (E.monic g) d
  least-irr {ξ} {d} g kh least g′ e dvd Dg′ 1≤e with NP.<-cmp e d
  ... | tri> _ _ d<e = NP.<⇒≤ d<e
  ... | tri≈ _ e≡d _ = NP.≤-reflexive (sym e≡d)
  ... | tri< e<d _ _ = ⊥-elim (cofactor-contra kh least (monic-degree g) dvd Dg′ 1≤e e<d)

  -- The minimal generator of a nonzero kernel element is irreducible.
  irreducible : ∀ {ξ p₀} → Kernel ξ p₀ → ¬ (p₀ ≈ₚ []) →
    Σ ℕ (λ d → Σ (Vec A d) (λ g → Kernel ξ (E.monic g) × IP.Irr (E.monic g) d))
  irreducible kp nz with minimal kp nz
  ... | d , g , kh , least = d , g , kh , least-irr g kh least
