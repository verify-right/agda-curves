{-# OPTIONS --safe --without-K #-}
-- A nonzero kernel of evaluation contains a monic element of least degree, which generates the kernel.
--
-- Setting. As in `Curves.EvalKernel`: A is a field (`isField`, `_≟_`, `inverse`), L is a commutative ring,
-- ρ : A → L a ring homomorphism, ξ ∈ L, and K_ξ = { p ∈ A[X] | p(ξ) = 0 }. Two decision procedures are assumed:
--   * `search`: A is finite, given as a decidable existential over A (for A = Fin q: `Data.Fin.Properties.any?`);
--   * `zeroL?`: equality with 0 in L is decidable.
--
-- Results.
--   * `least-from`: a decidable predicate P on ℕ with P k has a least witness n (no m < n satisfies P).
--   * `minimal`: if p₀ ∈ K_ξ is nonzero, there are d and g of length d such that h = monic g lies in K_ξ and every
--     r ∈ K_ξ with all coefficients of index ≥ d zero is zero.
--   * `principal`: every a ∈ K_ξ is a multiple of such an h.
--
-- Proof of `minimal`. Let P(n) say that some vector of length n + 1 whose last coefficient is nonzero, read as a
-- polynomial, lies in K_ξ. P(deg p₀) holds, so the least n with P(n) exists. Normalizing that polynomial p₁ by the inverse
-- of its leading coefficient gives h = monic g of degree n. If r ∈ K_ξ is nonzero with degree e, its truncation to
-- e + 1 coefficients witnesses P(e), so e ≥ n. Hence r is zero when its coefficients of index ≥ n vanish.
--
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter IV, §1 (every ideal of k[X] is principal,
-- by the division algorithm and a choice of an element of least degree).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_; _≥_; s≤s)
import Data.Nat.Properties as NP
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.Vec.Base as Vec using (Vec)
open import Data.List.Base using ([])
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable.Core using (_×?_; ¬?)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Binary.Definitions using (DecidableEquality; tri<; tri≈; tri>)

module Curves.EvalKernelMinimal {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (search : ∀ (P : A → Set) → (∀ a → Dec (P a)) → Dec (Σ A P))
  where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
import Algebra.Polynomial.Degree isField _≟_ as PD
import Algebra.Polynomial.Euclid isField _≟_ inverse as E
import Curves.EvalKernel isField _≟_ inverse as EK
open CommutativeRing Ring using (zeroʳ)

module Min {lc} (L : CommutativeRing lc 0ℓ) (ρ : A → CommutativeRing.Carrier L)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing Ring) (CommutativeRing.rawRing L) ρ)
  (zeroL? : ∀ x → Dec (CommutativeRing._≈_ L x (CommutativeRing.0# L)))
  where

  open import Polynomial.ListEval Ring L ρ hom using (evalφ; evalφ-·; evalφ-cong)
  open EK.Eval L ρ hom using (Kernel; coeff-beyond; generated)
  private module Lr = CommutativeRing L

  ------------------------------------------------------------------------
  -- Least witnesses of decidable predicates on ℕ.

  least-from : (P : ℕ → Set) → (∀ n → Dec (P n)) → ∀ k → P k →
    Σ ℕ (λ n → P n × ((m : ℕ) → m < n → ¬ P m))
  least-from P dec k pk = go k zero (λ m ()) (subst P (sym (NP.+-identityʳ k)) pk)
    where
    go : (f j : ℕ) → ((m : ℕ) → m < j → ¬ P m) → P (f + j) →
      Σ ℕ (λ n → P n × ((m : ℕ) → m < n → ¬ P m))
    go zero j nope pj = j , pj , nope
    go (suc f) j nope pjf with dec j
    ... | yes pj = j , pj , nope
    ... | no ¬pj = go f (suc j) nope′ (subst P (sym (NP.+-suc f j)) pjf)
      where
      nope′ : (m : ℕ) → m < suc j → ¬ P m
      nope′ m m<sj with m NP.≟ j
      ... | yes refl = ¬pj
      ... | no m≢j = nope m (NP.≤∧≢⇒< (NP.<⇒≤pred m<sj) m≢j)

  ------------------------------------------------------------------------
  -- Decidability of the search over coefficient vectors.

  decVec : ∀ k (Q : Vec A k → Set) → (∀ v → Dec (Q v)) → Dec (Σ (Vec A k) Q)
  decVec zero Q dec with dec Vec.[]
  ... | yes q = yes (Vec.[] , q)
  ... | no ¬q = no λ { (Vec.[] , q) → ¬q q }
  decVec (suc k) Q dec with search (λ a → Σ (Vec A k) (λ v → Q (a Vec.∷ v)))
      (λ a → decVec k (λ v → Q (a Vec.∷ v)) (λ v → dec (a Vec.∷ v)))
  ... | yes (a , v , q) = yes (a Vec.∷ v , q)
  ... | no ¬q = no λ { (a Vec.∷ v , q) → ¬q (a , v , q) }

  ------------------------------------------------------------------------
  -- Truncation of a polynomial of degree e to its first suc e coefficients.

  coeff-below : ∀ d (f : ℕ → A) i → i < d → coeff (Vec.toList (E.lowVec d f)) i ≡ f i
  coeff-below (suc d) f zero _ = refl
  coeff-below (suc d) f (suc i) (s≤s lt) = coeff-below d (λ n → f (suc n)) i lt

  truncation : ∀ {p e} → PD.Degree p e → Vec.toList (E.lowVec (suc e) (coeff p)) ≈ₚ p
  truncation {p} {e} D = coeffs lemma
    where
    lemma : ∀ i → coeff (Vec.toList (E.lowVec (suc e) (coeff p))) i ≡ coeff p i
    lemma i with NP.<-cmp i (suc e)
    ... | tri< lt _ _ = coeff-below (suc e) (coeff p) i lt
    ... | tri≈ _ eq _ = beyond (NP.≤-reflexive (sym eq))
      where beyond : suc e ≤ i → coeff (Vec.toList (E.lowVec (suc e) (coeff p))) i ≡ coeff p i
            beyond ge = trans (coeff-beyond (E.lowVec (suc e) (coeff p)) i ge) (sym (PD.Degree.above D i ge))
    ... | tri> _ _ gt = beyond (NP.<⇒≤ gt)
      where beyond : suc e ≤ i → coeff (Vec.toList (E.lowVec (suc e) (coeff p))) i ≡ coeff p i
            beyond ge = trans (coeff-beyond (E.lowVec (suc e) (coeff p)) i ge) (sym (PD.Degree.above D i ge))

  ------------------------------------------------------------------------
  -- Vectors of length suc n whose last coefficient is nonzero and whose polynomial lies in K_ξ.
  Qp : (ξ : Lr.Carrier) → (n : ℕ) → Vec A (suc n) → Set
  Qp ξ n v = Kernel ξ (Vec.toList v) × (coeff (Vec.toList v) n ≢ 𝟘)

  Pp : Lr.Carrier → ℕ → Set
  Pp ξ n = Σ (Vec A (suc n)) (Qp ξ n)

  decPp : ∀ ξ n → Dec (Pp ξ n)
  decPp ξ n = decVec (suc n) (Qp ξ n) (λ v → zeroL? (evalφ (Vec.toList v) ξ) ×? ¬? (coeff (Vec.toList v) n ≟ 𝟘))

  -- The truncation of a polynomial of degree d witnesses Pp d.
  witness : ∀ {ξ p d} → PD.Degree p d → Kernel ξ p → Pp ξ d
  witness {ξ} {p} {d} D kp = E.lowVec (suc d) (coeff p) ,
    (Lr.trans (evalφ-cong ξ (truncation D)) kp ,
     λ z → PD.Degree.leading D (trans (sym (coeff-below (suc d) (coeff p) d (NP.n<1+n d))) z))

  ------------------------------------------------------------------------
  -- The minimal generator.

  -- Let v be a witness at n with no witness below n. Then monic(v / c) generates K_ξ among polynomials of degree ≤ n.
  generator : ∀ {ξ n} (v : Vec A (suc n)) → Qp ξ n v → ((m : ℕ) → m < n → ¬ Pp ξ m) →
    Σ ℕ (λ d → Σ (Vec A d) (λ g → Kernel ξ (E.monic g) ×
      ((r : Poly) → Kernel ξ r → ((i : ℕ) → d ≤ i → coeff r i ≡ 𝟘) → r ≈ₚ [])))
  generator {ξ} {n} v (kv , nzv) least = n , g , kh , lp
    where
    p1 = Vec.toList v
    c = coeff p1 n
    ci = proj₁ (inverse c nzv)
    cc : c ⊗ ci ≡ 𝟙
    cc = proj₂ (inverse c nzv)
    f : ℕ → A
    f i = ci ⊗ coeff p1 i
    g : Vec A n
    g = E.lowVec n f

    hm : ∀ k → coeff (E.monic g) k ≡ coeff (ci · p1) k
    hm k with NP.<-cmp k n
    ... | tri< lt _ _ = trans (E.monic-below n f k lt) (sym (coeff-· ci p1 k))
    ... | tri≈ _ eq _ = subst (λ j → coeff (E.monic g) j ≡ coeff (ci · p1) j) (sym eq) at-n
      where
      at-n : coeff (E.monic g) n ≡ coeff (ci · p1) n
      at-n = trans (E.monic-top n f) (sym (trans (coeff-· ci p1 n) (trans (IsCommutativeRing.*-comm isField ci c) cc)))
    ... | tri> _ _ gt = trans (E.monic-above n f k gt)
      (sym (trans (coeff-· ci p1 k) (trans (cong (ci ⊗_) (coeff-beyond v k gt)) (zeroʳ ci))))

    hmon : E.monic g ≈ₚ (ci · p1)
    hmon = coeffs hm

    kh : Kernel ξ (E.monic g)
    kh = Lr.trans (evalφ-cong ξ hmon) (Lr.trans (evalφ-· ci p1 ξ) (Lr.trans (Lr.*-cong Lr.refl kv) (Lr.zeroʳ _)))

    lp : (r : Poly) → Kernel ξ r → ((i : ℕ) → n ≤ i → coeff r i ≡ 𝟘) → r ≈ₚ []
    lp r kr hi with PD.view r
    ... | PD.zero-poly z = z
    ... | PD.degree e Dr _ = ⊥-elim (least e (NP.≰⇒> (λ le → PD.Degree.leading Dr (hi e le)))
      (witness Dr kr))

  -- A nonzero kernel element has a monic generator of least degree.
  minimal : ∀ {ξ} {p₀} → Kernel ξ p₀ → ¬ (p₀ ≈ₚ []) →
    Σ ℕ (λ d → Σ (Vec A d) (λ g → Kernel ξ (E.monic g) ×
      ((r : Poly) → Kernel ξ r → ((i : ℕ) → d ≤ i → coeff r i ≡ 𝟘) → r ≈ₚ [])))
  minimal {ξ} {p₀} kp₀ nz with PD.view p₀
  ... | PD.zero-poly z = ⊥-elim (nz z)
  ... | PD.degree d D _ with least-from (Pp ξ) (decPp ξ) d (witness D kp₀)
  ... | n₀ , (v₀ , q₀) , least0 = generator v₀ q₀ least0

  -- Every a ∈ K_ξ is a multiple of the monic generator of least degree.
  principal : ∀ {ξ} {p₀} → Kernel ξ p₀ → ¬ (p₀ ≈ₚ []) →
    Σ ℕ (λ d → Σ (Vec A d) (λ g → Kernel ξ (E.monic g) ×
      ((a : Poly) → Kernel ξ a → ∃ λ w → a ≈ₚ w *ₚ E.monic g)))
  principal kp nz with minimal kp nz
  ... | d , g , kh , least = d , g , kh , λ a ka → generated g kh least a ka
