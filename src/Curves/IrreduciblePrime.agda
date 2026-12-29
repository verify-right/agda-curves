{-# OPTIONS --safe --without-K #-}
-- A polynomial p over a discrete field whose divisors of positive degree all have degree deg p is prime.
--
-- Setting. A is a field with decidable equality, F = A[X]. `Irr p d` says: every divisor g of p of positive degree has
-- degree at least d (so exactly d = deg p; such p is irreducible). A prime element p has the Euclid property
-- p ∣ xy ⇒ p ∣ x or p ∣ y.
-- Result (`euclid`). Irr p d with deg p = d ≥ 1 gives the Euclid property.
-- Proof. If p ∤ x, let g = gcd(p, x) = sp + tx (`Algebra.Polynomial.Euclid.gcd`). If g has positive degree it divides p, so
-- deg g = d and g is a unit multiple of p, hence p ∣ x. Otherwise g is a unit, 1 = u·p + v·x, and y = (uy + vw)·p when
-- xy = w·p. Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter IV, §1 and Chapter II, §5.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Curves.IrreduciblePrime {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙) where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
import Algebra.Polynomial.Degree isField _≟_ as PD
import Algebra.Polynomial.Euclid isField _≟_ inverse as E
import Curves.PolynomialDivision isField _≟_ inverse as PDiv
import LinearAlgebra.FieldIntegral isField inverse as FI
open import Algebra.Bundles using (CommutativeRing)
import Polynomial.IntegerSolver polyRing as P
import Polynomial.TruncatedChain Ring (λ a → a ≟ 𝟘) (λ a nz → inverse a nz) as TC
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid polyRing)
private module PDD = PD.Domain FI.integral
private module F = CommutativeRing Ring

Irr : Poly → ℕ → Set
Irr p d = ∀ g e → g ∣ p → PD.Degree g e → 1 ≤ e → d ≤ e

-- Constants multiply as in A.
const-mul : ∀ a b → const a *ₚ const b ≈ₚ const (a F.* b)
const-mul a b = TC.const-* a b

-- p = c·g with c ≠ 0: every multiple of g is a multiple of p.
unit-assoc : ∀ {p g c} → c ≢ 𝟘 → p ≈ₚ const c *ₚ g → ∀ {x} → g ∣ x → p ∣ x
unit-assoc {p} {g} {c} c≢0 e {x} (divides u eu) with inverse c c≢0
... | ci , cci = divides (u *ₚ const ci) (begin
  x                                  ≈⟨ eu ⟩
  u *ₚ g                             ≈⟨ *-congʳ u g≈ ⟩
  u *ₚ (const ci *ₚ p)               ≈⟨ P.solve 3 (λ u a p → u P.:* (a P.:* p) P.:= (u P.:* a) P.:* p) ≈-refl u (const ci) p ⟩
  (u *ₚ const ci) *ₚ p               ∎)
  where
  g≈ : g ≈ₚ const ci *ₚ p
  g≈ = begin
    g                                ≈⟨ ≈-sym (*-identityˡ g) ⟩
    const 𝟙 *ₚ g                     ≈⟨ *-cong (≈-sym (≈-trans (const-mul ci c) (TC.const-cong (trans (F.*-comm ci c) cci)))) ≈-refl ⟩
    (const ci *ₚ const c) *ₚ g       ≈⟨ *-assoc (const ci) (const c) g ⟩
    const ci *ₚ (const c *ₚ g)       ≈⟨ *-congʳ (const ci) (≈-sym e) ⟩
    const ci *ₚ p                    ∎

degree0-const : ∀ {g} (D : PD.Degree g 0) → g ≈ₚ const (coeff g 0)
degree0-const {g} D = coeffs λ { zero → refl ; (suc n) → PD.above D (suc n) (s≤s z≤n) }

-- If g = s·p + t·x is a nonzero constant, then p ∣ xy implies p ∣ y.
unit-case : ∀ {p x y s t g} → PD.Degree g 0 → g ≈ₚ s *ₚ p +ₚ t *ₚ x → p ∣ x *ₚ y → p ∣ y
unit-case {p} {x} {y} {s} {t} {g} Dg eg (divides w ew) with inverse (coeff g 0) (PD.leading Dg)
... | ci , cci = divides (u *ₚ y +ₚ v *ₚ w) (begin
  y                                  ≈⟨ ≈-sym (*-identityˡ y) ⟩
  const 𝟙 *ₚ y                       ≈⟨ *-cong one ≈-refl ⟩
  (u *ₚ p +ₚ v *ₚ x) *ₚ y            ≈⟨ P.solve 5 (λ u p v x y → (u P.:* p P.:+ v P.:* x) P.:* y P.:= u P.:* y P.:* p P.:+ v P.:* (x P.:* y)) ≈-refl u p v x y ⟩
  u *ₚ y *ₚ p +ₚ v *ₚ (x *ₚ y)       ≈⟨ +-cong ≈-refl (*-congʳ v ew) ⟩
  u *ₚ y *ₚ p +ₚ v *ₚ (w *ₚ p)       ≈⟨ P.solve 5 (λ u y v w p → u P.:* y P.:* p P.:+ v P.:* (w P.:* p) P.:= (u P.:* y P.:+ v P.:* w) P.:* p) ≈-refl u y v w p ⟩
  (u *ₚ y +ₚ v *ₚ w) *ₚ p            ∎)
  where
  u = const ci *ₚ s
  v = const ci *ₚ t
  one : const 𝟙 ≈ₚ u *ₚ p +ₚ v *ₚ x
  one = begin
    const 𝟙                          ≈⟨ ≈-sym (TC.const-cong (trans (F.*-comm ci (coeff g 0)) cci) ) ⟩
    const (ci F.* coeff g 0)         ≈⟨ ≈-sym (const-mul ci (coeff g 0)) ⟩
    const ci *ₚ const (coeff g 0)    ≈⟨ *-congʳ (const ci) (≈-sym (degree0-const Dg)) ⟩
    const ci *ₚ g                    ≈⟨ *-congʳ (const ci) eg ⟩
    const ci *ₚ (s *ₚ p +ₚ t *ₚ x)  ≈⟨ P.solve 5 (λ a s p t x → a P.:* (s P.:* p P.:+ t P.:* x) P.:= (a P.:* s) P.:* p P.:+ (a P.:* t) P.:* x) ≈-refl (const ci) s p t x ⟩
    u *ₚ p +ₚ v *ₚ x                ∎

-- A divisor of p that is at least as long as p is a unit multiple of p.
unit-factor : ∀ {p d g e k} → PD.Degree p d → PD.Degree g e → p ≈ₚ k *ₚ g → d ≤ e →
  Σ A λ c → c ≢ 𝟘 × p ≈ₚ const c *ₚ g
unit-factor {p} {d} {g} {e} {k} Dp Dg pk d≤e with PD.view k
... | PD.zero-poly z = ⊥-elim (PD.degree-nonzero Dp (≈-trans pk (≈-trans (*-cong z ≈-refl) ≈-refl)))
... | PD.degree j Dk _ with PD.degree-unique (PD.degree-cong pk Dp) (PDD.degree-* Dk Dg)
...   | de = coeff k 0 , PD.leading Dk0 , ≈-trans pk (*-cong (degree0-const Dk0) ≈-refl)
  where
  j0 : j ≡ 0
  j0 = NP.n≤0⇒n≡0 (NP.+-cancelʳ-≤ e j 0 (NP.≤-trans (NP.≤-reflexive (sym de)) d≤e))
  Dk0 : PD.Degree k 0
  Dk0 = subst (PD.Degree k) j0 Dk

-- The Euclid property.
euclid : ∀ {p d} → PD.Degree p d → 1 ≤ d → Irr p d → ∀ x y → p ∣ x *ₚ y → p ∣ x ⊎ p ∣ y
euclid {p} {d} Dp 1≤d irr x y pxy with PDiv.dec∣ p x (PD.degree-nonzero Dp)
... | yes px = inj₁ px
... | no ¬px = inj₂ (go (E.gcd p x))
  where
  go : E.GCD p x → p ∣ y
  go G with PD.view (E.GCD.g G)
  ... | PD.zero-poly z = ⊥-elim (PD.degree-nonzero Dp (≈-trans (_∣_.equation (E.GCD.left G))
        (≈-trans (*-congʳ (_∣_.quotient (E.GCD.left G)) z) (*-zeroʳ (_∣_.quotient (E.GCD.left G))))))
  ... | PD.degree zero Dg _ = unit-case {p} {x} {y} {E.GCD.s G} {E.GCD.t G} {E.GCD.g G} Dg (E.GCD.bezout G) pxy
  ... | PD.degree (suc e) Dg _ = ⊥-elim (¬px (unit-assoc {p} {E.GCD.g G} c≢0 peq (E.GCD.right G)))
    where
    dvd = E.GCD.left G
    k = _∣_.quotient dvd
    pk : p ≈ₚ k *ₚ E.GCD.g G
    pk = _∣_.equation dvd
    fac = unit-factor {p} {d} {E.GCD.g G} {suc e} {k} Dp Dg pk (irr (E.GCD.g G) (suc e) dvd Dg (s≤s z≤n))
    c≢0 = proj₁ (proj₂ fac)
    peq = proj₂ (proj₂ fac)
