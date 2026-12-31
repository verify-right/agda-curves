{-# OPTIONS --safe --without-K #-}
-- The two-map Bombieri–Stepanov bound  N_affine + 1 ≤ q + (2g+1)·s  for q = s², s > (g+1)².
--
-- Data. F = Fin q with q = s·s. A commutative F-algebra R with a pole-order function ν vanishing on constants and
-- pole spaces of dimension k + 1 − g (`Curves.TwoMapPoleSpace.Basis`), in which x ↦ x^s is additive (s a power of
-- the characteristic). F-points are F-algebra maps R → F.
--
-- Result (`bound`). For n points separated by functions of R,  n + 1 ≤ q + (2g+1)·s.
--
-- Proof. With ℓ, b from `Curves.TwoMapParameters` and bases u of L(ℓ), v of L(b), take two maps on coefficient
-- arrays c:
--     A(c) = Σ c u^s v   ∈ L(sℓ + b),            B(c) = Σ c u^s v^q.
-- A has a nonzero kernel by dimension. B is injective: the orders s·a + q·b′ with a ≤ ℓ < s are distinct. At every
-- F-point v^q = v, so B(c) and A(c) take the same values. And B(c) = h^s for h = Σ c^s u v^s. So for c ∈ ker A,
-- c ≠ 0, the function h is non-zero and vanishes at all points; `zeros≤order` gives n ≤ ν h, and
-- s·ν h = ν B(c) ≤ sℓ + qb. No multiplicities of zeros are needed.
--
-- One map cannot serve both purposes: A has a kernel, so it is not injective.
--
-- Sources: S. A. Stepanov, "On the number of points of a hyperelliptic curve over a finite prime field", Izv.
-- Akad. Nauk SSSR Ser. Mat. 33 (1969) 1171–1181; E. Bombieri, Séminaire Bourbaki 1972/73, Exp. 430,
-- Theorem 1, https://www.numdam.org/item/SB_1972-1973__15__234_0/ (constant q + 1 + (2g+1)s);
-- H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Theorem 5.2.3 (same construction).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _<_; _≤_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Nullary using (¬_)
open import Curves.WeightedBasisValuation using (Valuation)

module Curves.TwoMapBound {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {c ℓ′} (R : CommutativeRing c ℓ′)
  (ι : Fin (suc N) → CommutativeRing.Carrier R)
  (ι-hom : IsRingHomomorphism (CommutativeRing.rawRing (record { isCommutativeRing = isField }))
             (CommutativeRing.rawRing R) ι)
  (1≉0 : ¬ CommutativeRing._≈_ R (CommutativeRing.1# R) (CommutativeRing.0# R))
  (V : Valuation R)
  (ν-const : ∀ a → a ≢ 𝟘 → Valuation.ν V (ι a) ≡ 0)
  where

open import Curves.TwoMapPoleSpace isField inverse nontrivial R ι ι-hom 1≉0 V public
open CommutativeRing R renaming (_+_ to _⊞_; _*_ to _⊠_) hiding (zero)
open Valuation V

open import Data.Nat.Base using (zero; _∸_; s≤s; z≤n; NonZero; >-nonZero; _^_)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (_%_; [m+kn]%n≡m%n; m<n⇒m%n≡m)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (toℕ; combine; quotient; remainder; remQuot)
open import Data.Fin.Properties using (_≟_; combine-remQuot)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (yes; no)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
import Curves.FinSumHom +-monoid as SR
open import Algebra.Properties.CommutativeSemiring.Exp commutativeSemiring using (^-distrib-*)
open import Algebra.Properties.Semiring.Exp semiring using (^-congˡ; ^-assocʳ) renaming (_^_ to _^ᴿ_)
open import Algebra.Properties.Monoid.Sum F.+-monoid using () renaming (sum to sumF)
open import Algebra.Properties.Semiring.Exp F.semiring using () renaming (_^_ to _^ᶠ_; ^-assocʳ to ^ᶠ-assoc)
open import Curves.StepanovEvaluationMany {N} isField inverse nontrivial using (fermat)
import Algebra.Frobenius as Frobenius
open import Algebra.Properties.Semiring.Mult semiring using () renaming (_×_ to _×ᴿ_)
import Curves.TwoMapParameters as Parameters

------------------------------------------------------------------------
-- Powers.

private
  pow-nonzero : ∀ {x} → ¬ (x ≈ 0#) → ∀ n → ¬ (x ^ᴿ n ≈ 0#)
  pow-nonzero x≉0 zero = 1≉0
  pow-nonzero x≉0 (suc n) = *-nonzero x≉0 (pow-nonzero x≉0 n)

  ν-pow : ∀ {x} → ¬ (x ≈ 0#) → ∀ n → ν (x ^ᴿ suc n) ≡ suc n * ν x
  ν-pow {x} x≉0 zero = P.trans (ν-cong (*-identityʳ x)) (P.sym (NP.+-identityʳ (ν x)))
  ν-pow {x} x≉0 (suc n) = P.trans (ν-* x≉0 (pow-nonzero x≉0 (suc n))) (P.cong (ν x +_) (ν-pow x≉0 n))

  ev-pow : (p : Point) → ∀ x n → Point.ev p (x ^ᴿ n) ≡ Point.ev p x ^ᶠ n
  ev-pow p x zero = Point.1#-homo p
  ev-pow p x (suc n) = P.trans (Point.*-homo p x (x ^ᴿ n)) (P.cong (Point.ev p x F.*_) (ev-pow p x n))

  ι-pow : ∀ a n → ι a ^ᴿ n ≈ ι (a ^ᶠ n)
  ι-pow a zero = sym ι.1#-homo
  ι-pow a (suc n) = trans (*-congˡ (ι-pow a n)) (sym (ι.*-homo a (a ^ᶠ n)))

  -- F has no nilpotents.
  root-zero : ∀ a n → a ^ᶠ n ≡ F.0# → a ≡ F.0#
  root-zero a zero h = ⊥-elim (nontrivial h)
  root-zero a (suc n) h with a ≟ F.0#
  ... | yes a0 = a0
  ... | no a≢0 = root-zero a n (P.trans (P.sym (F.*-identityˡ (a ^ᶠ n)))
    (P.trans (P.cong (F._* (a ^ᶠ n)) (P.sym (P.trans (F.*-comm a′ a) (proj₂ (inverse a a≢0)))))
    (P.trans (F.*-assoc a′ a (a ^ᶠ n)) (P.trans (P.cong (a′ F.*_) h) (F.zeroʳ a′)))))
    where a′ = proj₁ (inverse a a≢0)

------------------------------------------------------------------------
-- The bound.

module _ {g s : ℕ} (large : suc g * suc g < s) (square : suc N ≡ s * s)
  (frobenius : ∀ x y → (x ⊞ y) ^ᴿ s ≈ x ^ᴿ s ⊞ y ^ᴿ s)
  (B : Basis g) where

  open Parameters g s large
  open Basis B

  private
    instance
      s≢0 : NonZero s
      s≢0 = >-nonZero s>0

    ν-const′ : ∀ {a} → a ≢ F.0# → ν (ι a) ≡ 0
    ν-const′ {a} = ν-const a

    zero-pow : ∀ n → 0 < n → 0# ^ᴿ n ≈ 0#
    zero-pow (suc n) _ = zeroˡ (0# ^ᴿ n)

    frob-sum : ∀ {n} (f : Fin n → Carrier) → sum f ^ᴿ s ≈ sum (λ i → f i ^ᴿ s)
    frob-sum {zero} f = zero-pow s s>0
    frob-sum {suc n} f = trans (frobenius (f Data.Fin.Base.zero) _) (+-congˡ (frob-sum (λ i → f (Data.Fin.Base.suc i))))

    fermat² : ∀ a → (a ^ᶠ s) ^ᶠ s ≡ a
    fermat² a = P.trans (^ᶠ-assoc a s s) (P.trans (P.cong (a ^ᶠ_) (P.sym square)) (fermat a))

    fermat-ss : ∀ a → a ^ᶠ (s * s) ≡ a
    fermat-ss a = P.trans (P.cong (a ^ᶠ_) (P.sym square)) (fermat a)

    nu nv top : ℕ
    nu = suc ℓ ∸ g
    nv = suc b ∸ g
    top = s * ℓ + b

    u v : Fin (nu * nv) → Carrier
    u x = w ℓ (quotient {nu} nv x)
    v x = w b (remainder {nu} nv x)

    Avec Bvec : Fin (nu * nv) → Carrier
    Avec x = u x ^ᴿ s ⊠ v x
    Bvec x = u x ^ᴿ s ⊠ v x ^ᴿ (s * s)

    u≉0 : ∀ x → ¬ (u x ≈ 0#)
    u≉0 x = w-nonzero ℓ _
    v≉0 : ∀ x → ¬ (v x ≈ 0#)
    v≉0 x = w-nonzero b _

    ν-us : ∀ x → ν (u x ^ᴿ s) ≡ s * ν (u x)
    ν-us x = lemma s s>0
      where
      lemma : ∀ n → 0 < n → ν (u x ^ᴿ n) ≡ n * ν (u x)
      lemma (suc n) _ = ν-pow (u≉0 x) n

    ν-vss : ∀ x → ν (v x ^ᴿ (s * s)) ≡ s * s * ν (v x)
    ν-vss x = lemma (s * s) (NP.*-mono-≤ s>0 s>0)
      where
      lemma : ∀ n → 0 < n → ν (v x ^ᴿ n) ≡ n * ν (v x)
      lemma (suc n) _ = ν-pow (v≉0 x) n

    ν-A : ∀ x → ν (Avec x) ≤ top
    ν-A x = P.subst (_≤ top) (P.sym (P.trans (ν-* (pow-nonzero (u≉0 x) s) (v≉0 x)) (P.cong (_+ ν (v x)) (ν-us x))))
      (NP.+-mono-≤ (NP.*-monoʳ-≤ s (w-order ℓ _)) (w-order b _))

    ν-B : ∀ x → ν (Bvec x) ≡ s * ν (u x) + s * s * ν (v x)
    ν-B x = P.trans (ν-* (pow-nonzero (u≉0 x) s) (pow-nonzero (v≉0 x) (s * s))) (P.cong₂ _+_ (ν-us x) (ν-vss x))

    -- s a + s² b determines a < s and b.
    digits : ∀ a a′ d d′ → a < s → a′ < s → s * a + s * s * d ≡ s * a′ + s * s * d′ → a ≡ a′ × d ≡ d′
    digits a a′ d d′ a<s a′<s e = a≡ , NP.*-cancelʳ-≡ d d′ s (NP.+-cancelˡ-≡ a _ _ (P.trans e′ (P.cong (_+ d′ * s) (P.sym a≡))))
      where
      shape : ∀ a d → s * a + s * s * d ≡ s * (a + d * s)
      shape a d = P.trans (P.cong (s * a +_) (P.trans (NP.*-assoc s s d) (P.cong (s *_) (NP.*-comm s d))))
        (P.sym (NP.*-distribˡ-+ s a (d * s)))
      e′ : a + d * s ≡ a′ + d′ * s
      e′ = NP.*-cancelˡ-≡ _ _ s (P.trans (P.sym (shape a d)) (P.trans e (shape a′ d′)))
      a≡ : a ≡ a′
      a≡ = P.trans (P.sym (m<n⇒m%n≡m a<s)) (P.trans (P.sym ([m+kn]%n≡m%n a d s))
        (P.trans (P.cong (_% s) e′) (P.trans ([m+kn]%n≡m%n a′ d′ s) (m<n⇒m%n≡m a′<s))))

    B-distinct : ∀ x y → ν (Bvec x) ≡ ν (Bvec y) → x ≡ y
    B-distinct x y e = P.trans (P.sym (combine-remQuot {nu} nv x))
      (P.trans (P.cong₂ combine (w-distinct ℓ _ _ (proj₁ both)) (w-distinct b _ _ (proj₂ both))) (combine-remQuot {nu} nv y))
      where
      u<s : ∀ x → ν (u x) < s
      u<s x = NP.≤-<-trans (w-order ℓ _) ℓ<s
      both : ν (u x) ≡ ν (u y) × ν (v x) ≡ ν (v y)
      both = digits _ _ _ _ (u<s x) (u<s y) (P.trans (P.sym (ν-B x)) (P.trans e (ν-B y)))

    B-nonzero : ∀ x → ¬ (Bvec x ≈ 0#)
    B-nonzero x = *-nonzero (pow-nonzero (u≉0 x) s) (pow-nonzero (v≉0 x) (s * s))

    module Kernel (z : Fin (nu * nv) → F.Carrier) (A0 : combo z Avec ≈ 0#) where
      h : Carrier
      h = combo (λ x → z x ^ᶠ s) (λ x → u x ⊠ v x ^ᴿ s)

      -- B(z) is the s-th power of h.
      power : h ^ᴿ s ≈ combo z Bvec
      power = trans (frob-sum (λ x → ι (z x ^ᶠ s) ⊠ (u x ⊠ v x ^ᴿ s))) (SR.sum-cong term)
        where
        term : ∀ x → (ι (z x ^ᶠ s) ⊠ (u x ⊠ v x ^ᴿ s)) ^ᴿ s ≈ ι (z x) ⊠ Bvec x
        term x = begin
          (ι (z x ^ᶠ s) ⊠ (u x ⊠ v x ^ᴿ s)) ^ᴿ s       ≈⟨ ^-distrib-* (ι (z x ^ᶠ s)) (u x ⊠ v x ^ᴿ s) s ⟩
          ι (z x ^ᶠ s) ^ᴿ s ⊠ (u x ⊠ v x ^ᴿ s) ^ᴿ s    ≈⟨ *-cong (ι-pow (z x ^ᶠ s) s) (^-distrib-* (u x) (v x ^ᴿ s) s) ⟩
          ι ((z x ^ᶠ s) ^ᶠ s) ⊠ (u x ^ᴿ s ⊠ (v x ^ᴿ s) ^ᴿ s) ≈⟨ *-cong (reflexive (P.cong ι (fermat² (z x)))) (*-congˡ (^-assocʳ (v x) s s)) ⟩
          ι (z x) ⊠ Bvec x                               ∎

      -- A and B take the same values at F-points.
      vanish : (p : Point) → Point.ev p h ≡ F.0#
      vanish p = root-zero _ s (begin-equality)
        where
        open Point p
        agree : ∀ x → z x F.* ev (Bvec x) ≡ z x F.* ev (Avec x)
        agree x = P.cong (z x F.*_) (P.trans (*-homo (u x ^ᴿ s) (v x ^ᴿ (s * s)))
          (P.trans (P.cong (ev (u x ^ᴿ s) F.*_) (P.trans (ev-pow p (v x) (s * s)) (fermat-ss (ev (v x)))))
            (P.sym (*-homo (u x ^ᴿ s) (v x)))))
        begin-equality : ev h ^ᶠ s ≡ F.0#
        begin-equality = P.trans (P.sym (ev-pow p h s))
          (P.trans (⟦⟧-cong power)
          (P.trans (ev-combo p z Bvec)
          (P.trans (SF.sum-cong {nu * nv} {λ x → z x F.* ev (Bvec x)} {λ x → z x F.* ev (Avec x)} agree)
          (P.trans (P.sym (ev-combo p z Avec))
          (P.trans (⟦⟧-cong A0) 0#-homo)))))
          where import Curves.FinSumHom F.+-monoid as SF

  bound : ∀ {n} (P : Fin n → Point) → Separated P → suc n ≤ s * s + suc (g + g) * s
  bound {n} P sep = finish (dependence Avec (w top) (λ x → span top (Avec x) 2g≤top (ν-A x)) surplus)
    where
    finish : Dependence Avec → suc n ≤ s * s + suc (g + g) * s
    finish (z , A0 , x , zx) = count n (NP.≤-trans (NP.*-monoʳ-≤ s n≤) sν≤)
      where
      open Kernel z A0
      ind : ¬ (combo z Bvec ≈ 0#) × Σ (Fin (nu * nv)) λ i → ν (combo z Bvec) ≡ ν (Bvec i)
      ind = independence ν-const′ z Bvec B-nonzero B-distinct x zx
      h≉0 : ¬ (h ≈ 0#)
      h≉0 h0 = proj₁ ind (trans (sym power) (trans (^-congˡ s h0) (zero-pow s s>0)))
      n≤ : n ≤ ν h
      n≤ = zeros≤order ν-const′ B P sep h h≉0 (λ i → vanish (P i))
      sν≤ : s * ν h ≤ s * ℓ + s * s * b
      sν≤ = P.subst (_≤ s * ℓ + s * s * b) (P.sym (P.trans (P.sym (ν-h s s>0)) (P.trans (ν-cong power) (proj₂ (proj₂ ind)))))
        (P.subst (_≤ s * ℓ + s * s * b) (P.sym (ν-B (proj₁ (proj₂ ind))))
          (NP.+-mono-≤ (NP.*-monoʳ-≤ s (w-order ℓ _)) (NP.*-monoʳ-≤ (s * s) (w-order b _))))
        where
        ν-h : ∀ m → 0 < m → ν (h ^ᴿ m) ≡ m * ν h
        ν-h (suc m) _ = ν-pow h≉0 m

------------------------------------------------------------------------
-- The additivity of x ↦ x^s in characteristic p.

frobenius-power : ∀ {p} → Prime p → p ×ᴿ 1# ≈ 0# →
  ∀ e x y → (x ⊞ y) ^ᴿ (p ^ e) ≈ x ^ᴿ (p ^ e) ⊞ y ^ᴿ (p ^ e)
frobenius-power {p} pr char zero x y = trans (*-identityʳ (x ⊞ y)) (+-cong (sym (*-identityʳ x)) (sym (*-identityʳ y)))
frobenius-power {p} pr char (suc e) x y = begin
  (x ⊞ y) ^ᴿ (p * p ^ e)                      ≈⟨ ^-assocʳ (x ⊞ y) p (p ^ e) ⟨
  ((x ⊞ y) ^ᴿ p) ^ᴿ (p ^ e)                   ≈⟨ ^-congˡ (p ^ e) (Frobenius.Characteristic.frobenius-+ R pr char x y) ⟩
  (x ^ᴿ p ⊞ y ^ᴿ p) ^ᴿ (p ^ e)                ≈⟨ frobenius-power pr char e (x ^ᴿ p) (y ^ᴿ p) ⟩
  (x ^ᴿ p) ^ᴿ (p ^ e) ⊞ (y ^ᴿ p) ^ᴿ (p ^ e)  ≈⟨ +-cong (^-assocʳ x p (p ^ e)) (^-assocʳ y p (p ^ e)) ⟩
  x ^ᴿ (p * p ^ e) ⊞ y ^ᴿ (p * p ^ e)         ∎
