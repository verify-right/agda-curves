{-# OPTIONS --safe --without-K #-}
-- The order of vanishing of a ring, extended to its fraction field.
--
-- Data. A commutative ring R with 1 ≉ 0, decidable `a ≈ 0`, and a zero-order function ν (`ZeroOrder`):
-- ν(ab) = ν a + ν b and ν(a + b) = ν a when ν a < ν b, on non-zero elements. This is the min-type counterpart of the
-- pole order `Curves.WeightedBasisValuation.Valuation`, where the larger value wins.
--
-- Results. K = Frac R is the fraction field of `Curves.SuperellipticFunctionFieldFraction`, built with the zero pole
-- order (the construction of K uses only that R is a domain). `ord (a/b) = ν a − ν b` satisfies, for non-zero elements:
--   `ord-cong`, `ord-*`, `ord-ι` (ord (ι r) = ν r), `ord-one`, `ord-inv`,
--   `ord-+` (min (ord z) (ord w) ≤ ord (z + w)), `ord-strict` (ord z < ord w ⇒ z + w ≉ 0 and ord (z + w) = ord z).
-- So ord is a discrete valuation of K (Stichtenoth, GTM 254, Definition 1.1.9).
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (¬_; Dec)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (_×_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)

module Curves.FractionZeroOrder where

record ZeroOrder {c ℓ} (R : CommutativeRing c ℓ) : Set (c ⊔ ℓ) where
  open CommutativeRing R
  field
    ν : Carrier → ℕ
    ν-cong : ∀ {a b} → a ≈ b → ν a ≡ ν b
    *-nonzero : ∀ {a b} → ¬ (a ≈ 0#) → ¬ (b ≈ 0#) → ¬ (a * b ≈ 0#)
    ν-* : ∀ {a b} → ¬ (a ≈ 0#) → ¬ (b ≈ 0#) → ν (a * b) ≡ ν a ℕ.+ ν b
    +-strict : ∀ {a b} → ¬ (a ≈ 0#) → ¬ (b ≈ 0#) → ν a ℕ.< ν b → ¬ (a + b ≈ 0#) × ν (a + b) ≡ ν a

module Fraction {c ℓ} (R : CommutativeRing c ℓ) (Z : ZeroOrder R)
  (dec : ∀ a → Dec (CommutativeRing._≈_ R a (CommutativeRing.0# R)))
  (1≉0 : ¬ CommutativeRing._≈_ R (CommutativeRing.1# R) (CommutativeRing.0# R))
  where

  import Data.Nat.Properties as NP
  open import Data.Integer.Base as ℤ using (ℤ; +_)
  import Data.Integer.Properties as ℤP
  open import Data.Integer.Solver using (module +-*-Solver)
  open import Data.Product.Base using (_,_; proj₁; proj₂)
  open import Data.Sum.Base using (inj₁; inj₂)
  open import Curves.WeightedBasisValuation using (Valuation)
  open CommutativeRing R
  open ZeroOrder Z
  open import Polynomial.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_)
  open import Algebra.Properties.Ring ring using (-‿distribˡ-*; -0#≈0#)

  -- The zero pole order: it carries the domain property, which is all the construction of K uses.
  trivial : Valuation R
  trivial = record { ν = λ _ → 0 ; ν-cong = λ _ → P.refl ; *-nonzero = *-nonzero ; ν-* = λ _ _ → P.refl
                   ; +-strict = λ _ _ () }

  open import Curves.SuperellipticFunctionFieldFraction R trivial dec 1≉0 public
    using (Frac; _/_[_]; num; den; den≉0; _≈ᶠ_; frac-eq; cross; _+ᶠ_; _*ᶠ_; ι; 0ᶠ; 1ᶠ; K; module K; ι-cong; ι-+; ι-*;
           ι-reflects; num-zero; zero-num; NonZero; *-NonZero; inv; *ᶠ-inverse; inv-NonZero)

  private
    nz : Carrier → Set ℓ
    nz a = ¬ (a ≈ 0#)

    nz-cong : ∀ {a b} → a ≈ b → nz a → nz b
    nz-cong e n z = n (trans e z)

    ν-1 : ν 1# ≡ 0
    ν-1 = NP.+-cancelˡ-≡ (ν 1#) (ν 1#) 0
      (P.trans (P.trans (P.sym (ν-* 1≉0 1≉0)) (ν-cong (*-identityˡ 1#))) (P.sym (NP.+-identityʳ (ν 1#))))

    -1≉0 : nz (- 1#)
    -1≉0 h = 1≉0 (trans (solve 1 (λ o → o := :- (:- o)) refl 1#) (trans (-‿cong h) -0#≈0#))

    ν--1 : ν (- 1#) ≡ 0
    ν--1 = NP.m+n≡0⇒m≡0 (ν (- 1#)) (P.trans (P.sym (ν-* -1≉0 -1≉0)) (P.trans (ν-cong sq) ν-1))
      where sq : - 1# * - 1# ≈ 1#
            sq = trans (solve 1 (λ o → :- o :* :- o := o :* o) refl 1#) (*-identityˡ 1#)

    neg-nz : ∀ {a} → nz a → nz (- a)
    neg-nz {a} na z = na (trans (solve 1 (λ a → a := :- (:- a)) refl a) (trans (-‿cong z) -0#≈0#))

    ν-neg : ∀ {a} → nz a → ν (- a) ≡ ν a
    ν-neg {a} na = P.trans (ν-cong e) (P.trans (ν-* -1≉0 na) (P.cong (ℕ._+ ν a) ν--1))
      where e : - a ≈ (- 1#) * a
            e = trans (-‿cong (sym (*-identityˡ a))) (-‿distribˡ-* 1# a)

    -- The non-strict triangle law.
    ν-min : ∀ {a b} → nz a → nz b → nz (a + b) → ν a ℕ.⊓ ν b ℕ.≤ ν (a + b)
    ν-min {a} {b} na nb ns = NP.≮⇒≥ contra
      where
      contra : ν (a + b) ℕ.< ν a ℕ.⊓ ν b → _
      contra lt = NP.<-irrefl (P.trans (P.sym (proj₂ s)) (ν-cong back)) (NP.<-≤-trans lt (NP.m⊓n≤n (ν a) (ν b)))
        where
        lt′ : ν (a + b) ℕ.< ν (- a)
        lt′ = P.subst (ν (a + b) ℕ.<_) (P.sym (ν-neg na)) (NP.<-≤-trans lt (NP.m⊓n≤m (ν a) (ν b)))
        s = +-strict ns (neg-nz na) lt′
        back : (a + b) + - a ≈ b
        back = solve 2 (λ a b → (a :+ b) :+ :- a := b) refl a b

    module S = +-*-Solver

  ord : Frac → ℤ
  ord z = + ν (num z) ℤ.- + ν (den z)

  private
    -- a + d = c + b in ℕ gives a − b = c − d in ℤ.
    shift : ∀ a b c′ d → a ℕ.+ d ≡ c′ ℕ.+ b → + a ℤ.- + b ≡ + c′ ℤ.- + d
    shift a b c′ d e = P.trans (S.solve 3 (λ a b d → a S.:- b S.:= (a S.:+ d) S.:- (b S.:+ d)) P.refl (+ a) (+ b) (+ d))
      (P.trans (P.cong (λ w → w ℤ.- (+ b ℤ.+ + d)) (P.cong +_ e))
        (S.solve 3 (λ b c′ d → (c′ S.:+ b) S.:- (b S.:+ d) S.:= c′ S.:- d) P.refl (+ b) (+ c′) (+ d)))

  ord-cong : ∀ {z w} → z ≈ᶠ w → NonZero z → ord z ≡ ord w
  ord-cong {z} {w} (frac-eq p) nzz = shift (ν (num z)) (ν (den z)) (ν (num w)) (ν (den w))
    (P.trans (P.sym (ν-* nzz (den≉0 w))) (P.trans (ν-cong p) (ν-* nzw (den≉0 z))))
    where
    nzw : NonZero w
    nzw h = *-nonzero nzz (den≉0 w) (trans p (trans (*-congʳ h) (zeroˡ _)))

  ord-* : ∀ z w → NonZero z → NonZero w → ord (z *ᶠ w) ≡ ord z ℤ.+ ord w
  ord-* z w nzz nzw = P.trans (P.cong₂ (λ a b → + a ℤ.- + b) (ν-* nzz nzw) (ν-* (den≉0 z) (den≉0 w)))
    (S.solve 4 (λ a c′ b d → (a S.:+ c′) S.:- (b S.:+ d) S.:= (a S.:- b) S.:+ (c′ S.:- d)) P.refl
      (+ ν (num z)) (+ ν (num w)) (+ ν (den z)) (+ ν (den w)))

  ord-ι : ∀ r → ord (ι r) ≡ + ν r
  ord-ι r = P.trans (P.cong (λ n → + ν r ℤ.- + n) ν-1) (ℤP.+-identityʳ _)

  ord-one : ord 1ᶠ ≡ + 0
  ord-one = P.trans (ord-ι 1#) (P.cong +_ ν-1)

  ord-inv : ∀ z (h : NonZero z) → ord (inv z h) ≡ ℤ.- ord z
  ord-inv z h = S.solve 2 (λ a b → b S.:- a S.:= S.:- (a S.:- b)) P.refl (+ ν (num z)) (+ ν (den z))

  private
    D : Frac → Frac → ℤ
    D z w = + (ν (den z) ℕ.+ ν (den w))

    over : ∀ (z w : Frac) → NonZero z → ord z ≡ + ν (num z * den w) ℤ.- D z w
    over z w nzz = P.trans (S.solve 3 (λ a b d → a S.:- b S.:= (a S.:+ d) S.:- (b S.:+ d)) P.refl
        (+ ν (num z)) (+ ν (den z)) (+ ν (den w)))
      (P.cong (λ n → + n ℤ.- D z w) (P.sym (ν-* nzz (den≉0 w))))

    over′ : ∀ (z w : Frac) → NonZero w → ord w ≡ + ν (num w * den z) ℤ.- D z w
    over′ z w nzw = P.trans (over w z nzw) (P.cong (λ n → + ν (num w * den z) ℤ.- + n) (NP.+-comm (ν (den w)) (ν (den z))))

    ord-sum : ∀ z w → ord (z +ᶠ w) ≡ + ν (num z * den w + num w * den z) ℤ.- D z w
    ord-sum z w = P.cong (λ n → + ν (num z * den w + num w * den z) ℤ.- + n) (ν-* (den≉0 z) (den≉0 w))

    mono : ∀ E {a b} → a ℕ.≤ b → + a ℤ.- E ℤ.≤ + b ℤ.- E
    mono E le = ℤP.+-monoˡ-≤ (ℤ.- E) (ℤ.+≤+ le)

    mono< : ∀ E {a b} → + a ℤ.- E ℤ.< + b ℤ.- E → a ℕ.< b
    mono< E {a} {b} lt = NP.≰⇒> λ le → ℤP.<-irrefl P.refl (ℤP.<-≤-trans lt (mono E le))

  ord-+ : ∀ z w → NonZero z → NonZero w → NonZero (z +ᶠ w) → ord z ℤ.⊓ ord w ℤ.≤ ord (z +ᶠ w)
  ord-+ z w nzz nzw nzs = P.subst (ord z ℤ.⊓ ord w ℤ.≤_) (P.sym (ord-sum z w)) go
    where
    A = num z * den w
    B = num w * den z
    bound : ν A ℕ.⊓ ν B ℕ.≤ ν (A + B)
    bound = ν-min (*-nonzero nzz (den≉0 w)) (*-nonzero nzw (den≉0 z)) nzs
    go : ord z ℤ.⊓ ord w ℤ.≤ + ν (A + B) ℤ.- D z w
    go with NP.≤-total (ν A) (ν B)
    ... | inj₁ le = ℤP.≤-trans (ℤP.i⊓j≤i (ord z) (ord w)) (P.subst (ℤ._≤ + ν (A + B) ℤ.- D z w) (P.sym (over z w nzz))
            (mono (D z w) (NP.≤-trans (NP.≤-reflexive (P.sym (NP.m≤n⇒m⊓n≡m le))) bound)))
    ... | inj₂ le = ℤP.≤-trans (ℤP.i⊓j≤j (ord z) (ord w)) (P.subst (ℤ._≤ + ν (A + B) ℤ.- D z w) (P.sym (over′ z w nzw))
            (mono (D z w) (NP.≤-trans (NP.≤-reflexive (P.sym (NP.m≥n⇒m⊓n≡n le))) bound)))

  ord-strict : ∀ z w → NonZero z → NonZero w → ord z ℤ.< ord w → NonZero (z +ᶠ w) × ord (z +ᶠ w) ≡ ord z
  ord-strict z w nzz nzw lt = proj₁ s ,
    P.trans (ord-sum z w) (P.trans (P.cong (λ n → + n ℤ.- D z w) (proj₂ s)) (P.sym (over z w nzz)))
    where
    s = +-strict (*-nonzero nzz (den≉0 w)) (*-nonzero nzw (den≉0 z))
          (mono< (D z w) (P.subst₂ ℤ._<_ (over z w nzz) (over′ z w nzw) lt))
