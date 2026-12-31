{-# OPTIONS --safe --without-K #-}
-- Pole spaces of one place, and the bound "distinct zeros ≤ pole order" by linear algebra.
--
-- Data. A commutative ring R over the finite field F = Fin (suc N), a pole-order function ν
-- (`Curves.WeightedBasisValuation.Valuation`), a number g, and for every k a family w k of dim k = k + 1 − g
-- elements of R with ν ≤ k and pairwise distinct ν, which spans all elements of order ≤ k when k ≥ 2g − 1.
-- For the affine ring of a curve with one place at infinity these are the Riemann–Roch spaces L(kP∞).
--
-- Results.
--   `independence`  a nontrivial F-combination of non-zero elements of distinct orders is non-zero, and its order
--                   is one of theirs;
--   `zeros≤order`   a non-zero h vanishing at n distinct F-points has n ≤ ν h.
--
-- Proof of `zeros≤order`. Take interpolants e_i (e_i(P_j) = δ_ij) and K large. The n functions e_i and the
-- dim(K − ν h) functions h·w lie in the space of dimension dim K and are linearly independent: evaluation at P_i
-- kills h·w and isolates e_i; then h·Σλw = 0 forces λ = 0. Hence n + dim(K − ν h) ≤ dim K.
-- No divisors, multiplicities or Riemann–Roch theorem are used.
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Theorem 1.4.11 (the degree
-- of the zero divisor); the argument here is the usual dimension count for evaluation codes (§2.2, Theorem 2.2.2).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Nat.Base using (ℕ; suc; _+_; _∸_; _≤_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Nullary using (¬_)
open import Curves.WeightedBasisValuation using (Valuation)

module Curves.TwoMapPoleSpace {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {c ℓ} (R : CommutativeRing c ℓ)
  (ι : Fin (suc N) → CommutativeRing.Carrier R)
  (ι-hom : IsRingHomomorphism (CommutativeRing.rawRing (record { isCommutativeRing = isField }))
             (CommutativeRing.rawRing R) ι)
  (1≉0 : ¬ CommutativeRing._≈_ R (CommutativeRing.1# R) (CommutativeRing.0# R))
  (V : Valuation R)
  where

F : CommutativeRing _ _
F = record { isCommutativeRing = isField }

module F = CommutativeRing F
open CommutativeRing R renaming (_+_ to _⊞_; _*_ to _⊠_) hiding (zero)
open Valuation V
module ι = IsRingHomomorphism ι-hom

open import Data.Nat.Base using (zero; _<_; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (zero; suc; _↑ˡ_; _↑ʳ_; splitAt)
open import Data.Fin.Properties using (_≟_; splitAt-↑ˡ; splitAt-↑ʳ; suc-injective)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
import Relation.Binary.PropositionalEquality as P
import Level
open import Relation.Binary.Reasoning.Setoid setoid
import Curves.FinSumHom +-monoid as SR
import Curves.FinSumHom F.+-monoid as SF
open import Algebra.Properties.Monoid.Sum +-monoid using (sum) public
open import Algebra.Properties.Monoid.Sum F.+-monoid using () renaming (sum to sumF)
open import Algebra.Properties.CommutativeSemiring.Exp F.commutativeSemiring using () renaming (_^_ to _^ᶠ_)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Kernel)
open import LinearAlgebra.WideKernel isField inverse nontrivial using (wide-kernel)

------------------------------------------------------------------------
-- The field inside R.

ι-nonzero : ∀ {a} → a ≢ F.0# → ¬ (ι a ≈ 0#)
ι-nonzero {a} a≢0 h = 1≉0 (begin
  1#            ≈⟨ ι.1#-homo ⟨
  ι F.1#        ≡⟨ P.cong ι (proj₂ (inverse a a≢0)) ⟨
  ι (a ⊗ b)     ≈⟨ ι.*-homo a b ⟩
  ι a ⊠ ι b     ≈⟨ *-congʳ h ⟩
  0# ⊠ ι b      ≈⟨ zeroˡ (ι b) ⟩
  0#            ∎)
  where b = proj₁ (inverse a a≢0)

no-zero-divisor : ∀ {a b} → ¬ (a ≈ 0#) → a ⊠ b ≈ 0# → ¬ ¬ (b ≈ 0#)
no-zero-divisor a≉0 ab b≉0 = *-nonzero a≉0 b≉0 ab

------------------------------------------------------------------------
-- Independence of elements of distinct order.

combo : ∀ {n} → (Fin n → F.Carrier) → (Fin n → Carrier) → Carrier
combo a z = sum (λ i → ι (a i) ⊠ z i)

module _ (ν-const : ∀ {a} → a ≢ F.0# → ν (ι a) ≡ 0) where

  private
    term : ∀ {a z} → a ≢ F.0# → ¬ (z ≈ 0#) → ¬ (ι a ⊠ z ≈ 0#) × ν (ι a ⊠ z) ≡ ν z
    term {a} {z} a≢0 z≉0 = *-nonzero (ι-nonzero a≢0) z≉0 ,
      P.trans (ν-* (ι-nonzero a≢0) z≉0) (P.cong (_+ ν z) (ν-const a≢0))

    zero-term : ∀ {a} z → a ≡ F.0# → ι a ⊠ z ≈ 0#
    zero-term z P.refl = trans (*-congʳ ι.0#-homo) (zeroˡ z)

    Result : ∀ {n} → (Fin n → F.Carrier) → (Fin n → Carrier) → Set ℓ
    Result a z = ((∀ i → a i ≡ F.0#) × combo a z ≈ 0#)
               ⊎ (Σ _ λ i → a i ≢ F.0# × ¬ (combo a z ≈ 0#) × ν (combo a z) ≡ ν (z i))

    lead : ∀ {n} (a : Fin n → F.Carrier) z → (∀ i → ¬ (z i ≈ 0#)) → (∀ i j → ν (z i) ≡ ν (z j) → i ≡ j) → Result a z
    lead {zero} a z _ _ = inj₁ ((λ ()) , refl)
    lead {suc n} a z nz inj with a zero ≟ F.0#
                               | lead (λ i → a (suc i)) (λ i → z (suc i)) (λ i → nz (suc i))
                                      (λ i j e → suc-injective (inj (suc i) (suc j) e))
    ... | yes a0 | inj₁ (all0 , s0) =
      inj₁ ((λ { zero → a0 ; (suc i) → all0 i }) , trans (+-cong (zero-term _ a0) s0) (+-identityˡ 0#))
    ... | yes a0 | inj₂ (i , ai , snz , sν) =
      inj₂ (suc i , ai , (λ h → snz (trans (sym drop) h)) , P.trans (ν-cong drop) sν)
      where drop = trans (+-congʳ (zero-term (z zero) a0)) (+-identityˡ _)
    ... | no a0 | inj₁ (_ , s0) =
      inj₂ (zero , a0 , (λ h → proj₁ t (trans (sym drop) h)) , P.trans (ν-cong drop) (proj₂ t))
      where
      t = term a0 (nz zero)
      drop = trans (+-congˡ s0) (+-identityʳ _)
    ... | no a0 | inj₂ (i , ai , snz , sν) with term a0 (nz zero)
    ...   | tnz , tν with NP.<-cmp (ν (z zero)) (ν (z (suc i)))
    ...     | tri≈ _ e _ = ⊥-elim (0≢suc (inj zero (suc i) e))
      where
      0≢suc : zero ≡ suc i → ⊥
      0≢suc ()
    ...     | tri< lt _ _ with +-strict tnz snz (P.subst₂ _<_ (P.sym tν) (P.sym sν) lt)
    ...       | nz′ , ν′ = inj₂ (suc i , ai , nz′ , P.trans ν′ sν)
    lead {suc n} a z nz inj | no a0 | inj₂ (i , ai , snz , sν) | tnz , tν | tri> _ _ gt
      with +-strict snz tnz (P.subst₂ _<_ (P.sym sν) (P.sym tν) gt)
    ...   | nz′ , ν′ = inj₂ (zero , a0 , (λ h → nz′ (trans (+-comm _ _) h)) ,
                              P.trans (ν-cong (+-comm _ _)) (P.trans ν′ tν))

  independence : ∀ {n} (a : Fin n → F.Carrier) z → (∀ i → ¬ (z i ≈ 0#)) → (∀ i j → ν (z i) ≡ ν (z j) → i ≡ j) →
    ∀ i₀ → a i₀ ≢ F.0# → ¬ (combo a z ≈ 0#) × Σ (Fin n) λ i → ν (combo a z) ≡ ν (z i)
  independence a z nz inj i₀ h with lead a z nz inj
  ... | inj₁ (all0 , _) = ⊥-elim (h (all0 i₀))
  ... | inj₂ (i , _ , s≉0 , sν) = s≉0 , i , sν

------------------------------------------------------------------------
-- F-points of R.

record Point : Set (c Level.⊔ ℓ) where
  field
    ev : Carrier → F.Carrier
    hom : IsRingHomomorphism rawRing F.rawRing ev
    ev-ι : ∀ a → ev (ι a) ≡ a
  open IsRingHomomorphism hom public

open Point

private
  sumF≗ : ∀ {n} (f g : Fin n → F.Carrier) → (∀ i → f i ≡ g i) → sumF f ≡ sumF g
  sumF≗ {n} f g h = SF.sum-cong {n} {f} {g} h

  sumF0 : ∀ {n} (f : Fin n → F.Carrier) → (∀ i → f i ≡ F.0#) → sumF f ≡ F.0#
  sumF0 {n} f h = SF.sum-zero {n} {f} h

ev-sum : (p : Point) → ∀ {n} (z : Fin n → Carrier) → ev p (sum z) ≡ sumF (λ i → ev p (z i))
ev-sum p z = SR.Into.sum-hom F.+-monoid (ev p) (0#-homo p) (+-homo p) z

ev-combo : (p : Point) → ∀ {n} (a : Fin n → F.Carrier) z → ev p (combo a z) ≡ sumF (λ i → a i F.* ev p (z i))
ev-combo p a z = P.trans (ev-sum p (λ i → ι (a i) ⊠ z i))
  (sumF≗ (λ i → ev p (ι (a i) ⊠ z i)) (λ i → a i F.* ev p (z i))
    (λ i → P.trans (*-homo p (ι (a i)) (z i)) (P.cong (F._* ev p (z i)) (ev-ι p (a i)))))

------------------------------------------------------------------------
-- Interpolation: points separated by functions have interpolating functions.

private
  prod : ∀ {n} → (Fin n → Carrier) → Carrier
  prod {zero} _ = 1#
  prod {suc n} f = f zero ⊠ prod (λ i → f (suc i))

  ev-* : (p : Point) → ∀ x y → ev p (x ⊠ y) ≡ ev p x F.* ev p y
  ev-* p x y = *-homo p x y

  prod-one : (p : Point) → ∀ {n} (f : Fin n → Carrier) → (∀ i → ev p (f i) ≡ F.1#) → ev p (prod f) ≡ F.1#
  prod-one p {zero} f _ = 1#-homo p
  prod-one p {suc n} f h = P.trans (ev-* p (f zero) (prod (λ i → f (suc i))))
    (P.trans (P.cong₂ F._*_ (h zero) (prod-one p (λ i → f (suc i)) (λ i → h (suc i)))) (F.*-identityˡ F.1#))

  prod-zero : (p : Point) → ∀ {n} (f : Fin n → Carrier) j → ev p (f j) ≡ F.0# → ev p (prod f) ≡ F.0#
  prod-zero p f zero h = P.trans (ev-* p (f zero) (prod (λ i → f (suc i))))
    (P.trans (P.cong (λ t → t F.* ev p (prod (λ i → f (suc i)))) h) (F.zeroˡ (ev p (prod (λ i → f (suc i))))))
  prod-zero p f (suc j) h = P.trans (ev-* p (f zero) (prod (λ i → f (suc i))))
    (P.trans (P.cong (λ t → ev p (f zero) F.* t) (prod-zero p (λ i → f (suc i)) j h)) (F.zeroʳ (ev p (f zero))))

Separated : ∀ {n} → (Fin n → Point) → Set c
Separated P = ∀ i j → i ≢ j → Σ Carrier λ f → ev (P i) f ≢ ev (P j) f

delta : ∀ {n} → Fin n → Fin n → F.Carrier
delta i j with i ≟ j
... | yes _ = F.1#
... | no _ = F.0#

private
  module Interpolate {n} (P : Fin n → Point) (sep : Separated P) where
    diff≢0 : ∀ {a b} → a ≢ b → a F.+ F.- b ≢ F.0#
    diff≢0 {a} {b} a≢b h = a≢b (P.trans (P.sym (F.+-identityʳ a))
      (P.trans (P.cong (a F.+_) (P.sym (F.-‿inverseˡ b)))
      (P.trans (P.sym (F.+-assoc a _ b)) (P.trans (P.cong (F._+ b) h) (F.+-identityˡ b)))))

    factor : (i j : Fin n) → Carrier
    factor i j with i ≟ j
    ... | yes _ = 1#
    ... | no i≢j = ι (proj₁ (inverse _ (diff≢0 (proj₂ (sep i j i≢j))))) ⊠ (proj₁ (sep i j i≢j) ⊞ - ι (ev (P j) (proj₁ (sep i j i≢j))))

    value : ∀ (p : Point) a b d → ev p (ι d ⊠ (a ⊞ - ι b)) ≡ d F.* (ev p a F.+ F.- b)
    value p a b d = P.trans (*-homo p _ _) (P.cong₂ F._*_ (ev-ι p d)
      (P.trans (+-homo p _ _) (P.cong (ev p a F.+_) (P.trans (-‿homo p _) (P.cong F.-_ (ev-ι p b))))))

    at-self : ∀ i j → ev (P i) (factor i j) ≡ F.1#
    at-self i j with i ≟ j
    ... | yes _ = 1#-homo (P i)
    ... | no i≢j = P.trans (value (P i) _ _ _) (P.trans (F.*-comm _ _) (proj₂ (inverse _ _)))

    at-other : ∀ i j → i ≢ j → ev (P j) (factor i j) ≡ F.0#
    at-other i j i≢j with i ≟ j
    ... | yes e = ⊥-elim (i≢j e)
    ... | no i≢j′ = P.trans (value (P j) f (ev (P j) f) d) (P.trans (P.cong (λ t → d F.* t) (F.-‿inverseʳ (ev (P j) f))) (F.zeroʳ d))
      where
      f = proj₁ (sep i j i≢j′)
      d = proj₁ (inverse _ (diff≢0 (proj₂ (sep i j i≢j′))))

    e : Fin n → Carrier
    e i = prod (factor i)

    e-at : ∀ j i → ev (P j) (e i) ≡ delta i j
    e-at j i with i ≟ j
    ... | yes P.refl = prod-one (P i) _ (at-self i)
    ... | no i≢j = prod-zero (P j) _ j (at-other i j i≢j)

sum-delta : ∀ {n} (a : Fin n → F.Carrier) j → sumF (λ i → a i F.* delta i j) ≡ a j
sum-delta a zero = P.trans (P.cong₂ F._+_ (F.*-identityʳ (a zero)) (sumF0 (λ i → a (suc i) F.* delta (suc i) zero) (λ i → F.zeroʳ (a (suc i))))) (F.+-identityʳ (a zero))
sum-delta a (suc j) = P.trans (P.cong₂ F._+_ (F.zeroʳ (a zero)) (P.trans (sumF≗ (λ i → a (suc i) F.* delta (suc i) (suc j)) (λ i → a (suc i) F.* delta i j) tail) (sum-delta (λ i → a (suc i)) j))) (F.+-identityˡ (a (suc j)))
  where
  tail : ∀ i → a (suc i) F.* delta (suc i) (suc j) ≡ a (suc i) F.* delta i j
  tail i with i ≟ j
  ... | yes _ = P.refl
  ... | no _ = P.refl

------------------------------------------------------------------------
-- More elements than the size of a spanning family are linearly dependent.

ι-sum : ∀ {m} (f : Fin m → F.Carrier) → ι (sumF f) ≈ sum (λ i → ι (f i))
ι-sum {zero} f = ι.0#-homo
ι-sum {suc m} f = trans (ι.+-homo _ _) (+-congˡ (ι-sum (λ i → f (suc i))))

Dependence : ∀ {n} → (Fin n → Carrier) → Set ℓ
Dependence {n} vec = Σ (Fin n → F.Carrier) λ z → combo z vec ≈ 0# × Σ (Fin n) λ x → z x ≢ F.0#

private
  module Expand {n D} (vec : Fin n → Carrier) (base : Fin D → Carrier)
    (M : Fin D → Fin n → F.Carrier) (eq : ∀ x → vec x ≈ combo (λ k → M k x) base) (z : Fin n → F.Carrier)
    (ker : ∀ k → sumF (λ x → M k x F.* z x) ≡ F.0#) where
    open import Algebra.Properties.Semiring.Sum semiring using (*-distribʳ-sum; ∑-comm)

    move : ∀ x k → ι (z x) ⊠ (ι (M k x) ⊠ base k) ≈ ι (M k x F.* z x) ⊠ base k
    move x k = trans (sym (*-assoc _ _ _)) (*-congʳ (trans (*-comm _ _) (sym (ι.*-homo _ _))))

    expand : ∀ x → ι (z x) ⊠ vec x ≈ sum (λ k → ι (M k x F.* z x) ⊠ base k)
    expand x = trans (*-congˡ (eq x)) (trans (*-distribˡ-sum (ι (z x)) (λ k → ι (M k x) ⊠ base k)) (SR.sum-cong (move x)))

    column : ∀ k → sum (λ x → ι (M k x F.* z x) ⊠ base k) ≈ 0#
    column k = begin
      sum (λ x → ι (M k x F.* z x) ⊠ base k) ≈⟨ *-distribʳ-sum (base k) (λ x → ι (M k x F.* z x)) ⟨
      sum (λ x → ι (M k x F.* z x)) ⊠ base k ≈⟨ *-congʳ (ι-sum (λ x → M k x F.* z x)) ⟨
      ι (sumF (λ x → M k x F.* z x)) ⊠ base k ≈⟨ *-congʳ (ι.⟦⟧-cong (ker k)) ⟩
      ι F.0# ⊠ base k                        ≈⟨ *-congʳ ι.0#-homo ⟩
      0# ⊠ base k                            ≈⟨ zeroˡ _ ⟩
      0#                                     ∎

    vanishes : combo z vec ≈ 0#
    vanishes = trans (SR.sum-cong expand) (trans (∑-comm (λ x k → ι (M k x F.* z x) ⊠ base k)) (SR.sum-zero column))

dependence : ∀ {n D} (vec : Fin n → Carrier) (base : Fin D → Carrier) →
  (∀ x → Σ (Fin D → F.Carrier) λ a → vec x ≈ combo a base) → D < n → Dependence vec
dependence {n} {D} vec base coords lt = finish (wide-kernel matrix lt)
  where
  matrix : Matrix D n
  matrix k x = proj₁ (coords x) k
  finish : (Σ (Fin n → F.Carrier) λ z → Kernel {D} {n} matrix z × Σ (Fin n) λ x → z x ≢ F.0#) → Dependence vec
  finish (z , ker , x , zx) = z , Expand.vanishes vec base matrix (λ x → proj₂ (coords x)) z ker , x , zx

------------------------------------------------------------------------
-- Pole spaces.

record Basis (g : ℕ) : Set (c Level.⊔ ℓ) where
  field
    w : ∀ k → Fin (suc k ∸ g) → Carrier
    w-nonzero : ∀ k i → ¬ (w k i ≈ 0#)
    w-order : ∀ k i → ν (w k i) ≤ k
    w-distinct : ∀ k i j → ν (w k i) ≡ ν (w k j) → i ≡ j
    span : ∀ k f → g + g ≤ suc k → ν f ≤ k → Σ (Fin (suc k ∸ g) → F.Carrier) λ a → f ≈ combo a (w k)

module _ (ν-const : ∀ {a} → a ≢ F.0# → ν (ι a) ≡ 0) {g} (B : Basis g) where
  open Basis B

  zeros≤order : ∀ {n} (P : Fin n → Point) → Separated P → ∀ h → ¬ (h ≈ 0#) → (∀ i → ev (P i) h ≡ F.0#) → n ≤ ν h
  zeros≤order {n} P sep h h≉0 van = NP.≮⇒≥ λ lt → contradiction (dependence vec (w K) (λ x → span K (vec x) 2g≤K (vec-order x)) (fits lt))
    where
    open Interpolate P sep
    total : ∀ {m} → (Fin m → ℕ) → ℕ
    total {zero} _ = 0
    total {suc m} f = f zero + total (λ i → f (suc i))
    ≤total : ∀ {m} (f : Fin m → ℕ) i → f i ≤ total f
    ≤total f zero = NP.m≤m+n _ _
    ≤total f (suc i) = NP.≤-trans (≤total (λ i → f (suc i)) i) (NP.m≤n+m _ (f zero))

    K′ = total (λ i → ν (e i)) + (g + g)
    K = K′ + ν h
    D = suc K ∸ g
    D′ = suc K′ ∸ g
    2g≤K′ : g + g ≤ suc K′
    2g≤K′ = NP.m≤n⇒m≤1+n (NP.m≤n+m (g + g) (total (λ i → ν (e i))))
    2g≤K : g + g ≤ suc K
    2g≤K = NP.≤-trans 2g≤K′ (s≤s (NP.m≤m+n K′ (ν h)))

    hw : Fin D′ → Carrier
    hw j = h ⊠ w K′ j

    hw-order : ∀ j → ν (hw j) ≤ K
    hw-order j = P.subst (_≤ K) (P.sym (ν-* h≉0 (w-nonzero K′ j)))
      (NP.≤-trans (NP.+-monoʳ-≤ (ν h) (w-order K′ j)) (NP.≤-reflexive (NP.+-comm (ν h) K′)))

    e-order : ∀ i → ν (e i) ≤ K
    e-order i = NP.≤-trans (≤total (λ i → ν (e i)) i) (NP.≤-trans (NP.m≤m+n _ (g + g)) (NP.m≤m+n K′ (ν h)))

    vec : Fin (n + D′) → Carrier
    vec x = [ e , hw ]′ (splitAt n x)

    vec-order : ∀ x → ν (vec x) ≤ K
    vec-order x with splitAt n x
    ... | inj₁ i = e-order i
    ... | inj₂ j = hw-order j

    fits : ν h < n → D < n + D′
    fits lt = P.subst (_< n + D′) (P.sym eq) (NP.+-monoˡ-< D′ lt)
      where
      g≤ : g ≤ suc K′
      g≤ = NP.≤-trans (NP.m≤m+n g g) 2g≤K′
      eq : D ≡ ν h + D′
      eq = P.trans (P.cong (λ t → suc t ∸ g) (NP.+-comm K′ (ν h)))
        (P.trans (P.cong (_∸ g) (P.sym (NP.+-suc (ν h) K′))) (NP.+-∸-assoc (ν h) g≤))

    contradiction : Dependence vec → ⊥
    contradiction (z , z0 , x , zx) = no-zero-divisor h≉0 hsum λ s0 →
        proj₁ (independence ν-const zʷ (w K′) (w-nonzero K′) (w-distinct K′) (proj₁ right) (proj₂ right)) s0
      where
      zᵉ : Fin n → F.Carrier
      zᵉ i = z (i ↑ˡ D′)
      zʷ : Fin D′ → F.Carrier
      zʷ j = z (n ↑ʳ j)

      split : combo zᵉ e ⊞ combo zʷ hw ≈ 0#
      split = trans (sym (trans (sum-split n _) (+-cong (SR.sum-cong left≈) (SR.sum-cong right≈)))) z0
        where
        sum-split : ∀ m {k} (f : Fin (m + k) → Carrier) → sum f ≈ sum (λ i → f (i ↑ˡ k)) ⊞ sum (λ j → f (m ↑ʳ j))
        sum-split zero f = sym (+-identityˡ _)
        sum-split (suc m) f = trans (+-congˡ (sum-split m (λ i → f (suc i)))) (sym (+-assoc _ _ _))
        left≈ : ∀ i → ι (z (i ↑ˡ D′)) ⊠ vec (i ↑ˡ D′) ≈ ι (zᵉ i) ⊠ e i
        left≈ i = *-congˡ (reflexive (P.cong [ e , hw ]′ (splitAt-↑ˡ n i D′)))
        right≈ : ∀ j → ι (z (n ↑ʳ j)) ⊠ vec (n ↑ʳ j) ≈ ι (zʷ j) ⊠ hw j
        right≈ j = *-congˡ (reflexive (P.cong [ e , hw ]′ (splitAt-↑ʳ n D′ j)))

      zᵉ≡0 : ∀ i → zᵉ i ≡ F.0#
      zᵉ≡0 j = P.trans (P.sym (P.trans (P.cong₂ F._+_ first second) (F.+-identityʳ _)))
        (P.trans (P.sym (+-homo (P j) _ _)) (P.trans (⟦⟧-cong (P j) split) (0#-homo (P j))))
        where
        first : ev (P j) (combo zᵉ e) ≡ zᵉ j
        first = P.trans (ev-combo (P j) zᵉ e) (P.trans (sumF≗ (λ i → zᵉ i F.* ev (P j) (e i)) (λ i → zᵉ i F.* delta i j) (λ i → P.cong (zᵉ i F.*_) (e-at j i))) (sum-delta zᵉ j))
        second : ev (P j) (combo zʷ hw) ≡ F.0#
        second = P.trans (ev-combo (P j) zʷ hw) (sumF0 (λ i → zʷ i F.* ev (P j) (hw i)) λ i → P.trans (P.cong (zʷ i F.*_)
          (P.trans (ev-* (P j) h (w K′ i)) (P.trans (P.cong (λ t → t F.* ev (P j) (w K′ i)) (van j)) (F.zeroˡ (ev (P j) (w K′ i)))))) (F.zeroʳ (zʷ i)))

      swap : ∀ x y z → x ⊠ (y ⊠ z) ≈ y ⊠ (x ⊠ z)
      swap x y z = trans (sym (*-assoc x y z)) (trans (*-congʳ (*-comm x y)) (*-assoc y x z))

      hsum : h ⊠ combo zʷ (w K′) ≈ 0#
      hsum = begin
        h ⊠ combo zʷ (w K′)                  ≈⟨ *-distribˡ-sum h (λ j → ι (zʷ j) ⊠ w K′ j) ⟩
        sum (λ j → h ⊠ (ι (zʷ j) ⊠ w K′ j)) ≈⟨ SR.sum-cong (λ j → swap h (ι (zʷ j)) (w K′ j)) ⟩
        combo zʷ hw                          ≈⟨ +-identityˡ _ ⟨
        0# ⊞ combo zʷ hw                     ≈⟨ +-congʳ e0 ⟨
        combo zᵉ e ⊞ combo zʷ hw             ≈⟨ split ⟩
        0#                                   ∎
        where
        e0 : combo zᵉ e ≈ 0#
        e0 = lemma zᵉ e zᵉ≡0
          where
          lemma : ∀ {m} (a : Fin m → F.Carrier) v → (∀ i → a i ≡ F.0#) → combo a v ≈ 0#
          lemma {zero} a v _ = refl
          lemma {suc m} a v q = trans (+-cong (trans (*-congʳ (trans (ι.⟦⟧-cong (q zero)) ι.0#-homo)) (zeroˡ _))
            (lemma (λ i → a (suc i)) (λ i → v (suc i)) (λ i → q (suc i)))) (+-identityˡ 0#)

      right : Σ (Fin D′) λ j → zʷ j ≢ F.0#
      right = locate (splitAt n x) P.refl
        where
        open import Data.Fin.Properties using (splitAt⁻¹-↑ˡ; splitAt⁻¹-↑ʳ)
        locate : ∀ s → splitAt n x ≡ s → Σ (Fin D′) λ j → zʷ j ≢ F.0#
        locate (inj₁ i) q = ⊥-elim (zx (P.trans (P.cong z (P.sym (splitAt⁻¹-↑ˡ q))) (zᵉ≡0 i)))
        locate (inj₂ j) q = j , λ h0 → zx (P.trans (P.cong z (P.sym (splitAt⁻¹-↑ʳ q))) h0)
