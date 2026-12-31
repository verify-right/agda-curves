{-# OPTIONS --safe --without-K #-}
-- #{E ≥ 0 : E ~ D} = (qˡ − 1)/(q − 1) for a field K ⊇ F_q of functions and a basis of L(D) of size ℓ.
--
-- Interface. F = Fin (suc Q) is a finite field. K is a commutative ring with 1 ≉ 0 and inverses of non-zero elements,
-- with ι : F → K multiplicative and ι 1 ≈ 1.  `div x p` is the divisor of x, for p : x ≉ 0, in an abelian group Div
-- with a predicate `Effective`.  `div` is a homomorphism, div (ι c) ≈ 0, and div x ≈ 0 ⇒ x ≈ ι c (exact constant
-- field F).
--
-- `L D x`: x ≈ 0, or x ≉ 0 and D + div x ≥ 0.  `FieldBasis D ℓ`: coordinates b : Fˡ → K, homogeneous and injective,
-- with image L(D).  Additivity of b and of L(D) is not used.
--
-- Result. `Basis.count`: #{E ≥ 0 : E ~ D} = lineCount q ℓ, and (q − 1)·lineCount q ℓ = qˡ − 1.  The bijection with
-- lines is `Curves.LinearSystemLines.Φ`, applied to the multiplicative group of K.
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Definition 1.4.4, Lemma 5.1.2.
open import Algebra.Bundles using (AbelianGroup; CommutativeRing)
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (∃; _×_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.LinearSystemField {Q : ℕ}
  {_⊕_ _⊗_ : Fin (suc Q) → Fin (suc Q) → Fin (suc Q)} {⊖_ : Fin (suc Q) → Fin (suc Q)} {𝟘 𝟙 : Fin (suc Q)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {k ℓk d ℓd e} (K : CommutativeRing k ℓk) (open CommutativeRing K using (Carrier; _≈_; _*_; 0#; 1#))
  (inverseᴷ : ∀ x → ¬ x ≈ 0# → ∃ λ y → x * y ≈ 1#)
  (nontrivialᴷ : ¬ 1# ≈ 0#)
  (ι : Fin (suc Q) → Carrier)
  (ι-* : ∀ a b → ι (a ⊗ b) ≈ ι a * ι b)
  (ι-1 : ι 𝟙 ≈ 1#)
  (Div : AbelianGroup d ℓd)
  (Effective : AbelianGroup.Carrier Div → Set e)
  (effective-resp : ∀ {D E} → AbelianGroup._≈_ Div D E → Effective D → Effective E)
  (div : (x : Carrier) → ¬ x ≈ 0# → AbelianGroup.Carrier Div)
  (div-cong : ∀ {x y} p r → x ≈ y → AbelianGroup._≈_ Div (div x p) (div y r))
  (div-* : ∀ x y p r s → AbelianGroup._≈_ Div (div (x * y) s) (AbelianGroup._∙_ Div (div x p) (div y r)))
  (div-const : ∀ c → c ≢ 𝟘 → ∀ p → AbelianGroup._≈_ Div (div (ι c) p) (AbelianGroup.ε Div))
  (div-kernel : ∀ x p → AbelianGroup._≈_ Div (div x p) (AbelianGroup.ε Div) → ∃ λ c → c ≢ 𝟘 × x ≈ ι c)
  where

open import Level using (_⊔_)
open import Data.Nat.Base using (_*_; _^_; _∸_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_)
open import Data.Vec.Base using (Vec)
open import Function.Bundles using (Inverse)
open import Relation.Binary.PropositionalEquality using (subst; setoid)
open import Algebra.Structures using (IsAbelianGroup)
open import LinearAlgebra.ProjectiveCount using (lineCount; module Over)

open Over isField inverse nontrivial using (zeros; scale)

private
  module R = CommutativeRing K
  module D = AbelianGroup Div

  product-nonzero : ∀ {x y} → ¬ x ≈ 0# → ¬ y ≈ 0# → ¬ (x R.* y) ≈ 0#
  product-nonzero {x} {y} x≉0 y≉0 xy≈0 with inverseᴷ x x≉0
  ... | x⁻¹ , xx⁻¹ = y≉0 (R.trans (R.sym (R.*-identityˡ y))
    (R.trans (R.*-congʳ (R.trans (R.sym xx⁻¹) (R.*-comm x x⁻¹)))
      (R.trans (R.*-assoc x⁻¹ x y) (R.trans (R.*-congˡ xy≈0) (R.zeroʳ x⁻¹)))))

  ι-nonzero : ∀ c → c ≢ 𝟘 → ¬ ι c ≈ 0#
  ι-nonzero c c≢0 ιc≈0 with inverse c c≢0
  ... | c⁻¹ , cc⁻¹ = nontrivialᴷ (R.trans (R.sym ι-1) (R.trans (R.reflexive (≡.cong ι (≡.sym cc⁻¹)))
    (R.trans (ι-* c c⁻¹) (R.trans (R.*-congʳ ιc≈0) (R.zeroˡ (ι c⁻¹))))))
    where import Relation.Binary.PropositionalEquality as ≡

  Unit : Set (k ⊔ ℓk)
  Unit = Σ Carrier (λ x → ¬ x ≈ 0#)

  _·_ : Unit → Unit → Unit
  (x , p) · (y , r) = x R.* y , product-nonzero p r

  _⁻¹ : Unit → Unit
  (x , p) ⁻¹ = proj₁ (inverseᴷ x p) , λ z → nontrivialᴷ (R.trans (R.sym (proj₂ (inverseᴷ x p)))
    (R.trans (R.*-congˡ z) (R.zeroʳ x)))

  one : Unit
  one = 1# , nontrivialᴷ

  units : AbelianGroup (k ⊔ ℓk) ℓk
  units = record
    { Carrier = Unit ; _≈_ = λ u v → proj₁ u ≈ proj₁ v ; _∙_ = _·_ ; ε = one ; _⁻¹ = _⁻¹
    ; isAbelianGroup = record
      { isGroup = record
        { isMonoid = record
          { isSemigroup = record
            { isMagma = record
              { isEquivalence = record { refl = R.refl ; sym = R.sym ; trans = R.trans }
              ; ∙-cong = R.*-cong }
            ; assoc = λ u v w → R.*-assoc _ _ _ }
          ; identity = (λ u → R.*-identityˡ _) , (λ u → R.*-identityʳ _) }
        ; inverse = (λ (x , p) → R.trans (R.*-comm _ x) (proj₂ (inverseᴷ x p)))
                  , (λ (x , p) → proj₂ (inverseᴷ x p))
        ; ⁻¹-cong = λ {(x , p)} {(y , r)} x≈y → inverse-unique x p y r x≈y }
      ; comm = λ u v → R.*-comm _ _ }
    }
    where
    inverse-unique : ∀ x p y r → x ≈ y → proj₁ (inverseᴷ x p) ≈ proj₁ (inverseᴷ y r)
    inverse-unique x p y r x≈y =
      let x′ = proj₁ (inverseᴷ x p) ; y′ = proj₁ (inverseᴷ y r)
          xx′ = proj₂ (inverseᴷ x p) ; yy′ = proj₂ (inverseᴷ y r)
      in R.trans (R.sym (R.*-identityʳ x′)) (R.trans (R.*-congˡ (R.sym yy′))
        (R.trans (R.sym (R.*-assoc x′ y y′)) (R.trans (R.*-congʳ (R.trans (R.*-congˡ (R.sym x≈y))
          (R.trans (R.*-comm x′ x) xx′))) (R.*-identityˡ y′))))

  const : (c : Fin (suc Q)) → c ≢ 𝟘 → Unit
  const c c≢0 = ι c , ι-nonzero c c≢0

open import Curves.LinearSystemLines isField inverse nontrivial Div units Effective effective-resp const
  (λ u → div (proj₁ u) (proj₂ u))
  (λ {u} {v} → div-cong (proj₂ u) (proj₂ v))
  (λ u v → div-* (proj₁ u) (proj₁ v) (proj₂ u) (proj₂ v) (proj₂ (u · v)))
  (λ c c≢0 → div-const c c≢0 (ι-nonzero c c≢0))
  (λ u z → let c , c≢0 , x≈ = div-kernel (proj₁ u) (proj₂ u) z in c , c≢0 , x≈)
  public

L : D.Carrier → Carrier → Set (ℓk ⊔ e)
L E x = x ≈ 0# ⊎ Σ (¬ x ≈ 0#) (λ p → Effective (E D.∙ div x p))

record FieldBasis (E : D.Carrier) (ℓ : ℕ) : Set (k ⊔ ℓk ⊔ e) where
  field
    b : Vec (Fin q) ℓ → Carrier
    b-zero : b (zeros ℓ) ≈ 0#
    b-scale : ∀ c v → b (scale c v) ≈ ι c R.* b v
    b-injective : ∀ v w → b v ≈ b w → v ≡ w
    b-in : ∀ v → L E (b v)
    b-onto : ∀ x → L E x → ∃ λ v → b v ≈ x

module FromField (E : D.Carrier) {ℓ} (fieldBasis : FieldBasis E ℓ) where
  open FieldBasis fieldBasis
  open import Data.Sum.Base using (inj₁; inj₂)
  open import Data.Empty using (⊥-elim)

  private
    b-nonzero : ∀ v → v ≢ zeros ℓ → ¬ b v ≈ 0#
    b-nonzero v v≢0 z = v≢0 (b-injective v (zeros ℓ) (R.trans z (R.sym b-zero)))

    effective : ∀ v p → L E (b v) → Effective (E D.∙ div (b v) p)
    effective v p (inj₁ z) = ⊥-elim (p z)
    effective v p (inj₂ (r , eff)) = effective-resp (D.∙-congˡ (div-cong r p R.refl)) eff

  basis : Basis E ℓ
  basis = record
    { element = λ v v≢0 → b v , b-nonzero v v≢0
    ; element-in = λ v v≢0 → effective v (b-nonzero v v≢0) (b-in v)
    ; spans = span
    ; scaled = λ v w _ _ c _ v≡ → R.trans (R.reflexive (cong b v≡)) (b-scale c w)
    ; reflects = λ v w _ _ c _ h → b-injective v (scale c w) (R.trans h (R.sym (b-scale c w)))
    }
    where
    open import Relation.Binary.PropositionalEquality using (cong)
    span : ∀ (g : Unit) → InL E g → ∃ λ v → ∃ λ (v≢0 : v ≢ zeros ℓ) → proj₁ g ≈ b v
    span (x , p) eff with b-onto x (inj₂ (p , eff))
    ... | v , bv≈x = v , (λ v≡0 → p (R.trans (R.sym bv≈x)
      (R.trans (R.reflexive (cong b v≡0)) b-zero))) , R.sym bv≈x

  open Count E basis public using (count; count-pred)
