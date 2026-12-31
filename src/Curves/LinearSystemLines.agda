{-# OPTIONS --safe --without-K #-}
-- The effective divisors linearly equivalent to D are the lines of L(D).
--
-- Interface. F = Fin (suc Q) is a finite field. `Div` is an abelian group of divisors with a predicate `Effective`
-- (E ≥ 0). `Fun` is the multiplicative group of non-zero functions, with the constants `const c`, c ≠ 0, and
-- `div : Fun → Div` a homomorphism whose kernel is the constants:
--   div (const c) ≈ 0,   and   div g ≈ 0 ⇒ g ≈ const c   (exact constant field F).
-- No places, degrees, Riemann–Roch or ring of functions are used.
--
-- Definitions. `InL D g` : D + div g ≥ 0, so L(D) = {0} ∪ {g | InL D g}. A line of L(D) is such a g up to a constant
-- factor (`LineOfL D`). `LinearSystem D` is the set of E ≥ 0 with E ≈ D + div g for some g.
--
-- Results.
--   `divisor↔constant`  D + div g ≈ D + div h  ⇔  g ≈ const c · h.
--   `Φ`                 LineOfL D ↔ LinearSystem D, [g] ↦ D + div g.
--   `Count.count`       if L(D) has a basis of size ℓ, LinearSystem D has `lineCount q ℓ` elements,
--   `Count.count-pred`  and (q − 1)·lineCount q ℓ = qˡ − 1.
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Lemma 5.1.2 and the proof of
-- Proposition 5.1.3 ((q − 1)·#{A ∈ c : A ≥ 0} = q^ℓ(c) − 1).
-- Related Lean: `TauCeti.Divisor.projectivizationEquivCompleteLinearSystem`,
-- google-deepmind/formal-papers, `PaperLib/NumberTheory/FunctionField/ZetaSeries.lean`, revision 5e959e168d.
open import Algebra.Bundles using (AbelianGroup)
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.LinearSystemLines {Q : ℕ}
  {_⊕_ _⊗_ : Fin (suc Q) → Fin (suc Q) → Fin (suc Q)} {⊖_ : Fin (suc Q) → Fin (suc Q)} {𝟘 𝟙 : Fin (suc Q)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {d ℓd f ℓf e} (Div : AbelianGroup d ℓd) (Fun : AbelianGroup f ℓf)
  (Effective : AbelianGroup.Carrier Div → Set e)
  (effective-resp : ∀ {D E} → AbelianGroup._≈_ Div D E → Effective D → Effective E)
  (const : (c : Fin (suc Q)) → c ≢ 𝟘 → AbelianGroup.Carrier Fun)
  (div : AbelianGroup.Carrier Fun → AbelianGroup.Carrier Div)
  (div-cong : ∀ {g h} → AbelianGroup._≈_ Fun g h → AbelianGroup._≈_ Div (div g) (div h))
  (div-∙ : ∀ g h → AbelianGroup._≈_ Div (div (AbelianGroup._∙_ Fun g h)) (AbelianGroup._∙_ Div (div g) (div h)))
  (div-const : ∀ c c≢0 → AbelianGroup._≈_ Div (div (const c c≢0)) (AbelianGroup.ε Div))
  (div-kernel : ∀ g → AbelianGroup._≈_ Div (div g) (AbelianGroup.ε Div) →
    ∃ λ c → ∃ λ (c≢0 : c ≢ 𝟘) → AbelianGroup._≈_ Fun g (const c c≢0))
  where

open import Level using (_⊔_; 0ℓ)
open import Data.Nat.Base using (_*_; _^_; _∸_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec)
open import Function.Bundles using (Inverse)
open import Function.Construct.Composition using () renaming (inverse to _∘↔_)
open import Function.Construct.Symmetry using () renaming (inverse to ↔-sym)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality using (refl; subst; setoid)
open import LinearAlgebra.ProjectiveCount using (lineCount; projective-count; line-enumeration; Line; module Over)

open Over isField inverse nontrivial using (zeros; scale; vector; vector-nonzero; decompose; unique)

private
  module D = AbelianGroup Div
  module G = AbelianGroup Fun
  module DP where
    open import Algebra.Properties.AbelianGroup Div public using (∙-cancelˡ; identityˡ-unique)
  module GP where
    open import Algebra.Properties.AbelianGroup Fun public using (//-rightDividesˡ)

q : ℕ
q = suc Q

private
  div-ε : div G.ε D.≈ D.ε
  div-ε = DP.identityˡ-unique _ _ (D.trans (D.sym (div-∙ G.ε G.ε)) (div-cong (G.identityˡ G.ε)))

-- g and h differ by a constant factor.
Associate : G.Carrier → G.Carrier → Set ℓf
Associate g h = ∃ λ c → ∃ λ (c≢0 : c ≢ 𝟘) → g G.≈ (const c c≢0 G.∙ h)

private
  div-associate : ∀ {g h} → Associate g h → div g D.≈ div h
  div-associate {g} {h} (c , c≢0 , e) = D.trans (div-cong e) (D.trans (div-∙ _ h)
    (D.trans (D.∙-congʳ (div-const c c≢0)) (D.identityˡ _)))

  associate-div : ∀ {g h} → div g D.≈ div h → Associate g h
  associate-div {g} {h} e with div-kernel (g G.∙ h G.⁻¹) quotient
    where
    quotient : div (g G.∙ h G.⁻¹) D.≈ D.ε
    quotient = D.trans (div-∙ g _) (D.trans (D.∙-congʳ e) (D.trans (D.sym (div-∙ h _))
      (D.trans (div-cong (G.inverseʳ h)) div-ε)))
  ... | c , c≢0 , k = c , c≢0 , G.trans (G.sym (GP.//-rightDividesˡ h g)) (G.∙-congʳ k)

divisor↔constant : ∀ D g h →
  (D D.∙ div g D.≈ D D.∙ div h → Associate g h) × (Associate g h → D D.∙ div g D.≈ D D.∙ div h)
divisor↔constant D g h =
  (λ e → associate-div (DP.∙-cancelˡ D _ _ e)) , (λ a → D.∙-congˡ (div-associate a))

InL : D.Carrier → G.Carrier → Set e
InL D g = Effective (D D.∙ div g)

LineOfL : D.Carrier → Setoid (f ⊔ e) ℓf
LineOfL D = record
  { Carrier = Σ G.Carrier (InL D)
  ; _≈_ = λ g h → Associate (proj₁ g) (proj₁ h)
  ; isEquivalence = record
    { refl = associate-div D.refl
    ; sym = λ a → associate-div (D.sym (div-associate a))
    ; trans = λ a b → associate-div (D.trans (div-associate a) (div-associate b))
    }
  }

LinearlyEquivalent : D.Carrier → D.Carrier → Set (f ⊔ ℓd)
LinearlyEquivalent E D = ∃ λ g → E D.≈ (D D.∙ div g)

LinearSystem : D.Carrier → Setoid (d ⊔ f ⊔ ℓd ⊔ e) ℓd
LinearSystem D = record
  { Carrier = Σ D.Carrier (λ E → Effective E × LinearlyEquivalent E D)
  ; _≈_ = λ E E′ → proj₁ E D.≈ proj₁ E′
  ; isEquivalence = record { refl = D.refl ; sym = D.sym ; trans = D.trans }
  }

Φ : ∀ D → Inverse (LineOfL D) (LinearSystem D)
Φ D = record
  { to = λ (g , p) → D D.∙ div g , p , g , D.refl
  ; from = λ (E , p , g , e) → g , effective-resp e p
  ; to-cong = λ a → D.∙-congˡ (div-associate a)
  ; from-cong = λ {(E , _ , _ , e)} {(E′ , _ , _ , e′)} E≈E′ →
      proj₁ (divisor↔constant D _ _) (D.trans (D.sym e) (D.trans E≈E′ e′))
  ; inverse =
      (λ {(E , _ , _ , e)} a → D.trans (D.∙-congˡ (div-associate a)) (D.sym e))
    , (λ {(g , _)} {(E , _ , _ , e)} E≈ → proj₁ (divisor↔constant D _ _) (D.trans (D.sym e) E≈))
  }

-- A basis of L(D) of size ℓ, as seen by the non-zero elements: coordinates for them that respect constant factors.
record Basis (D : D.Carrier) (ℓ : ℕ) : Set (f ⊔ ℓf ⊔ e) where
  field
    element : (v : Vec (Fin q) ℓ) → v ≢ zeros ℓ → G.Carrier
    element-in : ∀ v v≢0 → InL D (element v v≢0)
    spans : ∀ g → InL D g → ∃ λ v → ∃ λ v≢0 → g G.≈ element v v≢0
    scaled : ∀ v w v≢0 w≢0 c (c≢0 : c ≢ 𝟘) → v ≡ scale c w → element v v≢0 G.≈ (const c c≢0 G.∙ element w w≢0)
    reflects : ∀ v w v≢0 w≢0 c (c≢0 : c ≢ 𝟘) → element v v≢0 G.≈ (const c c≢0 G.∙ element w w≢0) → v ≡ scale c w

module Count (D : D.Carrier) {ℓ} (basis : Basis D ℓ) where
  open Basis basis

  private
    at : Line q ℓ → Σ G.Carrier (InL D)
    at l = element (vector l) (vector-nonzero l) , element-in _ _

    Lines = setoid (Line q ℓ)
    module L = Setoid (LineOfL D)

    line-of : ∀ g → ∃ λ l → L._≈_ (at l) g
    line-of (g , p) with spans g p
    ... | v , v≢0 , g≈ with decompose v v≢0
    ...   | c , l , c≢0 , v≡ = l , L.sym {x = g , p} {y = at l}
            (c , c≢0 , G.trans g≈ (scaled v (vector l) v≢0 (vector-nonzero l) c c≢0 v≡))

    at-injective : ∀ l m → L._≈_ (at l) (at m) → l ≡ m
    at-injective l m (c , c≢0 , e) = proj₂ (unique 𝟙 c l m nontrivial c≢0
      (subst (λ v → v ≡ scale c (vector m)) (scale-one (vector l))
        (reflects _ _ (vector-nonzero l) (vector-nonzero m) c c≢0 e)))
      where
      open IsCommutativeRing isField using (*-identityˡ)
      open import Data.Vec.Properties using (map-id; map-cong)
      open import Relation.Binary.PropositionalEquality using (sym; trans)
      scale-one : ∀ {n} (v : Vec (Fin q) n) → v ≡ scale 𝟙 v
      scale-one v = sym (trans (map-cong *-identityˡ v) (map-id v))

    coordinates : Inverse Lines (LineOfL D)
    coordinates = record
      { to = at
      ; from = λ g → proj₁ (line-of g)
      ; to-cong = λ { refl → L.refl {at _} }
      ; from-cong = λ {g} {h} g≈h → at-injective _ _
          (L.trans {at _} {g} {at _} (proj₂ (line-of g))
            (L.trans {g} {h} {at _} g≈h (L.sym {at _} {h} (proj₂ (line-of h)))))
      ; inverse =
          (λ {g} {l} e → L.trans {at l} {at (proj₁ (line-of g))} {g}
              (subst (λ k → L._≈_ (at l) (at k)) e (L.refl {at l})) (proj₂ (line-of g)))
        , (λ {l} {g} e → at-injective _ _ (L.trans {at _} {g} {at l} (proj₂ (line-of g)) e))
      }

  count : Inverse (setoid (Fin (lineCount q ℓ))) (LinearSystem D)
  count = ↔-sym (line-enumeration q ℓ) ∘↔ (coordinates ∘↔ Φ D)

  count-pred : Q * lineCount q ℓ ≡ q ^ ℓ ∸ 1
  count-pred = projective-count Q ℓ
