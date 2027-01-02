{-# OPTIONS --safe --without-K #-}
-- The rational points of the projective line over a finite field F on Fin n.
--
-- A point of P¹(F) is a line through 0 in F², given by a nonzero pair (x, y) up to nonzero scalars:
-- (x, y) ∼ (x', y') when (x', y') = (c·x, c·y) for some c ≠ 0 (`_∼_`, an equivalence relation).
-- Every class has exactly one normal form: [a : 1] for y ≠ 0 (a = x/y), and [1 : 0] = ∞ for y = 0.
--   `normalize` : nonzero pairs → F ⊎ ⊤ and `point` : F ⊎ ⊤ → nonzero pairs;
--   `normalize-point`: normalize ∘ point = id;   `point-normalize`: point (normalize v) ∼ v;
--   `normalize-respects`, `normalize-reflects`: normalize v ≡ normalize w ⇔ v ∼ w.
-- Hence normalize induces a bijection P¹(F) = (nonzero pairs)/∼ ≅ F ⊎ {∞}, and
--   `points` : F ⊎ ⊤ ↔ Fin (suc n), so P¹(F) has n + 1 points.
-- Hypotheses: the commutative-ring axioms on Fin n with _≡_, multiplicative inverses of nonzero elements.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, §6.1 (projective spaces over F_q).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (∃; Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.ProjectiveLinePoints {n : ℕ}
  {_⊕_ _⊗_ : Fin n → Fin n → Fin n} {⊖_ : Fin n → Fin n} {𝟘 𝟙 : Fin n}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  where

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Nullary.Negation.Core using (¬_)
open import Function.Bundles using (_↔_; mk↔ₛ′)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open Relation.Binary.PropositionalEquality.≡-Reasoning

open IsCommutativeRing isField using (*-assoc; *-comm; *-identityˡ; *-identityʳ; zeroˡ; zeroʳ)

------------------------------------------------------------------------
-- Nonzero pairs and scaling.

NonZero : Set
NonZero = Σ (Fin n × Fin n) λ (x , y) → ¬ (x ≡ 𝟘 × y ≡ 𝟘)

-- v ∼ w: w is a nonzero multiple of v.
_∼_ : NonZero → NonZero → Set
((x , y) , _) ∼ ((x′ , y′) , _) = ∃ λ c → c ≢ 𝟘 × x′ ≡ c ⊗ x × y′ ≡ c ⊗ y

private
  inv : ∀ c → c ≢ 𝟘 → Fin n
  inv c c≢0 = proj₁ (inverse c c≢0)

  inv-r : ∀ c c≢0 → c ⊗ inv c c≢0 ≡ 𝟙
  inv-r c c≢0 = proj₂ (inverse c c≢0)

  inv-l : ∀ c c≢0 → inv c c≢0 ⊗ c ≡ 𝟙
  inv-l c c≢0 = trans (*-comm _ c) (inv-r c c≢0)

  -- c·(c⁻¹·x) = x and c⁻¹·(c·x) = x.
  cancel : ∀ c d x → d ⊗ c ≡ 𝟙 → d ⊗ (c ⊗ x) ≡ x
  cancel c d x dc = trans (sym (*-assoc d c x)) (trans (cong (_⊗ x) dc) (*-identityˡ x))

  inv≢0 : ∀ c c≢0 → inv c c≢0 ≢ 𝟘
  inv≢0 c c≢0 eq = nontrivial (trans (sym (inv-r c c≢0)) (trans (cong (c ⊗_) eq) (zeroʳ c)))

  -- No zero divisors.
  mul≢0 : ∀ c y → c ≢ 𝟘 → y ≢ 𝟘 → c ⊗ y ≢ 𝟘
  mul≢0 c y c≢0 y≢0 eq = y≢0 (trans (sym (cancel c (inv c c≢0) y (inv-l c c≢0)))
    (trans (cong (inv c c≢0 ⊗_) eq) (zeroʳ _)))

  -- z·b = a ⇒ z = a·b⁻¹.
  div-unique : ∀ z a b b≢0 → z ⊗ b ≡ a → z ≡ a ⊗ inv b b≢0
  div-unique z a b b≢0 eq = begin
    z                       ≡⟨ sym (*-identityʳ z) ⟩
    z ⊗ 𝟙                   ≡⟨ cong (z ⊗_) (sym (inv-r b b≢0)) ⟩
    z ⊗ (b ⊗ inv b b≢0)     ≡⟨ sym (*-assoc z b _) ⟩
    (z ⊗ b) ⊗ inv b b≢0     ≡⟨ cong (_⊗ inv b b≢0) eq ⟩
    a ⊗ inv b b≢0           ∎

------------------------------------------------------------------------
-- ∼ is an equivalence relation.

∼-refl : ∀ v → v ∼ v
∼-refl ((x , y) , _) = 𝟙 , nontrivial , sym (*-identityˡ x) , sym (*-identityˡ y)

∼-sym : ∀ {v w} → v ∼ w → w ∼ v
∼-sym {(x , y) , _} (c , c≢0 , refl , refl) =
  inv c c≢0 , inv≢0 c c≢0 , sym (cancel c _ x (inv-l c c≢0)) , sym (cancel c _ y (inv-l c c≢0))

∼-trans : ∀ {u v w} → u ∼ v → v ∼ w → u ∼ w
∼-trans {(x , y) , _} (c , c≢0 , refl , refl) (d , d≢0 , refl , refl) =
  d ⊗ c , mul≢0 d c d≢0 c≢0 , sym (*-assoc d c x) , sym (*-assoc d c y)

------------------------------------------------------------------------
-- Normal forms: inj₁ a is [a : 1], inj₂ tt is ∞ = [1 : 0].

Point : Set
Point = Fin n ⊎ ⊤

point : Point → NonZero
point (inj₁ a) = (a , 𝟙) , λ (_ , 1≡0) → nontrivial 1≡0
point (inj₂ tt) = (𝟙 , 𝟘) , λ (1≡0 , _) → nontrivial 1≡0

private
  norm : ∀ x y → ¬ (x ≡ 𝟘 × y ≡ 𝟘) → Point
  norm x y _ with y ≟ 𝟘
  ... | yes _ = inj₂ tt
  ... | no y≢0 = inj₁ (x ⊗ inv y y≢0)

normalize : NonZero → Point
normalize ((x , y) , nz) = norm x y nz

normalize-point : ∀ p → normalize (point p) ≡ p
normalize-point (inj₁ a) with 𝟙 ≟ 𝟘
... | yes 1≡0 = ⊥-elim (nontrivial 1≡0)
... | no 1≢0 = cong inj₁ (sym (div-unique a a 𝟙 1≢0 (*-identityʳ a)))
normalize-point (inj₂ tt) with 𝟘 ≟ 𝟘
... | yes _ = refl
... | no 0≢0 = ⊥-elim (0≢0 refl)

point-normalize : ∀ v → point (normalize v) ∼ v
point-normalize ((x , y) , nz) with y ≟ 𝟘
... | yes refl = x , (λ x≡0 → nz (x≡0 , refl)) , sym (*-identityʳ x) , sym (zeroʳ x)
... | no y≢0 = y , y≢0 , eq , sym (*-identityʳ y)
  where
  eq : x ≡ y ⊗ (x ⊗ inv y y≢0)
  eq = sym (trans (cong (y ⊗_) (*-comm x _)) (cancel (inv y y≢0) y x (inv-r y y≢0)))

private
  norm-scale : ∀ c x y nz nz′ → c ≢ 𝟘 → norm (c ⊗ x) (c ⊗ y) nz′ ≡ norm x y nz
  norm-scale c x y nz nz′ c≢0 with y ≟ 𝟘 | c ⊗ y ≟ 𝟘
  ... | yes _ | yes _ = refl
  ... | yes refl | no cy≢0 = ⊥-elim (cy≢0 (zeroʳ c))
  ... | no y≢0 | yes cy≡0 = ⊥-elim (mul≢0 c y c≢0 y≢0 cy≡0)
  ... | no y≢0 | no cy≢0 = cong inj₁ (sym (div-unique (x ⊗ inv y y≢0) (c ⊗ x) (c ⊗ y) cy≢0 eq))
    where
    eq : (x ⊗ inv y y≢0) ⊗ (c ⊗ y) ≡ c ⊗ x
    eq = begin
      (x ⊗ inv y y≢0) ⊗ (c ⊗ y)   ≡⟨ cong ((x ⊗ inv y y≢0) ⊗_) (*-comm c y) ⟩
      (x ⊗ inv y y≢0) ⊗ (y ⊗ c)   ≡⟨ *-assoc x _ (y ⊗ c) ⟩
      x ⊗ (inv y y≢0 ⊗ (y ⊗ c))   ≡⟨ cong (x ⊗_) (cancel y _ c (inv-l y y≢0)) ⟩
      x ⊗ c                       ≡⟨ *-comm x c ⟩
      c ⊗ x                       ∎

normalize-respects : ∀ {v w} → v ∼ w → normalize v ≡ normalize w
normalize-respects {(x , y) , nz} {_ , nz′} (c , c≢0 , refl , refl) = sym (norm-scale c x y nz nz′ c≢0)

normalize-reflects : ∀ {v w} → normalize v ≡ normalize w → v ∼ w
normalize-reflects {v} {w} eq =
  ∼-trans {v} {point (normalize v)} {w} (∼-sym {point (normalize v)} {v} (point-normalize v))
    (∼-trans {point (normalize v)} {point (normalize w)} {w} (same eq) (point-normalize w))
  where
  same : ∀ {p q} → p ≡ q → point p ∼ point q
  same {p} refl = ∼-refl (point p)

------------------------------------------------------------------------
-- Counting: P¹(F) has n + 1 points.

points : Point ↔ Fin (suc n)
points = mk↔ₛ′ to from to-from from-to
  where
  to : Point → Fin (suc n)
  to (inj₁ a) = suc a
  to (inj₂ tt) = zero
  from : Fin (suc n) → Point
  from zero = inj₂ tt
  from (suc a) = inj₁ a
  to-from : ∀ i → to (from i) ≡ i
  to-from zero = refl
  to-from (suc a) = refl
  from-to : ∀ p → from (to p) ≡ p
  from-to (inj₁ a) = refl
  from-to (inj₂ tt) = refl
