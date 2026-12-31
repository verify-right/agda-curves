{-# OPTIONS --safe --without-K #-}
-- Regression for `Curves.TwoMapSuperellipticBound`: y² = x³ + 1 over F₂₅ = F₅[u]/(u² − 2).
--
-- Here m = 2, d = 3, g = 1, s = 5 > (g+1)² = 4. The curve has 35 affine points, its quadratic twist
-- y² = u(x³+1) has 15, and the theorem gives at most 39 (and at least 11 by `Curves.TwoMapTwist`).
-- In the coordinate ring y·y wraps to x³+1, and the leading terms of y² and x³ cancel: y² − x³ = 1.
module Curves.TwoMapSuperellipticExample where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (_%_; m%n<n)
open import Data.Nat.Primality using (Prime; prime?)
open import Data.Nat.Coprimality using (Coprime; coprime?)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; fromℕ<; combine; quotient; remainder)
open import Data.Fin.Properties using (_≟_; all?; any?; remQuot-combine; combine-remQuot)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; length; filter; allFin; cartesianProduct)
open import Relation.Nullary using (yes; no; Dec; ¬_)
open import Relation.Nullary.Decidable using (from-yes; _→-dec_; ¬?)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; isEquivalence)
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)

------------------------------------------------------------------------
-- F₅ on Fin 5, with the laws checked case by case.

mod5 : ℕ → Fin 5
mod5 n = fromℕ< (m%n<n n 5)

_+₅_ _*₅_ : Fin 5 → Fin 5 → Fin 5
a +₅ b = mod5 (toℕ a + toℕ b)
a *₅ b = mod5 (toℕ a * toℕ b)

neg₅ : Fin 5 → Fin 5
neg₅ zero = zero
neg₅ (suc zero) = suc (suc (suc (suc zero)))
neg₅ (suc (suc zero)) = suc (suc (suc zero))
neg₅ (suc (suc (suc zero))) = suc (suc zero)
neg₅ (suc (suc (suc (suc zero)))) = suc zero

F₅ : CommutativeRing _ _
F₅ = record
  { Carrier = Fin 5 ; _≈_ = _≡_ ; _+_ = _+₅_ ; _*_ = _*₅_ ; -_ = neg₅ ; 0# = zero ; 1# = suc zero
  ; isCommutativeRing = record
    { isRing = record
      { +-isAbelianGroup = record
        { isGroup = record
          { isMonoid = record
            { isSemigroup = record
              { isMagma = record { isEquivalence = isEquivalence ; ∙-cong = cong₂ _+₅_ }
              ; assoc = from-yes (all? λ a → all? λ b → all? λ c → ((a +₅ b) +₅ c) ≟ (a +₅ (b +₅ c))) }
            ; identity = from-yes (all? λ a → (zero +₅ a) ≟ a) , from-yes (all? λ a → (a +₅ zero) ≟ a) }
          ; inverse = from-yes (all? λ a → (neg₅ a +₅ a) ≟ zero) , from-yes (all? λ a → (a +₅ neg₅ a) ≟ zero)
          ; ⁻¹-cong = cong neg₅ }
        ; comm = from-yes (all? λ a → all? λ b → (a +₅ b) ≟ (b +₅ a)) }
      ; *-cong = cong₂ _*₅_
      ; *-assoc = from-yes (all? λ a → all? λ b → all? λ c → ((a *₅ b) *₅ c) ≟ (a *₅ (b *₅ c)))
      ; *-identity = from-yes (all? λ a → (suc zero *₅ a) ≟ a) , from-yes (all? λ a → (a *₅ suc zero) ≟ a)
      ; distrib = from-yes (all? λ a → all? λ b → all? λ c → (a *₅ (b +₅ c)) ≟ ((a *₅ b) +₅ (a *₅ c))) ,
                  from-yes (all? λ a → all? λ b → all? λ c → ((b +₅ c) *₅ a) ≟ ((b *₅ a) +₅ (c *₅ a)))
      }
    ; *-comm = from-yes (all? λ a → all? λ b → (a *₅ b) ≟ (b *₅ a)) }
  }

------------------------------------------------------------------------
-- F₂₅ = F₅[√2], carried by Fin 25.

open import Ring.QuadraticExtension F₅ (suc (suc zero)) as Q using (_+√_; re; im)
private
  module E = CommutativeRing Q.quadraticRing

enc : Q.Q → Fin 25
enc x = combine (re x) (im x)

dec : Fin 25 → Q.Q
dec k = quotient {5} 5 k +√ remainder {5} 5 k

dec-enc : ∀ x → dec (enc x) ≡ x
dec-enc (a +√ b) = cong (λ p → proj₁ p +√ proj₂ p) (remQuot-combine a b)

enc-dec : ∀ k → enc (dec k) ≡ k
enc-dec k = combine-remQuot {5} 5 k

_⊕_ _⊗_ : Fin 25 → Fin 25 → Fin 25
a ⊕ b = enc (dec a E.+ dec b)
a ⊗ b = enc (dec a E.* dec b)

⊖_ : Fin 25 → Fin 25
⊖ a = enc (E.- dec a)

𝟘 𝟙 : Fin 25
𝟘 = enc E.0#
𝟙 = enc E.1#

private
  eq : ∀ {x y} → x E.≈ y → x ≡ y
  eq (p , r) = cong₂ _+√_ p r

  lift : ∀ {x y} → x E.≈ y → enc x ≡ enc y
  lift h = cong enc (eq h)

  inside : ∀ x (g : Q.Q → Q.Q) → enc (g (dec (enc x))) ≡ enc (g x)
  inside x g = cong (λ z → enc (g z)) (dec-enc x)

isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙
isField = record
  { isRing = record
    { +-isAbelianGroup = record
      { isGroup = record
        { isMonoid = record
          { isSemigroup = record
            { isMagma = record { isEquivalence = isEquivalence ; ∙-cong = cong₂ _⊕_ }
            ; assoc = λ a b c → trans (inside (dec a E.+ dec b) (E._+ dec c))
                (trans (lift (E.+-assoc (dec a) (dec b) (dec c))) (sym (inside (dec b E.+ dec c) (dec a E.+_)))) }
          ; identity = (λ a → trans (inside E.0# (E._+ dec a)) (trans (lift (E.+-identityˡ (dec a))) (enc-dec a))) ,
                       (λ a → trans (inside E.0# (dec a E.+_)) (trans (lift (E.+-identityʳ (dec a))) (enc-dec a))) }
        ; inverse = (λ a → trans (inside (E.- dec a) (E._+ dec a)) (lift (E.-‿inverseˡ (dec a)))) ,
                    (λ a → trans (inside (E.- dec a) (dec a E.+_)) (lift (E.-‿inverseʳ (dec a))))
        ; ⁻¹-cong = cong ⊖_ }
      ; comm = λ a b → lift (E.+-comm (dec a) (dec b)) }
    ; *-cong = cong₂ _⊗_
    ; *-assoc = λ a b c → trans (inside (dec a E.* dec b) (E._* dec c))
        (trans (lift (E.*-assoc (dec a) (dec b) (dec c))) (sym (inside (dec b E.* dec c) (dec a E.*_))))
    ; *-identity = (λ a → trans (inside E.1# (E._* dec a)) (trans (lift (E.*-identityˡ (dec a))) (enc-dec a))) ,
                   (λ a → trans (inside E.1# (dec a E.*_)) (trans (lift (E.*-identityʳ (dec a))) (enc-dec a)))
    ; distrib = (λ a b c → trans (inside (dec b E.+ dec c) (dec a E.*_))
                   (trans (lift (E.distribˡ (dec a) (dec b) (dec c)))
                   (sym (cong₂ (λ x y → enc (x E.+ y)) (dec-enc (dec a E.* dec b)) (dec-enc (dec a E.* dec c)))))) ,
                (λ a b c → trans (inside (dec b E.+ dec c) (E._* dec a))
                   (trans (lift (E.distribʳ (dec a) (dec b) (dec c)))
                   (sym (cong₂ (λ x y → enc (x E.+ y)) (dec-enc (dec b E.* dec a)) (dec-enc (dec c E.* dec a))))))
    }
  ; *-comm = λ a b → lift (E.*-comm (dec a) (dec b)) }

private
  inverses : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙
  inverses = from-yes (all? λ x → ¬? (x ≟ 𝟘) →-dec any? λ y → (x ⊗ y) ≟ 𝟙)

  nontrivial : 𝟙 ≢ 𝟘
  nontrivial ()

------------------------------------------------------------------------
-- y² = x³ + 1.

open import Algebra.Polynomial.Base isField using (Poly; const; -ₚ_)
open import Algebra.Polynomial.DegreeBound isField using (Below; below)
open import Algebra.Polynomial.Degree isField _≟_ using (_≈?_)

private
  f₀ : Poly
  f₀ = const 𝟙

  f₀-below : Below f₀ 3
  f₀-below = below λ { (suc i) _ → refl }

  coprime : Coprime 2 3
  coprime = from-yes (coprime? 2 3)

open import Curves.TwoMapSuperellipticBound isField inverses nontrivial 1 3 (s≤s z≤n) coprime f₀ f₀-below
  using (affine; affine-bound; g; onCurve?)

genus : g ≡ 1
genus = refl

points : length affine ≡ 35
points = refl

bound : suc (length affine) ≤ 40
bound = affine-bound 5 5 1 (from-yes (prime? 5)) refl refl refl
  (from-yes (NP._<?_ (suc g * suc g) 5))

-- The twist by u = √2.
u : Fin 25
u = enc (zero +√ suc zero)

private
  twisted? : (z : Fin 25 × Fin 25) → Dec (proj₂ z ⊗ proj₂ z ≡ u ⊗ (((proj₁ z ⊗ proj₁ z) ⊗ proj₁ z) ⊕ 𝟙))
  twisted? (x , y) = (y ⊗ y) ≟ (u ⊗ (((x ⊗ x) ⊗ x) ⊕ 𝟙))

twist-points : length (filter twisted? (cartesianProduct (allFin 25) (allFin 25))) ≡ 15
twist-points = refl

------------------------------------------------------------------------
-- The coordinate ring: a wrap, and cancellation of equal leading terms.

open import Curves.TwoMapSuperelliptic isField inverses nontrivial 1 3 (s≤s z≤n) coprime f₀ f₀-below
  using (V; _≋_; _⊞_; 1v; mu; act; f)

y : V
y = mu 1v

x³ : V
x³ zero = 𝟘 ∷ 𝟘 ∷ 𝟘 ∷ 𝟙 ∷ []
x³ (suc _) = []

-x³ : V
-x³ j = -ₚ (x³ j)

-- y·y = x³ + 1.
wrap : act y y ≋ x³ ⊞ 1v
wrap = from-yes (all? λ j → act y y j ≈? (x³ ⊞ 1v) j)

-- y² and x³ both have pole order 6; their difference is 1, of order 0.
cancellation : act y y ⊞ -x³ ≋ 1v
cancellation = from-yes (all? λ j → (act y y ⊞ -x³) j ≈? 1v j)
