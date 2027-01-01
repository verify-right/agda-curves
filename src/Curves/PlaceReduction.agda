{-# OPTIONS --safe --without-K #-}
-- Reduction modulo a closed point of the affine line: the ring homomorphism F_q[x] → K_p = F_q[x]/(p).
--
-- Let p ∈ F_q[x] be irreducible of degree n = suc e (`MonogenicField.Irreducible`) and let K_p be the field
-- `LinearAlgebra.FiniteFieldTower.Tower p e I` on Fin (qⁿ). Reduction sends a polynomial to the code of its
-- canonical remainder:  red a = encode (a mod p).
--   `red-hom`     red is a ring homomorphism from `polyRing` to K_p;
--   `red-kernel`  red a = 0 ⇔ p ∣ a;
--   `red-mod`     red respects congruence modulo p;
--   `lift`        a section: red (lift k) = k, lift k the remainder that k encodes.
-- Proof. The operations of K_p are "operate, then reduce" on remainders (`MonogenicQuotient`), so
-- (a + b) mod p = (a mod p) +ₖ (b mod p) by `norm-unique`, and similarly for products; `encode` transports these
-- operations to Fin (qⁿ) (`encode-+`, `encode-*`). For the kernel, encode is injective and a mod p = 0 mod p
-- means a ≡ 0 (mod p).
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Theorem 1.86 (F[X]/(f) is a field).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Data.List.Base using (List; [])
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.PlaceReduction {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  where

open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_×_; _,_)
open import Function.Bundles using (Inverse)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Relation.Binary.PropositionalEquality as Eq using (refl; sym; trans; cong)
open import Algebra.Polynomial.Base isFieldF using (Poly; _+ₚ_; _*ₚ_; -ₚ_; const; 1#; _≈ₚ_; polyRing; _∣_; divides; +-identityʳₚ)
open import Algebra.Polynomial.Congruence isFieldF using (_≈[_]_; mod; mod-sym; mod-trans; mod-+; mod-*; mod-neg; ≈⇒≈[])
import Algebra.Polynomial.MonogenicQuotient
import LinearAlgebra.FiniteFieldTower as FT

private module Base = FT isFieldF inverseF 1≢0F

module At (p : List (Fin q)) (e : ℕ) (I : Base.Irreducible p e) where

  module Kp = Base.Tower p e I
  open Base.Irreducible I using (f-degree)
  private
    module MQ = Algebra.Polynomial.MonogenicQuotient isFieldF _≟_ inverseF p {suc e}
    module PR = CommutativeRing polyRing
  open MQ using (norm; toP; norm-correct; norm-unique)

  private
    nu = norm f-degree
    _+ₖ_ = MQ._+ₖ_ f-degree
    _*ₖ_ = MQ._*ₖ_ f-degree

    nu-+ : ∀ a b → nu (a +ₚ b) ≡ nu a +ₖ nu b
    nu-+ a b = norm-unique f-degree (mod-sym (mod-+ (norm-correct f-degree a) (norm-correct f-degree b)))

    nu-* : ∀ a b → nu (a *ₚ b) ≡ nu a *ₖ nu b
    nu-* a b = norm-unique f-degree (mod-sym (mod-* (norm-correct f-degree a) (norm-correct f-degree b)))

    nu-neg : ∀ a → nu (-ₚ a) ≡ MQ.-ₖ_ f-degree (nu a)
    nu-neg a = norm-unique f-degree (mod-sym (mod-neg (norm-correct f-degree a)))

    encode-injective : ∀ {x y} → Kp.encode x ≡ Kp.encode y → x ≡ y
    encode-injective {x} {y} h = trans (sym (Inverse.strictlyInverseˡ Kp.enumerate x))
      (trans (cong (Inverse.to Kp.enumerate) h) (Inverse.strictlyInverseˡ Kp.enumerate y))

    -- a ≡ 0 (mod p) ⇔ p ∣ a.
    mod-∣ : ∀ {a} → a ≈[ p ] [] → p ∣ a
    mod-∣ {a} (mod (divides c eq)) = divides c (PR.trans (PR.sym (+-identityʳₚ a)) eq)

    ∣-mod : ∀ {a} → p ∣ a → a ≈[ p ] []
    ∣-mod {a} (divides c eq) = mod (divides c (PR.trans (+-identityʳₚ a) eq))

    zero-rep : ∀ a → nu a ≡ nu [] → a ≈[ p ] []
    zero-rep a h = mod-trans (mod-sym (norm-correct f-degree a))
      (Eq.subst (λ v → toP f-degree v ≈[ p ] []) (sym h) (norm-correct f-degree []))

  lift : Kp.K → Poly
  lift k = toP f-degree (Inverse.to Kp.enumerate k)

  -- red is opaque: clients use its laws, so conversion never runs polynomial division on symbolic arguments.
  opaque
    red : Poly → Kp.K
    red a = Kp.encode (norm f-degree a)

  opaque
    unfolding red

    -- Reduction respects congruence modulo p, in particular equality of polynomials.
    red-mod : ∀ {a b} → a ≈[ p ] b → red a ≡ red b
    red-mod h = cong Kp.encode (norm-unique f-degree h)

    red-lift : ∀ k → red (lift k) ≡ k
    red-lift k = trans (cong Kp.encode (MQ.norm-toP f-degree (Inverse.to Kp.enumerate k)))
      (Inverse.strictlyInverseʳ Kp.enumerate k)

    red-+ : ∀ a b → red (a +ₚ b) ≡ red a Kp.+K red b
    red-+ a b = trans (cong Kp.encode (nu-+ a b)) (Kp.encode-+ (nu a) (nu b))

    red-* : ∀ a b → red (a *ₚ b) ≡ red a Kp.*K red b
    red-* a b = trans (cong Kp.encode (nu-* a b)) (Kp.encode-* (nu a) (nu b))

    red-neg : ∀ a → red (-ₚ a) ≡ Kp.-K red a
    red-neg a = trans (cong Kp.encode (nu-neg a))
      (cong (λ z → Kp.encode (MQ.-ₖ_ f-degree z)) (sym (Inverse.strictlyInverseˡ Kp.enumerate (nu a))))

    -- red a is the encoded remainder of a modulo p.
    red-encode : ∀ a → red a ≡ Kp.encode (norm f-degree a)
    red-encode a = refl

    red-zero : red [] ≡ Kp.0K
    red-zero = refl

    red-one : red (const 1#) ≡ Kp.1K
    red-one = refl

    red-kernel : ∀ a → (red a ≡ Kp.0K → p ∣ a) × (p ∣ a → red a ≡ Kp.0K)
    red-kernel a = (λ h → mod-∣ (zero-rep a (encode-injective {nu a} {nu []} h))) , (λ d → red-mod (∣-mod d))

  red-cong : ∀ {a b} → a ≈ₚ b → red a ≡ red b
  red-cong h = red-mod (≈⇒≈[] h)

  red-hom : IsRingHomomorphism PR.rawRing (CommutativeRing.rawRing (record { isCommutativeRing = Kp.isField })) red
  red-hom = record
    { isSemiringHomomorphism = record
      { isNearSemiringHomomorphism = record
        { +-isMonoidHomomorphism = record
          { isMagmaHomomorphism = record { isRelHomomorphism = record { cong = red-cong } ; homo = red-+ }
          ; ε-homo = red-zero }
        ; *-homo = red-* }
      ; 1#-homo = red-one }
    ; -‿homo = red-neg }

