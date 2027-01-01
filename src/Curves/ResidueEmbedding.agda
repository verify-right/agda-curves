{-# OPTIONS --safe --without-K #-}
-- The residue field K_p = F_q[X]/(p) embeds in L once p has a root ξ ∈ L.
--
-- Setting. F_q = Fin q is a field, p ∈ F_q[X] is irreducible of degree suc e (`Irreducible p e`), and
-- K_p = `LinearAlgebra.FiniteFieldTower.Tower p e I` has carrier Fin (q^(suc e)). L is a commutative ring with
-- structure map ρ : F_q → L and ξ ∈ L with p(ξ) = 0 (`kf`).
--
-- Result (`Fixed.ιK-*`). Let ι : K_p → L send the class of a polynomial a to a(ξ). Then
--   `ιK-red`   ι (red a) = a(ξ), where red a is the class of a in K_p (`Curves.PlaceReduction`);
--   `ιK-+`, `ιK-*`, `ιK-1`   ι is a ring homomorphism;
--   `ιK-zero`  ι k = 0 forces k = 0 (ι is injective, since K_p is a field and L is nontrivial).
--
-- Proof. The arithmetic of K_p is transported from F_q[X]/(p) (`encode-+`, `encode-*`), so ι is the evaluation
-- map of `Curves.KernelQuotient.Quot`, which is a ring homomorphism on F_q[X]/(p) when p(ξ) = 0 (`ι-norm`,
-- `ι-+`, `ι-*`, `ι-1`). Injectivity: if k ≠ 0 has an inverse k′, then 1 = ι(k k′) = ι(k) ι(k′) = 0 in L.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter IV, §1; Lidl–Niederreiter, Finite
-- Fields, 2nd ed., Thm 1.86.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (∃; _,_)
open import Data.Empty using (⊥-elim)
open import Level using (0ℓ)
open import Relation.Nullary using (yes; no)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; sym; trans)
open import Function.Bundles using (Inverse)

module Curves.ResidueEmbedding {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘) where

import Curves.PlaceReduction isFieldF inverseF 1≢0F as PR
import Curves.KernelQuotient isFieldF _≟_ inverseF as KQ
import Algebra.Polynomial.MonogenicQuotient
open import Algebra.Polynomial.Base isFieldF using (Poly; Ring)
open import Algebra.Polynomial.MonogenicField isFieldF _≟_ inverseF using (Irreducible)

module Bridge {lc} (L : CommutativeRing lc 0ℓ)
  (ρ : Fin q → CommutativeRing.Carrier L)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing Ring) (CommutativeRing.rawRing L) ρ)
  (ξ : CommutativeRing.Carrier L)
  where

  open import Polynomial.ListEval Ring L ρ hom using (evalφ; evalφ-cong)
  private module Lr = CommutativeRing L

  module Fixed (p : Poly) (e : ℕ) (I : Irreducible p e)
    (kf : evalφ p ξ Lr.≈ Lr.0#) (nontriv : ¬ (Lr.1# Lr.≈ Lr.0#)) where

    module A = PR.At p e I
    module Kp = A.Kp
    open Irreducible I using (f-degree)
    module Q = KQ.Quot L ρ hom ξ p f-degree
    module MQ = Algebra.Polynomial.MonogenicQuotient isFieldF _≟_ inverseF p {suc e}

    dec : Kp.K → Kp.Elem
    dec = Inverse.to Kp.enumerate

    enc-dec : ∀ k → Kp.encode (dec k) ≡ k
    enc-dec = Inverse.strictlyInverseʳ Kp.enumerate

    dec-enc : ∀ x → dec (Kp.encode x) ≡ x
    dec-enc = Inverse.strictlyInverseˡ Kp.enumerate

    ≡→≈ : ∀ {x y} → x ≡ y → x Lr.≈ y
    ≡→≈ refl = Lr.refl

    -- ι k = ι_p (dec k), with ι_p the evaluation map of F_q[X]/(p).
    ιK : Kp.K → Lr.Carrier
    ιK k = Q.ι (dec k)

    ιK-red : ∀ a → ιK (A.red a) Lr.≈ evalφ a ξ
    ιK-red a = Lr.trans (≡→≈ (cong (λ z → Q.ι (dec z)) (A.red-encode a)))
      (Lr.trans (≡→≈ (cong Q.ι (dec-enc (MQ.norm f-degree a)))) (Q.ι-norm kf a))

    ιK-+ : ∀ x y → ιK (x Kp.+K y) Lr.≈ (ιK x Lr.+ ιK y)
    ιK-+ x y = Lr.trans (≡→≈ (cong (λ z → Q.ι (dec z)) h1))
      (Lr.trans (≡→≈ (cong Q.ι (dec-enc (MQ._+ₖ_ f-degree (dec x) (dec y))))) (Q.ι-+ kf (dec x) (dec y)))
      where
      h1 : x Kp.+K y ≡ Kp.encode (MQ._+ₖ_ f-degree (dec x) (dec y))
      h1 = trans (cong₂ Kp._+K_ (sym (enc-dec x)) (sym (enc-dec y))) (sym (Kp.encode-+ (dec x) (dec y)))

    ιK-* : ∀ x y → ιK (x Kp.*K y) Lr.≈ (ιK x Lr.* ιK y)
    ιK-* x y = Lr.trans (≡→≈ (cong (λ z → Q.ι (dec z)) h1))
      (Lr.trans (≡→≈ (cong Q.ι (dec-enc (MQ._*ₖ_ f-degree (dec x) (dec y))))) (Q.ι-* kf (dec x) (dec y)))
      where
      h1 : x Kp.*K y ≡ Kp.encode (MQ._*ₖ_ f-degree (dec x) (dec y))
      h1 = trans (cong₂ Kp._*K_ (sym (enc-dec x)) (sym (enc-dec y))) (sym (Kp.encode-* (dec x) (dec y)))

    ιK-1 : ιK Kp.1K Lr.≈ Lr.1#
    ιK-1 = Lr.trans (≡→≈ (cong (λ z → Q.ι (dec z)) (trans (sym Kp.embed-one) (cong Kp.encode Kp.embedA-one))))
      (Lr.trans (≡→≈ (cong Q.ι (dec-enc (MQ.1ₖ f-degree)))) (Q.ι-1 kf))

    ιK-0 : ιK Kp.0K Lr.≈ Lr.0#
    ιK-0 = Lr.trans (≡→≈ (cong (λ z → Q.ι (dec z)) (trans (sym Kp.embed-zero) (cong Kp.encode Kp.embedA-zero))))
      (Lr.trans (≡→≈ (cong Q.ι (dec-enc (MQ.0ₖ f-degree)))) (Q.ι-0 kf))

    -- A nonzero k has ι(k) ≠ 0: k has an inverse k′, and ι(k)ι(k′) = ι(1) = 1 ≠ 0.
    ιK-nonzero : ∀ x → x ≢ Kp.0K → ¬ (ιK x Lr.≈ Lr.0#)
    ιK-nonzero x x≢0 hx = nontriv (inv-chain (Kp.inverse x x≢0))
      where
      inv-chain : (∃ λ y → x Kp.*K y ≡ Kp.1K) → Lr.1# Lr.≈ Lr.0#
      inv-chain (y , xy) = Lr.trans (Lr.sym ιK-1)
        (Lr.trans (≡→≈ (cong ιK (sym xy))) (Lr.trans (ιK-* x y) (Lr.trans (Lr.*-cong hx Lr.refl) (Lr.zeroˡ _))))

    -- The additive structure of K_p as a commutative ring, and ι as a ring homomorphism.
    Kring : CommutativeRing 0ℓ 0ℓ
    Kring = record { isCommutativeRing = Kp.isField }

    ιK-cong : ∀ {x y} → x ≡ y → ιK x Lr.≈ ιK y
    ιK-cong refl = Lr.refl

    inv-unique : ∀ a b → a Lr.+ b Lr.≈ Lr.0# → b Lr.≈ Lr.- a
    inv-unique a b h = Lr.trans (Lr.sym (Lr.+-identityʳ b))
      (Lr.trans (Lr.+-cong Lr.refl (Lr.sym (Lr.-‿inverseʳ a)))
      (Lr.trans (Lr.sym (Lr.+-assoc b a (Lr.- a)))
      (Lr.trans (Lr.+-cong (Lr.trans (Lr.+-comm b a) h) Lr.refl) (Lr.+-identityˡ (Lr.- a)))))

    ιK-neg : ∀ x → ιK (Kp.-K x) Lr.≈ Lr.- ιK x
    ιK-neg x = inv-unique (ιK x) (ιK (Kp.-K x))
      (Lr.trans (Lr.sym (ιK-+ x (Kp.-K x))) (Lr.trans (≡→≈ (cong ιK (CommutativeRing.-‿inverseʳ Kring x))) ιK-0))

    ιK-hom : IsRingHomomorphism (CommutativeRing.rawRing Kring) (CommutativeRing.rawRing L) ιK
    ιK-hom = record
      { isSemiringHomomorphism = record
        { isNearSemiringHomomorphism = record
          { +-isMonoidHomomorphism = record
            { isMagmaHomomorphism = record { isRelHomomorphism = record { cong = ιK-cong } ; homo = ιK-+ }
            ; ε-homo = ιK-0 }
          ; *-homo = ιK-* }
        ; 1#-homo = ιK-1 }
      ; -‿homo = ιK-neg }
