{-# OPTIONS --safe --without-K #-}
-- Affine point count of y² = X^d + f₀(X) over a field transported along a bijection.
--
-- Let K be a finite field on Fin n containing F_q (via a ring embedding `embed`), and T the field on Fin (suc N)
-- obtained from K along a bijection e (`LinearAlgebra.FiniteFieldTransport`). `Curve.length-affine` states
--   length (SB.affine) ≡ Σ_{x ∈ K} #{y ∈ 0 ∷ K* : y·y = f x}   (in ℤ),
-- where SB.affine filters `cartesianProduct (allFin (suc N)) (allFin (suc N))` by the curve equation over T,
-- f = X^d + f₀ over F_q, mapped to K by `embed`. The right side is the count
-- `LinearAlgebra.FiniteFieldQuadraticSum.affine-count`. The proof reads the equation in K through e
-- (`ev-map`, `f-map`, `hP`) and applies the counting lemma `Curves.AffineCountInvariance.Field.count-pairs-ℤ`.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _^_; _<_)
open import Data.Nat.Primality using (Prime)
import Data.Nat.Properties as NP
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; map; length; allFin; cartesianProduct)
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ℤP
open import Function.Bundles using (Inverse; mk⇔; _⇔_; _↔_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
import Algebra.Properties.Monoid.Sum ℤP.+-0-monoid as MS
open import Algebra.Properties.Semiring.Exp using ()
import Algebra.Polynomial.Base
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Curves.RingCharacteristic using (rep)
import Curves.TwoMapSuperellipticBound
import Curves.SuperellipticRing
import LinearAlgebra.FiniteFieldTransport
import Curves.AffineCountInvariance as ACI
import LinearAlgebra.UniqueListCount as LC
import LinearAlgebra.FiniteFieldUnitsFin

module Curves.ExtensionAffineCount
  {q : ℕ} {_⊕_ _⊗_ : Fin (suc q) → Fin (suc q) → Fin (suc q)} {⊖_ : Fin (suc q) → Fin (suc q)} {𝟘 𝟙 : Fin (suc q)}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (d : ℕ) (d>0 : 0 < d) (cop : Coprime 2 d)
  (f₀ : Poly isFieldF) (f₀-below : Below isFieldF f₀ d)
  {n N : ℕ} {_+K_ _*K_ : Fin n → Fin n → Fin n} {⊖K : Fin n → Fin n} {0K 1K : Fin n}
  (isK : IsCommutativeRing _≡_ _+K_ _*K_ ⊖K 0K 1K)
  (invK : ∀ x → x ≢ 0K → ∃ λ y → x *K y ≡ 1K)
  (nonK : 1K ≢ 0K)
  (e : Fin n ↔ Fin (suc N))
  (embed : Fin (suc q) → Fin n)
  (embed-add : ∀ a b → embed (a ⊕ b) ≡ embed a +K embed b)
  (embed-zero : embed 𝟘 ≡ 0K) (embed-one : embed 𝟙 ≡ 1K)
  where

module Tr = LinearAlgebra.FiniteFieldTransport isK invK nonK e
module PF = Algebra.Polynomial.Base isFieldF
module PK = Algebra.Polynomial.Base isK
module PT = Algebra.Polynomial.Base Tr.isField
module UK = LinearAlgebra.FiniteFieldUnitsFin isK invK nonK
open Inverse e using () renaming (to to enc)

emb : Fin (suc q) → Fin (suc N)
emb a = enc (embed a)

emb-add : ∀ a b → emb (a ⊕ b) ≡ emb a Tr.⊕ emb b
emb-add a b = trans (cong enc (embed-add a b)) (Tr.encode-+ (embed a) (embed b))

emb-zero : emb 𝟘 ≡ Tr.𝟘
emb-zero = cong enc embed-zero

emb-one : emb 𝟙 ≡ Tr.𝟙
emb-one = cong enc embed-one

module RF = Curves.SuperellipticRing isFieldF inverseF 1≢0F 1 d d>0 f₀ f₀-below

-- The polynomial X^d + f₀ over F_q.
fF : PF.Poly
fF = RF.f

module Curve (fb : Below Tr.isField (map emb f₀) d) where
  module SB = Curves.TwoMapSuperellipticBound Tr.isField Tr.inverse Tr.nontrivial 1 d d>0 cop (map emb f₀) fb
  module RT = Curves.SuperellipticRing Tr.isField Tr.inverse Tr.nontrivial 1 d d>0 (map emb f₀) fb

  ev-map : ∀ (p : List (Fin (suc q))) x →
    PT.eval (map emb p) (enc x) ≡ enc (PK.eval (map embed p) x)
  ev-map [] x = refl
  ev-map (a ∷ p) x = trans (cong (emb a Tr.⊕_) (trans (cong (enc x Tr.⊗_) (ev-map p x))
    (sym (Tr.encode-* x (PK.eval (map embed p) x)))))
    (sym (Tr.encode-+ (embed a) (x *K PK.eval (map embed p) x)))

  map-+ₚ : ∀ p r → map emb (p PF.+ₚ r) ≡ map emb p PT.+ₚ map emb r
  map-+ₚ [] r = refl
  map-+ₚ (a ∷ p) [] = refl
  map-+ₚ (a ∷ p) (b ∷ r) = cong₂ _∷_ (emb-add a b) (map-+ₚ p r)

  map-sh : ∀ k p → map emb (RF.sh k p) ≡ RT.sh k (map emb p)
  map-sh zero p = refl
  map-sh (suc k) p = cong₂ _∷_ emb-zero (map-sh k p)

  f-map : map emb fF ≡ RT.f
  f-map = trans (map-+ₚ (RF.sh d (PF.const 𝟙)) f₀)
    (cong₂ PT._+ₚ_ (trans (map-sh d (PF.const 𝟙)) (cong (RT.sh d) (cong (_∷ []) emb-one))) refl)

  -- The window curve equation y² = f(x) read in K.
  hP : ∀ x y → SB.OnCurve (enc x , enc y) ⇔ (y *K y ≡ PK.eval (map embed fF) x)
  hP x y = mk⇔ to from
    where
    rhs : PT.eval RT.f (enc x) ≡ enc (PK.eval (map embed fF) x)
    rhs = trans (cong (λ g → PT.eval g (enc x)) (sym f-map)) (ev-map fF x)
    pow2 : enc y Tr.⊗ (enc y Tr.⊗ Tr.𝟙) ≡ enc (y *K y)
    pow2 = trans (cong (enc y Tr.⊗_) (sym (Tr.encode-* y 1K)))
      (trans (sym (Tr.encode-* y (y *K 1K))) (cong enc (cong (y *K_) (IsCommutativeRing.*-identityʳ isK y))))
    to : SB.OnCurve (enc x , enc y) → y *K y ≡ PK.eval (map embed fF) x
    to h = ACI.Bij.enc-injective e (trans (sym pow2) (trans h rhs))
    from : y *K y ≡ PK.eval (map embed fF) x → SB.OnCurve (enc x , enc y)
    from h = trans pow2 (trans (cong enc h) (sym rhs))

  -- Affine count over K of y² = f(x): the integer `LinearAlgebra.FiniteFieldQuadraticSum.affine-count`.
  countK : ℤ
  countK = MS.sum {n}
    (λ x → ℤ.+ LC.count {Fin n} (λ y → (y *K y) ≟ PK.eval (map embed fF) x) (0K ∷ UK.units))

  length-affine : ℤ.+ length SB.affine ≡ countK
  length-affine = trans (cong ℤ.+_ (ACI.length-filter SB.onCurve? (cartesianProduct (allFin (suc N)) (allFin (suc N)))))
    (ACI.Field.count-pairs-ℤ isK invK nonK e SB.onCurve? (map embed fF) hP)
