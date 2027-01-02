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
open import Data.Product.Base using (∃; _×_; _,_; Σ)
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
import Algebra.Polynomial.BaseChange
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
  {_⊕T_ _⊗T_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖T : Fin (suc N) → Fin (suc N)} {𝟘T 𝟙T : Fin (suc N)}
  (isT : IsCommutativeRing _≡_ _⊕T_ _⊗T_ ⊖T 𝟘T 𝟙T)
  (invT : ∀ x → x ≢ 𝟘T → ∃ λ y → x ⊗T y ≡ 𝟙T)
  (nonT : 𝟙T ≢ 𝟘T)
  (enc-+ : ∀ a b → Inverse.to e (a +K b) ≡ Inverse.to e a ⊕T Inverse.to e b)
  (enc-* : ∀ a b → Inverse.to e (a *K b) ≡ Inverse.to e a ⊗T Inverse.to e b)
  (enc-0 : Inverse.to e 0K ≡ 𝟘T) (enc-1 : Inverse.to e 1K ≡ 𝟙T)
  (fT : Poly isT)
  (fT≡ : fT ≡ map (λ a → Inverse.to e (embed a)) f₀)
  (fb : Below isT fT d)
  where

module PF = Algebra.Polynomial.Base isFieldF
module PK = Algebra.Polynomial.Base isK
module PT = Algebra.Polynomial.Base isT
module UK = LinearAlgebra.FiniteFieldUnitsFin isK invK nonK
open Inverse e using () renaming (to to enc)

emb : Fin (suc q) → Fin (suc N)
emb a = enc (embed a)

emb-add : ∀ a b → emb (a ⊕ b) ≡ emb a ⊕T emb b
emb-add a b = trans (cong enc (embed-add a b)) (enc-+ (embed a) (embed b))

emb-zero : emb 𝟘 ≡ 𝟘T
emb-zero = trans (cong enc embed-zero) enc-0

emb-one : emb 𝟙 ≡ 𝟙T
emb-one = trans (cong enc embed-one) enc-1

module RF = Curves.SuperellipticRing isFieldF inverseF 1≢0F 1 d d>0 f₀ f₀-below

-- The polynomial X^d + f₀ over F_q.
fF : PF.Poly
fF = RF.f

import LinearAlgebra.QuadraticFibreSum isK invK nonK as QF

module Curve where
  module SB = Curves.TwoMapSuperellipticBound isT invT nonT 1 d d>0 cop fT fb
  module RT = Curves.SuperellipticRing isT invT nonT 1 d d>0 fT fb

  ev-map : ∀ (p : List (Fin (suc q))) x →
    PT.eval (map emb p) (enc x) ≡ enc (PK.eval (map embed p) x)
  ev-map [] x = sym enc-0
  ev-map (a ∷ p) x = trans (cong (emb a ⊕T_) (trans (cong (enc x ⊗T_) (ev-map p x))
    (sym (enc-* x (PK.eval (map embed p) x)))))
    (sym (enc-+ (embed a) (x *K PK.eval (map embed p) x)))

  map-+ₚ : ∀ p r → map emb (p PF.+ₚ r) ≡ map emb p PT.+ₚ map emb r
  map-+ₚ [] r = refl
  map-+ₚ (a ∷ p) [] = refl
  map-+ₚ (a ∷ p) (b ∷ r) = cong₂ _∷_ (emb-add a b) (map-+ₚ p r)

  map-sh : ∀ k p → map emb (RF.sh k p) ≡ RT.sh k (map emb p)
  map-sh zero p = refl
  map-sh (suc k) p = cong₂ _∷_ emb-zero (map-sh k p)

  f-map : map emb fF ≡ RT.f
  f-map = trans (map-+ₚ (RF.sh d (PF.const 𝟙)) f₀)
    (cong₂ PT._+ₚ_ (trans (map-sh d (PF.const 𝟙)) (cong (RT.sh d) (cong (_∷ []) emb-one))) (sym fT≡))

  -- The window curve equation y² = f(x) read in K.
  hP : ∀ x y → SB.OnCurve (enc x , enc y) ⇔ (y *K y ≡ PK.eval (map embed fF) x)
  hP x y = mk⇔ to from
    where
    rhs : PT.eval RT.f (enc x) ≡ enc (PK.eval (map embed fF) x)
    rhs = trans (cong (λ g → PT.eval g (enc x)) (sym f-map)) (ev-map fF x)
    pow2 : enc y ⊗T (enc y ⊗T 𝟙T) ≡ enc (y *K y)
    pow2 = trans (cong (λ t → enc y ⊗T (enc y ⊗T t)) (sym enc-1)) (trans (cong (enc y ⊗T_) (sym (enc-* y 1K)))
      (trans (sym (enc-* y (y *K 1K))) (cong enc (cong (y *K_) (IsCommutativeRing.*-identityʳ isK y)))))
    to : SB.OnCurve (enc x , enc y) → y *K y ≡ PK.eval (map embed fF) x
    to h = ACI.Bij.enc-injective e (trans (sym pow2) (trans h rhs))
    from : y *K y ≡ PK.eval (map embed fF) x → SB.OnCurve (enc x , enc y)
    from h = trans pow2 (trans (cong enc h) (sym rhs))

  -- Affine count over K of y² = f(x): the integer `LinearAlgebra.FiniteFieldQuadraticSum.affine-count`.
  countK : ℤ
  countK = QF.S (map embed fF)

  -- Number of affine points of the curve over T.
  lenK : ℕ
  lenK = length SB.affine

  length-affine : ℤ.+ lenK ≡ countK
  length-affine = trans (cong ℤ.+_ (ACI.length-filter SB.onCurve? (cartesianProduct (allFin (suc N)) (allFin (suc N)))))
    (trans (ACI.Field.count-pairs-ℤ isK invK nonK e SB.onCurve? (map embed fF) hP) (sym (QF.computation (map embed fF))))

  -- The three facts packaged, so that clients instantiate them once.
  result : Σ ℕ (λ L → Σ ℤ (λ C → ℤ.+ L ≡ C))
  result = lenK , countK , length-affine
