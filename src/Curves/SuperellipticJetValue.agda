{-# OPTIONS --safe --without-K #-}
-- The constant term of a jet is the value at the point, so r − r(P) vanishes to order 1, and (r − r(P))ˢ to
-- order s.
--
-- Results, for P = (a, b) on y^m = f(x) and the jet map J of `Curves.SuperellipticJet`:
--   `ε-J`         ε(J r) = r(P), ε the coefficient of t⁰u⁰v⁰ and r(P) = `Curves.SuperellipticPoint.Eval.ev`;
--   `vanish-pow`  J((r − r(P))ˢ) = 0, i.e. (r − r(P))ˢ vanishes to order s at P.
-- Proof of `vanish-pow`: X = J(r − r(P)) has degree 0 and no constant term, so X ∈ t·T (`low-0`) and
-- Xˢ ∈ tˢ·T = 0 (`Curves.SuperellipticJetCoordinates.low-pow`).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.SuperellipticJetValue {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  (a b : Fin (suc N)) (s : ℕ)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
open import Curves.SuperellipticPoint isField inverse nontrivial m′ d d>0 f₀ f₀-below using (ι; OnCurve; module Eval)
open import Curves.SuperellipticJet isField inverse nontrivial m′ d d>0 f₀ f₀-below a b s
  using (T; T₀; g₀; Q; J; J-sum; J-hom; Vanishes; φ; Y₀; Y₀′)
open import Curves.SuperellipticJetCoordinates isField inverse nontrivial m′ d d>0 f₀ f₀-below a b s
  using (ε; ε-*; ε-hom; low-pow; module AtPoint)
open import Data.Nat.Base using (zero)
open import Data.Fin.Base using (toℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as P
import Polynomial.ModIdeal as MI

private
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  module Fd = CommutativeRing Fld
  module T = CommutativeRing T
  module Q = CommutativeRing Q
  module R = CommutativeRing R
  module εh = IsRingHomomorphism ε-hom
  module JH = IsRingHomomorphism J-hom
  open import Algebra.Properties.Monoid.Sum Q.+-monoid using () renaming (sum to sumQ)
  open import Algebra.Properties.Monoid.Sum T.+-monoid using () renaming (sum to sumT)
  open import Algebra.Properties.Monoid.Sum Fd.+-monoid using () renaming (sum to sumF)
  open import Algebra.Properties.Semiring.Exp Q.semiring using () renaming (_^_ to _^Q_)
  open import Algebra.Properties.Semiring.Exp T.semiring using () renaming (_^_ to _^T_)
  open import Algebra.Properties.Semiring.Exp R.semiring using () renaming (_^_ to _^R_)
  open import Algebra.Properties.Semiring.Exp Fd.semiring using () renaming (_^_ to _^ᶠ_)
  import Curves.FinSumHom Fd.+-monoid as SF

  proj-sum : ∀ {n} (z : Fin n → Q.Carrier) → proj₁ (sumQ z) ≡ sumT (λ w → proj₁ (z w))
  proj-sum {zero} z = P.refl
  proj-sum {suc n} z = P.cong (proj₁ (z Fin.zero) T.+_) (proj-sum (λ w → z (Fin.suc w)))
    where import Data.Fin.Base as Fin

  ε-sum : ∀ {n} (z : Fin n → T.Carrier) → ε (sumT z) ≡ sumF (λ w → ε (z w))
  ε-sum {zero} z = εh.0#-homo
  ε-sum {suc n} z = P.trans (εh.+-homo (z Fin.zero) (sumT (λ w → z (Fin.suc w)))) (P.cong (ε (z Fin.zero) ⊕_) (ε-sum (λ w → z (Fin.suc w))))
    where import Data.Fin.Base as Fin

  pow-proj : ∀ (x : Q.Carrier) n → proj₁ (x ^Q n) T.≈ proj₁ x ^T n
  pow-proj x zero = T.refl
  pow-proj x (suc n) = T.*-cong (T.refl {proj₁ x}) (pow-proj x n)

module Value (on : OnCurve (a , b)) where
  open AtPoint on using (ε-φ; εY₀)
  open Eval a b on using (ev; ev-+; ev-ι)

  private
    εY : ∀ n → ε (proj₁ (Y₀′ ^Q n)) ≡ b ^ᶠ n
    εY zero = εh.1#-homo
    εY (suc n) = P.trans (ε-* Y₀ (proj₁ (Y₀′ ^Q n))) (P.cong₂ _⊗_ εY₀ (εY n))

  -- The constant term of J r is r(P).
  ε-J : ∀ r → ε (proj₁ (J r)) ≡ ev r
  ε-J r = P.trans (P.cong (λ z → ε (proj₁ z)) (J-sum r))
    (P.trans (P.cong ε (proj-sum (λ j → φ (r j) Q.* (Y₀′ ^Q toℕ j))))
    (P.trans (ε-sum (λ j → proj₁ (φ (r j) Q.* (Y₀′ ^Q toℕ j))))
      (SF.sum-cong (λ j → P.trans (ε-* (proj₁ (φ (r j))) (proj₁ (Y₀′ ^Q toℕ j))) (P.cong₂ _⊗_ (ε-φ (r j)) (εY (toℕ j)))))))

  -- (r − r(P))ˢ vanishes to order s at P.
  vanish-pow : ∀ r → Vanishes ((r ⊞ ι (⊖ ev r)) ^R s)
  vanish-pow r = Q.trans (J-pow w s) (MQ.lift (T.trans (pow-proj (J w) s) (low-pow (proj₂ (J w)) ε0 s)))
    where
    module MQ = MI T₀ g₀
    w = r ⊞ ι (⊖ ev r)
    ε0 : ε (proj₁ (J w)) ≡ 𝟘
    ε0 = P.trans (ε-J w) (P.trans (ev-+ r (ι (⊖ ev r))) (P.trans (P.cong (ev r ⊕_) (ev-ι (⊖ ev r))) (Fd.-‿inverseʳ (ev r))))
    J-pow : ∀ x n → J (x ^R n) Q.≈ J x ^Q n
    J-pow x zero = JH.1#-homo
    J-pow x (suc n) = Q.trans (JH.*-homo x (x ^R n)) (Q.*-cong (Q.refl {J x}) (J-pow x n))
