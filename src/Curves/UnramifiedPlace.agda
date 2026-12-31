{-# OPTIONS --safe --without-K #-}
-- The place of y^m = f(x) over an irreducible p ∈ F_q[x] cut out by a coprime factor of Y^m − f̄ modulo p.
--
-- Data. K_p = F_q[x]/(p), F̄ = Y^m − red(f) ∈ K_p[Y] (`Curves.PlaceReductionRing`), and a factorization
--     H̄·K̄ = F̄,   Ā·H̄ + B̄·K̄ = 1,   H̄ irreducible over K_p,
-- given as polynomials over K_p (`Factorization`). Coefficients are lifted to F_q[x] (`PlaceReduction.lift`) and
-- the lifted polynomials are evaluated at y (`liftR`, ψ ∘ liftR ≡ id modulo F̄).
-- Results, with h = H(y), k = K(y), a = A(y), b = B(y), e = b·k ∈ R and π = p·1:
--   `component`  e·g ∈ πR ⇔ H̄ ∣ ψ g  (ψ e ≡ B̄K̄ ≡ 1 mod H̄; F̄ = H̄K̄ ∣ B̄K̄·ψ g when H̄ ∣ ψ g);
--   `idem`       e² − e ∈ πR (`IdempotentPlaceOrder.coprime-idempotent`, hk ∈ πR, ah + bk − 1 ∈ πR);
--   `prime`      e·ab ∈ πR ⇒ e·a ∈ πR or e·b ∈ πR (Euclid's lemma for H̄);
--   `e∉πR`       e ∉ πR (else H̄ ∣ 1);
--   `Order.place`, `Order.zeroOrder`, `Order.Field`: for f of known degree and primitive (`CompositeRank.Primitive`),
--                the order ν_P of `IdempotentPlaceOrder.Place` and its extension ord_P to Frac R
--                (`FractionZeroOrder.Fraction`).
-- The place P lies over p, with residue field K_p[Y]/(H̄) (`Curves.UnramifiedPlaceResidue`).
-- Reference: J. Neukirch, Algebraic Number Theory, GTM 322, Ch. I, Proposition 8.3 (Dedekind–Kummer);
-- H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Theorem 3.3.7 (Kummer's theorem).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Data.List.Base using (List)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
import Algebra.Polynomial.MonogenicField
import Data.Fin.Properties

module Curves.UnramifiedPlace {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  (p : List (Fin (suc N))) (e : ℕ)
  (I : Algebra.Polynomial.MonogenicField.Irreducible isField Data.Fin.Properties._≟_ inverse p e)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Nat.Base as ℕ using (zero; z≤n; s≤s)
open import Data.Fin.Base using (zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.List.Base using ([]; _∷_)
open import Data.Integer.Base using (+_)
open import Function.Bundles using (Inverse)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as Eq using (refl; cong)
open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (V; _≋_; R; f; _•_; 1v; 0v; mu)
import Curves.SuperellipticPlaceData isField inverse nontrivial m′ d d>0 f₀ f₀-below as SPD
import Curves.PlaceReductionRing isField inverse nontrivial m′ d d>0 f₀ f₀-below p e I as PRR
import Algebra.Polynomial.Degree isField _≟_ as FD
import Algebra.Polynomial.Base isField as FB
import Curves.IdempotentPlaceOrder
import Curves.FractionZeroOrder
import Algebra.Polynomial.MonogenicField isField _≟_ inverse as FMF
import Curves.OddPlace {N} isField inverse nontrivial as OP
import Curves.CompositeRank {N} isField inverse nontrivial as CR
import Curves.PolynomialDegree (Algebra.Polynomial.Base.Ring isField) OP.dom as D1
open PRR using (module Kp; red; lift; red-lift; F̄; A; Y; ψ; ψ-hom; ψ-const; ψ-y; kernel; φ)

private
  module R = CommutativeRing R
  module A = CommutativeRing A
  module ψ = IsRingHomomorphism ψ-hom

import Algebra.Polynomial.Base Kp.isField as KB
open KB using (_+ₚ_; _*ₚ_; -ₚ_; const; X; coeff; coeffs; at; _≈ₚ_; polyRing; divides; _∣_)
open import Algebra.Polynomial.Congruence Kp.isField
  using (_≈[_]_; mod; quotient; ≈⇒≈[]; mod-trans; mod-sym; mod-*; mod-+; multiple-zero)
import Algebra.Polynomial.MonogenicField Kp.isField _≟_ Kp.inverse as KMF
open import Polynomial.ListRing (record { isCommutativeRing = Kp.isField }) using (cons-decompose)

private
  module KR = CommutativeRing polyRing

------------------------------------------------------------------
-- Lifting polynomials over K_p to R.

-- L ↦ L(y), by Horner's rule.
liftR : KB.Poly → V
liftR [] = 0v
liftR (a ∷ L) = (lift a • 1v) R.+ (mu 1v R.* liftR L)

private
  cons-step : ∀ a L → φ (lift a) +ₚ Y *ₚ L A.≈ a ∷ L
  cons-step a L = ≈⇒≈[] (KR.trans (KR.+-cong (KR.reflexive (cong const (red-lift a))) (KR.refl {Y *ₚ L}))
    (KR.sym (cons-decompose a L)))

  tail-step : ∀ L → ψ (liftR L) A.≈ L → ψ (mu 1v R.* liftR L) A.≈ Y *ₚ L
  tail-step L ih = A.trans (ψ.*-homo (mu 1v) (liftR L)) (A.*-cong ψ-y ih)

ψ-liftR : ∀ L → ψ (liftR L) A.≈ L
ψ-liftR [] = ψ.0#-homo
ψ-liftR (a ∷ L) = A.trans (ψ.+-homo (lift a • 1v) (mu 1v R.* liftR L))
  (A.trans (A.+-cong (ψ-const (lift a)) (tail-step L (ψ-liftR L))) (cons-step a L))

------------------------------------------------------------------
-- A factorization F̄ = H̄K̄ with ĀH̄ + B̄K̄ = 1 and H̄ irreducible.

record Factorization : Set where
  field
    H̄ K̄ Ā B̄ : KB.Poly
    factor : H̄ *ₚ K̄ ≈ₚ F̄
    bezout : Ā *ₚ H̄ +ₚ B̄ *ₚ K̄ ≈ₚ const Kp.1K
    e′ : ℕ
    irreducible : KMF.Irreducible H̄ e′

module Place (Fa : Factorization) where
  open Factorization Fa

  private
    p≠0 : ¬ p FB.≈ₚ []
    p≠0 = FD.degree-nonzero (FMF.Irreducible.f-degree I)

    module P = SPD.At p p≠0
    module IOP = Curves.IdempotentPlaceOrder R P.π P.cancel
    open IOP using (D-cong)

    module QH = CommutativeRing (quotient H̄)
    open import Polynomial.IntegerSolver (quotient H̄) using (solve; _:=_; _:+_; _:-_)
    open import Algebra.Properties.Ring QH.ring using (-0#≈0#)

  open IOP public using (D)

  -- Congruence modulo F̄ implies congruence modulo its factor H̄.
  coarse : ∀ {x y} → x ≈[ F̄ ] y → x ≈[ H̄ ] y
  coarse (mod (divides c eq)) = mod (divides (c *ₚ K̄)
    (KR.trans eq (KR.trans (KR.*-congˡ {c} (KR.sym factor))
      (KR.trans (KR.*-congˡ {c} (KR.*-comm H̄ K̄)) (KR.sym (KR.*-assoc c K̄ H̄))))))

  mod-∣ : ∀ {x} → x ≈[ H̄ ] [] → H̄ ∣ x
  mod-∣ {x} (mod (divides c eq)) = divides c (KR.trans (KR.sym (KB.+-identityʳₚ x)) eq)

  ∣-mod : ∀ {x} → H̄ ∣ x → x ≈[ H̄ ] []
  ∣-mod {x} (divides c eq) = mod (divides c (KR.trans (KB.+-identityʳₚ x) eq))

  private
    F̄-zero : F̄ ≈[ F̄ ] []
    F̄-zero = mod-trans (≈⇒≈[] (KR.sym (KB.*-identityˡ F̄))) (multiple-zero (const Kp.1K))

  h k a b : V
  h = liftR H̄
  k = liftR K̄
  a = liftR Ā
  b = liftR B̄

  -- The idempotent modulo π.
  ε : V
  ε = b R.* k

  private
    ψε : ψ ε A.≈ B̄ *ₚ K̄
    ψε = A.trans (ψ.*-homo b k) (A.*-cong (ψ-liftR B̄) (ψ-liftR K̄))

    BK≡1 : B̄ *ₚ K̄ QH.≈ const Kp.1K
    BK≡1 = QH.trans (solve 2 (λ x y → y := (x :+ y) :- x) QH.refl (Ā *ₚ H̄) (B̄ *ₚ K̄))
      (QH.trans (QH.+-cong (≈⇒≈[] bezout) (QH.-‿cong (multiple-zero Ā)))
        (QH.trans (QH.+-congˡ {const Kp.1K} -0#≈0#) (QH.+-identityʳ (const Kp.1K))))

  ψε-H : ψ ε ≈[ H̄ ] const Kp.1K
  ψε-H = QH.trans (coarse ψε) BK≡1

  private
    ψ-*H : ∀ u v → ψ (u R.* v) QH.≈ ψ u *ₚ ψ v
    ψ-*H u v = coarse (ψ.*-homo u v)

  component⇒ : ∀ g → D 1 (ε R.* g) → ψ g ≈[ H̄ ] []
  component⇒ g d = QH.trans (QH.sym (QH.*-identityˡ (ψ g)))
    (QH.trans (QH.*-congʳ (QH.sym ψε-H)) (QH.trans (QH.sym (ψ-*H ε g)) (coarse (proj₁ (kernel (ε R.* g)) d))))

  component⇐ : ∀ g → ψ g ≈[ H̄ ] [] → D 1 (ε R.* g)
  component⇐ g z = go (mod-∣ z)
    where
    shuffle : ∀ x y z w → (x *ₚ y) *ₚ (z *ₚ w) ≈ₚ (x *ₚ z) *ₚ (w *ₚ y)
    shuffle x y z w = KR.trans (KR.*-assoc x y (z *ₚ w)) (KR.trans (KR.*-congˡ {x} (KR.*-comm y (z *ₚ w)))
      (KR.trans (KR.sym (KR.*-assoc x (z *ₚ w) y)) (KR.trans (KR.*-congʳ {y} (KR.sym (KR.*-assoc x z w)))
        (KR.*-assoc (x *ₚ z) w y))))
    go : H̄ ∣ ψ g → D 1 (ε R.* g)
    go (divides c eq) = proj₂ (kernel (ε R.* g)) (A.trans (ψ.*-homo ε g) (A.trans (A.*-cong ψε (≈⇒≈[] eq))
          (A.trans (≈⇒≈[] (KR.trans (shuffle B̄ K̄ c H̄) (KR.*-congˡ {B̄ *ₚ c} factor))) (multiple-zero (B̄ *ₚ c)))))

  idem : D 1 (R._-_ (ε R.* ε) ε)
  idem = IOP.coprime-idempotent h k a b dhk dt
    where
    dhk : D 1 (h R.* k)
    dhk = proj₂ (kernel (h R.* k)) (A.trans (ψ.*-homo h k) (A.trans (A.*-cong (ψ-liftR H̄) (ψ-liftR K̄))
      (A.trans (≈⇒≈[] factor) F̄-zero)))
    x y : V
    x = a R.* h
    y = b R.* k
    ψ-x : ψ x A.≈ Ā *ₚ H̄
    ψ-x = A.trans (ψ.*-homo a h) (A.*-cong (ψ-liftR Ā) (ψ-liftR H̄))
    ψ-y′ : ψ y A.≈ B̄ *ₚ K̄
    ψ-y′ = A.trans (ψ.*-homo b k) (A.*-cong (ψ-liftR B̄) (ψ-liftR K̄))
    ψ-xy : ψ (x R.+ y) A.≈ const Kp.1K
    ψ-xy = A.trans (ψ.+-homo x y) (A.trans (A.+-cong ψ-x ψ-y′) (≈⇒≈[] bezout))
    ψ-m1 : ψ (R.- R.1#) A.≈ A.- const Kp.1K
    ψ-m1 = A.trans (ψ.-‿homo R.1#) (A.-‿cong ψ.1#-homo)
    dt : D 1 (R._-_ (x R.+ y) R.1#)
    dt = proj₂ (kernel (R._-_ (x R.+ y) R.1#)) (A.trans (ψ.+-homo (x R.+ y) (R.- R.1#))
      (A.trans (A.+-cong ψ-xy ψ-m1) (A.-‿inverseʳ (const Kp.1K))))

  prime : ∀ u v → D 1 (ε R.* (u R.* v)) → D 1 (ε R.* u) ⊎ D 1 (ε R.* v)
  prime u v d = [ (λ hu → inj₁ (component⇐ u (∣-mod hu))) , (λ hv → inj₂ (component⇐ v (∣-mod hv))) ]′
    (KMF.euclid-lemma (ψ u) (ψ v) irreducible (mod-∣ (QH.trans (QH.sym (ψ-*H u v)) (component⇒ (u R.* v) d))))

  ε∉πR : ¬ D 1 ε
  ε∉πR d = Kp.nontrivial (at one≈0 0)
    where
    one≡0 : const Kp.1K ≈[ H̄ ] []
    one≡0 = QH.trans (QH.sym (coarse ψ.1#-homo)) (component⇒ R.1# (D-cong (R.sym (R.*-identityʳ ε)) d))
    one≈0 : const Kp.1K ≈ₚ []
    one≈0 = KMF.unique-representative (KMF.Irreducible.f-degree irreducible) (s≤s z≤n) z≤n one≡0

  ------------------------------------------------------------------
  -- The order at the place, for f of known degree and primitive.

  module Order {d′} (df : D1.Degree f d′) (prim : CR.Primitive (suc m′) f) where

    private
      module B = P.Bound I df prim
      module PL = IOP.Place ε idem prime P.dec-D P.dec0 (B.bound ε ε∉πR)

    open PL public using (ν; ν-spec; ν-unique; ν-cong; ν-*; *-nonzero; +-strict; zeroOrder)

    one≉0 : ¬ R.1# ≋ 0v
    one≉0 z = nontrivial (FB.at (z zero) 0)

    -- ord_P on the function field Frac R.
    module Field = Curves.FractionZeroOrder.Fraction R zeroOrder P.dec0 one≉0
