{-# OPTIONS --safe --without-K #-}
-- Jets of order s at a point P = (a, b) of y^m = f(x), for any m, d (no coprimality).
--
-- Let M = F[u, v] (`Polynomial.Multivariate`, u = x₀, v = x₁) and T = M[t]/(tˢ) (`Polynomial.ListTruncated`).
-- The substitution x ↦ a + t·u, y ↦ b + t·v sends a polynomial h(x, y) to h(a + tu, b + tv), whose coefficient
-- of tᵏ is the homogeneous part of degree k of the Taylor expansion of h at P. So h ↦ h(a + tu, b + tv) mod tˢ
-- is the Taylor expansion at P modulo (u, v)ˢ, with the total degree recorded by t.  With
--     g = (b + tv)^m − f(a + tu)   and   Q = T/(g)   (`Polynomial.ModIdeal`),
-- the universal property of R = F[x][y]/(y^m − f) (`Curves.SuperellipticAlgebraMap`) gives the ring map
--     J : R → Q          (`J-hom`),     J(x) = a + tu (`J-x`),   J(y) = b + tv (`J-y`).
-- "h vanishes to order s at P" is J h ≈ 0 in Q (`Vanishes`).  Vanishing is an ideal condition (`vanish-*`).
--
-- Reference: the jet ring F[u, v]/((u, v)ˢ + (g)) of the local ring at P is the multiplicity setting of Stepanov's
-- method, W. M. Schmidt, Equations over Finite Fields, LNM 536 (1976), Chapter I, §3 (Lemma 3A).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)

module Curves.SuperellipticJet {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  (a b : Fin (suc N)) (s : ℕ)
  where

open import Algebra.Polynomial.Base isField using (Ring; polyRing)
open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
import Curves.SuperellipticAlgebraMap isField inverse nontrivial m′ d d>0 f₀ f₀-below as AM
open import Data.Nat.Base using (zero)
open import Data.Fin.Base using (zero)
open import Data.List.Base using ([]; _∷_)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
import Algebra.Morphism.Construct.Composition as Comp
open import Polynomial.Multivariate Ring using (Multi; embed; embed-hom; var; module Eval)
import Polynomial.ListRing as LR
import Polynomial.ListTruncated as LT
import Polynomial.ModIdeal as MI
open import Polynomial.MkHom using (module MkHom)

private
  m : ℕ
  m = suc m′
  module PR = CommutativeRing polyRing
  module R = CommutativeRing R

-- M = F[u, v], and T = M[t]/(tˢ).
M : CommutativeRing _ _
M = Multi 2

T : CommutativeRing _ _
T = LT.truncated M s

private
  module M = CommutativeRing M
  module T = CommutativeRing T
  module LM = LR M
  open import Algebra.Properties.Semiring.Exp T.semiring using (_^_)

u v : M.Carrier
u = var {2} zero
v = var {2} (Data.Fin.Base.suc zero)

-- Constants, and t·w for w ∈ M.
κ : Fin (suc N) → T.Carrier
κ c = embed 3 c

t· : M.Carrier → T.Carrier
t· w = M.0# ∷ w ∷ []

X₀ Y₀ : T.Carrier
X₀ = κ a T.+ t· u
Y₀ = κ b T.+ t· v

private
  -- M[t] → M[t]/(tˢ) is a ring map.
  module Pr = MkHom (LR.polyRing M) T (λ p → p) (LT.lift M) (λ p q → LT.refl′ M) (λ p q → LT.refl′ M) (LT.refl′ M)

  κT-hom : IsRingHomomorphism (CommutativeRing.rawRing Ring) T.rawRing κ
  κT-hom = Comp.isRingHomomorphism T.trans (embed-hom 3) Pr.isRingHom

  -- x ↦ a + tu on F[x], into T.
  module ET = Eval T κ κT-hom

  φT : P → T.Carrier
  φT p = ET.ev 1 p (λ _ → X₀)

-- The local equation of the curve at P.
g : T.Carrier
g = Y₀ ^ m T.- φT f

Q : CommutativeRing _ _
Q = MI.Mod T g

private
  module Q = CommutativeRing Q
  module MQ = MI T g

φ : P → Q.Carrier
φ = φT

φ-hom : IsRingHomomorphism PR.rawRing Q.rawRing φ
φ-hom = Comp.isRingHomomorphism Q.trans (ET.ev-hom 1 (λ _ → X₀)) MQ.proj-hom

private
  open import Polynomial.IntegerSolver T using (solve; _:=_; _:+_; _:*_; :-_; con)
  open import Data.Integer.Base using (+_)

  open import Algebra.Properties.Semiring.Exp Q.semiring using () renaming (_^_ to _^Q_)
  on : Y₀ ^Q m Q.≈ φ f
  -- The powers in T and in Q are the same terms, but their raw structures differ.
  pow-same : ∀ n → (Y₀ ^Q n) T.≈ (Y₀ ^ n)
  pow-same zero = T.refl
  pow-same (suc n) = T.*-cong {Y₀} {Y₀} T.refl (pow-same n)

  on = MQ.cong-by T.1# (T.trans (pow-same m) (solve 2 (λ y w → y := w :+ (y :+ :- w) :* con (+ 1)) T.refl (Y₀ ^ m) (φT f)))

module Map = AM.Map Q φ φ-hom Y₀

-- The jet map.
J : V → Q.Carrier
J = Map.ψ on

J-hom : IsRingHomomorphism R.rawRing Q.rawRing J
J-hom = Map.ψ-hom on

J-const : ∀ c → J (c • 1v) Q.≈ φ c
J-const = Map.ψ-const on

J-x : J (var {1} zero • 1v) Q.≈ X₀
J-x = Q.trans (J-const (var {1} zero)) (MQ.lift (ET.ev-var {1} zero (λ _ → X₀)))

J-y : J (mu 1v) Q.≈ Y₀
J-y = Map.ψ-y on

-- h vanishes to order s at P.
Vanishes : V → Set _
Vanishes h = J h Q.≈ Q.0#

vanish-* : ∀ h w → Vanishes h → Vanishes (act h w)
vanish-* h w z = Q.trans (IsRingHomomorphism.*-homo J-hom h w)
  (Q.trans (Q.*-congʳ z) (Q.zeroˡ (J w)))
