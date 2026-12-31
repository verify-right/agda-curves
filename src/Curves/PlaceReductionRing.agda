{-# OPTIONS --safe --without-K #-}
-- Reduction of the coordinate ring R = F_q[x][y]/(y^m − f) modulo π = p·1, for p ∈ F_q[x] irreducible:
-- the ring homomorphism
--     ψ : R → K_p[Y]/(F̄),   g ↦ ḡ = Σ_{j<m} red(g_j)·Yʲ,   F̄ = Y^m − red(f),
-- with K_p = F_q[x]/(p) (`Curves.PlaceReduction`).
--   `ψ-hom`   ψ is a ring homomorphism (`Curves.SuperellipticAlgebraMap.Map`, with φ = const ∘ red and Y^m ≡ φ(f)
--             modulo F̄);
--   `expand`  ψ g is, as a polynomial, the coefficient list red(g_0), …, red(g_{m−1});
--   `F̄-degree` F̄ has degree m;
--   `kernel`  g ∈ πR ⇔ ψ g ≡ 0 (mod F̄).
-- Proof of `kernel`. g ∈ πR ⇔ p ∣ g_j for all j (`Curves.SuperellipticPlaceData.At.D⇔`) ⇔ red(g_j) = 0 for all j
-- (`PlaceReduction.red-kernel`). A list of length m that is ≡ 0 modulo F̄, of degree m, is 0
-- (`MonogenicField.unique-representative`), so ψ g ≡ 0 (mod F̄) forces every red(g_j) = 0.
-- So R/πR ≅ K_p[Y]/(F̄): R is free over F_q[x] with basis 1, y, …, y^{m−1}.
-- Reference: J. Neukirch, Algebraic Number Theory, GTM 322, Ch. I, Proposition 8.3 (Dedekind–Kummer: O/pO ≅
-- k[Y]/(f̄) for a monogenic order); S. Lang, Algebra, GTM 211, Ch. IV, §1.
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

module Curves.PlaceReductionRing {N : ℕ}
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
open import Data.Nat.Base as ℕ using (zero; _≤_; z≤n; s≤s)
open import Data.Fin.Base using (zero; suc; toℕ)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.List.Base using ([]; _∷_; length)
open import Relation.Nullary using (¬_)
import Data.Nat.Properties as ℕP
import Algebra.Properties.Semiring.Exp
import Algebra.Polynomial.Degree isField _≟_ as FD
import Algebra.Polynomial.MonogenicField isField _≟_ inverse as FMF
open import Relation.Binary.PropositionalEquality as Eq using (refl; cong)
open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (V; _≋_; R; f; _•_; 1v; mu)
import Curves.SuperellipticAlgebraMap isField inverse nontrivial m′ d d>0 f₀ f₀-below as SAM
import Curves.SuperellipticPlaceData isField inverse nontrivial m′ d d>0 f₀ f₀-below as SPD
import Algebra.Polynomial.Base isField as FB
import Curves.PlaceReduction isField inverse nontrivial as PRd

open PRd.At p e I public using (module Kp; red; red-hom; red-kernel; red-cong; red-+; red-*; red-mod; lift; red-lift)

private
  m = suc m′
  K = Kp.K
  Kring : CommutativeRing _ _
  Kring = record { isCommutativeRing = Kp.isField }
  module KF = CommutativeRing Kring
  module FR = CommutativeRing FB.polyRing

import Algebra.Polynomial.Base Kp.isField as KB
import Algebra.Polynomial.MonogenicField Kp.isField _≟_ Kp.inverse as KMF
open KB using (_+ₚ_; _*ₚ_; -ₚ_; const; X; coeff; coeffs; at; _≈ₚ_; polyRing; divides)
open import Algebra.Polynomial.Congruence Kp.isField using (_≈[_]_; mod; quotient; ≈⇒≈[]; mod-trans; mod-sym)
import Algebra.Polynomial.Degree Kp.isField _≟_ as KD
open import Polynomial.ListRing Kring using (X-shift; cons-decompose)

private
  module KR = CommutativeRing polyRing
open Algebra.Properties.Semiring.Exp KR.semiring using (_^_)

------------------------------------------------------------------
-- The modulus F̄ = Y^m − red(f) and the target ring K_p[Y]/(F̄).

Y : KB.Poly
Y = X

F̄ : KB.Poly
F̄ = Y ^ m +ₚ (-ₚ const (red f))

A : CommutativeRing _ _
A = quotient F̄

private
  module A = CommutativeRing A

  lift≈ : ∀ {a b} → a ≈ₚ b → a ≈[ F̄ ] b
  lift≈ = ≈⇒≈[]

  const-+ : ∀ x y → const (x KF.+ y) ≈ₚ const x +ₚ const y
  const-+ x y = coeffs λ { zero → refl ; (suc n) → refl }

  const-* : ∀ x y → const (x KF.* y) ≈ₚ const x *ₚ const y
  const-* x y = KR.sym (KR.trans (KB.*-const (const x) y) (coeffs λ { zero → KF.*-comm y x ; (suc n) → refl }))

  const-neg : ∀ x → const (KF.- x) ≈ₚ -ₚ const x
  const-neg x = coeffs λ { zero → refl ; (suc n) → refl }

φ : FB.Poly → KB.Poly
φ c = const (red c)

private
  module RH = IsRingHomomorphism red-hom

φ-hom : IsRingHomomorphism FR.rawRing A.rawRing φ
φ-hom = record
  { isSemiringHomomorphism = record
    { isNearSemiringHomomorphism = record
      { +-isMonoidHomomorphism = record
        { isMagmaHomomorphism = record
          { isRelHomomorphism = record { cong = λ h → lift≈ (KR.reflexive (cong const (red-cong h))) }
          ; homo = λ a b → lift≈ (KR.trans (KR.reflexive (cong const (red-+ a b))) (const-+ _ _)) }
        ; ε-homo = lift≈ (KR.trans (KR.reflexive (cong const RH.0#-homo)) (coeffs λ { zero → refl ; (suc n) → refl })) }
      ; *-homo = λ a b → lift≈ (KR.trans (KR.reflexive (cong const (red-* a b))) (const-* _ _)) }
    ; 1#-homo = lift≈ (KR.reflexive (cong const RH.1#-homo)) }
  ; -‿homo = λ a → lift≈ (KR.trans (KR.reflexive (cong const (RH.-‿homo a))) (const-neg _)) }

private
  module AE = Algebra.Properties.Semiring.Exp A.semiring

on : (Y AE.^ m) A.≈ φ f
on = mod (divides (const KF.1#) eqn)
  where
  -- The two exponentiations (in K_p[Y] and in A) agree.
  agree : ∀ k → Y AE.^ k ≈ₚ Y ^ k
  agree zero = KR.refl
  agree (suc k) = KR.*-congˡ {Y} (agree k)
  eqn : Y AE.^ m +ₚ (-ₚ φ f) ≈ₚ const KF.1# *ₚ F̄
  eqn = KR.trans (KR.+-cong (agree m) KR.refl) (KB.≈-sym (KB.*-identityˡ F̄))

private
  module M = SAM.Map A φ φ-hom Y

-- ψ is opaque: clients use only its laws, so conversion checks never unfold the sum Σ red(g_j)·Yʲ.
opaque
  ψ : V → KB.Poly
  ψ = M.ψ on

opaque
  unfolding ψ

  ψ-hom : IsRingHomomorphism (CommutativeRing.rawRing R) A.rawRing ψ
  ψ-hom = M.ψ-hom on

  ψ-const : ∀ c → ψ (c • 1v) A.≈ φ c
  ψ-const = M.ψ-const on

  ψ-y : ψ (mu 1v) A.≈ Y
  ψ-y = M.ψ-y on

------------------------------------------------------------------
-- ψ g is the list of the reduced coordinates.

listOf : ∀ k → (Fin k → K) → KB.Poly
listOf zero c = []
listOf (suc k) c = c zero ∷ listOf k (λ j → c (suc j))

length-listOf : ∀ k c → length (listOf k c) ≡ k
length-listOf zero c = refl
length-listOf (suc k) c = cong suc (length-listOf k (λ j → c (suc j)))

coeff-listOf : ∀ k c (j : Fin k) → coeff (listOf k c) (toℕ j) ≡ c j
coeff-listOf (suc k) c zero = refl
coeff-listOf (suc k) c (suc j) = coeff-listOf k (λ j → c (suc j)) j

listOf-zero : ∀ k c → (∀ j → c j ≡ Kp.0K) → listOf k c ≈ₚ []
listOf-zero zero c h = KR.refl
listOf-zero (suc k) c h = coeffs λ { zero → h zero ; (suc n) → at (listOf-zero k (λ j → c (suc j)) (λ j → h (suc j))) n }

private
  open import Algebra.Properties.Monoid.Sum KR.+-monoid using (sum)
  open import Algebra.Properties.Semiring.Sum KR.semiring using (*-distribˡ-sum)
  import Curves.FinSumHom KR.+-monoid as SK

  swap : ∀ a b c → a *ₚ (b *ₚ c) ≈ₚ b *ₚ (a *ₚ c)
  swap a b c = KR.trans (KR.sym (KR.*-assoc a b c)) (KR.trans (KR.*-congʳ (KR.*-comm a b)) (KR.*-assoc b a c))

expand-list : ∀ k (c : Fin k → K) → sum (λ j → const (c j) *ₚ (Y AE.^ toℕ j)) ≈ₚ listOf k c
expand-list zero c = KR.refl
expand-list (suc k) c = KR.trans (KR.+-cong (KB.*-identityʳ (const (c zero)))
    (KR.trans (SK.sum-cong (λ j → swap (const (c (suc j))) Y (Y AE.^ toℕ j)))
      (KR.trans (KR.sym (*-distribˡ-sum Y (λ j → const (c (suc j)) *ₚ (Y AE.^ toℕ j))))
        (KR.*-congˡ {Y} (expand-list k (λ j → c (suc j)))))))
  (KR.sym (cons-decompose (c zero) (listOf k (λ j → c (suc j)))))

opaque
  unfolding ψ

  expand : ∀ (g : V) → ψ g ≈ₚ listOf m (λ j → red (g j))
  expand g = expand-list m (λ j → red (g j))

------------------------------------------------------------------
-- F̄ has degree m.

private
  Y-degree : ∀ k → KD.Degree (Y ^ k) k
  Y-degree zero = KD.degree-at Kp.nontrivial λ { (suc n) _ → refl }
  Y-degree (suc k) = KD.degree-cong (KR.sym (X-shift (Y ^ k))) (KD.shift (Y-degree k))

F̄-degree : KD.Degree F̄ m
F̄-degree = KD.degree-cong (KR.sym shape) (KD.shift (Y-degree m′))
  where
  shape : F̄ ≈ₚ (KF.- red f) ∷ (Y ^ m′)
  shape = KR.trans (KR.+-cong (X-shift (Y ^ m′)) KR.refl)
    (coeffs λ { zero → KF.+-identityˡ _ ; (suc n) → at (KB.+-identityʳₚ (Y ^ m′)) n })

------------------------------------------------------------------
-- The kernel of ψ is πR.

private
  p≠0 : ¬ p FB.≈ₚ []
  p≠0 = FD.degree-nonzero (FMF.Irreducible.f-degree I)

  module P = SPD.At p p≠0

  p¹ : p FB.*ₚ FR.1# FB.≈ₚ p
  p¹ = FR.*-identityʳ p

  from¹ : ∀ {x} → (P._^ₚ_ p 1) FB.∣ x → p FB.∣ x
  from¹ (FB.divides c h) = FB.divides c (FR.trans h (FR.*-congˡ {c} p¹))

  to¹ : ∀ {x} → p FB.∣ x → (P._^ₚ_ p 1) FB.∣ x
  to¹ (FB.divides c h) = FB.divides c (FR.trans h (FR.*-congˡ {c} (FR.sym p¹)))

  -- g ∈ πR ⇔ every red(g_j) = 0.
  D→red : ∀ (g : V) → P.D 1 g → ∀ j → red (g j) ≡ Kp.0K
  D→red g d j = proj₂ (red-kernel (g j)) (from¹ (proj₁ (P.D⇔ 1 g) d j))

  red→D : ∀ (g : V) → (∀ j → red (g j) ≡ Kp.0K) → P.D 1 g
  red→D g h = proj₂ (P.D⇔ 1 g) λ j → to¹ (proj₁ (red-kernel (g j)) (h j))

  list-zero : ∀ (g : V) → listOf m (λ j → red (g j)) ≈[ F̄ ] [] → ∀ j → red (g j) ≡ Kp.0K
  list-zero g h j = Eq.trans (Eq.sym (coeff-listOf m (λ j → red (g j)) j))
    (at (KMF.unique-representative F̄-degree (ℕP.≤-reflexive (length-listOf m (λ j → red (g j)))) z≤n h) (toℕ j))

kernel : ∀ (g : V) → (P.D 1 g → ψ g ≈[ F̄ ] []) × (ψ g ≈[ F̄ ] [] → P.D 1 g)
kernel g = (λ d → lift≈ (KR.trans (expand g) (listOf-zero m _ (D→red g d))))
         , (λ h → red→D g (list-zero g (mod-trans (lift≈ (KR.sym (expand g))) h)))
