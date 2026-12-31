{-# OPTIONS --safe --without-K #-}
-- Jets of order s at a point P = (a, b) of y^m = f(x), for any m, d (no coprimality).
--
-- Let M = F[u, v] (`Polynomial.Multivariate`, u = x₀, v = x₁) and T = M[t]/(tˢ) (`Polynomial.ListTruncated`).
-- The substitution x ↦ a + t·u, y ↦ b + t·v sends a polynomial h(x, y) to h(a + tu, b + tv), whose coefficient
-- of tᵏ is the homogeneous part of degree k of the Taylor expansion of h at P. So h ↦ h(a + tu, b + tv) mod tˢ
-- is the Taylor expansion at P modulo (u, v)ˢ, with the total degree recorded by t.  With
--     g = (b + tv)^m − f(a + tu).
-- Grade M[t] by deg u = deg v = 1, deg t = −1 (`Curves.GradedPolynomial`).  The elements of degree 0 are the
-- Σ c tᵏ uⁱ vʲ with i + j = k; they form a subring T₀ of T (`T₀`), which contains a + tu, b + tv, every
-- p(a + tu) and g (`X₀-graded`, `Y₀-graded`, `φ-graded`, `g-graded`).  With Q = T₀/(g) (`Polynomial.ModIdeal`),
-- the universal property of R = F[x][y]/(y^m − f) (`Curves.SuperellipticAlgebraMap`) gives the ring map
--     J : R → Q          (`J-hom`),     J(x) = a + tu (`J-x`),   J(y) = b + tv (`J-y`).
-- "h vanishes to order s at P" is J h ≈ 0 in Q (`Vanishes`): J h = g·W mod tˢ with W of degree 0.  Working in T₀
-- rather than T makes the witnesses W homogeneous, so the coordinates of g·W are a linear function of the
-- coordinates of W (`Curves.SuperellipticJetCoordinates`).  Vanishing is an ideal condition (`vanish-*`).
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
open import Curves.GradedPolynomial using (Grading; trivial; module Lift; module Subring)
open import Data.Integer.Base as ℤ using (+_; -[1+_])
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (refl)
import Relation.Binary.PropositionalEquality as Eq
open import Data.Product.Base using (_,_; proj₁; proj₂)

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

κ-hom : IsRingHomomorphism (CommutativeRing.rawRing Ring) T.rawRing κ
κ-hom = κT-hom

-- p ↦ p(a + tu); by Horner's rule φT (c ∷ p) = κ c + X₀ · φT p.
φT : P → T.Carrier
φT p = ET.ev 1 p (λ _ → X₀)

-- The local equation of the curve at P.
g : T.Carrier
g = Y₀ ^ m T.- φT f

------------------------------------------------------------------------
-- Total degree on F[v] and F[u, v]; t has weight −1 on F[u, v][t].

G₁ : Grading (Multi 1)
G₁ = Lift.grading Ring (trivial Ring) (+ 1)

G₂ : Grading M
G₂ = Lift.grading (Multi 1) G₁ (+ 1)

G₃ : Grading (LR.polyRing M)
G₃ = Lift.grading M G₂ -[1+ 0 ]

private
  module G₀ = Grading (trivial Ring)
  module G₁ = Grading G₁
  module G₂ = Grading G₂
  module G₃ = Grading G₃
  module L₁ = Lift Ring (trivial Ring) (+ 1)
  module L₂ = Lift (Multi 1) G₁ (+ 1)
  module L₃ = Lift M G₂ -[1+ 0 ]

-- Homogeneous of degree 0: the coefficient of tᵏ has total degree k.
Graded : T.Carrier → Set
Graded = G₃.Hom (+ 0)

private
  c-hom : ∀ c → G₀.Hom (+ 0) c
  c-hom c ne = ⊥-elim (ne refl)

  v₁ : G₁.Hom (+ 1) (CommutativeRing.0# Ring ∷ CommutativeRing.1# Ring ∷ [])
  v₁ = L₁.HomX-∷ (G₀.Hom-0 _) (L₁.HomX-∷ (c-hom _) (L₁.HomX-[] _))

  u-hom : G₂.Hom (+ 1) u
  u-hom = L₂.HomX-∷ (G₁.Hom-0 _) (L₂.HomX-∷ G₁.Hom-1 (L₂.HomX-[] _))

  v-hom : G₂.Hom (+ 1) v
  v-hom = L₂.HomX-∷ v₁ (L₂.HomX-[] _)

  t·-graded : ∀ {w} → G₂.Hom (+ 1) w → Graded (t· w)
  t·-graded h = L₃.HomX-∷ (G₂.Hom-0 _) (L₃.HomX-∷ h (L₃.HomX-[] _))

tu-graded : Graded (t· u)
tu-graded = t·-graded u-hom

tv-graded : Graded (t· v)
tv-graded = t·-graded v-hom

κ-graded : ∀ c → Graded (κ c)
κ-graded c = L₃.HomX-∷ (L₂.HomX-∷ (L₁.HomX-∷ (c-hom c) (L₁.HomX-[] _)) (L₂.HomX-[] _)) (L₃.HomX-[] _)

X₀-graded : Graded X₀
X₀-graded = G₃.Hom-+ (κ-graded a) (t·-graded u-hom)

Y₀-graded : Graded Y₀
Y₀-graded = G₃.Hom-+ (κ-graded b) (t·-graded v-hom)

φ-graded : ∀ p → Graded (φT p)
φ-graded [] = G₃.Hom-0 _
φ-graded (c ∷ p) = G₃.Hom-+ (κ-graded c) (G₃.Hom-* X₀-graded (φ-graded p))

pow-graded : ∀ {x} → Graded x → ∀ n → Graded (x ^ n)
pow-graded h zero = G₃.Hom-1
pow-graded h (suc n) = G₃.Hom-* h (pow-graded h n)

g-graded : Graded g
g-graded = G₃.Hom-+ (pow-graded Y₀-graded m) (G₃.Hom-neg (φ-graded f))

------------------------------------------------------------------------
-- The degree-0 subring T₀ of T, and Q = T₀/(g).

private
  module Sub = Subring T Graded (G₃.Hom-0 _) G₃.Hom-1 G₃.Hom-+ G₃.Hom-* G₃.Hom-neg

T₀ : CommutativeRing _ _
T₀ = Sub.ring0

private
  module T₀ = CommutativeRing T₀

-- Constants of T₀.
κ₀ : Fin (suc N) → T₀.Carrier
κ₀ c = κ c , κ-graded c

g₀ : T₀.Carrier
g₀ = g , g-graded

Q : CommutativeRing _ _
Q = MI.Mod T₀ g₀

private
  module Q = CommutativeRing Q
  module MQ = MI T₀ g₀

φ : P → Q.Carrier
φ p = φT p , φ-graded p

private
  module ETh = IsRingHomomorphism (ET.ev-hom 1 (λ _ → X₀))
  module φ₀ = MkHom polyRing T₀ φ ETh.⟦⟧-cong ETh.+-homo ETh.*-homo ETh.1#-homo

φ-hom : IsRingHomomorphism PR.rawRing Q.rawRing φ
φ-hom = Comp.isRingHomomorphism Q.trans φ₀.isRingHom MQ.proj-hom

Y₀′ : Q.Carrier
Y₀′ = Y₀ , Y₀-graded

private
  open import Polynomial.IntegerSolver T using (solve; _:=_; _:+_; _:*_; :-_; con)
  open import Data.Integer.Base using (+_)

  open import Algebra.Properties.Semiring.Exp Q.semiring using () renaming (_^_ to _^Q_)
  on : Y₀′ ^Q m Q.≈ φ f
  -- The powers in T and in Q have the same underlying terms, but their raw structures differ.
  pow-same : ∀ n → proj₁ (Y₀′ ^Q n) T.≈ (Y₀ ^ n)
  pow-same zero = T.refl
  pow-same (suc n) = T.*-cong {Y₀} {Y₀} T.refl (pow-same n)

  on = MQ.cong-by T₀.1# (T.trans (pow-same m) (solve 2 (λ y w → y := w :+ (y :+ :- w) :* con (+ 1)) T.refl (Y₀ ^ m) (φT f)))

private
  module Map = AM.Map Q φ φ-hom Y₀′

-- The jet map.  It is opaque: its normal form is a large pair, and unfolding it in conversion checks is slow
-- (SLOWNESS.md); clients use `J-def` and the laws below.
opaque
  J : V → Q.Carrier
  J = Map.ψ on

  -- The defining formula J v = Σ_j φ(v_j)·Y₀ʲ.
  J-def : J ≡ Map.ψ on
  J-def = refl

J-hom : IsRingHomomorphism R.rawRing Q.rawRing J
J-hom = Eq.subst (IsRingHomomorphism R.rawRing Q.rawRing) (Eq.sym J-def) (Map.ψ-hom on)

J-const : ∀ c → J (c • 1v) Q.≈ φ c
J-const c = Eq.subst (λ j → j (c • 1v) Q.≈ φ c) (Eq.sym J-def) (Map.ψ-const on c)

J-y : J (mu 1v) Q.≈ Y₀′
J-y = Eq.subst (λ j → j (mu 1v) Q.≈ Y₀′) (Eq.sym J-def) (Map.ψ-y on)

-- The formula, pointwise.
module _ where
  open import Algebra.Properties.Monoid.Sum Q.+-monoid using () renaming (sum to sumQ)
  open import Data.Fin.Base using (toℕ)

  J-sum : ∀ v → J v ≡ sumQ (λ j → φ (v j) Q.* (Y₀′ ^Q toℕ j))
  J-sum v = Eq.cong (λ j → j v) J-def

J-x : J (var {1} zero • 1v) Q.≈ (X₀ , X₀-graded)
J-x = Q.trans (J-const (var {1} zero)) (MQ.lift (ET.ev-var {1} zero (λ _ → X₀)))

-- h vanishes to order s at P.
Vanishes : V → Set _
Vanishes h = J h Q.≈ Q.0#

vanish-* : ∀ h w → Vanishes h → Vanishes (act h w)
vanish-* h w z = Q.trans (IsRingHomomorphism.*-homo J-hom h w)
  (Q.trans (Q.*-cong z (Q.refl {J w})) (Q.zeroˡ (J w)))
