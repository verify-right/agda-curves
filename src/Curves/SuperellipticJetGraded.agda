{-# OPTIONS --safe --without-K #-}
-- The Taylor jets of `Curves.SuperellipticJet` are homogeneous of degree 0 for the grading of F[u, v][t] with
-- deg u = deg v = 1 and deg t = −1 (`Curves.GradedPolynomial`):
--     J h = Σ c_{kij} tᵏ uⁱ vʲ  with only i + j = k      (`graded-J`).
-- Proof. The constants, t·u and t·v have degree 0; so do X₀ = a + tu and Y₀ = b + tv, every φ(p) = p(X₀)
-- (Horner's rule), and every Σ_j φ(h_j)·Y₀ʲ, because degree-0 elements form a subring.
-- Client: the coordinates of jets, in which the witnesses of equality in Q of degree ≠ 0 contribute nothing.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)

module Curves.SuperellipticJetGraded {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  (a b : Fin (suc N)) (s : ℕ)
  where

open import Algebra.Polynomial.Base isField using (Ring)
open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below using (V; P)
open import Curves.SuperellipticJet isField inverse nontrivial m′ d d>0 f₀ f₀-below a b s
open import Curves.GradedPolynomial using (Grading; trivial; module Lift)
open import Polynomial.Multivariate Ring using (Multi)
import Polynomial.ListRing as LR
open import Data.Nat.Base using (zero)
open import Data.Fin.Base using (zero; suc; toℕ)
open import Data.List.Base using ([]; _∷_)
open import Data.Integer.Base as ℤ using (+_; -[1+_])
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (refl)

private
  module Q = CommutativeRing Q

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
Graded : CommutativeRing.Carrier T → Set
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

  κ-graded : ∀ c → Graded (κ c)
  κ-graded c = L₃.HomX-∷ (L₂.HomX-∷ (L₁.HomX-∷ (c-hom c) (L₁.HomX-[] _)) (L₂.HomX-[] _)) (L₃.HomX-[] _)

  t·-graded : ∀ {w} → G₂.Hom (+ 1) w → Graded (t· w)
  t·-graded h = L₃.HomX-∷ (G₂.Hom-0 _) (L₃.HomX-∷ h (L₃.HomX-[] _))

  ·0 : ∀ {p q} → Graded p → Graded q → Graded (CommutativeRing._*_ T p q)
  ·0 hp hq = G₃.Hom-* hp hq

X₀-graded : Graded X₀
X₀-graded = G₃.Hom-+ (κ-graded a) (t·-graded u-hom)

Y₀-graded : Graded Y₀
Y₀-graded = G₃.Hom-+ (κ-graded b) (t·-graded v-hom)

φ-graded : ∀ p → Graded (φ p)
φ-graded [] = G₃.Hom-0 _
φ-graded (c ∷ p) = G₃.Hom-+ (κ-graded c) (·0 X₀-graded (φ-graded p))

private
  open import Algebra.Properties.Semiring.Exp Q.semiring using (_^_)
  open import Algebra.Properties.Monoid.Sum Q.+-monoid using (sum)

  pow-graded : ∀ n → Graded (Y₀ ^ n)
  pow-graded zero = G₃.Hom-1
  pow-graded (suc n) = ·0 Y₀-graded (pow-graded n)

  sum-graded : ∀ {n} (h : Fin n → Q.Carrier) → (∀ i → Graded (h i)) → Graded (sum h)
  sum-graded {zero} h g = G₃.Hom-0 _
  sum-graded {suc n} h g = G₃.Hom-+ (g zero) (sum-graded (λ i → h (suc i)) (λ i → g (suc i)))

graded-J : ∀ h → Graded (J h)
graded-J h = sum-graded _ (λ j → ·0 (φ-graded (h j)) (pow-graded (toℕ j)))
