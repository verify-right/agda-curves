{-# OPTIONS --safe --without-K #-}
-- Covering of F = Fin q, q = mE + 1, m ≥ 1, by the values of f: for f of degree d,
--     q ≤ Σ_{c^m = 1} N c + d                                           (`cover`),
-- where N c = #{x | f x ≠ 0, (f x)^E = c} (`Curves.StepanovBoundMany.N`) and c runs over the list `RU.μ m` of the
-- m-th roots of unity of F.
--
-- Proof. For x with f x ≠ 0, a = f x satisfies a^q = a, so (a^E)^m = a^(mE) = 1: the value (f x)^E is an m-th root
-- of unity. So every x is a root of f or is counted in some N c, c ∈ μ_m (`cover-list`, by induction on the list of
-- points), and f has at most d roots by `Algebra.Polynomial.Roots.Domain.roots-bound`. Disjointness is not needed.
-- The list μ_m has at most m entries (`Curves.RootsOfUnity.μ-bound`).
--
-- Source: W. M. Schmidt, Equations over Finite Fields: An Elementary Approach, LNM 536, Ch. I §3 and Ch. II.
-- The case m = 2 is `Curves.StepanovCover`, where μ_2 = {1, −1} by `LinearAlgebra.EulerCriterion`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_)
open import Data.Fin.Base using (Fin)
open import Function.Base using (_$_)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
module Curves.StepanovCoverMany {m E : ℕ}
  {_⊕_ _⊗_ : Fin (suc (m * E)) → Fin (suc (m * E)) → Fin (suc (m * E))}
  {⊖_ : Fin (suc (m * E)) → Fin (suc (m * E))} {𝟘 𝟙 : Fin (suc (m * E))}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Properties using (_≟_)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
import Algebra.Polynomial.Roots isField _≟_ as Roots
import LinearAlgebra.FieldIntegral isField inverse as FI
import Algebra.Polynomial.Degree isField _≟_ as PD
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Ring) using (_^_; ^-assocʳ)
import Curves.StepanovAuxiliaryMany {m} {E} isField inverse nontrivial as SA
import Curves.PolynomialDegree Ring SA.dom as D1
import Curves.StepanovBoundMany {m} {E} isField inverse nontrivial as SB
import Curves.StepanovEvaluationMany {m * E} isField inverse nontrivial as SE
import Curves.RootsOfUnity isField inverse nontrivial as RU
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.Propositional.Properties as ∈P
open import Data.List.Base using (foldr)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base as ℕ using (_≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_; filter; allFin; length)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All.Properties as AllP
import Data.List.Relation.Unary.AllPairs.Properties as APP
import Data.List.Relation.Unary.Unique.Propositional.Properties as UP
open import Data.List.Properties using (length-tabulate)
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_,_)
open import Relation.Nullary using (yes; no; Dec; ¬_)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong)
private module F = CommutativeRing Ring
private module RD = Roots.Domain nontrivial FI.integral

private
  q = SB.q

  filter-yes : ∀ {P : Fin q → Set} (P? : ∀ x → Dec (P x)) x xs → P x →
    length (filter P? (x ∷ xs)) ≡ suc (length (filter P? xs))
  filter-yes P? x xs p with P? x
  ... | yes _ = refl
  ... | no ¬p = ⊥-elim (¬p p)

  filter-no : ∀ {P : Fin q → Set} (P? : ∀ x → Dec (P x)) x xs → ¬ P x →
    length (filter P? (x ∷ xs)) ≡ length (filter P? xs)
  filter-no P? x xs ¬p with P? x
  ... | yes p = ⊥-elim (¬p p)
  ... | no _ = refl

  filter-mono : ∀ {P : Fin q → Set} (P? : ∀ x → Dec (P x)) x xs →
    length (filter P? xs) ≤ length (filter P? (x ∷ xs))
  filter-mono P? x xs with P? x
  ... | yes _ = ℕP.n≤1+n _
  ... | no _ = ℕP.≤-refl

  sum-mono : ∀ {a a′ b b′} → a ≤ a′ → b ≤ b′ → a + b ≤ a′ + b′
  sum-mono = ℕP.+-mono-≤

------------------------------------------------------------------------
-- Counting over a list of values c.

module _ (f : Poly) where
  private
    counted? = SB.counted? f
    N = SB.N f

  -- Σ_{c ∈ cs} #{x ∈ xs | f x ≠ 0, (f x)^E = c}.
  sumF : List (Fin q) → List (Fin q) → ℕ
  sumF [] xs = 0
  sumF (c ∷ cs) xs = length (filter (counted? c) xs) + sumF cs xs

  sumF-mono : ∀ cs x xs → sumF cs xs ≤ sumF cs (x ∷ xs)
  sumF-mono [] x xs = z≤n
  sumF-mono (c ∷ cs) x xs = sum-mono (filter-mono (counted? c) x xs) (sumF-mono cs x xs)

  sumF-step : ∀ {cs c₀} x xs → c₀ ∈ cs → SB.counted f c₀ x → suc (sumF cs xs) ≤ sumF cs (x ∷ xs)
  sumF-step {c ∷ cs} {c₀} x xs (here refl) p =
    ℕP.≤-trans (s≤s (sum-mono (ℕP.≤-refl {length (filter (counted? c) xs)}) (sumF-mono cs x xs)))
      (ℕP.≤-reflexive (cong (_+ sumF cs (x ∷ xs)) (sym (filter-yes (counted? c₀) x xs p))))
  sumF-step {c ∷ cs} x xs (there h) p =
    ℕP.≤-trans (ℕP.≤-reflexive (sym (ℕP.+-suc (length (filter (counted? c) xs)) (sumF cs xs))))
      (sum-mono (filter-mono (counted? c) x xs) (sumF-step x xs h p))

------------------------------------------------------------------------
-- m-th roots of unity.

-- a ≠ 0 and a · y = a give y = 1.
cancel : ∀ {a y} → a ≢ 𝟘 → a ⊗ y ≡ a → y ≡ 𝟙
cancel {a} {y} a≢0 h with inverse a a≢0
... | b , ab = trans (sym (F.*-identityˡ y))
  (trans (cong (_⊗ y) (sym ba)) (trans (F.*-assoc b a y) (trans (cong (b ⊗_) h) ba)))
  where ba : b ⊗ a ≡ 𝟙
        ba = trans (F.*-comm b a) ab

-- a^q = a in F_q, so (a^E)^m = a^(mE) = 1 for a ≠ 0.
unit-power : ∀ a → a ≢ 𝟘 → (a ^ E) ^ m ≡ 𝟙
unit-power a a≢0 = trans (^-assocʳ a E m) (trans (cong (a ^_) (ℕP.*-comm E m)) (cancel a≢0 (SE.fermat a)))

module _ (f : Poly) where
  isZero : ∀ x → Dec (eval f x ≡ 𝟘)
  isZero x = eval f x ≟ 𝟘

  rootsOf : List (Fin q)
  rootsOf = filter isZero (allFin q)

module _ (f : Poly) {d : ℕ} (Df : D1.Degree f d) where
  private
    roots = rootsOf f
    zero? = isZero f
    units = RU.μ m

  roots≤d : length roots ≤ d
  roots≤d = RD.roots-bound {f} {d} roots (PD.degree-at (D1.leading Df) (D1.above Df))
    (APP.filter⁺ zero? (UP.allFin⁺ q)) (AllP.all-filter zero? (allFin q))

  cover-list : ∀ xs → length xs ≤ sumF f units xs + length (filter zero? xs)
  cover-list [] = z≤n
  cover-list (x ∷ xs) = step (eval f x ≟ 0′) (cover-list xs)
    where
    0′ = 𝟘
    step : Dec (eval f x ≡ 𝟘) → _ → _
    step (yes z) ih = ℕP.≤-trans (s≤s ih)
      (ℕP.≤-trans (ℕP.≤-reflexive (sym (ℕP.+-suc (sumF f units xs) (length (filter zero? xs)))))
        (ℕP.≤-trans (sum-mono ℕP.≤-refl (ℕP.≤-reflexive (sym (filter-yes zero? x xs z)))) (sum-mono (sumF-mono f units x xs) ℕP.≤-refl)))
    step (no nz) ih = ℕP.≤-trans (s≤s ih)
      (sum-mono (sumF-step f x xs mem (nz , refl)) (filter-mono zero? x xs))
      where
      c₀ = eval f x ^ E
      mem : c₀ ∈ units
      mem = ∈P.∈-filter⁺ (λ c → c ^ m ≟ 𝟙) (∈P.∈-allFin c₀) (unit-power (eval f x) nz)

  -- Every x has f x = 0 or (f x)^E an m-th root of unity, and f has at most d roots: q ≤ Σ_c N c + d.
  cover : q ≤ sumF f units (allFin q) + d
  cover = ℕP.≤-trans (ℕP.≤-reflexive (sym (length-tabulate (λ x → x))))
    (ℕP.≤-trans (cover-list (allFin q)) (ℕP.+-monoʳ-≤ _ roots≤d))
