{-# OPTIONS --safe --without-K #-}
-- Graded closure of determinants.
--
-- Setting. R is a commutative ring and B n x a family of predicates on R ("x has weight at least n" in the sense
-- of a grading by ideals: X-degree bounds, or divisibility by the n-th power of an element) such that
--   B n 0,   B n x → B n y → B n (x + y),   B n x → B n (−x),   B a x → B b y → B (a + b) (x·y),   B 0 1,
-- and B n is invariant under ≈.
--
-- Result. If the entry A_{ij} has weight ω i j (so B (ω i j) A_ij) then the term ε(σ)·∏ᵢ A_{iσᵢ} of the
-- determinant has weight Σᵢ ω i σᵢ (`term-graded`), and det A has weight n·t when all entries have weight t
-- (`det-graded`). The sum over words has the weight of its terms (`box-graded`).
-- Also `box-not`: if F τ has weight < n and all other F σ have weight ≥ n, then Σ_σ F σ does not (one term of the
-- determinant is separated from the others).
--
-- Uses: `Curves.XqBelow` (degree bounds of a determinant of polynomials), `Curves.ValuationDeterminant`.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (Level; _⊔_) renaming (suc to lsuc)
module Curves.GradedDeterminant {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Fin.Properties using (_≟_; <-cmp; suc-injective)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Relation.Nullary using (yes; no; ¬_)
import Relation.Binary.PropositionalEquality as P
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum)
open import Matrix.Determinant.Base R using (Row; box; term; weighted; det; D)
open import Matrix.Determinant.Sign R using (ε; sgn; Pr)
open import Matrix.Base semiring using (Matrix)
open import Relation.Binary.Reasoning.Setoid setoid

record Grading (ℓB : Level) : Set (c ⊔ ℓ ⊔ lsuc ℓB) where
  field
    B : ℕ → Carrier → Set ℓB
    B-cong : ∀ {n x y} → x ≈ y → B n x → B n y
    B-zero : ∀ {n} → B n 0#
    B-+ : ∀ {n x y} → B n x → B n y → B n (x + y)
    B-neg : ∀ {n x} → B n x → B n (- x)
    B-* : ∀ {a b x y} → B a x → B b y → B (a ℕ.+ b) (x * y)
    B-one : B 0 1#

module _ {ℓB} (G : Grading ℓB) where
  open Grading G

  sum-graded : ∀ {n} {N} (g : Fin N → Carrier) → (∀ i → B n (g i)) → B n (sum g)
  sum-graded {N = zero} g h = B-zero
  sum-graded {N = suc N} g h = B-+ (h Fin.zero) (sum-graded (λ i → g (Fin.suc i)) (λ i → h (Fin.suc i)))

  box-graded : ∀ {n m d} (F : Vec (Fin m) d → Carrier) → (∀ σ → B n (F σ)) → B n (box F)
  box-graded {d = zero} F h = h []
  box-graded {d = suc d} F h = sum-graded _ (λ a → box-graded (λ v → F (a ∷ v)) (λ v → h (a ∷ v)))

  -- The weight of the word σ when the letter a in row i has weight ω i a.
  weightSum : ∀ {m d} → (Fin d → Fin m → ℕ) → Vec (Fin m) d → ℕ
  weightSum {d = zero} ω [] = 0
  weightSum {d = suc d} ω (a ∷ σ) = ω Fin.zero a ℕ.+ weightSum (λ i → ω (Fin.suc i)) σ

  term-graded : ∀ {m d} (ω : Fin d → Fin m → ℕ) (rs : Vec (Row m) d) (σ : Vec (Fin m) d) →
    (∀ i → B (ω i (lookup σ i)) (lookup rs i (lookup σ i))) → B (weightSum ω σ) (term rs σ)
  term-graded ω [] [] h = B-one
  term-graded ω (r ∷ rs) (a ∷ σ) h = B-* (h Fin.zero) (term-graded (λ i → ω (Fin.suc i)) rs σ (λ i → h (Fin.suc i)))

  private
    ∑-const : ∀ {m} d t σ → weightSum {m} {d} (λ _ _ → t) σ P.≡ d ℕ.* t
    ∑-const zero t [] = P.refl
    ∑-const (suc d) t (a ∷ σ) = P.cong (t ℕ.+_) (∑-const d t σ)

    sgn-graded : ∀ {m} (a b : Fin m) → B 0 (sgn a b)
    sgn-graded a b with <-cmp a b
    ... | tri< _ _ _ = B-one
    ... | tri≈ _ _ _ = B-zero
    ... | tri> _ _ _ = B-neg B-one

    Pr-graded : ∀ {m d} (a : Fin m) (v : Vec (Fin m) d) → B 0 (Pr a v)
    Pr-graded a [] = B-one
    Pr-graded a (b ∷ v) = B-* (sgn-graded a b) (Pr-graded a v)

  ε-graded : ∀ {m d} (v : Vec (Fin m) d) → B 0 (ε v)
  ε-graded [] = B-one
  ε-graded (a ∷ v) = B-* (Pr-graded a v) (ε-graded v)

  -- Every entry of weight t gives a term of weight d·t.
  term-uniform : ∀ {m d} t (rs : Vec (Row m) d) σ → (∀ i a → B t (lookup rs i a)) → B (d ℕ.* t) (term rs σ)
  term-uniform {m} {d} t rs σ h = P.subst (λ w → B w (term rs σ)) (∑-const d t σ)
    (term-graded (λ _ _ → t) rs σ (λ i → h i (lookup σ i)))

  -- Weight of the determinant: every entry of weight t gives weight n·t.
  det-graded : ∀ {n} t (A : Matrix n n) → (∀ i j → B t (A i j)) → B (n ℕ.* t) (det A)
  det-graded {n} t A h = box-graded {d = n} _ (λ σ → B-* (ε-graded σ)
    (term-uniform t (tabulate A) σ (λ i a → P.subst (λ r → B t (r a)) (P.sym (lookup∘tabulate A i)) (h i a))))

  -- If the sum is in B n and all summands but one are, so is the remaining one.
  B-remove : ∀ {n x y} → B n (x + y) → B n y → B n x
  B-remove {n} {x} {y} h k = B-cong (solve 2 (λ a b → (a :+ b) :+ :- b := a) refl x y) (B-+ h (B-neg k))
    where open import Ring.IntegerSolver R using (solve; _:=_; _:+_; :-_)

  sum-not : ∀ {n N} (g : Fin N → Carrier) (b : Fin N) → (∀ a → a P.≢ b → B n (g a)) → ¬ B n (g b) → ¬ B n (sum g)
  sum-not {N = suc N} g Fin.zero rest nb s = nb (B-remove s (sum-graded _ (λ a → rest (Fin.suc a) (λ ()))))
  sum-not {N = suc N} g (Fin.suc b) rest nb s =
    sum-not (λ a → g (Fin.suc a)) b (λ a ne → rest (Fin.suc a) (λ eq → ne (suc-injective eq))) nb
      (B-remove′ s (rest Fin.zero (λ ())))
    where
    B-remove′ : ∀ {n x y} → B n (x + y) → B n x → B n y
    B-remove′ {n} {x} {y} h k = B-cong (solve 2 (λ a b → :- a :+ (a :+ b) := b) refl x y) (B-+ (B-neg k) h)
      where open import Ring.IntegerSolver R using (solve; _:=_; _:+_; :-_)

  -- Σ_σ F σ is not in B n when F τ is not and every other F σ is.
  box-not : ∀ {n m d} (F : Vec (Fin m) d → Carrier) (τ : Vec (Fin m) d) → (∀ σ → σ P.≢ τ → B n (F σ)) → ¬ B n (F τ) → ¬ B n (box F)
  box-not {d = zero} F [] rest nt = nt
  box-not {d = suc d} F (b ∷ τ) rest nt = sum-not _ b
    (λ a ne → box-graded _ (λ v → rest (a ∷ v) (λ eq → ne (P.cong Vec.head eq))))
    (box-not (λ v → F (b ∷ v)) τ (λ v ne → rest (b ∷ v) (λ eq → ne (P.cong Vec.tail eq))) nt)
    where import Data.Vec.Base as Vec
