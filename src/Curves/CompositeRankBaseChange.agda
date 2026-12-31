{-# OPTIONS --safe --without-K #-}
-- A squarefree nonconstant polynomial is primitive for every composite-rank exponent.
--
-- `CR.Primitive m g` says that g is not c·h^l for a prime l. Let g be squarefree and nonconstant,
-- and suppose g = c·h^l with l = 2 + k. Then h·h divides g, so h is a unit (`sqf`), hence h is
-- constant (`UC.unit-const`) and so is h^l. Then g is constant, a contradiction. The argument
-- does not use m.
--
-- Base change (`primitive-base-change`): if f over a field K has a Bézout certificate for f and
-- f′ and a nonzero coefficient of positive degree, then its image under a ring homomorphism
-- K → L is primitive.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s)
open import Data.Nat.Primality using (Prime; prime⇒nonTrivial)
open import Data.Product.Base using (∃; Σ; _,_)
open import Data.List.Base using (List)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans)
module Curves.CompositeRankBaseChange {n : ℕ}
  {_⊕_ _⊗_ : Fin (suc n) → Fin (suc n) → Fin (suc n)} {⊖_ : Fin (suc n) → Fin (suc n)} {𝟘 𝟙 : Fin (suc n)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
import Curves.CompositeRank {n} isField inverse nontrivial as CR
import Algebra.Polynomial.UnitConstant isField _≟_ inverse nontrivial as UC
import Polynomial.IntegerSolver polyRing as P
open P using (_:=_; _:+_; _:*_)
open import Curves.NormMatrix polyRing using (pw)

private
  FR : CommutativeRing _ _
  FR = record { isCommutativeRing = isField }

  eqP : ∀ {p q} → p ≡ q → p ≈ₚ q
  eqP refl = ≈-refl

  -- l > 1 gives l = suc (suc k).
  split-succ : ∀ l → 1 ℕ.< l → Σ ℕ (λ k → l ≡ suc (suc k))
  split-succ zero ()
  split-succ (suc zero) (s≤s ())
  split-succ (suc (suc k)) _ = k , refl

  -- If h is constant then so is every power of h.
  pw-constant : ∀ {a h} → h ≈ₚ const a → ∀ k → Σ (Fin (suc n)) (λ b → pw h k ≈ₚ const b)
  pw-constant _ zero = 𝟙 , ≈-refl
  pw-constant {a} {h} e (suc k) with pw-constant e k
  ... | (b , eb) = (b ⊗ a) , ≈-trans (*-cong e eb) (*-const (const a) b)

  -- g = c·h^(2+k) with h·h ∣ g.
  square-factor : ∀ {g h c} k → g ≈ₚ c · pw h (suc (suc k)) → g ≈ₚ (c · pw h k) *ₚ (h *ₚ h)
  square-factor {g} {h} {c} k e = ≈-trans e (≈-trans
    (·-cong refl (P.solve 2 (λ x y → y :* (y :* x) := x :* (y :* y)) ≈-refl (pw h k) h))
    (≈-sym (·-* c (pw h k) (h *ₚ h))))

-- Squarefree and nonconstant implies primitive.
squarefree-primitive : ∀ m (g : Poly) → (∀ {h} → h *ₚ h ∣ g → h ∣ const 𝟙) →
  (∃ λ j → coeff g (suc j) ≢ 𝟘) → CR.Primitive m g
squarefree-primitive m g sqf (j , nz) l pl _ c h e
  with split-succ l (ℕ.nonTrivial⇒n>1 l ⦃ prime⇒nonTrivial pl ⦄)
... | (k , refl) with sqf {h} (divides (c · pw h k) (square-factor k e))
... | divides u eu with UC.unit-const {h = h} {s = u} eu
... | (a , ha) with pw-constant ha (suc (suc k))
... | (b , hb) = nz (trans (at (≈-trans e (·-cong {a = c} {b = c} refl hb)) (suc j))
                 (trans (coeff-· c (const b) (suc j)) (CommutativeRing.zeroʳ FR c)))

-- Base change from a field K to L = Fin (suc n).
module BaseChange {K : Set} {_⊕ₖ_ _⊗ₖ_ : K → K → K} {⊖ₖ_ : K → K} {0ₖ 1ₖ : K}
  (isK : IsCommutativeRing _≡_ _⊕ₖ_ _⊗ₖ_ ⊖ₖ_ 0ₖ 1ₖ)
  (inverseK : ∀ x → x ≢ 0ₖ → Σ K (λ y → x ⊗ₖ y ≡ 1ₖ))
  (φ : K → Fin (suc n))
  (φ-⊕ : ∀ x y → φ (x ⊕ₖ y) ≡ φ x ⊕ φ y)
  (φ-⊗ : ∀ x y → φ (x ⊗ₖ y) ≡ φ x ⊗ φ y)
  (φ-1 : φ 1ₖ ≡ 𝟙) where

  import Algebra.Polynomial.SquarefreeBaseChange isK isField φ φ-⊕ φ-⊗ φ-1 as SB
  import Algebra.Polynomial.Congruence isK as CK
  import Algebra.Polynomial.Derivative isK as DK
  import Algebra.Polynomial.Base isK as PK

  -- f over K with a Bézout certificate for (f, f′) and a nonzero coefficient of positive degree
  -- has primitive image φf.
  primitive-base-change : ∀ m (f : List K) → CK.Coprime f (f DK.′) →
    (∃ λ j → PK.coeff f (suc j) ≢ 0ₖ) → CR.Primitive m (SB.mapP f)
  primitive-base-change m f C N =
    squarefree-primitive m (SB.mapP f) (λ {h} → SB.squarefree-map {f = f} C {h = h}) (SB.nonconstant-map inverseK nontrivial {f = f} N)
