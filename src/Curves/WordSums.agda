{-# OPTIONS --safe --without-K #-}
-- Two facts about words τ : Vec (Fin n) n used to isolate one term of a determinant.
--
--   * `sum-or-zero` (Lemma W): either the sign ε τ of the word vanishes, or the letters of τ add up to
--     0 + 1 + … + (n−1). Reason: sorting preserves the sum of the letters, and a sorted word is either the identity
--     word or repeats a letter, in which case ε vanishes (`Matrix.Determinant.Sign.sort-classify`).
--   * `ε-unit`: if the letters of τ are pairwise distinct then ε τ is 1 or −1.
open import Algebra.Bundles using (CommutativeRing)
module Curves.WordSums {c ℓ} (C : CommutativeRing c ℓ) where

open CommutativeRing C hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; toℕ)
open import Data.Fin.Properties using (<-cmp; _≤?_; <-irrefl)
open import Data.Vec.Base using (Vec; []; _∷_; allFin)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>; Tri)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver C using (solve; _:=_; _:*_; :-_)
open import Matrix.Determinant.Sign C

tsum : ∀ {m d} → Vec (Fin m) d → ℕ
tsum [] = 0
tsum (a ∷ v) = toℕ a ℕ.+ tsum v

tsum-insert : ∀ {m d} (a : Fin m) (v : Vec (Fin m) d) → tsum (insert a v) P.≡ toℕ a ℕ.+ tsum v
tsum-insert a [] = P.refl
tsum-insert a (b ∷ v) with a ≤? b
... | yes _ = P.refl
... | no _ = P.trans (P.cong (toℕ b ℕ.+_) (tsum-insert a v))
  (P.trans (P.sym (NP.+-assoc (toℕ b) (toℕ a) (tsum v))) (P.trans (P.cong (ℕ._+ tsum v) (NP.+-comm (toℕ b) (toℕ a))) (NP.+-assoc (toℕ a) (toℕ b) (tsum v))))

tsum-sort : ∀ {m d} (v : Vec (Fin m) d) → tsum (sort v) P.≡ tsum v
tsum-sort [] = P.refl
tsum-sort (a ∷ v) = P.trans (tsum-insert a (sort v)) (P.cong (toℕ a ℕ.+_) (tsum-sort v))

sum-or-zero : ∀ {n} (τ : Vec (Fin n) n) → ε τ ≈ 0# ⊎ tsum τ P.≡ tsum (allFin n)
sum-or-zero τ with sort-classify τ
... | inj₁ inc = inj₂ (P.trans (P.sym (tsum-sort τ)) (P.cong tsum (increasing-identity (sort τ) inc)))
... | inj₂ adj = inj₁ (ε-repeated τ adj)

------------------------------------------------------------------------
-- Signs of words with distinct letters.

Unit : Carrier → Set ℓ
Unit x = x ≈ 1# ⊎ x ≈ - 1#

Unit-* : ∀ {x y} → Unit x → Unit y → Unit (x * y)
Unit-* (inj₁ a) (inj₁ b) = inj₁ (trans (*-cong a b) (*-identityˡ 1#))
Unit-* (inj₁ a) (inj₂ b) = inj₂ (trans (*-cong a b) (*-identityˡ _))
Unit-* (inj₂ a) (inj₁ b) = inj₂ (trans (*-cong a b) (*-identityʳ _))
Unit-* (inj₂ a) (inj₂ b) = inj₁ (trans (*-cong a b) (trans (solve 1 (λ o → (:- o) :* (:- o) := o :* o) refl 1#) (*-identityˡ 1#)))

sgn-unit : ∀ {m} {a b : Fin m} → a P.≢ b → Unit (sgn a b)
sgn-unit {a = a} {b} ne = go (<-cmp a b)
  where
  go : Tri (a Fin.< b) (a P.≡ b) (b Fin.< a) → Unit (sgn a b)
  go (tri< lt _ _) = inj₁ (sgn-< lt)
  go (tri≈ _ eq _) = ⊥-elim (ne eq)
  go (tri> _ _ gt) = inj₂ (sgn-> gt)

Fresh : ∀ {m d} → Fin m → Vec (Fin m) d → Set
Fresh a [] = ⊤
Fresh a (b ∷ v) = (a P.≢ b) × Fresh a v

Distinct : ∀ {m d} → Vec (Fin m) d → Set
Distinct [] = ⊤
Distinct (a ∷ v) = Fresh a v × Distinct v

Pr-unit : ∀ {m d} (a : Fin m) (v : Vec (Fin m) d) → Fresh a v → Unit (Pr a v)
Pr-unit a [] _ = inj₁ refl
Pr-unit a (b ∷ v) (ne , fr) = Unit-* (sgn-unit ne) (Pr-unit a v fr)

ε-unit : ∀ {m d} (v : Vec (Fin m) d) → Distinct v → Unit (ε v)
ε-unit [] _ = inj₁ refl
ε-unit (a ∷ v) (fr , ds) = Unit-* (Pr-unit a v fr) (ε-unit v ds)
