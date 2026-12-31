{-# OPTIONS --safe --without-K #-}
-- The fields F_{q^(2 suc j)} of the point-estimate family, built from one base field F_q, q = suc Q.
--
-- Let F = F_q be a field on Fin (suc Q) with characteristic p = suc Q (hypothesis `charF`). For j ∈ ℕ put
--     k_j = suc (j + j),   ℓ_j = suc k_j = 2 suc j,   s_j = q^(suc j),   suc N_j = q^(ℓ_j) = s_j · s_j.
-- Then, for every j:
--   * `Tr.isField j`: a field structure on Fin (suc (N j)). It is `Ext (k j)`, the field F_q[X]/(f) with q^(ℓ_j)
--     elements of `LinearAlgebra.FiniteFieldMonicTower`, moved along a cast Fin (q^ℓ_j) ↔ Fin (suc N_j)
--     (`LinearAlgebra.FiniteFieldTransport`). Inverses and nontriviality come with it.
--   * `emb j`: the base embedding F → Fin (suc (N j)), a unital additive and multiplicative map.
--   * `char-j`: the transported field has characteristic p, i.e. p·1 = 0 (`Curves.RingCharacteristic`).
--   * `f j = map (emb j) f₀` and `f-below j : Below (f j) d` for a base polynomial f₀ with `Below f₀ d`
--     (`Algebra.Polynomial.BaseChange`).
-- The size equalities needed by `Curves.PointEstimateDeltaOne`: `sucN` (suc (N j) = q^ℓ_j), `suct`
-- (suc (t j) = s_j, with t_j = q^(suc j) − 1) and `square` (suc (N j) = suc (t j) · suc (t j)).
--
-- References: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., Theorem 1.86 (F_q[X]/(f) is a field with
-- q^n elements) and Theorem 3.25 (irreducible polynomials of every degree).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc; pred; _+_; _*_; _^_; _≤_)
open import Data.Fin.Base using (Fin; cast)
open import Data.Fin.Properties using (cast-involutive)
open import Data.List.Base using (List; map)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (∃)
open import Function.Bundles using (_↔_; mk↔ₛ′; Inverse)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Curves.RingCharacteristic using (rep; char-transfer)
import Curves.RingCharacteristic
import LinearAlgebra.FiniteFieldTransport

module Curves.ExtensionFieldFamily (Q : ℕ)
  {_⊕_ _⊗_ : Fin (suc Q) → Fin (suc Q) → Fin (suc Q)} {⊖_ : Fin (suc Q) → Fin (suc Q)} {𝟘 𝟙 : Fin (suc Q)}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (charF : rep _⊕_ 𝟘 (suc Q) 𝟙 ≡ 𝟘)
  where

import LinearAlgebra.FiniteFieldMonicTower isFieldF inverseF 1≢0F as FFMT

-- Casts of finite sets along an equality of sizes.
cast-iso : ∀ {m n} → m ≡ n → Fin m ↔ Fin n
cast-iso eq = mk↔ₛ′ (cast eq) (cast (sym eq))
  (λ x → cast-involutive eq (sym eq) x) (λ y → cast-involutive (sym eq) eq y)

-- suc (pred x) = x for x ≥ 1.
suc-pred : ∀ {x} → 1 ≤ x → suc (pred x) ≡ x
suc-pred {suc n} _ = refl
import Algebra.Polynomial.Base isFieldF as PB
import Algebra.Polynomial.DegreeBound isFieldF as DB
import Algebra.Polynomial.DegreeBound
import Algebra.Polynomial.BaseChange

------------------------------------------------------------------------
-- Indices and sizes.

k : ℕ → ℕ
k j = suc (j + j)

ℓ : ℕ → ℕ
ℓ j = suc (k j)

ℓ-eq : ∀ j → ℓ j ≡ suc j + suc j
ℓ-eq j = sym (cong suc (ℕP.+-suc j j))

Nj : ℕ → ℕ
Nj j = pred ((suc Q) ^ ℓ j)

tj : ℕ → ℕ
tj j = pred ((suc Q) ^ suc j)

sucN : ∀ j → suc (Nj j) ≡ (suc Q) ^ ℓ j
sucN j = suc-pred (ℕP.m^n>0 (suc Q) (ℓ j))

suct : ∀ j → suc (tj j) ≡ (suc Q) ^ suc j
suct j = suc-pred (ℕP.m^n>0 (suc Q) (suc j))

sq : ∀ j → (suc Q) ^ ℓ j ≡ (suc Q) ^ suc j * (suc Q) ^ suc j
sq j = trans (cong ((suc Q) ^_) (ℓ-eq j)) (ℕP.^-distribˡ-+-* (suc Q) (suc j) (suc j))

square : ∀ j → suc (Nj j) ≡ suc (tj j) * suc (tj j)
square j = trans (sucN j) (trans (sq j) (cong₂ _*_ (sym (suct j)) (sym (suct j))))

------------------------------------------------------------------------
-- The fields.

finite : ∀ j → Fin ((suc Q) ^ ℓ j) ↔ Fin (suc (Nj j))
finite j = cast-iso (sym (sucN j))

module E (j : ℕ) = FFMT.Ext (k j)

module Tr (j : ℕ) = LinearAlgebra.FiniteFieldTransport (E.isField j) (E.inverse j) (E.nontrivial j) (finite j)

-- The base embedding into the j-th field, and its laws.
emb : ∀ j → Fin (suc Q) → Fin (suc (Nj j))
emb j a = Inverse.to (finite j) (E.embed j a)

emb-add : ∀ j a b → emb j (a ⊕ b) ≡ Tr._⊕_ j (emb j a) (emb j b)
emb-add j a b = trans (cong (Inverse.to (finite j)) (E.embed-add j a b))
  (Tr.encode-+ j (E.embed j a) (E.embed j b))

emb-mul : ∀ j a b → emb j (a ⊗ b) ≡ Tr._⊗_ j (emb j a) (emb j b)
emb-mul j a b = trans (cong (Inverse.to (finite j)) (E.embed-mul j a b))
  (Tr.encode-* j (E.embed j a) (E.embed j b))

emb-zero : ∀ j → emb j 𝟘 ≡ Tr.𝟘 j
emb-zero j = cong (Inverse.to (finite j)) (E.embed-zero j)

emb-one : ∀ j → emb j 𝟙 ≡ Tr.𝟙 j
emb-one j = cong (Inverse.to (finite j)) (E.embed-one j)

-- The characteristic of the j-th field is the prime suc Q: rep form, and the form of
-- `Curves.PointEstimateDeltaOne` (`(suc Q) ×ᶠ 𝟙 ≡ 𝟘`, with × from `Algebra.Properties.Semiring.Mult`).
char-j : ∀ j → rep (Tr._⊕_ j) (Tr.𝟘 j) (suc Q) (Tr.𝟙 j) ≡ Tr.𝟘 j
char-j j = char-transfer {_+A_ = _⊕_} {0A = 𝟘} {1A = 𝟙} {_+B_ = Tr._⊕_ j} {0B = Tr.𝟘 j} {1B = Tr.𝟙 j}
  (emb j) (emb-add j) (emb-zero j) (emb-one j) (suc Q) charF

-- The multiple (suc Q) × 𝟙 in the sense of `Algebra.Properties.Semiring.Mult` for the j-th field is the n-fold sum
-- (`MR.mult-rep`); combined with `char-j` this is the hypothesis `char` of `Curves.PointEstimateDeltaOne`.
module MR (j : ℕ) = Curves.RingCharacteristic.MultRep (Tr.isField j)

------------------------------------------------------------------------
-- The base polynomial in the j-th field.

module DBj (j : ℕ) = Algebra.Polynomial.DegreeBound (Tr.isField j)

module Polynomial {d : ℕ} (f₀ : PB.Poly) (f₀-below : DB.Below f₀ d) where

  f : ∀ j → List (Fin (suc (Nj j)))
  f j = map (emb j) f₀

  f-below : ∀ j → DBj.Below j (f j) d
  f-below j = Algebra.Polynomial.BaseChange.below-map isFieldF (Tr.isField j) (emb j) (emb-zero j) f₀-below
