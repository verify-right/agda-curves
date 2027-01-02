{-# OPTIONS --safe --without-K #-}
-- Explicit sufficient conditions for the Stepanov parameters of `Curves.StepanovParameters`, and the
-- resulting point-count bounds for all q.
--
-- Setting: F = Fin q, q = mE + 1, m ≥ 1, f of degree d with independence `SA.Indep f d`.
--
-- `good-exists`: if 1 ≤ m, m ≤ E and 4md + 12 ≤ q, then some M satisfies `P.Good m E d M`.
--   The witness is the radius of `PE.shrink` applied to M = E, so M ≤ E and q ≤ 4M² and M² ≤ q.
--   The condition 2M + 2md + 2 ≤ q follows from M² ≤ q and q ≥ 2(2md + 2) + 8 (`radius-small`).
-- `error-large`: under the same conditions, `SE.Error m d (affine f)`.
-- `error-all-q`: `SE.Error m d (affine f)` for every q (no size condition; `SE.bound-indep`).
-- `sharp`: under the same conditions, there is M with `P.Good m E d M` and the bound with constant
--   6(md + 1) (`PB.bound-indep`), which is at most `Curves.StepanovScaleMany.constant m d`.
--
-- Source: W. M. Schmidt, Equations over Finite Fields: An Elementary Approach, LNM 536, Ch. I §3 and Ch. II.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_; z≤n; s≤s)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; sym; trans; cong)
open import Relation.Nullary using (yes; no)
module Curves.StepanovParametersLarge {m E : ℕ}
  {_⊕_ _⊗_ : Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E))}
  {⊖_ : Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E))} {𝟘 𝟙 : Fin (suc (m Data.Nat.Base.* E))}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)

import Curves.StepanovAuxiliaryMany {m} {E} isField inverse nontrivial as SA
import Curves.PolynomialDegree Ring SA.dom as D1
import Curves.StepanovErrorMany {m} {E} isField inverse nontrivial as SE
import Curves.StepanovParameters as P
import Curves.StepanovParametersBound {m} {E} isField inverse nontrivial as PB
import Curves.StepanovParametersError {m} {E} isField inverse nontrivial as PE

------------------------------------------------------------------------
-- Arithmetic

-- (suc B)² = B² + (2B + 1)
succ-sq : ∀ B → suc B * suc B ≡ B * B + (2 * B + 1)
succ-sq = solve-∀

-- With B = a + 8 + c: B² = 4(a + B) + P, where P ≥ 0.
big-sq : ∀ a c → (a + 8 + c) * (a + 8 + c)
  ≡ 4 * (a + (a + 8 + c)) + (a * a + c * c + 2 * a * c + 8 * a + 12 * c + 32)
big-sq = solve-∀

dbl-sq : ∀ r → (2 * r) * (2 * r) ≡ 4 * (r * r)
dbl-sq = solve-∀

-- Used to identify `a + (a + 8 + c)` with `2a + 8 + c` and `(a + 8 + c) + a`.
lin : ∀ a c → a + (a + 8 + c) ≡ (2 * a + 8) + c
lin = solve-∀

lin′ : ∀ a c → (a + 8 + c) + a ≡ (2 * a + 8) + c
lin′ = solve-∀

-- x + suc y ≤ x is impossible.
¬suc+≤ : ∀ x y → x + suc y ≤ x → ⊥
¬suc+≤ zero _ ()
¬suc+≤ (suc x) y (s≤s h) = ¬suc+≤ x y h

-- If B < 2r and r² ≤ a + B with B = a + 8 + c, then B² < 4r² ≤ 4(a + B) ≤ B², which is impossible.
-- The hypothesis `a + 8 + c < 2 * r` is `suc B ≤ 2 * r`.
contra : ∀ a c r → r * r ≤ a + (a + 8 + c) → a + 8 + c < 2 * r → ⊥
contra a c r h lt = ¬suc+≤ (B * B) (2 * B) (NP.≤-trans (NP.≤-reflexive (cong (B * B +_) (NP.+-comm 1 (2 * B)))) step₃)
  where
  B = a + 8 + c
  step₁ : suc B * suc B ≤ (2 * r) * (2 * r)
  step₁ = NP.*-mono-≤ lt lt
  step₂ : suc B * suc B ≤ 4 * (a + B)
  step₂ = NP.≤-trans step₁ (NP.≤-trans (NP.≤-reflexive (dbl-sq r)) (NP.*-monoʳ-≤ 4 h))
  step₃ : B * B + (2 * B + 1) ≤ B * B
  step₃ = NP.≤-trans (NP.≤-reflexive (sym (succ-sq B)))
    (NP.≤-trans step₂ (NP.≤-trans (NP.m≤m+n (4 * (a + B)) _) (NP.≤-reflexive (sym (big-sq a c)))))

-- 2r ≤ a + 8 + c whenever r² ≤ a + (a + 8 + c).
step : ∀ a c r → r * r ≤ a + (a + 8 + c) → 2 * r ≤ a + 8 + c
step a c r h with (2 * r) NP.≤? (a + 8 + c)
... | yes le = le
... | no nle = ⊥-elim (contra a c r h (NP.≰⇒> nle))

-- If 2a + 8 ≤ q and r² ≤ q, then 2r + a ≤ q.
radius-small : ∀ a q r → 2 * a + 8 ≤ q → r * r ≤ q → 2 * r + a ≤ q
radius-small a q r floor h =
  NP.≤-trans (NP.+-monoˡ-≤ a (step a c r h′)) (NP.≤-reflexive (trans (lin′ a c) eq))
  where
  c = q ∸ (2 * a + 8)
  eq : (2 * a + 8) + c ≡ q
  eq = NP.m+[n∸m]≡n floor
  h′ : r * r ≤ a + (a + 8 + c)
  h′ = NP.≤-trans h (NP.≤-reflexive (sym (trans (lin a c) eq)))

-- x + 1 ≤ 4x... more precisely suc x ≤ 4x for 1 ≤ x.
four : ∀ x → 4 * x ≡ (x + x) + (x + x)
four = solve-∀

suc≤4x : ∀ x → 1 ≤ x → suc x ≤ 4 * x
suc≤4x x h = NP.≤-trans (NP.≤-trans (NP.≤-reflexive (NP.+-comm 1 x)) (NP.+-monoʳ-≤ x h))
  (NP.≤-trans (NP.m≤m+n (x + x) (x + x)) (NP.≤-reflexive (sym (four x))))

-- Fixed sizes: 2(2x+2)+8 = 4x+12 and 2r + (2x+2) rearranged.
floor-eq : ∀ x → 2 * (2 * x + 2) + 8 ≡ 4 * x + 12
floor-eq = solve-∀

------------------------------------------------------------------------
-- Existence of Stepanov parameters

-- m ≤ E gives mE + 1 ≤ 4E².
witness-le : 1 ≤ m → m ≤ E → suc (m * E) ≤ 4 * (E * E)
witness-le hm mE = NP.≤-trans (s≤s (NP.*-monoˡ-≤ E mE)) (suc≤4x (E * E) one-le)
  where
  1≤E : 1 ≤ E
  1≤E = NP.≤-trans hm mE
  one-le : 1 ≤ E * E
  one-le = NP.*-mono-≤ 1≤E 1≤E

-- suc (suc (2md + 2r)) = 2r + (2md + 2) up to commutativity.
reorder : ∀ x r → suc (suc (2 * x + 2 * r)) ≡ 2 * r + (2 * x + 2)
reorder = solve-∀

-- The index condition of `P.Good` from r² ≤ q and 4md + 12 ≤ q.
big-of : ∀ d r → 4 * (m * d) + 12 ≤ suc (m * E) → r * r ≤ suc (m * E)
  → suc (suc (2 * (m * d) + 2 * r)) ≤ suc (m * E)
big-of d r big12 r²≤q = NP.≤-trans (NP.≤-reflexive (reorder (m * d) r))
  (radius-small (2 * (m * d) + 2) (suc (m * E)) r (NP.≤-trans (NP.≤-reflexive (floor-eq (m * d))) big12) r²≤q)

-- Sufficient condition: 1 ≤ m, m ≤ E and 4md + 12 ≤ mE + 1.
good-exists : ∀ d → 1 ≤ m → m ≤ E → 4 * (m * d) + 12 ≤ suc (m * E) → ∃ λ M → P.Good m E d M
good-exists d hm mE big12 with PE.shrink (m * E) E (witness-le hm mE)
... | r , 1≤r , r≤E , q≤4r² , r²≤q =
  r , record
    { 1≤m = hm ; 1≤M = 1≤r ; M≤E = r≤E ; q≤4M² = q≤4r² ; big = big-of d r big12 r²≤q }

------------------------------------------------------------------------
-- Error bounds

-- Pattern matching is done on a variable in helpers, not by `with` on the computed `good-exists`.
error-of-exists : ∀ f {d} → D1.Degree f d → SA.Indep f d → (∃ λ M → P.Good m E d M) → SE.Error m d (SE.affine f)
error-of-exists f Df ind (M , g) = PE.error-of-good f Df ind g

-- Under the size condition, the affine count satisfies `SE.Error`.
error-large : ∀ f {d} → D1.Degree f d → SA.Indep f d → 1 ≤ m → m ≤ E → 4 * (m * d) + 12 ≤ suc (m * E)
  → SE.Error m d (SE.affine f)
error-large f {d} Df ind hm mE big12 = error-of-exists f Df ind (good-exists d hm mE big12)

-- For every q (small q included), `SE.Error` holds under independence alone.
error-all-q : ∀ f {d} → D1.Degree f d → SA.Indep f d → 1 ≤ m → SE.Error m d (SE.affine f)
error-all-q f Df ind hm = SE.bound-indep f Df ind hm

sharp-of-exists : ∀ f {d} → D1.Degree f d → SA.Indep f d → (∃ λ M → P.Good m E d M) →
  ∃ λ M → P.Good m E d M ×
      (SE.affine f ≤ suc (m * E) + m * (6 * (m * d + 1) * M + d)
       × suc (m * E) ≤ SE.affine f + m * (6 * (m * d + 1) * M + d))
sharp-of-exists f Df ind (M , g) = M , g , PB.bound-indep f Df ind g

-- Under the size condition, the sharper constant 6(md + 1) holds for some admissible M.
sharp : ∀ f {d} → D1.Degree f d → SA.Indep f d → 1 ≤ m → m ≤ E → 4 * (m * d) + 12 ≤ suc (m * E)
  → ∃ λ M → P.Good m E d M ×
      (SE.affine f ≤ suc (m * E) + m * (6 * (m * d + 1) * M + d)
       × suc (m * E) ≤ SE.affine f + m * (6 * (m * d + 1) * M + d))
sharp f {d} Df ind hm mE big12 = sharp-of-exists f Df ind (good-exists d hm mE big12)
