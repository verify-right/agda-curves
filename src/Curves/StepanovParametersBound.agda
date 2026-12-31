{-# OPTIONS --safe --without-K #-}
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
-- End-to-end point count for y^m = f(x) over F = Fin q, q = mE + 1, with the Stepanov parameters of
-- `Curves.StepanovParameters`. For f of degree d with independence `SA.Indep` (for instance gcd(m, d) = 1,
-- or the composite primitive hypothesis of `Curves.StepanovErrorComposite`) and any multiplicity M with
-- `P.Good m E d M` (1 ≤ m, 1 ≤ M ≤ E, q ≤ 4M², 2md + 2M + 2 ≤ q), the affine count
--     n = m · N 1 + #roots f        (`Curves.StepanovErrorMany.affine`)
-- satisfies  |n − q| ≤ m (h + d)  with h = 6 (md + 1) M, i.e.  q ≤ n + m(h + d) and n ≤ q + m(h + d).
--
-- This is `Curves.StepanovErrorMany.bound-indep` with the radius r replaced by M: the per-class bound
-- m N c ≤ q + h comes from `Curves.StepanovParameters.estimate` applied to `Curves.StepanovBoundMany.stepanov`,
-- and the covering and root-count steps are those of `Curves.StepanovErrorMany` (`combine`).
--
-- Source: W. M. Schmidt, Equations over Finite Fields: An Elementary Approach, LNM 536, Ch. I §3 and Ch. II.
module Curves.StepanovParametersBound {m E : ℕ}
  {_⊕_ _⊗_ : Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E))}
  {⊖_ : Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E))} {𝟘 𝟙 : Fin (suc (m Data.Nat.Base.* E))}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
open import Data.Nat.Base using (_*_; _≤_; _∸_; z≤n; s≤s; zero)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (sym; cong; trans; refl)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Ring) using (_^_)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Properties using (_≟_)
import Data.List.Membership.Propositional.Properties as ∈P
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Base using (List; []; _∷_; length; allFin; filter)
open import Data.List.Properties using (length-tabulate; length-filter)

import Curves.StepanovAuxiliaryMany {m} {E} isField inverse nontrivial as SA
import Curves.PolynomialDegree Ring SA.dom as D1
import Curves.StepanovBoundMany {m} {E} isField inverse nontrivial as SB
import Curves.StepanovCoverMany {m} {E} isField inverse nontrivial as SC
import Curves.RootsOfUnity isField inverse nontrivial as RU
import Curves.StepanovErrorMany {m} {E} isField inverse nontrivial as SE
import Curves.StepanovErrorComposite {m} {E} isField inverse nontrivial as SCP
import Curves.CompositeRank {m * E} isField inverse nontrivial as CR
import Curves.StepanovParameters as P
import Curves.StepanovScaleMany as Scale

private
  q = SB.q
  module F = CommutativeRing Ring

  sumG : (Fin q → ℕ) → List (Fin q) → ℕ
  sumG g [] = 0
  sumG g (c ∷ cs) = g c + sumG g cs

  sumG-total : ∀ {g B} cs → (∀ c → m * g c ≤ B) → m * sumG g cs ≤ length cs * B
  sumG-total [] h = NP.≤-reflexive (NP.*-zeroʳ m)
  sumG-total {g} {B} (c ∷ cs) h = NP.≤-trans (NP.≤-reflexive (NP.*-distribˡ-+ m (g c) (sumG g cs)))
    (NP.+-mono-≤ (h c) (sumG-total cs h))

  -- m Σ_{cs} g + B ≤ m g(c₁) + |cs| B for c₁ ∈ cs (the class c₁ = 1 is the only one kept exact).
  sumG-member : ∀ {g B c₁ cs} → (∀ c → m * g c ≤ B) → c₁ ∈ cs →
    m * sumG g cs + B ≤ m * g c₁ + length cs * B
  sumG-member {g} {B} {c₁} {c ∷ cs} h (here refl) = NP.≤-trans
    (NP.≤-trans (NP.+-mono-≤ (NP.≤-reflexive (NP.*-distribˡ-+ m (g c₁) (sumG g cs))) (NP.≤-reflexive refl)) (NP.≤-reflexive (assocA m (g c₁) (sumG g cs) B)))
    (NP.≤-trans (NP.+-monoʳ-≤ (m * g c₁) (NP.+-mono-≤ (sumG-total cs h) (NP.≤-reflexive refl))) (NP.≤-reflexive (assocB m (g c₁) (length cs) B)))
    where
    assocA : ∀ m a s B → m * a + m * s + B ≡ m * a + (m * s + B)
    assocA = solve-∀
    assocB : ∀ m a l B → m * a + (l * B + B) ≡ m * a + (suc l) * B
    assocB = solve-∀
  sumG-member {g} {B} {c₁} {c ∷ cs} h (there mem) = NP.≤-trans
    (NP.≤-reflexive (assocC m (g c) (sumG g cs) B))
    (NP.≤-trans (NP.+-mono-≤ (h c) (sumG-member h mem)) (NP.≤-reflexive (assocD B m (g c₁) (length cs))))
    where
    assocC : ∀ m a s B → m * (a + s) + B ≡ m * a + (m * s + B)
    assocC = solve-∀
    assocD : ∀ B m a l → B + (m * a + l * B) ≡ m * a + (suc l) * B
    assocD = solve-∀

  one-pow : ∀ n → 𝟙 ^ n ≡ 𝟙
  one-pow zero = refl
  one-pow (suc n) = trans (cong (𝟙 ⊗_) (one-pow n)) (F.*-identityˡ 𝟙)

  sumF≡sumG : ∀ f cs xs → SC.sumF f cs xs ≡ sumG (λ c → length (filter (SB.counted? f c) xs)) cs
  sumF≡sumG f [] xs = refl
  sumF≡sumG f (c ∷ cs) xs = cong (length (filter (SB.counted? f c) xs) +_) (sumF≡sumG f cs xs)

-- The per-class bound m N c ≤ q + 6 (md + 1) M for every c ∈ F, from the Stepanov inequality and the
-- arithmetic of `Curves.StepanovParameters`.
per-class : ∀ {f d M} → (Df : D1.Degree f d) → SA.Indep f d → (g : P.Good m E d M) → ∀ c →
  m * SB.N f c ≤ q + 6 * (m * d + 1) * M
per-class {f} Df ind g c with P.hypotheses g
... | _ , _ , M≤E , dim , sep =
  P.estimate g (SB.N f c) (SB.stepanov f Df ind (P.Good.1≤m g) c M≤E dim sep)

-- Point count with the Stepanov parameters, under independence of f.
bound-indep : ∀ f {d M} → D1.Degree f d → SA.Indep f d → (g : P.Good m E d M) →
  SE.affine f ≤ q + m * (6 * (m * d + 1) * M + d) × q ≤ SE.affine f + m * (6 * (m * d + 1) * M + d)
bound-indep f {d} {M} Df ind g = combined
  where
  h = 6 * (m * d + 1) * M
  count : ∀ c → m * SB.N f c ≤ q + h
  count = per-class Df ind g

  unit-mem : 𝟙 ∈ RU.μ m
  unit-mem = ∈P.∈-filter⁺ (λ c → c ^ m ≟ 𝟙) (∈P.∈-allFin 𝟙) (one-pow m)

  sums : m * SC.sumF f (RU.μ m) (allFin q) + (q + h) ≤ m * SB.N f 𝟙 + m * (q + h)
  sums = NP.≤-trans (NP.≤-trans (NP.+-mono-≤ (NP.≤-reflexive (cong (m *_) (sumF≡sumG f (RU.μ m) (allFin q)))) (NP.≤-reflexive refl))
    (sumG-member {c₁ = 𝟙} count unit-mem))
    (NP.+-monoʳ-≤ (m * SB.N f 𝟙) (NP.*-monoˡ-≤ (q + h) (RU.μ-bound m (P.Good.1≤m g))))

  combined : SE.affine f ≤ q + m * (h + d) × q ≤ SE.affine f + m * (h + d)
  combined = Scale.combine m q d h (SB.N f 𝟙) (SC.sumF f (RU.μ m) (allFin q)) (length (SC.rootsOf f))
    (P.Good.1≤m g) (SC.cover f Df) (SC.roots≤d f Df) (count 𝟙) sums

-- The same bound for the composite hypothesis of `Curves.StepanovErrorComposite`: a primitive f over the
-- prime divisors of m (`CR.Primitive`) gives independence (`SCP.independence`).
bound-composite : ∀ f {d M} → D1.Degree f d → CR.Primitive m f → (g : P.Good m E d M) →
  SE.affine f ≤ q + m * (6 * (m * d + 1) * M + d) × q ≤ SE.affine f + m * (6 * (m * d + 1) * M + d)
bound-composite f {d} {M} Df prim g = bound-indep f Df (SCP.independence f Df prim (P.Good.1≤m g)) g
