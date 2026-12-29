{-# OPTIONS --safe --without-K #-}
-- At each divisor m of the final degree, work in power coordinates
-- 1,Z,...,Z^(m-1) for Z^m=f/g. The matrix W clears the scalar g.
-- For each nonzero polynomial vector U, adj(W)/det(W) inverts W.
-- Thus g times its first column represents the inverse of U over K(Y).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Curves.BinomialInverse {n : ℕ}
  {_⊕_ _⊗_ : Fin (suc n) → Fin (suc n) → Fin (suc n)} {⊖_ : Fin (suc n) → Fin (suc n)} {𝟘 𝟙 : Fin (suc n)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_; _·_)
open import Data.Product.Base using (_×_; _,_)
open import Data.List.Base using ([])
open import Relation.Nullary using (¬_)
import Data.Nat.Divisibility as D
import Polynomial.ListRing Ring as X
import Curves.OddPlace {n} isField inverse nontrivial as OP
import Curves.PolynomialDegree Ring OP.dom as PD
import Curves.CompositeRank {n} isField inverse nontrivial as CR
import Curves.MonicNonSquare Ring OP.dom as MS
import Curves.NormMatrix polyRing as NM
private module C = CommutativeRing polyRing
open import Matrix.Base C.semiring using (Matrix; _·_; _≋_; I)
open import Matrix.GramProjector polyRing using (adjugate-identity; left-adjugate; _⋆_)
open import Matrix.Determinant polyRing using (det)
open import Matrix.Adjugate polyRing using (adj)

stage-inverse : ∀ {m d} (f : Poly) → PD.Degree f d → CR.Primitive m f →
  ∀ k → suc k D.∣ m → ∀ g → g ≢ 𝟘 → ∀ U i → i < suc k → ¬ U i ≈ₚ [] →
  let W = NM.M {suc k} U (X.const g) f in
  ∃ λ b → (¬ b ≈ₚ []) × ∃ λ (V : Matrix (suc k) (suc k)) →
    (W · V ≋ (b ⋆ I)) × (V · W ≋ (b ⋆ I))
stage-inverse f df prim k km g ng U i lt nz =
  det W , nd , adj W , adjugate-identity W , left-adjugate W (λ {x} {y} → MS.cancel (det W) x y nd)
  where
  W = NM.M {suc k} U (X.const g) f
  stage : CR.Primitive (suc k) f
  stage l pl lk = prim l pl (D.∣-trans lk km)
  nd : ¬ det W ≈ₚ []
  nd h = nz (CR.at-point k f df stage U g ng f (C.refl {f}) h i lt)
