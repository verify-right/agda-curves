{-# OPTIONS --safe --without-K #-}
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Curves.AffineFibresMany {m E : ℕ}
  {_⊕_ _⊗_ : Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E))}
  {⊖_ : Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E))} {𝟘 𝟙 : Fin (suc (m Data.Nat.Base.* E))}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
open import Data.Nat.Base using (_*_; _<_; _≤_; >-nonZero; s≤s)
open import Data.Product.Base using (_,_)
import Relation.Binary.PropositionalEquality as P
import Data.Nat.Properties as NP
import Curves.StepanovAuxiliaryMany {m} {E} isField inverse nontrivial as SA
import Curves.StepanovErrorMany {m} {E} isField inverse nontrivial as SE
import Curves.PolynomialDegree Ring SA.dom as D1
import Curves.CompositeRank {m * E} isField inverse nontrivial as CR
import Curves.StepanovErrorComposite {m} {E} isField inverse nontrivial as CE
import Curves.StepanovCoverMany {m} {E} isField inverse nontrivial as SC
import Curves.StepanovBoundMany {m} {E} isField inverse nontrivial as SB
import Curves.StepanovEvaluationMany {m * E} isField inverse nontrivial as EV
import Curves.PowerFibres isField inverse nontrivial as PF
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Ring) using (_^_; ^-assocʳ)
open import Data.List.Base using (List; []; _∷_; filter; length; allFin)
open import Data.List.Properties using (filter-accept; filter-reject)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Nullary using (Dec; yes; no)
open P using (refl; sym; trans; cong; subst; cong₂)
import Data.Nat.Properties as N

enumerate : Poly → List (Fin (suc (m * E))) → ℕ
enumerate f [] = 0
enumerate f (x ∷ xs) = PF.size m (eval f x) + enumerate f xs

points : Poly → ℕ
points f = enumerate f (allFin (suc (m * E)))

module _ (f : Poly) (pos : 1 ≤ m) where
  private
    module T = PF.Fibres m E pos refl
      (λ y ne → trans (^-assocʳ y m E) (SC.cancel ne (EV.fermat y)))
    sq = SB.counted? f 𝟙
    root = SC.isZero f
    total : List (Fin (suc (m * E))) → ℕ
    total xs = m * length (filter sq xs) + length (filter root xs)

    rows : ∀ xs → enumerate f xs ≡ total xs
    rows [] rewrite N.*-zeroʳ m = refl
    rows (x ∷ xs) = add (root x) (sq x)
      where
      add : Dec (eval f x ≡ 𝟘) → Dec (SB.counted f 𝟙 x) → enumerate f (x ∷ xs) ≡ total (x ∷ xs)
      add (yes z) _ rewrite filter-reject sq {x} {xs} (λ p → proj₁ p z)
                          | filter-accept root {x} {xs} z
                          | N.+-suc (m * length (filter sq xs)) (length (filter root xs)) =
        cong₂ _+_ (trans (cong (PF.size m) z) T.one) (rows xs)
      add (no nz) (yes p) rewrite filter-reject root {x} {xs} nz | filter-accept sq {x} {xs} p
                                | N.*-suc m (length (filter sq xs))
                                | N.+-assoc m (m * length (filter sq xs)) (length (filter root xs)) =
        cong₂ _+_ (T.full _ (proj₂ p)) (rows xs)
      add (no nz) (no ns) rewrite filter-reject root {x} {xs} nz | filter-reject sq {x} {xs} ns =
        cong₂ _+_ (T.empty _ nz (λ e → ns (nz , e))) (rows xs)

  affine-count : points f ≡ SE.affine f
  affine-count = rows _

  enumerated-bound : ∀ {d} → D1.Degree f d → CR.Primitive m f → SE.Error m d (points f)
  enumerated-bound {d} df prim = subst (SE.Error m d) (sym affine-count)
    (CE.bound-composite f df prim pos)
