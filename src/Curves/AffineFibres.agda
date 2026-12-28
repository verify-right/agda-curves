{-# OPTIONS --safe --without-K #-}
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Fin.Base using (Fin)
open import Function.Base using (_$_)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
module Curves.AffineFibres {E : ℕ}
  {_⊕_ _⊗_ : Fin (suc (E + E)) → Fin (suc (E + E)) → Fin (suc (E + E))}
  {⊖_ : Fin (suc (E + E)) → Fin (suc (E + E))} {𝟘 𝟙 : Fin (suc (E + E))}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
import Curves.StepanovBound {E} isField inverse nontrivial as SB
import Curves.StepanovCover {E} isField inverse nontrivial as SC
import Curves.StepanovError {E} isField inverse nontrivial as SE
import LinearAlgebra.EulerCriterion isField inverse nontrivial E refl as EC
open import Data.Fin.Properties using (_≟_)
import Algebra.Polynomial.Roots isField _≟_ as Roots
import LinearAlgebra.FieldIntegral isField inverse as FI
private module RD = Roots.Domain nontrivial FI.integral
open import Algebra.Bundles using (CommutativeRing)
private module F = CommutativeRing Ring
open import Algebra.Properties.Ring F.ring using (-‿distribˡ-*; [-x][-y]≈xy)
open import Data.Nat.Base using (_*_; s≤s)
import Data.Nat.Properties as N
open import Data.List.Base using (List; []; _∷_; filter; length; allFin)
open import Data.List.Properties using (length-tabulate; filter-accept; filter-reject)
open import Data.List.Relation.Unary.All.Properties using (tabulate⁺)
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (allFin⁺)
import Data.Empty
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_,_; _×_)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong; subst)
open import Relation.Nullary using (yes; no; Dec)

private
  q = SB.q

  -- If 1 = -1 then all q points are roots of X^(E+1) - X.
  odd : 𝟙 ≢ ⊖ 𝟙
  odd eq = N.<-irrefl refl (N.<-≤-trans
    (s≤s (N.+-monoˡ-< E EC.E≥1)) le)
    where
    fixed : ∀ x → EC.pow (suc E) x ≡ x
    fixed x with EC.cover x
    ... | inj₁ z = trans (cong (_⊗ EC.pow E x) z) (trans (F.zeroˡ _) (sym z))
    ... | inj₂ (inj₁ e) = trans (cong (x ⊗_) e) (F.*-identityʳ x)
    ... | inj₂ (inj₂ e) = trans (cong (x ⊗_) (trans e (sym eq))) (F.*-identityʳ x)
    le : q Data.Nat.Base.≤ suc E
    le = N.≤-trans (N.≤-reflexive (sym (length-tabulate (λ x → x))))
      (RD.roots-bound (allFin q) (EC.diff-degree (suc E) 1 (s≤s EC.E≥1))
        (allFin⁺ q) (tabulate⁺ (λ x → EC.f-root x (fixed x))))

  distinct : ∀ a → a ≢ 𝟘 → a ≢ ⊖ a
  distinct a nz eq = cancel (inverse a nz)
    where
    cancel : (∃ λ b → a ⊗ b ≡ 𝟙) → Data.Empty.⊥
    cancel (b , e) = odd (trans (sym e) (trans (cong (_⊗ b) eq)
      (trans (sym (-‿distribˡ-* a b)) (cong ⊖_ e))))

module _ (f : Poly) where
  -- The constructors give complete lists of distinct solutions above x.
  data Fibre (x : Fin q) : ℕ → Set where
    empty : (∀ y → y ⊗ y ≢ eval f x) → Fibre x 0
    one : (a : Fin q) → a ⊗ a ≡ eval f x → (∀ y → y ⊗ y ≡ eval f x → y ≡ a) → Fibre x 1
    two : (a b : Fin q) → a ≢ b → a ⊗ a ≡ eval f x → b ⊗ b ≡ eval f x →
      (∀ y → y ⊗ y ≡ eval f x → y ≡ a ⊎ y ≡ b) → Fibre x 2

  data Count : List (Fin q) → ℕ → Set where
    done : Count [] 0
    step : ∀ {x xs k n} → Fibre x k → Count xs n → Count (x ∷ xs) (k + n)

  private
    sq = SB.counted? f 𝟙
    root = SC.isZero f
    total : List (Fin q) → ℕ
    total xs = 2 * length (filter sq xs) + length (filter root xs)

    pair : ∀ x → SB.counted f 𝟙 x → Fibre x 2
    pair x (nz , e) = build (EC.square-of-power-one (eval f x) (trans (SC.pow-^ E (eval f x)) e))
      where
      build : (∃ λ a → a ≢ 𝟘 × a ⊗ a ≡ eval f x) → Fibre x 2
      build (a , ne , p) = two a (⊖ a) (distinct a ne) p (trans ([-x][-y]≈xy a a) p)
        λ y h → EC.square-root-pair y a (trans h (sym p))

    rows : ∀ xs → Count xs (total xs)
    rows [] = done
    rows (x ∷ xs) = add (root x) (sq x)
      where
      add : Dec (eval f x ≡ 𝟘) → Dec (SB.counted f 𝟙 x) → Count (x ∷ xs) (total (x ∷ xs))
      add (yes z) _ rewrite filter-reject sq {x} {xs} (λ p → Data.Product.Base.proj₁ p z)
                          | filter-accept root {x} {xs} z
                          | N.+-suc (2 * length (filter sq xs)) (length (filter root xs)) =
        step (one 𝟘 (trans (F.zeroˡ 𝟘) (sym z)) unique) (rows xs)
        where
        unique : ∀ y → y ⊗ y ≡ eval f x → y ≡ 𝟘
        unique y h with y ≟ 𝟘
        ... | yes e = e
        ... | no ne = Data.Empty.⊥-elim (FI.integral ne ne (trans h z))
      add (no nz) (yes p) rewrite filter-reject root {x} {xs} nz | filter-accept sq {x} {xs} p
                                | N.+-suc (length (filter sq xs)) (length (filter sq xs) + 0) =
        step (pair x p) (rows xs)
      add (no nz) (no ns) rewrite filter-reject root {x} {xs} nz | filter-reject sq {x} {xs} ns =
        step (empty no-root) (rows xs)
        where
        no-root : ∀ y → y ⊗ y ≢ eval f x
        no-root y p = ns (nz , trans (sym (SC.pow-^ E (eval f x)))
          (EC.square-iff-power-one (eval f x) (y , (λ e → nz (trans (sym p)
            (trans (cong (_⊗ y) e) (F.zeroˡ y)))) , p)))

  affine-count : Count (allFin q) (SE.affine f)
  affine-count = rows (allFin q)

import Curves.StepanovAuxiliary {E} isField inverse nontrivial as SA
import Curves.PolynomialDegree Ring SA.dom as D
open import Curves.StepanovScale using (constant)
open import Data.Nat.Base using (_≤_; >-nonZero)

C : ℕ → ℕ
C d = constant d + 2 * d

-- A purely integral certificate of |N − q| ≤ C(d) √q.
affine-error : ∀ f {d} → 1 ≤ d → D.Degree f d → coeff f d ≡ 𝟙 → SE.Squarefree f →
  Count f (allFin q) (SE.affine f) ×
  (∃ λ r → r * r ≤ q × SE.affine f ≤ q + C d * r × q ≤ SE.affine f + C d * r)
affine-error f {d} pos deg mon sf = affine-count f , absorb (SE.squarefree-bound f pos deg mon sf)
  where
  absorb : SE.Error d (SE.affine f) →
    ∃ λ r → r * r ≤ q × SE.affine f ≤ q + C d * r × q ≤ SE.affine f + C d * r
  absorb (r , p , rr , upper , lower) = r , rr ,
    N.≤-trans upper (N.+-monoʳ-≤ q enlarge) ,
    N.≤-trans lower (N.+-monoʳ-≤ (SE.affine f) enlarge)
    where
    enlarge : constant d * r + 2 * d ≤ C d * r
    enlarge = N.≤-trans (N.+-monoʳ-≤ (constant d * r) (N.m≤m*n (2 * d) r {{>-nonZero p}}))
      (N.≤-reflexive (sym (N.*-distribʳ-+ r (constant d) (2 * d))))
