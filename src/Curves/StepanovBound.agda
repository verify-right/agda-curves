{-# OPTIONS --safe --without-K #-}
-- Stepanov's bound (theorem A): over F = Fin q, q = 2E + 1, for f monic of degree d with `NonSquare f`,
-- and N c = #{x ∈ F | f x ≠ 0, (f x)^E = c}:
--     1 ≤ L → 1 ≤ K → M ≤ E → M·(M·d + K + L) < 2·L·K → 2·(K ∸ 1) + d < q →
--     M · N c ≤ (L ∸ 1)·q + E·d + K                                       (`stepanov`).
--
-- Proof. `Curves.StepanovAuxiliary.auxiliary-polynomial` gives W ≠ 0 with H_k W (x) = 0 for k < M at each
-- counted x, so (X − x)^M ∣ W (`Algebra.Polynomial.HasseTaylor.vanishing-hasse⇒divides`). The counted points are
-- distinct elements of a field, hence unit-separated, so `Algebra.Polynomial.MultiplicityBound.multiplicity-bound`
-- gives M·N ≤ deg W. Every term of W has degree < (L ∸ 1)·q + E·d + K (`below-W`).
-- N c is the length of the list of counted points, the filter of `allFin q`; its entries are pairwise distinct.
--
-- Source: Lean `stepanov_card_mul_le_of_forall_pow_eq`, google-deepmind/formal-papers
-- PaperLib/NumberTheory/LegendreSymbol/Stepanov.lean (rev a83cc06f); W. M. Schmidt, Equations over Finite
-- Fields: An Elementary Approach, Ch. I, §3.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Fin.Base using (Fin)
open import Function.Base using (_$_)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Curves.StepanovBound {E : ℕ}
  {_⊕_ _⊗_ : Fin (suc (E + E)) → Fin (suc (E + E)) → Fin (suc (E + E))}
  {⊖_ : Fin (suc (E + E)) → Fin (suc (E + E))} {𝟘 𝟙 : Fin (suc (E + E))}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Properties using (_≟_; toℕ<n; toℕ-fromℕ<)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
open import Algebra.Polynomial.DegreeBound isField using (Below; below; vanish; below-*; below-mono; below-+)
open import Algebra.Polynomial.HasseDeriv isField using (hasse)
import Algebra.Polynomial.HasseClearing isField as HC
open import Algebra.Polynomial.HasseTaylor isField using (vanishing-hasse⇒divides)
open import Algebra.Polynomial.Coprime isField using (UnitSep; Divide) renaming (pow to powC)
open import Algebra.Polynomial.Roots isField _≟_ using (lin)
open import Polynomial.ListTaylor Ring using (pow)
import Algebra.Polynomial.Degree isField _≟_ as PD
open import Algebra.Polynomial.MultiplicityBound isField _≟_ nontrivial using (multiplicity-bound; total)
import Curves.StepanovAuxiliary {E} isField inverse nontrivial as SA
import Curves.StepanovEvaluation {E} isField inverse nontrivial as SE
open import Algebra.Properties.Monoid.Sum (CommutativeRing.+-monoid polyRing) using () renaming (sum to sumP)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Ring) using (_^_)
open import Data.Nat.Base as ℕ using (_*_; _≤_; _<_; _∸_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base as Fin using (toℕ; fromℕ<)
open import Data.List.Base using (List; []; _∷_; map; filter; allFin; length)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
import Data.List.Relation.Unary.AllPairs as AP
import Data.List.Relation.Unary.AllPairs.Properties as APP
import Data.List.Relation.Unary.Unique.Propositional.Properties as UP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; Σ)
open import Relation.Nullary using (¬_; yes; no; Dec)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Nullary.Decidable using (¬?; _×?_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
private module F = CommutativeRing Ring

import Curves.PolynomialDegree Ring SA.dom as D1
import Curves.StepanovNonvanishing Ring SA.dom as NV

q : ℕ
q = SE.q

------------------------------------------------------------------------
-- Arithmetic.

private
  pred≡∸ : ∀ n → ℕ.pred n ≡ n ∸ 1
  pred≡∸ ℕ.zero = refl
  pred≡∸ (suc n) = refl

  fin≤ : ∀ {L} (l : Fin L) → toℕ l ≤ L ∸ 1
  fin≤ {L} l = subst (toℕ l ≤_) (pred≡∸ L) (ℕP.<⇒≤pred (toℕ<n l))

bound-u : ∀ {L K} d (j : Fin K) (l : Fin L) → toℕ j + suc (toℕ l * q) ≤ (L ∸ 1) * q + E * d + K
bound-u {L} {K} d j l = ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-suc (toℕ j) (toℕ l * q)))
  (ℕP.≤-trans (ℕP.+-mono-≤ (toℕ<n j) (ℕP.*-monoˡ-≤ q (fin≤ l)))
    (ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-comm K ((L ∸ 1) * q))) (ℕP.+-monoˡ-≤ K (ℕP.m≤m+n ((L ∸ 1) * q) (E * d)))))

bound-v : ∀ {L K} d (j : Fin K) (l : Fin L) → (E * d + toℕ j) + suc (toℕ l * q) ≤ (L ∸ 1) * q + E * d + K
bound-v {L} {K} d j l = ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-assoc (E * d) (toℕ j) (suc (toℕ l * q))))
  (ℕP.≤-trans (ℕP.+-monoʳ-≤ (E * d) (ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-suc (toℕ j) (toℕ l * q)))
      (ℕP.+-mono-≤ (toℕ<n j) (ℕP.*-monoˡ-≤ q (fin≤ l)))))
    (ℕP.≤-reflexive swap))
  where
  A = (L ∸ 1) * q
  swap : E * d + (K + A) ≡ A + E * d + K
  swap = trans (cong (E * d +_) (ℕP.+-comm K A))
    (trans (sym (ℕP.+-assoc (E * d) A K)) (cong (_+ K) (ℕP.+-comm (E * d) A)))

-- 2 L K = L K + L K.
two-mul : ∀ L K → 2 * L * K ≡ L * K + L * K
two-mul L K = trans (ℕP.*-distribʳ-+ K L (L + 0)) (cong (L * K +_) (cong (_* K) (ℕP.+-identityʳ L)))

-- 2 (K ∸ 1) + d < q gives (d + (K ∸ 1)) + (K ∸ 1) < q.
small-form : ∀ d K → 2 * (K ∸ 1) + d < q → (d + (K ∸ 1)) + (K ∸ 1) < q
small-form d K h = subst (_< q) (trans (cong (_+ d) (cong ((K ∸ 1) +_) (ℕP.+-identityʳ (K ∸ 1))))
  (trans (ℕP.+-comm ((K ∸ 1) + (K ∸ 1)) d) (sym (ℕP.+-assoc d (K ∸ 1) (K ∸ 1))))) h

------------------------------------------------------------------------
-- Degree bound of W.

below-sum : ∀ {n N} {g : Fin n → Poly} → (∀ i → Below (g i) N) → Below (sumP g) N
below-sum {ℕ.zero} B = below λ i _ → refl
below-sum {suc n} B = below-+ (B Fin.zero) (below-sum (λ i → B (Fin.suc i)))

module _ (f : Poly) {d : ℕ} (Fb : Below f (suc d)) (c : Fin q) {L K : ℕ} where

  below-Wu : ∀ (u : Fin L → Fin K → Fin q) → Below (SE.Wu f Fb c u) ((L ∸ 1) * q + E * d + K)
  below-Wu u = below-sum λ l → below-sum λ j → below-mono (bound-u d j l)
    (SA.below-· (u l j) (below-* {m = toℕ j} {n = suc (toℕ l * q)} (HC.X-below (toℕ j)) (HC.X-below (toℕ l * q))))

  below-Wv : ∀ (v : Fin L → Fin K → Fin q) → Below (SE.Wv f Fb c v) ((L ∸ 1) * q + E * d + K)
  below-Wv v = below-sum λ l → below-sum λ j → below-mono (bound-v d j l)
    (SA.below-· (v l j) (below-* {m = E * d + toℕ j} {n = suc (toℕ l * q)}
      (subst (Below (pow f E *ₚ pow X (toℕ j))) (ℕP.+-suc (E * d) (toℕ j))
        (below-* {m = E * d} {n = suc (toℕ j)} (HC.pow-below f Fb E) (HC.X-below (toℕ j)))) (HC.X-below (toℕ l * q))))

  below-W : ∀ (u v : Fin L → Fin K → Fin q) → Below (SE.Wu f Fb c u +ₚ SE.Wv f Fb c v) ((L ∸ 1) * q + E * d + K)
  below-W u v = below-+ (below-Wu u) (below-Wv v)

------------------------------------------------------------------------
-- Counting.

-- The power of `Algebra.Polynomial.Coprime` is that of `Polynomial.ListTaylor`.
pow-same : ∀ p m → powC p m ≡ pow p m
pow-same p ℕ.zero = refl
pow-same p (suc m) = cong (p *ₚ_) (pow-same p m)

-- Distinct points of F are unit-separated.
unit-sep : ∀ {m} {a b : Fin q} → a ≢ b → UnitSep (a , m) (b , m)
unit-sep {a = a} {b} a≢b = inverse (b ⊕ (⊖ a)) (λ z → a≢b (sym (x∙y⁻¹≈ε⇒x≈y b a z)))
  where open import Algebra.Properties.Group (CommutativeRing.+-group Ring) using (x∙y⁻¹≈ε⇒x≈y)

module _ (f : Poly) (c : Fin q) where

  counted : Fin q → Set
  counted x = eval f x ≢ 𝟘 × eval f x ^ E ≡ c

  counted? : ∀ x → Dec (counted x)
  counted? x = ¬? (eval f x ≟ 𝟘) ×? (eval f x ^ E ≟ c)

  -- The points x with f x ≠ 0 and (f x)^E = c, without repetition.
  points : List (Fin q)
  points = filter counted? (allFin q)

  -- N c.
  N : ℕ
  N = length points

  points-distinct : AllPairs _≢_ points
  points-distinct = APP.filter⁺ counted? (UP.allFin⁺ q)

  points-counted : All counted points
  points-counted = AllP.all-filter counted? (allFin q)

total-map : ∀ M (xs : List (Fin q)) → total (map (λ x → x , M) xs) ≡ length xs * M
total-map M [] = refl
total-map M (x ∷ xs) = cong (M +_) (total-map M xs)

------------------------------------------------------------------------
-- Theorem A.

module _ (f : Poly) {d : ℕ} (Df : D1.Degree f d) (mon : coeff f d ≡ 𝟙) (NS : NV.NonSquare f) (c : Fin q) where

  Fb : Below f (suc d)
  Fb = below (λ i le → D1.above Df i le)

  -- A degree-e polynomial below n has e < n.
  degree<below : ∀ {p n e} → PD.Degree p e → Below p n → e < n
  degree<below {_} {n} {e} D B with ℕP.<-cmp e n
  ... | tri< lt _ _ = lt
  ... | tri≈ _ eq _ = ⊥-elim (PD.leading D (vanish B e (ℕP.≤-reflexive (sym eq))))
  ... | tri> _ _ gt = ⊥-elim (PD.leading D (vanish B e (ℕP.<⇒≤ gt)))

  stepanov : ∀ {L K M} → 1 ≤ L → 1 ≤ K → M ≤ E → M * (M * d + K + L) < 2 * L * K → 2 * (K ∸ 1) + d < q →
    M * N f c ≤ (L ∸ 1) * q + E * d + K
  stepanov {L} {K} {M} 1≤L 1≤K M≤E cap small = go (SA.auxiliary-polynomial f Df mon NS c {L} {K} {M} M≤E
      (subst (M * (M * d + K + L) <_) (two-mul L K) cap) (small-form d K small))
    where
    go : _ → M * N f c ≤ (L ∸ 1) * q + E * d + K
    go (u , v , nz , van) = finish (PD.view W)
      where
      W = SE.Wu f Fb c u +ₚ SE.Wv f Fb c v
      divides-at : ∀ x → counted f c x → powC (lin x) M ∣ W
      divides-at x (fx≢0 , fxE) = subst (_∣ W) (sym (pow-same (lin x) M)) $ vanishing-hasse⇒divides x W M λ k k<M →
        subst (λ t → eval (hasse t W) x ≡ 𝟘) (toℕ-fromℕ< k<M) (van (fromℕ< k<M) x fxE fx≢0)
      rs = map (λ x → x , M) (points f c)
      seps : AllPairs UnitSep rs
      seps = APP.map⁺ {f = λ x → x , M} (AP.map (λ {a} {b} → unit-sep {M} {a} {b}) (points-distinct f c))
      divs : Divide W rs
      divs = AllP.map⁺ (All.map (λ {x} h → divides-at x h) (points-counted f c))
      finish : PD.View W → M * N f c ≤ (L ∸ 1) * q + E * d + K
      finish (PD.zero-poly z) = ⊥-elim (nz z)
      finish (PD.degree e De _) = ℕP.≤-trans
        (ℕP.≤-trans (ℕP.≤-reflexive (ℕP.*-comm M (N f c))) (ℕP.≤-trans (ℕP.≤-reflexive (sym (total-map M (points f c)))) (multiplicity-bound rs De seps divs)))
        (ℕP.<⇒≤ (degree<below De (below-W f Fb c u v)))
