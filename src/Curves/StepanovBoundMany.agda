{-# OPTIONS --safe --without-K #-}
-- Stepanov's bound for y^m = f(x): over F = Fin q, q = mE + 1, m ≥ 1, for f of degree d with gcd(m, d) = 1 and
-- N c = #{x ∈ F | f x ≠ 0, (f x)^E = c}:
--     M ≤ E → M·(M·d + K + L) < m·L·K → m·(K ∸ 1) + m·d < q →
--     M · N c ≤ (L ∸ 1)·q + (m ∸ 1)·E·d + K                               (`stepanov`).
--
-- Proof. `Curves.StepanovAuxiliaryMany.auxiliary-polynomial` gives W ≠ 0 with H_k W (x) = 0 for k < M at each
-- counted x, so (X − x)^M ∣ W (`Algebra.Polynomial.HasseTaylor.vanishing-hasse⇒divides`). The counted points are
-- distinct elements of a field, hence unit-separated, so `Algebra.Polynomial.MultiplicityBound.multiplicity-bound`
-- gives M·N ≤ deg W. Every term of W has degree < (L ∸ 1)·q + (m ∸ 1)·E·d + K, since the exponents of f are
-- i·E ≤ (m ∸ 1)·E.
--
-- Source: W. M. Schmidt, Equations over Finite Fields: An Elementary Approach, LNM 536, Ch. I §3 and Ch. II.
-- The case m = 2 is `Curves.StepanovBound`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_)
open import Data.Fin.Base using (Fin)
open import Function.Base using (_$_)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Curves.StepanovBoundMany {m E : ℕ}
  {_⊕_ _⊗_ : Fin (suc (m * E)) → Fin (suc (m * E)) → Fin (suc (m * E))}
  {⊖_ : Fin (suc (m * E)) → Fin (suc (m * E))} {𝟘 𝟙 : Fin (suc (m * E))}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Properties using (_≟_; toℕ<n; toℕ-fromℕ<)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
open import Algebra.Polynomial.DegreeBound isField using (Below; below; vanish; below-*; below-mono; below-+)
open import Data.Nat.Coprimality using (Coprime)
open import Algebra.Polynomial.HasseDeriv isField using (hasse)
import Algebra.Polynomial.HasseClearing isField as HC
open import Algebra.Polynomial.HasseTaylor isField using (vanishing-hasse⇒divides)
open import Algebra.Polynomial.Coprime isField using (UnitSep; Divide) renaming (pow to powC)
open import Algebra.Polynomial.Roots isField _≟_ using (lin)
open import Polynomial.ListTaylor Ring using (pow)
import Algebra.Polynomial.Degree isField _≟_ as PD
open import Algebra.Polynomial.MultiplicityBound isField _≟_ nontrivial using (multiplicity-bound; total)
import Curves.StepanovAuxiliaryMany {m} {E} isField inverse nontrivial as SA
import Curves.StepanovEvaluationMany {m * E} isField inverse nontrivial as SE
open import Algebra.Properties.Monoid.Sum (CommutativeRing.+-monoid polyRing) using () renaming (sum to sumP)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Ring) using (_^_)
open import Data.Nat.Base as ℕ using (_≤_; _<_; _∸_; z≤n; s≤s)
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

-- Degree bound of one term: e ≤ Em gives e d + j + (l q + 1) ≤ (L ∸ 1) q + Em d + K.
bound-term : ∀ {L K} d Em e (j : Fin K) (l : Fin L) → e ≤ Em →
  (e * d + toℕ j) + suc (toℕ l * q) ≤ (L ∸ 1) * q + Em * d + K
bound-term {L} {K} d Em e j l e≤Em = ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-assoc (e * d) (toℕ j) (suc (toℕ l * q))))
  (ℕP.≤-trans (ℕP.+-mono-≤ (ℕP.*-monoˡ-≤ d e≤Em) (ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-suc (toℕ j) (toℕ l * q)))
      (ℕP.+-mono-≤ (toℕ<n j) (ℕP.*-monoˡ-≤ q (fin≤ l)))))
    (ℕP.≤-reflexive swap))
  where
  A = (L ∸ 1) * q
  swap : Em * d + (K + A) ≡ A + Em * d + K
  swap = trans (cong (Em * d +_) (ℕP.+-comm K A))
    (trans (sym (ℕP.+-assoc (Em * d) A K)) (cong (_+ K) (ℕP.+-comm (Em * d) A)))

------------------------------------------------------------------------
-- Degree bound of W.

below-sum : ∀ {n N} {g : Fin n → Poly} → (∀ i → Below (g i) N) → Below (sumP g) N
below-sum {ℕ.zero} B = below λ i _ → refl
below-sum {suc n} B = below-+ (B Fin.zero) (below-sum (λ i → B (Fin.suc i)))

module _ (f : Poly) {d : ℕ} (Fb : Below f (suc d)) {L K : ℕ} where

  below-Wn : ∀ Em e → e ≤ Em → ∀ (g : Fin L → Fin K → Fin q) →
    Below (SE.Wn f e g) ((L ∸ 1) * q + Em * d + K)
  below-Wn Em e e≤Em g = below-sum λ l → below-sum λ j → below-mono (bound-term d Em e j l e≤Em)
    (SA.below-· (g l j) (below-* {m = e * d + toℕ j} {n = suc (toℕ l * q)}
      (subst (Below (pow f e *ₚ pow X (toℕ j))) (ℕP.+-suc (e * d) (toℕ j))
        (below-* {m = e * d} {n = suc (toℕ j)} (HC.pow-below f Fb e) (HC.X-below (toℕ j)))) (HC.X-below (toℕ l * q))))

  below-W : ∀ (n : Fin m → ℕ) (c : Fin m → Fin q) (B : Fin m → ℕ → ℕ → Poly) → (∀ i → n i ≤ (m ∸ 1) * E) →
    ∀ (w : Fin m → Fin L → Fin K → Fin q) → Below (SE.Wm f m n c B w) ((L ∸ 1) * q + ((m ∸ 1) * E) * d + K)
  below-W n c B n≤ w = below-sum λ i → below-Wn ((m ∸ 1) * E) (n i) (n≤ i) (w i)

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
-- Theorem A for y^m = f(x).

module _ (f : Poly) {d : ℕ} (Df : D1.Degree f d) (ind : SA.Indep f d) (1≤m : 1 ≤ m) (c : Fin q) where

  Fb : Below f (suc d)
  Fb = below (λ i le → D1.above Df i le)

  degree<below : ∀ {p n e} → PD.Degree p e → Below p n → e < n
  degree<below {_} {n} {e} D B with ℕP.<-cmp e n
  ... | tri< lt _ _ = lt
  ... | tri≈ _ eq _ = ⊥-elim (PD.leading D (vanish B e (ℕP.≤-reflexive (sym eq))))
  ... | tri> _ _ gt = ⊥-elim (PD.leading D (vanish B e (ℕP.<⇒≤ gt)))

  iE≤ : ∀ (i : Fin m) → toℕ i * E ≤ (m ∸ 1) * E
  iE≤ i = ℕP.*-monoˡ-≤ E (fin≤ i)

  stepanov : ∀ {L K M} → M ≤ E → M * (M * d + K + L) < m * (L * K) → m * (K ∸ 1) + m * d < q →
    M * N f c ≤ (L ∸ 1) * q + ((m ∸ 1) * E) * d + K
  stepanov {L} {K} {M} M≤E cap small = go (SA.auxiliary-polynomial f Df ind 1≤m c {L} {K} {M} M≤E cap small)
    where
    go : SA.Result f Df ind 1≤m c M≤E → M * N f c ≤ (L ∸ 1) * q + ((m ∸ 1) * E) * d + K
    go (w , nz , van) = finish (PD.view W)
      where
      W = SE.Wm f m (SA.nexp f Df ind 1≤m c) (SA.cval f Df ind 1≤m c) (SA.Bm f Df ind 1≤m c) w
      divides-at : ∀ x → counted f c x → powC (lin x) M ∣ W
      divides-at x (fx≢0 , fxE) = subst (_∣ W) (sym (pow-same (lin x) M)) $ vanishing-hasse⇒divides x W M λ k k<M →
        subst (λ t → eval (hasse t W) x ≡ 𝟘) (toℕ-fromℕ< k<M) (van (fromℕ< k<M) x fxE fx≢0)
      rs = map (λ x → x , M) (points f c)
      seps : AllPairs UnitSep rs
      seps = APP.map⁺ {f = λ x → x , M} (AP.map (λ {a} {b} → unit-sep {M} {a} {b}) (points-distinct f c))
      divs : Divide W rs
      divs = AllP.map⁺ (All.map (λ {x} h → divides-at x h) (points-counted f c))
      finish : PD.View W → M * N f c ≤ (L ∸ 1) * q + ((m ∸ 1) * E) * d + K
      finish (PD.zero-poly z) = ⊥-elim (nz z)
      finish (PD.degree e De _) = ℕP.≤-trans
        (ℕP.≤-trans (ℕP.≤-reflexive (ℕP.*-comm M (N f c))) (ℕP.≤-trans (ℕP.≤-reflexive (sym (total-map M (points f c)))) (multiplicity-bound rs De seps divs)))
        (ℕP.<⇒≤ (degree<below De (below-W f Fb (SA.nexp f Df ind 1≤m c) (SA.cval f Df ind 1≤m c) (SA.Bm f Df ind 1≤m c) iE≤ w)))
