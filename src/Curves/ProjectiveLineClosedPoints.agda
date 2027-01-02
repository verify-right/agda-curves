{-# OPTIONS --safe --without-K #-}
-- The closed points of the projective line over a finite field, and their number in each degree.
--
-- Let F be a field on Fin q. A closed point of degree d of P¹ is here, by definition, either a monic irreducible
-- polynomial of degree d over F or, when d = 1, the point ∞. This is the standard description of the closed points
-- of P¹; it is not derived from a scheme-theoretic definition. A monic polynomial of degree d is given by its index
-- i : Fin (q^d), as `monicAt d i`, and `irrI e i ≡ 1` says that monicAt (e+1) i is irreducible. This equation is a
-- proposition, so a polynomial gives at most one point.
--
--   `irreducible`, `point-of`:  the finite points of degree e+1 are the monic irreducible polynomials of degree e+1,
--                               up to equality of coefficients; `finite-unique`: each occurs once;
--   `count d`:                  Σ_{i<q^d} irrI (d−1) i, plus 1 when d = 1;
--   `enumerate`:                ClosedPoint d ↔ Fin (count d);
--   `count-one`, `count-lyndon`: count 1 = lyndon q 1 + 1 and count d = lyndon q d for d ≥ 2;
--   `listed k`:                 the points of degree at most k, without repetition (`listed-complete`,
--                               `listed-degree`, `listed-unique`); their degrees are `points count k`
--                               (`degrees-listed`).
-- Proof: the i with irrI e i = 1 are the disjoint union of blocks of size irrI e i ∈ {0,1}, so their number is the
-- sum of the indicators; `Combinatorics.IrreducibleCountGauss` evaluates the sum.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Theorem 3.25 (Gauss count); M. Mustață, Zeta
--   Functions in Algebraic Geometry, https://public.websites.umich.edu/~mmustata/zeta_book.pdf (closed points).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.ProjectiveLineClosedPoints {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  where

open import Data.Nat.Base using (zero; suc; pred; _+_; _≤_; _^_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base using () renaming (zero to fzero; suc to fsuc)
import Data.Fin.Properties as FP
open import Data.List.Base using (List; []; _∷_; _++_; map; tabulate; replicate)
open import Data.List.Properties using (map-++; map-tabulate)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-tabulate⁺; ∈-tabulate⁻)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.Unique.Propositional.Properties as Unique
open import Data.List.Relation.Unary.AllPairs using ([])
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Product.Properties using (,-injectiveʳ-UIP)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥)
open import Function.Base using (id; _∘_)
open import Function.Bundles using (_↔_; mk↔ₛ′; Inverse)
open import Function.Properties.Inverse using (↔-trans)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import Counting.Blocks using (total; blocks)
import Combinatorics.FinSum as FinSum
open import Combinatorics.Necklace using (lyndon)
open import Combinatorics.IrreducibleCountGauss isField inverse nontrivial using (Irr; irreducible-count-Gauss)
open import Algebra.Polynomial.Base isField using (Poly; _≈ₚ_; ≈-sym)
open import Algebra.Polynomial.MonicCount isField FP._≟_ inverse using (MonicOf; index)
open import Algebra.Polynomial.MonicFactor isField FP._≟_ inverse nontrivial using (module Search)
open Search {q = q} id id (λ _ → refl) using (monicAt)
open import Algebra.Polynomial.MonicMultiples isField FP._≟_ inverse nontrivial {q = q} id id (λ _ → refl) (λ _ → refl)
  using (monicAt-index)
open import Algebra.Polynomial.MonicIrreducible isField FP._≟_ inverse nontrivial {q = q} id id (λ _ → refl) (λ _ → refl)
  using (not-ind; irrInd-true; irrInd-irr; irr-cong)
open import Algebra.Polynomial.MonicDivisorSum isField FP._≟_ inverse nontrivial {q = q} id id (λ _ → refl) (λ _ → refl)
  using (irrI)
import Algebra.Polynomial.MonogenicField isField FP._≟_ inverse as MF
open import Curves.MonicIrreducibleList isField inverse nontrivial using (monicAt-inj)
open import Curves.EffectiveDivisors using (points)

data ClosedPoint : ℕ → Set where
  finite : ∀ {e} (i : Fin (q ^ suc e)) → irrI e i ≡ 1 → ClosedPoint (suc e)
  ∞      : ClosedPoint 1

------------------------------------------------------------------------
-- Finite points and monic irreducible polynomials.

irreducible : ∀ e i → irrI e i ≡ 1 → MF.Irreducible (monicAt (suc e) i) e
irreducible = irrInd-irr

point-of : ∀ {e f} → MonicOf f (suc e) → MF.Irreducible f e →
           Σ (Fin (q ^ suc e)) λ i → irrI e i ≡ 1 × monicAt (suc e) i ≈ₚ f
point-of {e} {f} M I = i , irrInd-true e i (irr-cong I (≈-sym same)) , same
  where
  i : Fin (q ^ suc e)
  i = index id id (λ _ → refl) (λ _ → refl) M
  same : monicAt (suc e) i ≈ₚ f
  same = monicAt-index (suc e) M

finite-cong : ∀ {e} {i j : Fin (q ^ suc e)} (u : irrI e i ≡ 1) (v : irrI e j ≡ 1) → i ≡ j → finite i u ≡ finite j v
finite-cong u v refl = cong (finite _) (NP.≡-irrelevant u v)

finite-unique : ∀ {e} {i j : Fin (q ^ suc e)} (u : irrI e i ≡ 1) (v : irrI e j ≡ 1) →
                monicAt (suc e) i ≈ₚ monicAt (suc e) j → finite i u ≡ finite j v
finite-unique {e} {i} {j} u v eq = finite-cong u v (monicAt-inj e i j eq)

------------------------------------------------------------------------
-- The number of closed points of each degree.

count : ℕ → ℕ
count zero = 0
count (suc zero) = suc (Irr 1)
count (suc (suc e)) = Irr (suc (suc e))

private
  indicator↔ : ∀ {P : Set} (d : Dec P) → (not-ind d ≡ 1) ↔ Fin (not-ind d)
  indicator↔ (yes _) = mk↔ₛ′ (λ ()) (λ ()) (λ ()) (λ ())
  indicator↔ (no _) = mk↔ₛ′ (λ _ → fzero) (λ _ → refl) (λ { fzero → refl ; (fsuc ()) }) (λ u → NP.≡-irrelevant refl u)

  Σ-map : ∀ {n} {A B : Fin n → Set} → (∀ i → A i ↔ B i) → Σ (Fin n) A ↔ Σ (Fin n) B
  Σ-map f = mk↔ₛ′ (λ (i , a) → i , Inverse.to (f i) a) (λ (i , b) → i , Inverse.from (f i) b)
    (λ (i , b) → cong (i ,_) (Inverse.strictlyInverseˡ (f i) b)) (λ (i , a) → cong (i ,_) (Inverse.strictlyInverseʳ (f i) a))

  total≡Σ : ∀ {n} (f : Fin n → ℕ) → total f ≡ FinSum.Σ n f
  total≡Σ {zero} f = refl
  total≡Σ {suc n} f = cong (f fzero +_) (total≡Σ (f ∘ fsuc))

  Finite : ℕ → Set
  Finite e = Σ (Fin (q ^ suc e)) λ i → irrI e i ≡ 1

finite↔ : ∀ e → (Σ (Fin (q ^ suc e)) λ i → irrI e i ≡ 1) ↔ Fin (Irr (suc e))
finite↔ e = subst (λ n → Finite e ↔ Fin n) (total≡Σ (irrI e))
  (↔-trans (Σ-map (λ i → indicator↔ (Search.search id id (λ _ → refl) (monicAt (suc e) i) e))) (blocks (irrI e)))

enumerate : ∀ d → ClosedPoint d ↔ Fin (count d)
enumerate zero = mk↔ₛ′ (λ ()) (λ ()) (λ ()) (λ ())
enumerate (suc zero) = mk↔ₛ′ to from to-from from-to
  where
  module E = Inverse (finite↔ 0)
  to : ClosedPoint 1 → Fin (suc (Irr 1))
  to (finite i u) = fsuc (E.to (i , u))
  to ∞ = fzero
  point : Finite 0 → ClosedPoint 1
  point (i , u) = finite i u
  from : Fin (suc (Irr 1)) → ClosedPoint 1
  from fzero = ∞
  from (fsuc j) = point (E.from j)
  to-from : ∀ j → to (from j) ≡ j
  to-from fzero = refl
  to-from (fsuc j) = cong fsuc (E.strictlyInverseˡ j)
  from-to : ∀ x → from (to x) ≡ x
  from-to (finite i u) = cong point (E.strictlyInverseʳ (i , u))
  from-to ∞ = refl
enumerate (suc (suc e)) = ↔-trans
  (mk↔ₛ′ (λ { (finite i u) → i , u }) (λ (i , u) → finite i u) (λ { (i , u) → refl }) (λ { (finite i u) → refl }))
  (finite↔ (suc e))

count-one : count 1 ≡ suc (lyndon q 1)
count-one = cong suc (irreducible-count-Gauss 0)

count-lyndon : ∀ e → count (suc (suc e)) ≡ lyndon q (suc (suc e))
count-lyndon e = irreducible-count-Gauss (suc e)

------------------------------------------------------------------------
-- The points of degree at most k.

Point : Set
Point = Σ ℕ ClosedPoint

private
  nth : ∀ d → Fin (count d) → Point
  nth d j = d , Inverse.from (enumerate d) j

  nth-injective : ∀ d {i j} → nth d i ≡ nth d j → i ≡ j
  nth-injective d {i} {j} eq = trans (sym (Inverse.strictlyInverseˡ (enumerate d) i))
    (trans (cong (Inverse.to (enumerate d)) (,-injectiveʳ-UIP NP.≡-irrelevant eq)) (Inverse.strictlyInverseˡ (enumerate d) j))

listed : ℕ → List Point
listed zero = []
listed (suc k) = tabulate (nth (suc k)) ++ listed k

listed-complete : ∀ k {d} (x : ClosedPoint d) → d ≤ k → (d , x) ∈ listed k
listed-complete zero (finite i u) ()
listed-complete zero ∞ ()
listed-complete (suc k) {d} x d≤ with NP.m≤n⇒m<n∨m≡n d≤
... | inj₁ (s≤s d≤k) = ∈-++⁺ʳ (tabulate (nth (suc k))) (listed-complete k x d≤k)
... | inj₂ refl = ∈-++⁺ˡ (subst (λ y → (suc k , y) ∈ tabulate (nth (suc k)))
  (Inverse.strictlyInverseʳ (enumerate (suc k)) x) (∈-tabulate⁺ {f = nth (suc k)} (Inverse.to (enumerate (suc k)) x)))

listed-degree : ∀ k {p} → p ∈ listed k → proj₁ p ≤ k
listed-degree (suc k) p∈ with ∈-++⁻ (tabulate (nth (suc k))) p∈
... | inj₂ q∈ = NP.m≤n⇒m≤1+n (listed-degree k q∈)
... | inj₁ q∈ with ∈-tabulate⁻ {f = nth (suc k)} q∈
...   | _ , refl = NP.≤-refl

listed-unique : ∀ k → Unique (listed k)
listed-unique zero = []
listed-unique (suc k) = Unique.++⁺ (Unique.tabulate⁺ (nth-injective (suc k))) (listed-unique k) disjoint
  where
  disjoint : ∀ {p} → p ∈ tabulate (nth (suc k)) × p ∈ listed k → ⊥
  disjoint (a , b) with ∈-tabulate⁻ {f = nth (suc k)} a
  ... | _ , refl = NP.1+n≰n (listed-degree k b)

-- `Curves.EffectiveDivisors` describes a point of degree δ+1 by δ.
weight : Point → ℕ
weight (d , _) = pred d

degrees-listed : ∀ k → map weight (listed k) ≡ points count k
degrees-listed zero = refl
degrees-listed (suc k) = trans (map-++ weight (tabulate (nth (suc k))) (listed k))
  (cong₂ _++_ (trans (map-tabulate (nth (suc k)) weight) (constant (count (suc k)))) (degrees-listed k))
  where
  constant : ∀ n → tabulate {n = n} (λ _ → k) ≡ replicate n k
  constant zero = refl
  constant (suc n) = cong (k ∷_) (constant n)
