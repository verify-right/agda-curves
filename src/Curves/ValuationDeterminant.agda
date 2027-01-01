{-# OPTIONS --safe --without-K #-}
-- The determinant of the norm matrix `Curves.NormMatrix.M` is nonzero, by an exact p-adic valuation.
--
-- Setting. C is a decidable integral domain, p ∈ C a prime element (`Curves.PlaceValuation`), m = m′ + 1,
-- a ∈ ℕ, U₀, …, U_{m−1}, F₁, F₂ ∈ C. Put wᵢ = m·vᵢ + a·i. Assume
--   * F₁ has valuation 0 and F₂ has valuation a;
--   * pᵛⁱ divides Uᵢ for i < m, and Uᵢ₀ has valuation exactly vᵢ₀;
--   * wᵢ₀ ≤ wᵢ for i < m, and wᵢ = wᵢ′ implies i = i′ (for a prime to m this is automatic from i ≢ i′ mod m).
-- Then det M(U, F₁, F₂) does not lie in (pʷⁱ⁰⁺¹), in particular it is nonzero, and it lies in (pʷⁱ⁰): its p-adic
-- valuation is exactly wᵢ₀ (`det-Ex`).
--
-- Proof. The entry (j, k) has valuation at least e = v_δ + a·lap with δ = (j − k) mod m (`Curves.CyclicIndex`)
-- and m·e + a·j = w_δ + a·k. For a word σ with ε σ ≠ 0 the letters add up to 0 + … + (m−1) (`Curves.WordSums`),
-- so m·Σⱼ e(j, σⱼ) = Σⱼ w_{δ(j,σⱼ)} ≥ m·wᵢ₀, with equality only for the word σ₀ with δ(j, σ₀ⱼ) = i₀ for all j.
-- Every term of σ ≠ σ₀ then lies in (pʷⁱ⁰⁺¹), and the term of σ₀ has valuation exactly wᵢ₀ (`ε σ₀ = ±1`).
-- This is the p-adic leading-term argument for a determinant (Lang, Algebra, XIII §4, with a valuation in place
-- of a degree).
open import Algebra.Bundles using (CommutativeRing)
open import Curves.DecDomain using (DecDomain)
open import Relation.Nullary using (¬_)
module Curves.ValuationDeterminant {c ℓ} (C : CommutativeRing c ℓ) (Dom : DecDomain C)
  (p : CommutativeRing.Carrier C) (p≉0 : ¬ CommutativeRing._≈_ C p (CommutativeRing.0# C))
  where

open CommutativeRing C hiding (zero) renaming (_*_ to _·_; _+_ to _⊞_)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _<_; _≤_)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using () renaming (solve to nsolve; _:+_ to _⊕_; _:*_ to _⊗_; _:=_ to _≐_)
open import Data.Fin.Base as Fin using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n; toℕ-injective; suc-injective; fromℕ<-toℕ; toℕ-fromℕ<; all?; ¬∀⇒∃¬)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate; allFin)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate∘lookup; tabulate-cong)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_; _≢_)
import Curves.PlaceValuation C Dom p p≉0 as PV
open PV using (Div; B; Ex; pp)
open import Curves.CyclicIndex
open import Curves.WeightSums
open import Curves.WordSums C
open import Curves.NormMatrix C using (M; entry; entry-ge; entry-lt)
open import Curves.GradedDeterminant C using (weightSum; term-graded; ε-graded; box-not; box-graded)
open import Matrix.Determinant.Base C using (Row; term; det; box)
open import Matrix.Determinant.Sign C using (ε)
open import Ring.IntegerSolver C using (solve; _:=_; _:+_; _:*_; :-_)

module _ (euclid : ∀ x y → Div (x · y) → Div x ⊎ Div y) (p∤1 : ¬ Div 1#)
  (m′ a : ℕ) (v : ℕ → ℕ) (U : ℕ → Carrier) (F₁ F₂ : Carrier) (i₀ : ℕ)
  (F₁Ex : Ex 0 F₁) (F₂Ex : Ex a F₂)
  (Ub : ∀ i → i < suc m′ → B (v i) (U i)) (U₀ : Ex (v i₀) (U i₀)) (i₀<m : i₀ < suc m′)
  (w : ℕ → ℕ) (w≡ : ∀ i → w i ≡ suc m′ * v i + a * i)
  (min : ∀ i → i < suc m′ → w i₀ ≤ w i)
  (winj : ∀ i i′ → i < suc m′ → i′ < suc m′ → w i ≡ w i′ → i ≡ i′)
  where

  m : ℕ
  m = suc m′

  gr = PV.grading euclid

  castB : ∀ {n n′ x y} → n ≡ n′ → x ≡ y → B n x → B n′ y
  castB P.refl P.refl b = b

  castEx : ∀ {n n′ x y} → n ≡ n′ → x ≡ y → Ex n x → Ex n′ y
  castEx P.refl P.refl e = e

  expo : ℕ → ℕ → ℕ
  expo j k = v (δ m j k) + a * lap j k

  expo-ge : ∀ j k → k ≤ j → expo j k ≡ v (j ∸ k)
  expo-ge j k h = P.trans (P.cong₂ (λ x l → v x + a * l) (δ-ge m j k h) (lap-ge j k h))
    (P.trans (P.cong (v (j ∸ k) +_) (NP.*-zeroʳ a)) (NP.+-identityʳ _))

  expo-lt : ∀ j k → ¬ k ≤ j → expo j k ≡ v (j + m ∸ k) + a
  expo-lt j k h = P.trans (P.cong₂ (λ x l → v x + a * l) (δ-lt m j k h) (lap-lt j k h))
    (P.cong (v (j + m ∸ k) +_) (NP.*-identityʳ a))

  B₁ : B 0 F₁
  B₁ = proj₁ F₁Ex , proj₁ (proj₂ F₁Ex)

  B₂ : B a F₂
  B₂ = proj₁ F₂Ex , proj₁ (proj₂ F₂Ex)

  entry-B : ∀ j k → j < m → k < m → B (expo j k) (entry U F₁ F₂ m j k)
  entry-B j k j<m k<m = go (k NP.≤? j)
    where
    go : Dec (k ≤ j) → B (expo j k) (entry U F₁ F₂ m j k)
    go (yes h) = castB (P.trans (NP.+-identityʳ _) (P.sym (expo-ge j k h))) (P.sym (entry-ge U F₁ F₂ m j k h))
      (PV.B-* euclid {v (j ∸ k)} {0} {U (j ∸ k)} {F₁} (Ub (j ∸ k) (NP.≤-<-trans (NP.m∸n≤m j k) j<m)) B₁)
    go (no h) = castB (P.sym (expo-lt j k h)) (P.sym (entry-lt U F₁ F₂ m j k h))
      (PV.B-* euclid {v (j + m ∸ k)} {a} {U (j + m ∸ k)} {F₂} (Ub (j + m ∸ k) (P.subst (_< m) (δ-lt m j k h) (δ< m j k j<m k<m))) B₂)

  entry-Ex : ∀ j k → j < m → k < m → δ m j k ≡ i₀ → Ex (expo j k) (entry U F₁ F₂ m j k)
  entry-Ex j k j<m k<m d = go (k NP.≤? j)
    where
    go : Dec (k ≤ j) → Ex (expo j k) (entry U F₁ F₂ m j k)
    go (yes h) = castEx (P.trans (NP.+-identityʳ _) (P.trans (P.cong v i₀≡) (P.sym (expo-ge j k h))))
      (P.trans (P.cong (λ t → U t · F₁) i₀≡) (P.sym (entry-ge U F₁ F₂ m j k h)))
      (PV.Ex-* euclid {v i₀} {0} {U i₀} {F₁} U₀ F₁Ex)
      where i₀≡ : i₀ ≡ j ∸ k
            i₀≡ = P.trans (P.sym d) (δ-ge m j k h)
    go (no h) = castEx (P.trans (P.cong (_+ a) (P.cong v i₀≡)) (P.sym (expo-lt j k h)))
      (P.trans (P.cong (λ t → U t · F₂) i₀≡) (P.sym (entry-lt U F₁ F₂ m j k h)))
      (PV.Ex-* euclid {v i₀} {a} {U i₀} {F₂} U₀ F₂Ex)
      where i₀≡ : i₀ ≡ j + m ∸ k
            i₀≡ = P.trans (P.sym d) (δ-lt m j k h)

  J : ∀ j k → k < m → m * expo j k + a * j ≡ w (δ m j k) + a * k
  J j k k<m = P.trans (nsolve 5 (λ m vd a l j → m ⊗ (vd ⊕ a ⊗ l) ⊕ a ⊗ j ≐ m ⊗ vd ⊕ a ⊗ (j ⊕ m ⊗ l)) P.refl m (v d) a l j)
    (P.trans (P.cong (λ t → m * v d + a * t) (P.sym (δ-spec m j k k<m)))
      (P.trans (nsolve 5 (λ m vd a k d → m ⊗ vd ⊕ a ⊗ (k ⊕ d) ≐ (m ⊗ vd ⊕ a ⊗ d) ⊕ a ⊗ k) P.refl m (v d) a k d)
        (P.cong (_+ a * k) (P.sym (w≡ d)))))
    where d = δ m j k
          l = lap j k

  ω : Fin m → Fin m → ℕ
  ω i k = expo (toℕ i) (toℕ k)

  W : Fin m → Fin m → ℕ
  W i k = w (δ m (toℕ i) (toℕ k))

  Rs : Vec (Row m) m
  Rs = tabulate (M {m} U F₁ F₂)

  ws≡ : ∀ {d} (ω′ : Fin d → Fin m → ℕ) (σ : Vec (Fin m) d) → weightSum gr ω′ σ ≡ wsum ω′ σ
  ws≡ {zero} ω′ [] = P.refl
  ws≡ {suc d} ω′ (k ∷ σ) = P.cong (ω′ Fin.zero k +_) (ws≡ (λ i → ω′ (Fin.suc i)) σ)

  rowOK : ∀ i k → lookup Rs i k ≡ entry U F₁ F₂ m (toℕ i) (toℕ k)
  rowOK i k = P.cong (λ r → r k) (lookup∘tabulate (M {m} U F₁ F₂) i)

  -- m·E = Σ w_δ when the letters of σ add up to 0 + … + (m−1).
  mE : ∀ σ → tsum σ ≡ tsum (allFin m) → m * wsum ω σ ≡ wsum W σ
  mE σ ts = NP.+-cancelʳ-≡ (a * fsum {m} toℕ) _ _
    (P.trans (wsum-identity a ω W toℕ (λ i k → J (toℕ i) (toℕ k) (toℕ<n k)) σ)
      (P.cong (λ t → wsum W σ + a * t) (P.trans ts (tsum-allFin m))))

  ------------------------------------------------------------------
  -- The word σ₀ with δ(j, σ₀ⱼ) = i₀.

  σ₀f : Fin m → Fin m
  σ₀f j = Fin.fromℕ< (δ< m (toℕ j) i₀ (toℕ<n j) i₀<m)

  σ₀ : Vec (Fin m) m
  σ₀ = tabulate σ₀f

  toℕσ₀f : ∀ j → toℕ (σ₀f j) ≡ δ m (toℕ j) i₀
  toℕσ₀f j = toℕ-fromℕ< (δ< m (toℕ j) i₀ (toℕ<n j) i₀<m)

  δσ₀ : ∀ j → δ m (toℕ j) (toℕ (lookup σ₀ j)) ≡ i₀
  δσ₀ j = P.trans (P.cong (δ m (toℕ j)) (P.trans (P.cong toℕ (lookup∘tabulate σ₀f j)) (toℕσ₀f j))) (δ-δ m (toℕ j) i₀ (toℕ<n j) i₀<m)

  σ₀f-inj : ∀ x y → σ₀f x ≡ σ₀f y → x ≡ y
  σ₀f-inj x y e = toℕ-injective (δ-injˡ m i₀ (toℕ x) (toℕ y) i₀<m (toℕ<n x) (toℕ<n y)
    (P.trans (P.sym (toℕσ₀f x)) (P.trans (P.cong toℕ e) (toℕσ₀f y))))

  Fresh-tab : ∀ {n} (b : Fin m) (g : Fin n → Fin m) → (∀ i → b ≢ g i) → Fresh b (tabulate g)
  Fresh-tab {zero} b g h = tt
  Fresh-tab {suc n} b g h = h Fin.zero , Fresh-tab b (λ i → g (Fin.suc i)) (λ i → h (Fin.suc i))

  Dist-tab : ∀ {n} (g : Fin n → Fin m) → (∀ x y → g x ≡ g y → x ≡ y) → Distinct (tabulate g)
  Dist-tab {zero} g inj = tt
  Dist-tab {suc n} g inj = Fresh-tab (g Fin.zero) (λ i → g (Fin.suc i)) noZ
    , Dist-tab (λ i → g (Fin.suc i)) (λ x y e → suc-injective (inj (Fin.suc x) (Fin.suc y) e))
    where
    noZ : ∀ i → g Fin.zero ≢ g (Fin.suc i)
    noZ i e with inj _ _ e
    ... | ()

  ------------------------------------------------------------------
  -- The term of σ₀ has valuation exactly wᵢ₀.

  Ex-≈ : ∀ {n x y} → x ≈ y → Ex n x → Ex n y
  Ex-≈ e (z , h , nz) = z , trans (sym e) h , nz

  Ex1 : Ex 0 1#
  Ex1 = 1# , sym (*-identityˡ 1#) , p∤1

  ExNeg1 : Ex 0 (- 1#)
  ExNeg1 = - 1# , sym (*-identityʳ _) , λ { (y , e) → p∤1 (- y ,
    trans (solve 1 (λ o → o := :- (:- o)) refl 1#) (trans (-‿cong e) (solve 2 (λ y p → :- (y :* p) := (:- y) :* p) refl y p))) }

  Exε : Ex 0 (ε σ₀)
  Exε with ε-unit σ₀ (Dist-tab σ₀f σ₀f-inj)
  ... | inj₁ e = Ex-≈ {0} {1#} {ε σ₀} (sym e) Ex1
  ... | inj₂ e = Ex-≈ {0} { - 1# } {ε σ₀} (sym e) ExNeg1

  ε≉0 : ¬ ε σ₀ ≈ 0#
  ε≉0 e0 with Exε
  ... | y , e , ny = ny (0# , trans (trans (sym (*-identityʳ y)) (trans (sym e) e0)) (sym (zeroˡ p)))

  term-ex : ∀ {d} (ω′ : Fin d → Fin m → ℕ) (rs : Vec (Row m) d) (σ : Vec (Fin m) d) →
    (∀ i → Ex (ω′ i (lookup σ i)) (lookup rs i (lookup σ i))) → Ex (wsum ω′ σ) (term rs σ)
  term-ex {zero} ω′ [] [] h = Ex1
  term-ex {suc d} ω′ (r ∷ rs) (k ∷ σ) h = PV.Ex-* euclid {ω′ Fin.zero k} {wsum (λ i → ω′ (Fin.suc i)) σ} {r k} {term rs σ} (h Fin.zero) (term-ex (λ i → ω′ (Fin.suc i)) rs σ (λ i → h (Fin.suc i)))

  ts₀ : tsum σ₀ ≡ tsum (allFin m)
  ts₀ with sum-or-zero σ₀
  ... | inj₁ e = ⊥-elim (ε≉0 e)
  ... | inj₂ t = t

  E₀ : wsum ω σ₀ ≡ w i₀
  E₀ = NP.*-cancelˡ-≡ _ _ m (P.trans (mE σ₀ ts₀) (wsum-const (w i₀) W σ₀ (λ i → P.cong w (δσ₀ i))))

  term₀ : Ex (w i₀) (ε σ₀ · term Rs σ₀)
  term₀ = castEx {0 + wsum ω σ₀} {w i₀} {ε σ₀ · term Rs σ₀} (E₀) P.refl (PV.Ex-* euclid {0} {wsum ω σ₀} {ε σ₀} {term Rs σ₀} Exε
    (term-ex ω Rs σ₀ (λ i → castEx {ω i (lookup σ₀ i)} {ω i (lookup σ₀ i)} {entry U F₁ F₂ m (toℕ i) (toℕ (lookup σ₀ i))} {lookup Rs i (lookup σ₀ i)} P.refl (P.sym (rowOK i (lookup σ₀ i)))
      (entry-Ex (toℕ i) (toℕ (lookup σ₀ i)) (toℕ<n i) (toℕ<n (lookup σ₀ i)) (δσ₀ i)))))

  ------------------------------------------------------------------
  -- The other terms.

  entryB′ : ∀ i k → B (ω i k) (lookup Rs i k)
  entryB′ i k = castB {ω i k} {ω i k} {entry U F₁ F₂ m (toℕ i) (toℕ k)} {lookup Rs i k} P.refl (P.sym (rowOK i k))
    (entry-B (toℕ i) (toℕ k) (toℕ<n i) (toℕ<n k))

  termB : ∀ σ → B (wsum ω σ) (term Rs σ)
  termB σ = castB {weightSum gr ω σ} {wsum ω σ} (ws≡ ω σ) P.refl (term-graded gr ω Rs σ (λ i → entryB′ i (lookup σ i)))

  σ≡σ₀ : ∀ σ → (∀ i → δ m (toℕ i) (toℕ (lookup σ i)) ≡ i₀) → σ ≡ σ₀
  σ≡σ₀ σ all = P.trans (P.sym (tabulate∘lookup σ)) (tabulate-cong (λ i → toℕ-injective
    (δ-inj m (toℕ i) _ _ (toℕ<n (lookup σ i)) (toℕ<n (σ₀f i))
      (P.trans (all i) (P.sym (P.trans (P.cong (δ m (toℕ i)) (toℕσ₀f i)) (δ-δ m (toℕ i) i₀ (toℕ<n i) i₀<m)))))))

  big : ∀ σ → σ ≢ σ₀ → tsum σ ≡ tsum (allFin m) → suc (w i₀) ≤ wsum ω σ
  big σ ne ts with all? (λ i → δ m (toℕ i) (toℕ (lookup σ i)) NP.≟ i₀)
  ... | yes all = ⊥-elim (ne (σ≡σ₀ σ all))
  ... | no n with ¬∀⇒∃¬ m _ (λ i → δ m (toℕ i) (toℕ (lookup σ i)) NP.≟ i₀) n
  ...   | i , ¬e = NP.*-cancelˡ-< m _ _ (P.subst (m * w i₀ <_) (P.sym (mE σ ts))
    (wsum-strict (w i₀) W σ (λ j → min _ (δ< m (toℕ j) _ (toℕ<n j) (toℕ<n (lookup σ j))))
      (i , NP.≤∧≢⇒< (min _ (δ< m (toℕ i) _ (toℕ<n i) (toℕ<n (lookup σ i))))
        (λ eq → ¬e (P.sym (winj i₀ _ i₀<m (δ< m (toℕ i) _ (toℕ<n i) (toℕ<n (lookup σ i))) eq))))))

  rest : ∀ σ → σ ≢ σ₀ → B (suc (w i₀)) (ε σ · term Rs σ)
  rest σ ne with sum-or-zero σ
  ... | inj₁ e0 = PV.B-cong euclid {suc (w i₀)} {0#} {ε σ · term Rs σ} (sym (trans (*-congʳ e0) (zeroˡ _))) (PV.B-zero euclid {suc (w i₀)})
  ... | inj₂ ts = PV.B-* euclid {0} {suc (w i₀)} (ε-graded gr σ) (PV.B-≤ euclid (big σ ne ts) (termB σ))

  -- The determinant of the norm matrix is not divisible by p^(w i₀ + 1).
  det-not : ¬ B (suc (w i₀)) (det (M {m} U F₁ F₂))
  det-not = box-not gr {suc (w i₀)} (λ σ → ε σ · term Rs σ) σ₀ rest (PV.Ex-notB euclid {w i₀} {ε σ₀ · term Rs σ₀} term₀)

  det-nonzero : ¬ det (M {m} U F₁ F₂) ≈ 0#
  det-nonzero e = det-not (PV.B-cong euclid {suc (w i₀)} {0#} {det (M {m} U F₁ F₂)} (sym e) (PV.B-zero euclid {suc (w i₀)}))

  -- Every term lies in (p^(w i₀)), so the determinant does.
  det-B : B (w i₀) (det (M {m} U F₁ F₂))
  det-B = box-graded gr {w i₀} (λ σ → ε σ · term Rs σ) each
    where
    low : ∀ σ → tsum σ ≡ tsum (allFin m) → w i₀ ≤ wsum ω σ
    low σ ts = NP.*-cancelˡ-≤ m (P.subst (m * w i₀ ≤_) (P.sym (mE σ ts))
      (wsum-lower (w i₀) W σ (λ j → min _ (δ< m (toℕ j) _ (toℕ<n j) (toℕ<n (lookup σ j))))))
    each : ∀ σ → B (w i₀) (ε σ · term Rs σ)
    each σ with sum-or-zero σ
    ... | inj₁ e0 = PV.B-cong euclid {w i₀} {0#} {ε σ · term Rs σ} (sym (trans (*-congʳ e0) (zeroˡ _))) (PV.B-zero euclid {w i₀})
    ... | inj₂ ts = PV.B-* euclid {0} {w i₀} (ε-graded gr σ) (PV.B-≤ euclid (low σ ts) (termB σ))

  -- The p-adic valuation of the determinant is exactly w i₀.
  det-Ex : Ex (w i₀) (det (M {m} U F₁ F₂))
  det-Ex = proj₁ det-B , proj₂ det-B , λ { (z , yz) → det-not (z ,
    trans (proj₂ det-B) (trans (*-congʳ yz) (*-assoc z p (pp (w i₀))))) }
