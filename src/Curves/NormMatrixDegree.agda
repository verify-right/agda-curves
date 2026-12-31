{-# OPTIONS --safe --without-K #-}
-- The exact degree of the norm determinant `Curves.NormMatrix.M` over F[x], by a leading-term argument.
--
-- Setting. F is a field with decidable equality, m = m′ + 1, a ∈ ℕ, U₀, …, U_{m−1}, F₂ ∈ F[x], F₁ = 1.
-- Put wᵢ = m·Dᵢ + a·i. Assume
--   * F₂ has degree exactly a;
--   * deg Uᵢ ≤ Dᵢ for i < m, and U_{i₀} has degree exactly D_{i₀};
--   * wᵢ ≤ w_{i₀} for every i < m with Uᵢ ≠ 0, and wᵢ = wᵢ′ implies i = i′.
-- Then det M(U, 1, F₂) has degree exactly w_{i₀} (`det-degree`).
--
-- Proof. The dual of `Curves.ValuationDeterminant`, with degree upper bounds in place of p-adic lower bounds.
-- The entry (j, k) has degree at most e = D_δ + a·lap with δ = (j − k) mod m, and m·e + a·j = w_δ + a·k.
-- A word σ with ε σ ≠ 0 uses the letters 0, …, m−1 once (`Curves.WordSums.sum-or-zero`), so
-- m·Σⱼ e(j, σⱼ) = Σⱼ w_{δ(j,σⱼ)}. If every entry on σ is non-zero this is ≤ m·w_{i₀}, with equality only for the
-- word σ₀ with δ(j, σ₀ⱼ) = i₀ for all j; a word with a zero entry contributes 0. So every term but that of σ₀
-- has degree < w_{i₀}, and the term of σ₀ is ±∏ U_{i₀}·(1 or F₂) of degree exactly w_{i₀}.
-- Client: `Curves.SuperellipticNormDegree` (deg N(g) = pole order of g at infinity).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. IV, §1 (degree of a product over an integral domain).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Data.Product.Base using (∃)
module Curves.NormMatrixDegree {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField using (polyRing; Poly; _≈ₚ_; _*ₚ_; const; coeff; coeffs; at)
open import Algebra.Polynomial.DegreeBound isField as DB using (Below; below; vanish; below-mono; below-cong; below-+; below-neg; below-*)
open import Algebra.Polynomial.Degree isField _≟_ using (Degree; degree-at; leading; above; degree-cong; view; zero-poly; degree)
open DB.Decidable _≟_ using (degree-below; degree-+; degree-neg; module Field)
open Field inverse using (integral)
open import Algebra.Polynomial.Degree isField _≟_ using (module Domain)
open Domain integral using (degree-*)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _<_; _≤_)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using () renaming (solve to nsolve; _:+_ to _⊕′_; _:*_ to _⊗′_; _:=_ to _≐_)
open import Data.Fin.Base as Fin using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n; toℕ-injective; suc-injective; fromℕ<-toℕ; toℕ-fromℕ<; all?; ¬∀⇒∃¬)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate; allFin)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate∘lookup; tabulate-cong)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using ([]; _∷_)
open import Relation.Nullary using (¬_; Dec; yes; no; ¬?)
import Relation.Binary.PropositionalEquality as P

private
  C = polyRing
  module C = CommutativeRing C
open C using (_≈_; 0#; 1#) renaming (_*_ to _·_; _+_ to _⊞_)

open import Curves.CyclicIndex
open import Curves.WeightSums
open import Curves.WordSums C
open import Curves.NormMatrix C using (M; entry; entry-ge; entry-lt)
import Curves.GradedDeterminant C as GD
open import Matrix.Determinant.Base C using (Row; term; det; box)
open import Matrix.Determinant.Sign C using (ε)
open import Algebra.Properties.CommutativeMonoid.Sum C.+-commutativeMonoid using (sum)

------------------------------------------------------------------------
-- Degree bounds `deg x ≤ n` form a grading.

Bd : ℕ → Poly → Set
Bd n x = Below x (suc n)

grading : GD.Grading _
grading = record
  { B = Bd
  ; B-cong = below-cong
  ; B-zero = below λ i _ → P.refl
  ; B-+ = below-+
  ; B-neg = below-neg
  ; B-* = λ {a} {b} {x} {y} bx by → P.subst (Below (x *ₚ y)) (NP.+-suc a b) (below-* bx by)
  ; B-one = below λ { zero () ; (suc i) _ → P.refl }
  }

private
  -- Sums of polynomials of degree < n, with one summand of degree exactly n.
  sum-below : ∀ {n N} (g : Fin N → Poly) → (∀ i → Below (g i) n) → Below (sum g) n
  sum-below {N = zero} g h = below λ i _ → P.refl
  sum-below {N = suc N} g h = below-+ (h Fin.zero) (sum-below (λ i → g (Fin.suc i)) (λ i → h (Fin.suc i)))

  box-below : ∀ {n m d} (F : Vec (Fin m) d → Poly) → (∀ σ → Below (F σ) n) → Below (box F) n
  box-below {d = zero} F h = h []
  box-below {d = suc d} F h = sum-below _ (λ a → box-below (λ v → F (a ∷ v)) (λ v → h (a ∷ v)))

  +-comm-deg : ∀ {x y n} → Degree (x ⊞ y) n → Degree (y ⊞ x) n
  +-comm-deg {x} {y} = degree-cong (C.+-comm x y)

  sum-degree : ∀ {n N} (g : Fin N → Poly) (b : Fin N) → (∀ a → a P.≢ b → Below (g a) n) → Degree (g b) n →
    Degree (sum g) n
  sum-degree {N = suc N} g Fin.zero rest db =
    degree-+ db (sum-below (λ a → g (Fin.suc a)) (λ a → rest (Fin.suc a) (λ ())))
  sum-degree {N = suc N} g (Fin.suc b) rest db = +-comm-deg {sum (λ a → g (Fin.suc a))} {g Fin.zero}
    (degree-+ (sum-degree (λ a → g (Fin.suc a)) b (λ a ne → rest (Fin.suc a) (λ eq → ne (suc-injective eq))) db)
      (rest Fin.zero (λ ())))

  box-degree : ∀ {n m d} (F : Vec (Fin m) d → Poly) (τ : Vec (Fin m) d) → (∀ σ → σ P.≢ τ → Below (F σ) n) →
    Degree (F τ) n → Degree (box F) n
  box-degree {d = zero} F [] rest dt = dt
  box-degree {d = suc d} F (b ∷ τ) rest dt = sum-degree _ b
    (λ a ne → box-below _ (λ v → rest (a ∷ v) (λ eq → ne (P.cong Data.Vec.Base.head eq))))
    (box-degree (λ v → F (b ∷ v)) τ (λ v ne → rest (b ∷ v) (λ eq → ne (P.cong Data.Vec.Base.tail eq))) dt)
    where import Data.Vec.Base

  -- A term with a zero entry is zero.
  term-zero : ∀ {m d} (rs : Vec (Row m) d) (σ : Vec (Fin m) d) (i : Fin d) →
    lookup rs i (lookup σ i) ≈ 0# → term rs σ ≈ 0#
  term-zero (r ∷ rs) (a ∷ σ) Fin.zero z = C.trans (C.*-congʳ {term rs σ} z) (C.zeroˡ (term rs σ))
  term-zero (r ∷ rs) (a ∷ σ) (Fin.suc i) z = C.trans (C.*-congˡ {r a} (term-zero rs σ i z)) (C.zeroʳ (r a))

  zeroDec : ∀ x → Dec (x ≈ 0#)
  zeroDec x with view x
  ... | zero-poly z = yes z
  ... | degree _ D _ = no λ z → leading D (at z _)

module _ (m′ a : ℕ) (D : ℕ → ℕ) (U : ℕ → Poly) (F₂ : Poly) (i₀ : ℕ)
  (F₂deg : Degree F₂ a)
  (Ub : ∀ i → i < suc m′ → Bd (D i) (U i)) (U₀ : Degree (U i₀) (D i₀)) (i₀<m : i₀ < suc m′)
  (w : ℕ → ℕ) (w≡ : ∀ i → w i ≡ suc m′ * D i + a * i)
  (max : ∀ i → i < suc m′ → ¬ U i ≈ 0# → w i ≤ w i₀)
  (winj : ∀ i i′ → i < suc m′ → i′ < suc m′ → w i ≡ w i′ → i ≡ i′)
  where

  private
    m : ℕ
    m = suc m′

    F₁ : Poly
    F₁ = 1#

    castB : ∀ {n n′ x y} → n ≡ n′ → x ≡ y → Bd n x → Bd n′ y
    castB P.refl P.refl b = b

    castD : ∀ {n n′ x y} → n ≡ n′ → x ≡ y → Degree x n → Degree y n′
    castD P.refl P.refl e = e

    one-deg : Degree 1# 0
    one-deg = degree-at nontrivial (λ { (suc n) _ → P.refl })

    expo : ℕ → ℕ → ℕ
    expo j k = D (δ m j k) + a * lap j k

    expo-ge : ∀ j k → k ≤ j → expo j k ≡ D (j ∸ k)
    expo-ge j k h = P.trans (P.cong₂ (λ x l → D x + a * l) (δ-ge m j k h) (lap-ge j k h))
      (P.trans (P.cong (D (j ∸ k) +_) (NP.*-zeroʳ a)) (NP.+-identityʳ _))

    expo-lt : ∀ j k → ¬ k ≤ j → expo j k ≡ D (j + m ∸ k) + a
    expo-lt j k h = P.trans (P.cong₂ (λ x l → D x + a * l) (δ-lt m j k h) (lap-lt j k h))
      (P.cong (D (j + m ∸ k) +_) (NP.*-identityʳ a))

    B₁ : Bd 0 F₁
    B₁ = GD.Grading.B-one grading

    B₂ : Bd a F₂
    B₂ = degree-below F₂deg

    open GD.Grading grading using (B-*)

    entry-B : ∀ j k → j < m → k < m → Bd (expo j k) (entry U F₁ F₂ m j k)
    entry-B j k j<m k<m = go (k NP.≤? j)
      where
      go : Dec (k ≤ j) → Bd (expo j k) (entry U F₁ F₂ m j k)
      go (yes h) = castB (P.trans (NP.+-identityʳ _) (P.sym (expo-ge j k h))) (P.sym (entry-ge U F₁ F₂ m j k h))
        (B-* {D (j ∸ k)} {0} {U (j ∸ k)} {F₁} (Ub (j ∸ k) (NP.≤-<-trans (NP.m∸n≤m j k) j<m)) B₁)
      go (no h) = castB (P.sym (expo-lt j k h)) (P.sym (entry-lt U F₁ F₂ m j k h))
        (B-* {D (j + m ∸ k)} {a} {U (j + m ∸ k)} {F₂} (Ub (j + m ∸ k) (P.subst (_< m) (δ-lt m j k h) (δ< m j k j<m k<m))) B₂)

    entry-D : ∀ j k → δ m j k ≡ i₀ → Degree (entry U F₁ F₂ m j k) (expo j k)
    entry-D j k d = go (k NP.≤? j)
      where
      go : Dec (k ≤ j) → Degree (entry U F₁ F₂ m j k) (expo j k)
      go (yes h) = castD (P.trans (P.cong (_+ 0) (P.cong D i₀≡)) (P.trans (NP.+-identityʳ _) (P.sym (expo-ge j k h))))
        (P.trans (P.cong (λ t → U t · F₁) i₀≡) (P.sym (entry-ge U F₁ F₂ m j k h)))
        (degree-* U₀ one-deg)
        where i₀≡ : i₀ ≡ j ∸ k
              i₀≡ = P.trans (P.sym d) (δ-ge m j k h)
      go (no h) = castD (P.trans (P.cong (_+ a) (P.cong D i₀≡)) (P.sym (expo-lt j k h)))
        (P.trans (P.cong (λ t → U t · F₂) i₀≡) (P.sym (entry-lt U F₁ F₂ m j k h)))
        (degree-* U₀ F₂deg)
        where i₀≡ : i₀ ≡ j + m ∸ k
              i₀≡ = P.trans (P.sym d) (δ-lt m j k h)

    -- A non-zero entry has a non-zero U_δ.
    entry-U : ∀ j k → ¬ entry U F₁ F₂ m j k ≈ 0# → ¬ U (δ m j k) ≈ 0#
    entry-U j k nz z = go (k NP.≤? j)
      where
      go : Dec (k ≤ j) → ⊥
      go (yes h) = nz (C.trans (C.reflexive (entry-ge U F₁ F₂ m j k h))
        (C.trans (C.*-congʳ {F₁} (C.trans (C.reflexive (P.cong U (P.sym (δ-ge m j k h)))) z)) (C.zeroˡ F₁)))
      go (no h) = nz (C.trans (C.reflexive (entry-lt U F₁ F₂ m j k h))
        (C.trans (C.*-congʳ {F₂} (C.trans (C.reflexive (P.cong U (P.sym (δ-lt m j k h)))) z)) (C.zeroˡ F₂)))

    J : ∀ j k → k < m → m * expo j k + a * j ≡ w (δ m j k) + a * k
    J j k k<m = P.trans (nsolve 5 (λ m vd a l j → m ⊗′ (vd ⊕′ a ⊗′ l) ⊕′ a ⊗′ j ≐ m ⊗′ vd ⊕′ a ⊗′ (j ⊕′ m ⊗′ l)) P.refl m (D d) a l j)
      (P.trans (P.cong (λ t → m * D d + a * t) (P.sym (δ-spec m j k k<m)))
        (P.trans (nsolve 5 (λ m vd a k d → m ⊗′ vd ⊕′ a ⊗′ (k ⊕′ d) ≐ (m ⊗′ vd ⊕′ a ⊗′ d) ⊕′ a ⊗′ k) P.refl m (D d) a k d)
          (P.cong (_+ a * k) (P.sym (w≡ d)))))
      where d = δ m j k
            l = lap j k

    ω : Fin m → Fin m → ℕ
    ω i k = expo (toℕ i) (toℕ k)

    W : Fin m → Fin m → ℕ
    W i k = w (δ m (toℕ i) (toℕ k))

    Rs : Vec (Row m) m
    Rs = tabulate (M {m} U F₁ F₂)

    ws≡ : ∀ {d} (ω′ : Fin d → Fin m → ℕ) (σ : Vec (Fin m) d) → GD.weightSum grading ω′ σ ≡ wsum ω′ σ
    ws≡ {zero} ω′ [] = P.refl
    ws≡ {suc d} ω′ (k ∷ σ) = P.cong (ω′ Fin.zero k +_) (ws≡ (λ i → ω′ (Fin.suc i)) σ)

    rowOK : ∀ i k → lookup Rs i k ≡ entry U F₁ F₂ m (toℕ i) (toℕ k)
    rowOK i k = P.cong (λ r → r k) (lookup∘tabulate (M {m} U F₁ F₂) i)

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
    -- The term of σ₀ has degree exactly w i₀.

    neg-one-deg : Degree (C.- 1#) 0
    neg-one-deg = degree-neg one-deg

    Dε : Degree (ε σ₀) 0
    Dε with ε-unit σ₀ (Dist-tab σ₀f σ₀f-inj)
    ... | inj₁ e = degree-cong (C.sym e) one-deg
    ... | inj₂ e = degree-cong (C.sym e) neg-one-deg

    term-D : ∀ {d} (ω′ : Fin d → Fin m → ℕ) (rs : Vec (Row m) d) (σ : Vec (Fin m) d) →
      (∀ i → Degree (lookup rs i (lookup σ i)) (ω′ i (lookup σ i))) → Degree (term rs σ) (wsum ω′ σ)
    term-D {zero} ω′ [] [] h = one-deg
    term-D {suc d} ω′ (r ∷ rs) (k ∷ σ) h = degree-* (h Fin.zero) (term-D (λ i → ω′ (Fin.suc i)) rs σ (λ i → h (Fin.suc i)))

    ε≉0 : ¬ ε σ₀ ≈ 0#
    ε≉0 z = leading Dε (at z 0)

    ts₀ : tsum σ₀ ≡ tsum (allFin m)
    ts₀ with sum-or-zero σ₀
    ... | inj₁ e = ⊥-elim (ε≉0 e)
    ... | inj₂ t = t

    E₀ : wsum ω σ₀ ≡ w i₀
    E₀ = NP.*-cancelˡ-≡ _ _ m (P.trans (mE σ₀ ts₀) (wsum-const (w i₀) W σ₀ (λ i → P.cong w (δσ₀ i))))

    term₀ : Degree (ε σ₀ · term Rs σ₀) (w i₀)
    term₀ = castD E₀ P.refl (degree-* Dε (term-D ω Rs σ₀ (λ i → castD P.refl (P.sym (rowOK i (lookup σ₀ i)))
      (entry-D (toℕ i) (toℕ (lookup σ₀ i)) (δσ₀ i)))))

    ------------------------------------------------------------------
    -- The other terms have degree < w i₀.

    entryB′ : ∀ i k → Bd (ω i k) (lookup Rs i k)
    entryB′ i k = castB P.refl (P.sym (rowOK i k)) (entry-B (toℕ i) (toℕ k) (toℕ<n i) (toℕ<n k))

    termB : ∀ σ → Bd (wsum ω σ) (term Rs σ)
    termB σ = castB (ws≡ ω σ) P.refl (GD.term-graded grading ω Rs σ (λ i → entryB′ i (lookup σ i)))

    σ≡σ₀ : ∀ σ → (∀ i → δ m (toℕ i) (toℕ (lookup σ i)) ≡ i₀) → σ ≡ σ₀
    σ≡σ₀ σ all = P.trans (P.sym (tabulate∘lookup σ)) (tabulate-cong (λ i → toℕ-injective
      (δ-inj m (toℕ i) _ _ (toℕ<n (lookup σ i)) (toℕ<n (σ₀f i))
        (P.trans (all i) (P.sym (P.trans (P.cong (δ m (toℕ i)) (toℕσ₀f i)) (δ-δ m (toℕ i) i₀ (toℕ<n i) i₀<m)))))))

    -- Along a word with non-zero entries, wsum ω σ < w i₀ unless σ = σ₀.
    small : ∀ σ → σ ≢ σ₀ → tsum σ ≡ tsum (allFin m) → (∀ i → ¬ lookup Rs i (lookup σ i) ≈ 0#) → suc (wsum ω σ) ≤ w i₀
    small σ ne ts nz with all? (λ i → δ m (toℕ i) (toℕ (lookup σ i)) NP.≟ i₀)
    ... | yes all = ⊥-elim (ne (σ≡σ₀ σ all))
    ... | no n with ¬∀⇒∃¬ m _ (λ i → δ m (toℕ i) (toℕ (lookup σ i)) NP.≟ i₀) n
    ...   | i , ¬e = NP.*-cancelˡ-< m _ _ (P.subst (_< m * w i₀) (P.sym (mE σ ts))
      (upper {m} {W} {σ} (λ j → le j) (i , NP.≤∧≢⇒< (le i) (λ eq → ¬e (winj _ i₀ (δ<′ i) i₀<m eq)))))
      where
      δ<′ : ∀ j → δ m (toℕ j) (toℕ (lookup σ j)) < m
      δ<′ j = δ< m (toℕ j) _ (toℕ<n j) (toℕ<n (lookup σ j))
      le : ∀ j → W j (lookup σ j) ≤ w i₀
      le j = max _ (δ<′ j) (entry-U (toℕ j) (toℕ (lookup σ j))
        (λ z → nz j (C.trans (C.reflexive (rowOK j (lookup σ j))) z)))
      -- Σ of m numbers ≤ t, one of them < t, is < m·t.
      upper : ∀ {d} {V : Fin d → Fin m → ℕ} {τ : Vec (Fin m) d} → (∀ j → V j (lookup τ j) ≤ w i₀) →
        Σ (Fin d) (λ j → V j (lookup τ j) < w i₀) → wsum V τ < d * w i₀
      upper {suc d} {V} {k ∷ τ} h (Fin.zero , lt) = NP.+-mono-<-≤ lt (lower {d} {λ i → V (Fin.suc i)} {τ} (λ j → h (Fin.suc j)))
        where
        lower : ∀ {d} {V : Fin d → Fin m → ℕ} {τ : Vec (Fin m) d} → (∀ j → V j (lookup τ j) ≤ w i₀) → wsum V τ ≤ d * w i₀
        lower {zero} {V} {[]} h = ℕ.z≤n
        lower {suc d} {V} {k ∷ τ} h = NP.+-mono-≤ (h Fin.zero) (lower {d} {λ i → V (Fin.suc i)} {τ} (λ j → h (Fin.suc j)))
      upper {suc d} {V} {k ∷ τ} h (Fin.suc j , lt) = NP.+-mono-≤-< (h Fin.zero) (upper {d} {λ i → V (Fin.suc i)} {τ} (λ j → h (Fin.suc j)) (j , lt))

    rest : ∀ σ → σ ≢ σ₀ → Below (ε σ · term Rs σ) (w i₀)
    rest σ ne with sum-or-zero σ
    ... | inj₁ e0 = zeroB (C.trans (C.*-congʳ {term Rs σ} e0) (C.zeroˡ (term Rs σ)))
      where zeroB : ∀ {x} → x ≈ 0# → Below x (w i₀)
            zeroB z = below-cong (C.sym z) (below λ i _ → P.refl)
    ... | inj₂ ts with all? (λ i → ¬? (zeroDec (lookup Rs i (lookup σ i))))
    ...   | no some with ¬∀⇒∃¬ m _ (λ i → ¬? (zeroDec (lookup Rs i (lookup σ i)))) some
    ...     | i , z = below-cong (C.sym (C.trans (C.*-congˡ {ε σ} (term-zero Rs σ i (decidable-stable (zeroDec _) z))) (C.zeroʳ (ε σ))))
                (below λ i _ → P.refl)
      where open import Relation.Nullary.Decidable using (decidable-stable)
    rest σ ne | inj₂ ts | yes nz = below-mono (small σ ne ts nz)
      (P.subst (Below (ε σ · term Rs σ)) P.refl (GD.Grading.B-* grading {0} {wsum ω σ} (GD.ε-graded grading σ) (termB σ)))

  -- The determinant of the norm matrix has degree exactly w i₀.
  det-degree : Degree (det (M {suc m′} U 1# F₂)) (w i₀)
  det-degree = box-degree (λ σ → ε σ · term Rs σ) σ₀ rest term₀
