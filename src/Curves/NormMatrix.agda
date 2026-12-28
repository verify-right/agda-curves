{-# OPTIONS --safe --without-K #-}
-- The norm matrix of multiplication by V = Σ_{i<m} U_i Zⁱ on C[Z]/(F₁·Zᵐ − F₂).
--
-- Setting. C is a commutative ring, U_0, …, U_{m−1} ∈ C and F₁, F₂ ∈ C. Let Z be an element with F₁·Zᵐ = F₂. In the
-- basis 1, Z, …, Z^{m−1}, multiplication by V = Σ U_i Zⁱ has the matrix with entry (j, k) equal to the coefficient of
-- Z^j in V·Z^k, multiplied by F₁ to clear denominators:
--     M_{jk} = U_{j−k}·F₁         if k ≤ j,
--     M_{jk} = U_{j+m−k}·F₂       if j < k.
-- (Zᵐ = F₂/F₁ moves the terms Z^{i+k}, i + k ≥ m, down.)
--
-- Result (`null-row`, `det-zero`). Let w ∈ C with F₂ = F₁·wᵐ. The row vector r = (w^j)_j satisfies
--     Σ_j r_j·M_{jk} = F₁·w^k·Σ_i U_i wⁱ.
-- Hence if Σ_i U_i wⁱ = 0 then r·M = 0, and multiplying with the adjugate (A·adj A = det A·I, `Matrix.Adjugate`) gives
-- det M·r_k = 0 for every k; with k = 0, r₀ = 1, so det M = 0.
-- The substitution step: in R[X][Y] with Y ↦ X^q, F₁ = f(X), F₂ = f(Y) and w = f^E satisfy F₂(X, X^q) = f^q = f·(f^E)^m
-- when q = mE + 1 (`Curves.StepanovNorm`).
--
-- Reference: the norm of V ∈ L = K[Z]/(Zᵐ − a) is the determinant of its multiplication matrix, N(V) = det M_V; this is
-- the standard characterization used for Kummer extensions (S. Lang, Algebra, Ch. VI, §5, norm and trace via
-- the regular representation).
open import Algebra.Bundles using (CommutativeRing)
module Curves.NormMatrix {c ℓ} (C : CommutativeRing c ℓ) where

open CommutativeRing C hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _≤_)
import Data.Nat.Properties as ℕP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base as Fin using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n; _≟_)
open import Data.Nat.Properties using (_≤?_)
open import Data.Product.Base using (∃; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; ¬_)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; sum-replicate-zero; ∑-comm)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum; *-distribʳ-sum)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _·_; I)
open import Matrix.Adjugate C using (adj; adjugate-diagonal; adjugate-off)
open import Matrix.Determinant C using (det)
open import Ring.IntegerSolver C using (solve; _:=_; _:+_; _:*_)

------------------------------------------------------------------------
-- Sums over {0, …, n − 1} and powers.

ΣN : ℕ → (ℕ → Carrier) → Carrier
ΣN zero g = 0#
ΣN (suc n) g = g 0 + ΣN n (λ i → g (suc i))

ΣN-cong : ∀ n {g h} → (∀ i → i ℕ.< n → g i ≈ h i) → ΣN n g ≈ ΣN n h
ΣN-cong zero e = refl
ΣN-cong (suc n) e = +-cong (e 0 (ℕ.s≤s ℕ.z≤n)) (ΣN-cong n (λ i lt → e (suc i) (ℕ.s≤s lt)))

ΣN-split : ∀ a b g → ΣN (a ℕ.+ b) g ≈ ΣN a g + ΣN b (λ j → g (a ℕ.+ j))
ΣN-split zero b g = sym (+-identityˡ _)
ΣN-split (suc a) b g = trans (+-congˡ (ΣN-split a b (λ i → g (suc i))))
  (sym (+-assoc _ _ _))

sum-ΣN : ∀ n (g : ℕ → Carrier) → sum {n} (λ j → g (toℕ j)) ≈ ΣN n g
sum-ΣN zero g = refl
sum-ΣN (suc n) g = +-congˡ (sum-ΣN n (λ i → g (suc i)))

pw : Carrier → ℕ → Carrier
pw w zero = 1#
pw w (suc n) = w * pw w n

pw-+ : ∀ w a b → pw w (a ℕ.+ b) ≈ pw w a * pw w b
pw-+ w zero b = sym (*-identityˡ _)
pw-+ w (suc a) b = trans (*-congˡ (pw-+ w a b)) (sym (*-assoc _ _ _))

------------------------------------------------------------------------
-- The matrix.

entry : (U : ℕ → Carrier) (F₁ F₂ : Carrier) (m j k : ℕ) → Carrier
entry U F₁ F₂ m j k with k ≤? j
... | yes _ = U (j ∸ k) * F₁
... | no _ = U (j ℕ.+ m ∸ k) * F₂

entry-ge : ∀ U F₁ F₂ m j k → k ≤ j → entry U F₁ F₂ m j k ≡ U (j ∸ k) * F₁
entry-ge U F₁ F₂ m j k p with k ≤? j
... | yes _ = P.refl
... | no ¬p = ⊥-elim (¬p p)

entry-lt : ∀ U F₁ F₂ m j k → ¬ (k ≤ j) → entry U F₁ F₂ m j k ≡ U (j ℕ.+ m ∸ k) * F₂
entry-lt U F₁ F₂ m j k ¬p with k ≤? j
... | yes p = ⊥-elim (¬p p)
... | no _ = P.refl

-- The norm matrix.
M : ∀ {m} → (ℕ → Carrier) → Carrier → Carrier → Matrix m m
M {m} U F₁ F₂ j k = entry U F₁ F₂ m (toℕ j) (toℕ k)

------------------------------------------------------------------------
-- The row (w^j) times M.

ΣN-scale : ∀ n x (g : ℕ → Carrier) → ΣN n (λ j → x * g j) ≈ x * ΣN n g
ΣN-scale zero x g = sym (zeroʳ x)
ΣN-scale (suc n) x g = trans (+-cong refl (ΣN-scale n x (λ i → g (suc i)))) (sym (distribˡ x _ _))

private
  rot : ∀ j k t → j ℕ.+ (k ℕ.+ t) ≡ k ℕ.+ (t ℕ.+ j)
  rot = solve-∀

  idx-lt : ∀ j k t → (j ℕ.+ (k ℕ.+ t)) ∸ k ≡ t ℕ.+ j
  idx-lt j k t = P.trans (P.cong (_∸ k) (rot j k t)) (ℕP.m+n∸m≡n k (t ℕ.+ j))

-- Column k of r·M, with m = k + t.
null-term : ∀ U F₁ F₂ w k t → F₂ ≈ F₁ * pw w (k ℕ.+ t) →
  ΣN (k ℕ.+ t) (λ j → pw w j * entry U F₁ F₂ (k ℕ.+ t) j k) ≈ (F₁ * pw w k) * ΣN (t ℕ.+ k) (λ i → U i * pw w i)
null-term U F₁ F₂ w k t hF = begin
  ΣN (k ℕ.+ t) g
    ≈⟨ ΣN-split k t g ⟩
  ΣN k g + ΣN t (λ j → g (k ℕ.+ j))
    ≈⟨ +-cong (ΣN-cong k low) (ΣN-cong t high) ⟩
  ΣN k (λ j → x * (U (t ℕ.+ j) * pw w (t ℕ.+ j))) + ΣN t (λ j → x * (U j * pw w j))
    ≈⟨ +-cong (ΣN-scale k x _) (ΣN-scale t x _) ⟩
  x * ΣN k (λ j → U (t ℕ.+ j) * pw w (t ℕ.+ j)) + x * ΣN t (λ j → U j * pw w j)
    ≈⟨ +-comm _ _ ⟩
  x * ΣN t (λ j → U j * pw w j) + x * ΣN k (λ j → U (t ℕ.+ j) * pw w (t ℕ.+ j))
    ≈⟨ sym (distribˡ x _ _) ⟩
  x * (ΣN t (λ j → U j * pw w j) + ΣN k (λ j → U (t ℕ.+ j) * pw w (t ℕ.+ j)))
    ≈⟨ *-congˡ (sym (ΣN-split t k (λ i → U i * pw w i))) ⟩
  x * ΣN (t ℕ.+ k) (λ i → U i * pw w i) ∎
  where
  x = F₁ * pw w k
  g = λ j → pw w j * entry U F₁ F₂ (k ℕ.+ t) j k
  low : ∀ j → j ℕ.< k → g j ≈ x * (U (t ℕ.+ j) * pw w (t ℕ.+ j))
  low j j<k = begin
    pw w j * entry U F₁ F₂ (k ℕ.+ t) j k  ≡⟨ P.cong (pw w j *_) (entry-lt U F₁ F₂ (k ℕ.+ t) j k (λ k≤j → ℕP.<-irrefl P.refl (ℕP.<-≤-trans j<k k≤j))) ⟩
    pw w j * (U (j ℕ.+ (k ℕ.+ t) ∸ k) * F₂)  ≡⟨ P.cong (λ n → pw w j * (U n * F₂)) (idx-lt j k t) ⟩
    pw w j * (U (t ℕ.+ j) * F₂)              ≈⟨ *-congˡ (*-congˡ hF) ⟩
    pw w j * (U (t ℕ.+ j) * (F₁ * pw w (k ℕ.+ t)))
      ≈⟨ *-congˡ (*-congˡ (*-congˡ (pw-+ w k t))) ⟩
    pw w j * (U (t ℕ.+ j) * (F₁ * (pw w k * pw w t)))
      ≈⟨ solve 5 (λ pj u f pk pt → pj :* (u :* (f :* (pk :* pt))) := (f :* pk) :* (u :* (pt :* pj))) refl _ _ _ _ _ ⟩
    (F₁ * pw w k) * (U (t ℕ.+ j) * (pw w t * pw w j))
      ≈⟨ *-congˡ (*-congˡ (sym (pw-+ w t j))) ⟩
    x * (U (t ℕ.+ j) * pw w (t ℕ.+ j)) ∎
  high : ∀ j → j ℕ.< t → g (k ℕ.+ j) ≈ x * (U j * pw w j)
  high j _ = begin
    pw w (k ℕ.+ j) * entry U F₁ F₂ (k ℕ.+ t) (k ℕ.+ j) k  ≡⟨ P.cong (pw w (k ℕ.+ j) *_) (entry-ge U F₁ F₂ (k ℕ.+ t) (k ℕ.+ j) k (ℕP.m≤m+n k j)) ⟩
    pw w (k ℕ.+ j) * (U (k ℕ.+ j ∸ k) * F₁)  ≡⟨ P.cong (λ n → pw w (k ℕ.+ j) * (U n * F₁)) (ℕP.m+n∸m≡n k j) ⟩
    pw w (k ℕ.+ j) * (U j * F₁)              ≈⟨ *-congʳ (pw-+ w k j) ⟩
    (pw w k * pw w j) * (U j * F₁)
      ≈⟨ solve 4 (λ pk pj u f → (pk :* pj) :* (u :* f) := (f :* pk) :* (u :* pj)) refl _ _ _ _ ⟩
    x * (U j * pw w j) ∎

private
  null-row′ : ∀ m U F₁ F₂ w k t → k ℕ.+ t ≡ m → F₂ ≈ F₁ * pw w m →
    ΣN m (λ j → pw w j * entry U F₁ F₂ m j k) ≈ (F₁ * pw w k) * ΣN m (λ i → U i * pw w i)
  null-row′ m U F₁ F₂ w k t P.refl hF = P.subst (λ n → ΣN (k ℕ.+ t) (λ j → pw w j * entry U F₁ F₂ (k ℕ.+ t) j k) ≈ (F₁ * pw w k) * ΣN n (λ i → U i * pw w i))
    (ℕP.+-comm t k) (null-term U F₁ F₂ w k t hF)

-- Σ_j w^j·M_{jk} = F₁·w^k·Σ_i U_i wⁱ, when F₂ = F₁·wᵐ.
null-row : ∀ {m} U F₁ F₂ w (k : Fin m) → F₂ ≈ F₁ * pw w m →
  sum (λ j → pw w (toℕ j) * M U F₁ F₂ j k) ≈ (F₁ * pw w (toℕ k)) * ΣN m (λ i → U i * pw w i)
null-row {m} U F₁ F₂ w k hF with ℕP.m≤n⇒∃[o]m+o≡n (ℕP.<⇒≤ (toℕ<n k))
... | t , eq = trans (sum-ΣN m (λ j → pw w j * entry U F₁ F₂ m j (toℕ k))) (null-row′ m U F₁ F₂ w (toℕ k) t eq hF)

-- If Σ_i U_i wⁱ = 0 and F₂ = F₁·wᵐ then det M = 0.
det-zero : ∀ {m} U F₁ F₂ w → F₂ ≈ F₁ * pw w (suc m) → ΣN (suc m) (λ i → U i * pw w i) ≈ 0# →
  det (M {suc m} U F₁ F₂) ≈ 0#
det-zero {m} U F₁ F₂ w hF hS = begin
  det A                       ≈⟨ sym (adjugate-diagonal A Fin.zero) ⟩
  prod Fin.zero               ≈⟨ sym (*-identityˡ _) ⟩
  r Fin.zero * prod Fin.zero  ≈⟨ sym (trans (+-congˡ (trans (sum-cong-≋ rest0) (sum-replicate-zero m))) (+-identityʳ _)) ⟩
  sum (λ j → r j * prod j)    ≈⟨ swap ⟩
  0# ∎
  where
  A = M {suc m} U F₁ F₂
  r : Fin (suc m) → Carrier
  r j = pw w (toℕ j)
  prod : Fin (suc m) → Carrier
  prod j = (A · adj A) j Fin.zero
  rest0 : ∀ j → r (Fin.suc j) * prod (Fin.suc j) ≈ 0#
  rest0 j = trans (*-congˡ (adjugate-off A (Fin.suc j) Fin.zero (λ ()))) (zeroʳ _)
  a : Fin (suc m) → Carrier
  a l = adj A l Fin.zero
  col : ∀ l → sum (λ j → r j * A j l) ≈ 0#
  col l = trans (null-row U F₁ F₂ w l hF) (trans (*-congˡ hS) (zeroʳ _))
  swap : sum (λ j → r j * prod j) ≈ 0#
  swap = begin
    sum (λ j → r j * prod j)
      ≈⟨ sum-cong-≋ (λ j → *-distribˡ-sum {suc m} (r j) (λ l → A j l * a l)) ⟩
    sum (λ j → sum (λ l → r j * (A j l * a l)))
      ≈⟨ ∑-comm (λ j l → r j * (A j l * a l)) ⟩
    sum (λ l → sum (λ j → r j * (A j l * a l)))
      ≈⟨ sum-cong-≋ colzero ⟩
    sum {suc m} (λ l → 0#)
      ≈⟨ zsum ⟩
    0# ∎
    where
    zsum : sum {suc m} (λ l → 0#) ≈ 0#
    zsum = sum-replicate-zero (suc m)
    colzero : ∀ l → sum (λ j → r j * (A j l * a l)) ≈ 0#
    colzero l = begin
      sum (λ j → r j * (A j l * a l))   ≈⟨ sum-cong-≋ {suc m} (λ j → sym (*-assoc (r j) (A j l) (a l))) ⟩
      sum (λ j → (r j * A j l) * a l)   ≈⟨ sym (*-distribʳ-sum {suc m} (a l) (λ j → r j * A j l)) ⟩
      sum (λ j → r j * A j l) * a l     ≈⟨ trans (*-congʳ (col l)) (zeroˡ _) ⟩
      0# ∎
