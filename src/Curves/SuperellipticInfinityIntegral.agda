{-# OPTIONS --safe --without-K #-}
-- The valuation ring at P∞ in the basis bⱼ: z is integral at P∞ iff its coefficients aⱼ are integral at x = ∞.
--
-- For y^m = f(x), m ≥ 2, gcd(m, d) = 1, write z = Σ aⱼ bⱼ (`Curves.SuperellipticInfinityExpansion.expansion`).
--   `ord-expansion`   for z ≠ 0, ord z = m·ord∞ aⱼ + δⱼ for some aⱼ ≠ 0, and ord z ≤ m·ord∞ aⱼ + δⱼ for all aⱼ ≠ 0;
--   `integral→`       ord z ≥ 0 ⇒ ord∞ aⱼ ≥ 0 for every aⱼ ≠ 0;
--   `→integral`       ord∞ aⱼ ≥ 0 for every aⱼ ≠ 0 ⇒ ord z ≥ 0.
-- So O_P∞ = ⊕ⱼ O∞·bⱼ with O∞ the valuation ring of ord∞ on k(x): b₀, …, b_(m−1) is an integral basis at P∞.
-- Proof: the terms have pairwise distinct orders (`ord-term-distinct`), so ord z is their minimum
-- (`Curves.FractionLeadingFin.min-sum`), and 0 ≤ δⱼ < m.
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Prop. 3.7.3, Lemma 1.1.11.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.SuperellipticInfinityIntegral {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (n d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc (suc n)) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (zero; _*_; _≤_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (toℕ)
open import Data.Fin.Properties using (any?; toℕ-injective; toℕ<n)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; +≤+)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using ([])
open import Relation.Nullary using (¬_; Dec; yes; no; ¬?)
import Relation.Binary.PropositionalEquality as P
open import Algebra.Polynomial.Base isField using (_≈ₚ_; polyRing)
import Curves.TwoMapSuperelliptic as SS
open SS isField inverse nontrivial (suc n) d d>0 cop f₀ f₀-below using (valuation)
open import Curves.SuperellipticRing isField inverse nontrivial (suc n) d d>0 f₀ f₀-below using (_≋_; 0v; 1v; R)
open import Curves.SuperellipticFunctionField isField inverse nontrivial (suc n) d d>0 cop f₀ f₀-below
  using (Frac; num; _≈ᶠ_; _*ᶠ_; 0ᶠ; K; NonZero; *-NonZero; ord; ord-cong; dec-zero; one≉0)
open import Curves.SuperellipticDomain isField inverse nontrivial (suc n) d d>0 f₀ f₀-below renaming (ι to ιR) using ()
open import Curves.SuperellipticFunctionFieldTrace isField inverse nontrivial (suc n) d d>0 cop f₀ f₀-below
  using (module Q; emb)
open import Curves.SuperellipticInfinityBasis isField inverse nontrivial n d d>0 cop f₀ f₀-below using (b; b-NonZero)
open import Curves.SuperellipticDifferentInfinity n d cop using (m; defect; defect-<)
open import Curves.SuperellipticInfinityExpansion isField inverse nontrivial n d d>0 cop f₀ f₀-below
  using (acoef; expansion; emb-nz; ord-term; ord-term-distinct)
open import Curves.FractionLeadingFin R valuation dec-zero one≉0 using (nz-transfer; zero-sum; min-sum; MinOf)

private
  module PR = CommutativeRing polyRing
  module R = CommutativeRing R
  module KR = CommutativeRing K
  module S = +-*-Solver

open import Algebra.Properties.Monoid.Sum KR.+-monoid using () renaming (sum to sumK)

private
  g : Frac → Fin m → Frac
  g z j = emb (acoef z j) *ᶠ b (toℕ j)

  -- g j ≠ 0 iff aⱼ ≠ 0.
  nz-a : ∀ z j → NonZero (g z j) → Q.NonZero (acoef z j)
  nz-a z j ng h = ng (R.trans (R.*-congʳ {num (b (toℕ j))} (λ c → PR.trans (PR.*-congʳ {1v c} h) (PR.zeroˡ (1v c)))) (R.zeroˡ (num (b (toℕ j)))))

  a-nz : ∀ z j → Q.NonZero (acoef z j) → NonZero (g z j)
  a-nz z j na = *-NonZero {emb (acoef z j)} {b (toℕ j)} (emb-nz (acoef z j) na) (b-NonZero (toℕ j))

  distinct : ∀ z i j → i P.≢ j → NonZero (g z i) → NonZero (g z j) → ord (g z i) P.≢ ord (g z j)
  distinct z i j i≢j ni nj = ord-term-distinct (acoef z i) (acoef z j) (toℕ i) (toℕ j) (nz-a z i ni) (nz-a z j nj)
    (toℕ<n i) (toℕ<n j) (λ q → i≢j (toℕ-injective q))

  -- j-th term is zero, from a decision and the absence of non-zero terms.
  zero-at : ∀ z j → Dec (num (g z j) ≋ 0v) → ¬ Σ (Fin m) (λ i → NonZero (g z i)) → num (g z j) ≋ 0v
  zero-at z j (yes q) _ = q
  zero-at z j (no q) none = ⊥-elim (none (j , q))

  from-dec : ∀ z → NonZero z → Dec (Σ (Fin m) (λ j → NonZero (g z j))) → Σ (Fin m) (λ j → NonZero (g z j))
  from-dec z nz (yes w) = w
  from-dec z nz (no none) = ⊥-elim (nz-transfer {z} {0ᶠ} (KR.trans (expansion z) (zero-sum (g z) (λ j → zero-at z j (dec-zero (num (g z j))) none))) nz (λ _ → PR.refl))

  witness : ∀ z → NonZero z → Σ (Fin m) (λ j → NonZero (g z j))
  witness z nz = from-dec z nz (any? (λ j → ¬? (dec-zero (num (g z j)))))

ord-expansion : ∀ z → NonZero z →
  (∀ j → (na : Q.NonZero (acoef z j)) → ord z ℤ.≤ + m ℤ.* Q.ord (acoef z j) ℤ.+ + defect (toℕ j)) ×
  Σ (Fin m) λ j → Σ (Q.NonZero (acoef z j)) λ na → ord z ≡ + m ℤ.* Q.ord (acoef z j) ℤ.+ + defect (toℕ j)
ord-expansion z nz = from-min (min-sum (g z) (distinct z) (witness z nz))
  where
  oz : ord z ≡ ord (sumK (g z))
  oz = ord-cong (expansion z) nz
  from-min : MinOf (g z) (sumK (g z)) →
    (∀ j → (na : Q.NonZero (acoef z j)) → ord z ℤ.≤ + m ℤ.* Q.ord (acoef z j) ℤ.+ + defect (toℕ j)) ×
    Σ (Fin m) λ j → Σ (Q.NonZero (acoef z j)) λ na → ord z ≡ + m ℤ.* Q.ord (acoef z j) ℤ.+ + defect (toℕ j)
  from-min (nS , le , j , nj , eq) =
    (λ i na → ℤP.≤-trans (ℤP.≤-reflexive oz) (ℤP.≤-trans (le i (a-nz z i na)) (ℤP.≤-reflexive (ord-term (acoef z i) (toℕ i) na)))) ,
    j , nz-a z j nj , P.trans oz (P.trans (P.sym eq) (ord-term (acoef z j) (toℕ j) (nz-a z j nj)))

private
  -- 0 ≤ m·e + δ with δ < m gives 0 ≤ e.
  nonneg : ∀ e δ → δ < m → + 0 ℤ.≤ + m ℤ.* e ℤ.+ + δ → + 0 ℤ.≤ e
  nonneg (+ k) δ _ _ = +≤+ Data.Nat.Base.z≤n
  nonneg -[1+ k ] δ δ<m h = ⊥-elim (NP.<-irrefl P.refl (NP.<-≤-trans δ<m
    (NP.≤-trans (NP.m≤m+n m (m * k)) (NP.≤-trans (NP.≤-reflexive (P.sym (NP.*-suc m k))) (ℤP.drop‿+≤+ le)))))
    where
    le : + (m * suc k) ℤ.≤ + δ
    le = P.subst₂ ℤ._≤_ (ℤP.+-identityˡ (+ (m * suc k)))
      (P.trans (P.cong (λ t → + m ℤ.* -[1+ k ] ℤ.+ + δ ℤ.+ t) (ℤP.pos-* m (suc k)))
        (S.solve 3 (λ M E D → M S.:* (S.:- E) S.:+ D S.:+ M S.:* E S.:= D) P.refl (+ m) (+ suc k) (+ δ)))
      (ℤP.+-monoˡ-≤ (+ (m * suc k)) h)

  -- 0 ≤ e gives 0 ≤ m·e + δ.
  nonneg′ : ∀ e δ → + 0 ℤ.≤ e → + 0 ℤ.≤ + m ℤ.* e ℤ.+ + δ
  nonneg′ (+ k) δ _ = P.subst (+ 0 ℤ.≤_) (P.cong (ℤ._+ + δ) (ℤP.pos-* m k)) (ℤP.≤-trans (+≤+ Data.Nat.Base.z≤n) (ℤP.≤-reflexive (ℤP.pos-+ (m * k) δ)))

integral→ : ∀ z → NonZero z → + 0 ℤ.≤ ord z → ∀ j → Q.NonZero (acoef z j) → + 0 ℤ.≤ Q.ord (acoef z j)
integral→ z nz h j na = nonneg (Q.ord (acoef z j)) (defect (toℕ j)) (defect-< (toℕ j)) (ℤP.≤-trans h (Data.Product.Base.proj₁ (ord-expansion z nz) j na))

→integral : ∀ z → NonZero z → (∀ j → Q.NonZero (acoef z j) → + 0 ℤ.≤ Q.ord (acoef z j)) → + 0 ℤ.≤ ord z
→integral z nz h = go (Data.Product.Base.proj₂ (ord-expansion z nz))
  where
  go : Σ (Fin m) (λ j → Σ (Q.NonZero (acoef z j)) λ na → ord z ≡ + m ℤ.* Q.ord (acoef z j) ℤ.+ + defect (toℕ j)) → + 0 ℤ.≤ ord z
  go (j , na , eq) = ℤP.≤-trans (nonneg′ (Q.ord (acoef z j)) (defect (toℕ j)) (h j na)) (ℤP.≤-reflexive (P.sym eq))
