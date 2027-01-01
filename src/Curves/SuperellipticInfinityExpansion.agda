{-# OPTIONS --safe --without-K #-}
-- Expansion in the local basis bⱼ = y^j/x^cⱼ (cⱼ = ⌈jd/m⌉) at P∞, for y^m = f(x), m ≥ 2, gcd(m, d) = 1.
--
-- Results.
--   `y-b`          yʲ = x^cⱼ·bⱼ;
--   `expansion`    z = Σ_{j<m} aⱼ·bⱼ with aⱼ = coord z j · x^cⱼ ∈ k(x) (`acoef`);
--   `ord-term`     ord (a·bⱼ) = m·ord∞ a + δⱼ for a ≠ 0, δⱼ = m cⱼ − j d ∈ [0, m);
--   `ord-term-distinct`  for i ≠ j < m the orders of a·bᵢ and a′·bⱼ differ: they are ≡ δᵢ, δⱼ (mod m), and
--                  δ is injective on [0, m) (`Curves.SuperellipticDifferentInfinity.defect-inj`).
-- So `Curves.FractionLeadingTerm.leading` applies to the non-zero terms of the expansion.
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

module Curves.SuperellipticInfinityExpansion {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (n d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc (suc n)) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (zero; _+_; _*_; _≤_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (zero; suc; toℕ)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using ([])
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Algebra.Polynomial.Base isField using (_≈ₚ_; polyRing; X; at)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Curves.SuperellipticRing isField inverse nontrivial (suc n) d d>0 f₀ f₀-below
  using (V; _≋_; 0v; 1v; act; act-cong; act-comm; act-one; act-mu; act-linear; Linear; mu; mu^; R; f)
open import Curves.SuperellipticFunctionField isField inverse nontrivial (suc n) d d>0 cop f₀ f₀-below
  using (Frac; _/_[_]; num; den; den≉0; _≈ᶠ_; frac-eq; _*ᶠ_; 1ᶠ; inv; pow; x; y; K; NonZero; ord; ord-*;
         *ᶠ-inverse; pow-NonZero; x≉0) renaming (ι to ιK)
open import Curves.SuperellipticDomain isField inverse nontrivial (suc n) d d>0 f₀ f₀-below
  using (ι-hom) renaming (ι to ιR)
open import Curves.SuperellipticFunctionFieldTrace isField inverse nontrivial (suc n) d d>0 cop f₀ f₀-below
  using (module Q; emb; ord-emb)
open import Curves.SuperellipticFunctionFieldCoordinates isField inverse nontrivial (suc n) d d>0 cop f₀ f₀-below
  using (coord)
open import Curves.SuperellipticFunctionFieldReconstruct isField inverse nontrivial (suc n) d d>0 cop f₀ f₀-below
  using (recon)
open import Curves.SuperellipticInfinityBasis isField inverse nontrivial n d d>0 cop f₀ f₀-below
  using (b; b-NonZero; ord-b)
open import Curves.SuperellipticDifferentInfinity n d cop using (m; ceil; defect; defect-<; defect-inj)
open import Curves.SuperellipticTraceDualInfinity isField inverse nontrivial n d d>0 cop f₀ f₀-below using (Xp)

private
  module PR = CommutativeRing polyRing
  module R = CommutativeRing R
  module KR = CommutativeRing K
  module H = IsRingHomomorphism ι-hom

open import Algebra.Properties.Monoid.Sum KR.+-monoid using () renaming (sum to sumK)

private
  ι-* : ∀ p q → act (ιR p) (ιR q) ≋ ιR (p PR.* q)
  ι-* p q = R.sym (H.*-homo p q)

  mu-cong : ∀ {u v} → u ≋ v → mu u ≋ mu v
  mu-cong e zero    = PR.*-congˡ {f} (e (Data.Fin.Base.fromℕ (suc n)))
  mu-cong e (suc j) = e (Data.Fin.Base.inject₁ j)

  y-step : ∀ w → act (mu 1v) w ≋ mu w
  y-step w = R.trans (act-comm (mu 1v) w) (R.trans (act-mu w 1v) (mu-cong (act-one w)))

  pow-y : ∀ i → num (pow y i) ≋ mu^ i 1v
  pow-y zero    = R.refl
  pow-y (suc i) = R.trans (Linear.cong (act-linear (mu 1v)) (pow-y i)) (y-step (mu^ i 1v))

  pow-den : ∀ v i → den (pow (ιK v) i) ≋ 1v
  pow-den v zero    = R.refl
  pow-den v (suc i) = R.trans (Linear.cong (act-linear 1v) (pow-den v i)) (act-one 1v)

  pow-x : ∀ c → num (pow x c) ≋ ιR (Xp c)
  pow-x zero    = R.sym H.1#-homo
  pow-x (suc c) = R.trans (Linear.cong (act-linear (ιR X)) (pow-x c)) (ι-* X (Xp c))

  one≢0 : ¬ (PR.1# ≈ₚ [])
  one≢0 z = nontrivial (at z 0)

-- x^c in k(x).
Xq : ℕ → Q.Frac
Xq c = Xp c Q./ PR.1# [ one≢0 ]

private
  -- emb (x^c) · (x^c)⁻¹ = 1.
  x-cancel : ∀ c → emb (Xq c) *ᶠ inv (pow x c) (pow-NonZero {x} x≉0 c) ≈ᶠ 1ᶠ
  x-cancel c = frac-eq (R.trans (R.*-identityʳ (act (ιR (Xp c)) (den (pow x c))))
    (R.trans (act-cong {ιR (Xp c)} {ιR (Xp c)} {den (pow x c)} {1v} R.refl (pow-den _ c))
    (R.trans (act-one (ιR (Xp c)))
    (R.trans (R.sym (pow-x c)) (R.sym (R.trans (R.*-identityˡ (act (ιR PR.1#) (num (pow x c))))
      (R.trans (act-cong {ιR PR.1#} {1v} {num (pow x c)} {num (pow x c)} H.1#-homo R.refl) (R.*-identityˡ (num (pow x c))))))))))

  y-ι : ∀ j → pow y j ≈ᶠ ιK (mu^ j 1v)
  y-ι j = frac-eq (R.trans (R.*-identityʳ (num (pow y j)))
    (R.trans (pow-y j) (R.sym (R.trans (act-cong {mu^ j 1v} {mu^ j 1v} {den (pow y j)} {1v} R.refl (pow-den _ j)) (act-one (mu^ j 1v))))))

y-b : ∀ j → ιK (mu^ j 1v) ≈ᶠ emb (Xq (ceil j)) *ᶠ b j
y-b j = KR.sym (KR.trans (KR.trans (KR.trans
    (KR.sym (KR.*-assoc (emb (Xq c)) (pow y j) ix))
    (KR.*-congʳ {ix} (KR.*-comm (emb (Xq c)) (pow y j))))
  (KR.trans (KR.*-assoc (pow y j) (emb (Xq c)) ix) (KR.trans (KR.*-congˡ {pow y j} (x-cancel c)) (KR.*-identityʳ (pow y j)))))
  (y-ι j))
  where
  c = ceil j
  ix = inv (pow x c) (pow-NonZero {x} x≉0 c)

-- emb is multiplicative.
emb-* : ∀ s t → emb (s Q.*ᶠ t) ≈ᶠ emb s *ᶠ emb t
emb-* s t = frac-eq (R.*-cong (H.*-homo (Q.num s) (Q.num t)) (R.sym (H.*-homo (Q.den s) (Q.den t))))

-- The coefficients of z in the basis bⱼ.
acoef : Frac → Fin m → Q.Frac
acoef z j = coord z j Q.*ᶠ Xq (ceil (toℕ j))

expansion : ∀ z → z ≈ᶠ sumK (λ j → emb (acoef z j) *ᶠ b (toℕ j))
expansion z = KR.trans (recon z) (sum-cong _ _ term)
  where
  sum-cong : ∀ {k} (g h : Fin k → Frac) → (∀ j → g j ≈ᶠ h j) → sumK g ≈ᶠ sumK h
  sum-cong {zero} g h e = KR.refl
  sum-cong {suc k} g h e = KR.+-cong (e zero) (sum-cong (λ j → g (suc j)) (λ j → h (suc j)) (λ j → e (suc j)))
  term : ∀ j → emb (coord z j) *ᶠ ιK (mu^ (toℕ j) 1v) ≈ᶠ emb (acoef z j) *ᶠ b (toℕ j)
  term j = KR.trans (KR.*-congˡ {emb (coord z j)} (y-b (toℕ j)))
    (KR.trans (KR.sym (KR.*-assoc (emb (coord z j)) (emb (Xq (ceil (toℕ j)))) (b (toℕ j))))
    (KR.*-congʳ {b (toℕ j)} (KR.sym (emb-* (coord z j) (Xq (ceil (toℕ j)))))))

------------------------------------------------------------------------
-- Orders of the terms.

emb-nz : ∀ s → Q.NonZero s → NonZero (emb s)
emb-nz s ns h = ns (PR.trans (PR.sym (PR.*-identityʳ (Q.num s))) (h zero))

ord-term : ∀ a j → (na : Q.NonZero a) → ord (emb a *ᶠ b j) ≡ + m ℤ.* Q.ord a ℤ.+ + defect j
ord-term a j na = P.trans (ord-* (emb a) (b j) (emb-nz a na) (b-NonZero j)) (P.cong₂ ℤ._+_ (ord-emb a na) (ord-b j))

private
  module S = +-*-Solver

  -- m·e + a = m·e′ + b with a, b < m forces a = b.
  sep : ∀ {a c} e e′ → a < m → c < m → + m ℤ.* e ℤ.+ + a ≡ + m ℤ.* e′ ℤ.+ + c → a ≡ c
  sep {a} {c} e e′ a<m c<m eq = go (e′ ℤ.- e) h h′
    where
    h : + a ≡ + c ℤ.+ + m ℤ.* (e′ ℤ.- e)
    h = P.trans (S.solve 3 (λ M E A → A S.:= (M S.:* E S.:+ A) S.:- M S.:* E) P.refl (+ m) e (+ a))
      (P.trans (P.cong (ℤ._- (+ m ℤ.* e)) eq)
        (S.solve 4 (λ M E E′ C → (M S.:* E′ S.:+ C) S.:- M S.:* E S.:= C S.:+ M S.:* (E′ S.:- E)) P.refl (+ m) e e′ (+ c)))
    h′ : + c ≡ + a ℤ.+ + m ℤ.* (ℤ.- (e′ ℤ.- e))
    h′ = P.trans (S.solve 3 (λ M E C → C S.:= (M S.:* E S.:+ C) S.:- M S.:* E) P.refl (+ m) e′ (+ c))
      (P.trans (P.cong (ℤ._- (+ m ℤ.* e′)) (P.sym eq))
        (S.solve 4 (λ M E E′ A → (M S.:* E S.:+ A) S.:- M S.:* E′ S.:= A S.:+ M S.:* (S.:- (E′ S.:- E))) P.refl (+ m) e e′ (+ a)))
    big : ∀ {u v} k → + u ≡ + v ℤ.+ + m ℤ.* + suc k → u < m → _
    big {u} {v} k p u<m = NP.<-irrefl P.refl (NP.<-≤-trans u<m (P.subst (m ≤_) (P.sym u≡)
      (NP.≤-trans (NP.m≤m+n m (m * k)) (P.subst (m + m * k ≤_) (P.sym (P.trans (P.cong (λ t → v + t) (NP.*-suc m k)) P.refl)) (NP.m≤n+m (m + m * k) v)))))
      where
      u≡ : u ≡ v + m * suc k
      u≡ = ℤP.+-injective (P.trans p (P.trans (P.cong (λ t → + v ℤ.+ t) (P.sym (ℤP.pos-* m (suc k)))) (P.sym (ℤP.pos-+ v (m * suc k)))))
    go : ∀ D → + a ≡ + c ℤ.+ + m ℤ.* D → + c ≡ + a ℤ.+ + m ℤ.* (ℤ.- D) → a ≡ c
    go (+ zero) p _ = ℤP.+-injective (P.trans p (P.trans (P.cong (λ t → + c ℤ.+ t) (ℤP.*-zeroʳ (+ m))) (ℤP.+-identityʳ (+ c))))
    go (+ suc k) p _ = ⊥-elim (big k p a<m)
    go -[1+ k ] _ q = ⊥-elim (big k q c<m)

ord-term-distinct : ∀ a a′ i j → (na : Q.NonZero a) → (na′ : Q.NonZero a′) → i < m → j < m → i ≢ j →
  ord (emb a *ᶠ b i) ≢ ord (emb a′ *ᶠ b j)
ord-term-distinct a a′ i j na na′ i<m j<m i≢j eq = i≢j (defect-inj i j i<m j<m
  (sep (Q.ord a) (Q.ord a′) (defect-< i) (defect-< j) (P.trans (P.sym (ord-term a i na)) (P.trans eq (ord-term a′ j na′)))))
