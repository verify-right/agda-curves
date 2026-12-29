{-# OPTIONS --safe --without-K #-}
-- A prime place of F_q[Y] at which a monic non-l-th-power f has multiplicity prime to l.
--
-- Setting. A = Fin (suc n) is a finite field, F = A[Y], l ≥ 2. f ∈ F is monic and is not g^l for any g ∈ F.
-- Result (`place`). There is p of degree d ≥ 1 with `Irr p d` (so p is prime, `Curves.IrreduciblePrime.euclid`) and an
-- exact valuation f = z·pᵃ, p ∤ z, with l ∤ a.
-- Proof. Strong induction on deg f. Take a monic irreducible divisor p of f (`Curves.MonicDivisor.exists-irr`) and its
-- exact valuation v (`Curves.PlaceExistence.valuation`), f = y·pᵛ. If l ∤ v, p is the place. If l ∣ v, then y is monic of
-- smaller degree and not an l-th power (else f = (g·p^(v/l))^l); the induction hypothesis gives a place p′ of y. Here
-- p′ ∤ pᵛ: otherwise p′ ∣ p by the Euclid property, p = c·p′ for a constant c (irreducibility), hence p ∣ y. So f has the
-- same exact valuation at p′ as y.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter VI, §9 (Kummer extensions; y^l = f is irreducible when f is
-- not an l-th power) uses the same multiplicity argument.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Curves.OddPlace {n : ℕ}
  {_⊕_ _⊗_ : Fin (suc n) → Fin (suc n) → Fin (suc n)} {⊖_ : Fin (suc n) → Fin (suc n)} {𝟘 𝟙 : Fin (suc n)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
open import Data.Fin.Properties using (_≟_)
import Algebra.Polynomial.Degree isField _≟_ as PD
import LinearAlgebra.FieldIntegral isField inverse as FI
import Curves.IrreduciblePrime isField _≟_ inverse as IP
import Curves.PolynomialDivision isField _≟_ inverse as PDiv
import Curves.MonicDivisor isField inverse nontrivial as MD
open import Curves.DecDomain Ring using (DecDomain)
import Polynomial.IntegerSolver polyRing as P
open import Curves.NormMatrix polyRing using (pw; pw-+)
import Data.Nat.Properties as NP
import Data.Nat.Divisibility as ND
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid polyRing)
private module F = CommutativeRing Ring
private module C = CommutativeRing polyRing

dom : DecDomain
dom = record { dec = λ a → a ≟ 𝟘 ; integral = FI.integral }

import Curves.PolynomialDegree Ring dom as D1
import Curves.PlaceExistence Ring dom as PE

------------------------------------------------------------------------
-- Powers.

pw-* : ∀ a b k → pw (a *ₚ b) k ≈ₚ pw a k *ₚ pw b k
pw-* a b zero = ≈-sym (*-identityˡ C.1#)
pw-* a b (suc k) = ≈-trans (*-congʳ (a *ₚ b) (pw-* a b k))
  (P.solve 4 (λ a b x y → (a P.:* b) P.:* (x P.:* y) P.:= (a P.:* x) P.:* (b P.:* y)) ≈-refl a b (pw a k) (pw b k))

pw-pw : ∀ a k t → pw (pw a k) t ≈ₚ pw a (t * k)
pw-pw a k zero = ≈-refl
pw-pw a k (suc t) = ≈-trans (*-congʳ (pw a k) (pw-pw a k t)) (≈-sym (pw-+ a k (t * k)))

pw-one : ∀ t → pw C.1# t ≈ₚ C.1#
pw-one zero = ≈-refl
pw-one (suc t) = ≈-trans (*-identityˡ (pw C.1# t)) (pw-one t)

-- Prime elements divide a power only by dividing the base.
module _ (p : Poly) (euc : ∀ x y → p ∣ x *ₚ y → p ∣ x ⊎ p ∣ y) where
  euclid-pw : ∀ q t → p ∣ pw q (suc t) → p ∣ q
  euclid-pw q zero (divides u e) = divides u (≈-trans (≈-sym (*-identityʳ q)) e)
  euclid-pw q (suc t) h with euc q (pw q (suc t)) h
  ... | inj₁ d = d
  ... | inj₂ d = euclid-pw q t d

------------------------------------------------------------------------
-- Degrees: the two degree predicates agree over a finite field.

toD1 : ∀ {p d} → PD.Degree p d → D1.Degree p d
toD1 D = D1.degree-at (PD.leading D) (PD.above D)

fromD1 : ∀ {p d} → D1.Degree p d → PD.Degree p d
fromD1 D = PD.degree-at (D1.leading D) (D1.above D)

-- The leading coefficient of a power of a monic polynomial is 1.
pw-top : ∀ p d′ → (Dp : D1.Degree p (suc d′)) → coeff p (suc d′) ≡ 𝟙 → ∀ v → coeff (pw p v) (v * suc d′) ≡ 𝟙
pw-top p d′ Dp mp zero = refl
pw-top p d′ Dp mp (suc v) =
  trans (D1.lead-* Dp (PE.pw-degree p d′ Dp v)) (trans (cong₂ F._*_ mp (pw-top p d′ Dp mp v)) (F.*-identityˡ 𝟙))

------------------------------------------------------------------------
-- The place.

Place : ℕ → Poly → Set
Place l f = Σ Poly λ p → Σ ℕ λ d → PD.Degree p (suc d) × IP.Irr p (suc d) ×
  Σ ℕ λ a → ¬ (l ND.∣ a) × Σ Poly λ y → f ≈ₚ y *ₚ pw p a × ¬ (p ∣ y)

place : ∀ l → 2 ≤ l → ∀ k f → PD.Degree f k → coeff f k ≡ 𝟙 → (∀ g → ¬ f ≈ₚ pw g l) → Place l f
place l 2≤l = NI.<-rec (λ k → ∀ f → PD.Degree f k → coeff f k ≡ 𝟙 → (∀ g → ¬ f ≈ₚ pw g l) → Place l f) step
  where
  import Data.Nat.Induction as NI
  step : ∀ k → (∀ {j} → j < k → ∀ f → PD.Degree f j → coeff f j ≡ 𝟙 → (∀ g → ¬ f ≈ₚ pw g l) → Place l f) →
    ∀ f → PD.Degree f k → coeff f k ≡ 𝟙 → (∀ g → ¬ f ≈ₚ pw g l) → Place l f
  step zero rec f Df mon np = ⊥-elim (np C.1# (≈-trans (subst (λ c → f ≈ₚ const c) mon (IP.degree0-const Df)) (≈-sym (pw-one l))))
  step (suc k) rec f Df mon np with MD.exists-irr (suc k) f Df mon (s≤s z≤n)
  ... | p , zero , pd , Dp , mp , () , irr
  ... | p , suc d′ , pd , Dp , mp , _ , irr = after
    where
    Dp1 = toD1 Dp
    decDiv : ∀ y → Dec (Σ Poly λ z → y ≈ₚ z *ₚ p)
    decDiv y with PDiv.dec∣ p y (PD.degree-nonzero Dp)
    ... | yes (divides z e) = yes (z , e)
    ... | no ¬d = no λ { (z , e) → ¬d (divides z e) }
    euc : ∀ x y → p ∣ x *ₚ y → p ∣ x ⊎ p ∣ y
    euc = IP.euclid Dp (s≤s z≤n) irr

    after : Place l f
    after with PE.valuation p d′ Dp1 decDiv (toD1 Df)
    ... | v , y , e , nd = by-l (l ND.∣? v)
      where
      ndy : ¬ (p ∣ y)
      ndy (divides z eq) = nd (z , eq)

      by-l : Dec (l ND.∣ v) → Place l f
      by-l (no ¬lv) = p , d′ , Dp , irr , v , ¬lv , y , e , ndy
      by-l (yes (ND.divides t vt)) = pos v vt e nd
        where
        pos : ∀ v → v ≡ t * l → f ≈ₚ y *ₚ pw p v → ¬ Σ Poly (λ z → y ≈ₚ z *ₚ p) → Place l f
        pos zero _ e0 nd0 = ⊥-elim (nd0 (_∣_.quotient pd , ≈-trans (≈-sym (*-identityʳ y)) (≈-trans (≈-sym e0) (_∣_.equation pd))))
        pos (suc w) vt′ e0 nd0 = ydeg (D1.view y)
          where
          ydeg : D1.View y → Place l f
          ydeg (D1.zero-poly z) = ⊥-elim (D1.degree-nonzero (toD1 Df) (≈-trans e0 (≈-trans (*-cong z ≈-refl) (C.zeroˡ (pw p (suc w))))))
          ydeg (D1.degree γ Dy) = lower
            where
            Dpw = PE.pw-degree p d′ Dp1 (suc w)
            Dyp : D1.Degree f (γ + suc w * suc d′)
            Dyp = D1.degree-cong (≈-sym e0) (D1.degree-* Dy Dpw)
            nk : suc k ≡ γ + suc w * suc d′
            nk = D1.degree-unique (toD1 Df) Dyp
            γ<k : γ < suc k
            γ<k = subst (γ <_) (sym nk)
              (NP.≤-trans (s≤s (NP.m≤m+n γ (d′ + w * suc d′))) (NP.≤-reflexive (sym (NP.+-suc γ (d′ + w * suc d′)))))
            cy : coeff y γ ≡ 𝟙
            cy = trans (sym (F.*-identityʳ _)) (trans (cong (λ x → coeff y γ F.* x) (sym (pw-top p d′ Dp1 mp (suc w))))
              (trans (sym (D1.lead-* Dy Dpw)) (trans (cong (coeff (y *ₚ pw p (suc w))) (sym nk))
                (trans (sym (at e0 (suc k))) mon))))
            npy : ∀ g → ¬ y ≈ₚ pw g l
            npy g yg = np (g *ₚ pw p t) (begin
              f                                   ≈⟨ e0 ⟩
              y *ₚ pw p (suc w)                   ≈⟨ *-cong yg (idx vt′) ⟩
              pw g l *ₚ pw p (t * l)              ≈⟨ *-congʳ (pw g l) (idx (NP.*-comm t l)) ⟩
              pw g l *ₚ pw p (l * t)              ≈⟨ *-congʳ (pw g l) (≈-sym (pw-pw p t l)) ⟩
              pw g l *ₚ pw (pw p t) l             ≈⟨ ≈-sym (pw-* g (pw p t) l) ⟩
              pw (g *ₚ pw p t) l                  ∎)
              where
              idx : ∀ {a b} → a ≡ b → pw p a ≈ₚ pw p b
              idx refl = ≈-refl
            lower : Place l f
            lower = fromIH (rec γ<k y (fromD1 Dy) cy npy)
              where
              fromIH : Place l y → Place l f
              fromIH (p′ , d″ , Dp′ , irr′ , zero , nℓ , z , ey , ndz) = ⊥-elim (nℓ (ND.divides 0 refl))
              fromIH (p′ , d″ , Dp′ , irr′ , suc b , nℓ , z , ey , ndz) =
                p′ , d″ , Dp′ , irr′ , suc b , nℓ , z *ₚ pw p (suc w) , eq , nd′
                where
                euc′ = IP.euclid Dp′ (s≤s z≤n) irr′
                eq : f ≈ₚ (z *ₚ pw p (suc w)) *ₚ pw p′ (suc b)
                eq = begin
                  f                                   ≈⟨ e0 ⟩
                  y *ₚ pw p (suc w)                   ≈⟨ *-cong ey ≈-refl ⟩
                  (z *ₚ pw p′ (suc b)) *ₚ pw p (suc w) ≈⟨ P.solve 3 (λ z a b → (z P.:* a) P.:* b P.:= (z P.:* b) P.:* a) ≈-refl z (pw p′ (suc b)) (pw p (suc w)) ⟩
                  (z *ₚ pw p (suc w)) *ₚ pw p′ (suc b) ∎
                p′∣y : p′ ∣ y
                p′∣y = divides (z *ₚ pw p′ b) (≈-trans ey
                  (P.solve 3 (λ z a b → z P.:* (a P.:* b) P.:= (z P.:* b) P.:* a) ≈-refl z p′ (pw p′ b)))
                nd′ : ¬ (p′ ∣ z *ₚ pw p (suc w))
                nd′ h with euc′ z (pw p (suc w)) h
                ... | inj₁ d = ndz d
                ... | inj₂ d with euclid-pw p′ euc′ p w d
                ...   | divides k′ pk with IP.unit-factor {p} {suc d′} {p′} {suc d″} {k′} Dp Dp′ pk
                                             (irr p′ (suc d″) (divides k′ pk) Dp′ (s≤s z≤n))
                ...     | c , c≢0 , pc = ndy (IP.unit-assoc {p} {p′} {c} c≢0 pc {y} p′∣y)

------------------------------------------------------------------------
-- Non-monic f: scale by the inverse of the leading coefficient.

·-id : ∀ p → 𝟙 · p ≈ₚ p
·-id p = coeffs λ k → trans (coeff-· 𝟙 p k) (F.*-identityˡ _)

·-inv : ∀ {a b} → a F.* b ≡ 𝟙 → ∀ p → a · (b · p) ≈ₚ p
·-inv {a} {b} cc p = ≈-trans (·-· a b p) (≈-trans (·-cong cc ≈-refl) (·-id p))

-- A polynomial that is not a constant times an l-th power has a place of multiplicity prime to l.
place-any : ∀ l → 2 ≤ l → ∀ k f → PD.Degree f k → (∀ c g → ¬ f ≈ₚ c · pw g l) → Place l f
place-any l 2≤l k f Df ncp with inverse (coeff f k) (PD.leading Df)
... | ci , cci = scaled (place l 2≤l k (ci · f) Dh mon nph)
  where
  c = coeff f k
  mon : coeff (ci · f) k ≡ 𝟙
  mon = trans (coeff-· ci f k) (trans (F.*-comm ci c) cci)
  Dh : PD.Degree (ci · f) k
  Dh = PD.degree-at (λ z → nontrivial (trans (sym mon) z))
         (λ j lt → trans (coeff-· ci f j) (trans (cong (ci F.*_) (PD.above Df j lt)) (F.zeroʳ ci)))
  nph : ∀ g → ¬ (ci · f) ≈ₚ pw g l
  nph g h = ncp c g (≈-trans (≈-sym (·-inv {c} {ci} cci f)) (·-cong refl h))
  scaled : Place l (ci · f) → Place l f
  scaled (p , d , Dp , irr , a , nl , y , e , nd) = p , d , Dp , irr , a , nl , c · y , eq , nd′
    where
    eq : f ≈ₚ (c · y) *ₚ pw p a
    eq = ≈-trans (≈-sym (·-inv {c} {ci} cci f))
           (≈-trans (·-cong refl e) (≈-sym (·-* c y (pw p a))))
    nd′ : ¬ (p ∣ c · y)
    nd′ (divides u eu) = nd (divides (ci · u) (≈-trans (≈-sym (·-inv {ci} {c} (trans (F.*-comm ci c) cci) y))
      (≈-trans (·-cong refl eu) (≈-sym (·-* ci u p)))))
