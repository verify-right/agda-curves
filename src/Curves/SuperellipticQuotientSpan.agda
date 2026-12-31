{-# OPTIONS --safe --without-K #-}
-- Spanning of the weighted monomial basis of the coordinate ring of y^m = f (`Curves.TwoMapSuperelliptic`).
--
-- Notation as in `Curves.TwoMapSuperelliptic`: the ring is V = F[x]^m with y = μ·1 (`mu`, `mu^`), and ν is the
-- pole order.  The monomial x^i y^j is `mono i j = act (pe (X^i)) (mu^ j 1v)`, where pe a = a·1v is the constant
-- polynomial a in component 0 and X^i = sh i (const 1).
--
-- Result (`span`).  Let ν v ≤ k.  Then
--   (1) every coefficient coeff (v j) i with i·m + j·d > k vanishes, and
--   (2) v = Σ_{j < m} Σ_{i ≤ k} const(c_{i,j}) · x^i y^j   with c_{i,j} = coeff (v j) i ∈ F.
-- By (1) the terms of weight above k drop out, so v is a combination of monomials of weight ≤ k.
--
-- Proof.  v = Σ_j v_j y^j (`expand`).  Each v_j = Σ_{i ≤ k} const(c_{i,j}) X^i (`expand-P`), because the coefficients
-- of degree > k vanish (`ν-monomial`).  A constant acts only on component 0 (`act-pe`), so (2) is checked componentwise.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.SuperellipticQuotientSpan {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Curves.TwoMapSuperelliptic isField inverse nontrivial m′ d d>0 cop f₀ f₀-below
open import Algebra.Polynomial.Base isField using (const; coeff; _≈ₚ_; coeffs; at; polyRing; zero-*; coeff-+; ≈-sym; ≈-trans; ≈-refl; _*ₚ_)
open import Data.List.Base using ([])
open import Data.Nat.Base using (zero; suc; _+_; _*_; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as NP
import Data.Fin.Base as Fin
import Data.Fin.Properties as FinP
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as P using (refl)
F : CommutativeRing _ _
F = record { isCommutativeRing = isField }
module F = CommutativeRing F
module PR = CommutativeRing polyRing

open import Algebra.Properties.Monoid.Sum PR.+-monoid using () renaming (sum to sumP)
open import Algebra.Properties.Monoid.Sum F.+-monoid using () renaming (sum to sumF)
open import Algebra.Properties.Semiring.Sum PR.semiring using (*-distribʳ-sum)
import Curves.FinSumHom PR.+-monoid as SP
import Curves.FinSumHom F.+-monoid as SF
open SP.Into F.+-monoid using () renaming (sum-hom to sum-coeff)

------------------------------------------------------------------------
-- Coefficients of sums and of shifted constants.

coeff-sumP : ∀ {n} (g : Fin.Fin n → P) t → coeff (sumP g) t ≡ sumF (λ a → coeff (g a) t)
coeff-sumP g t = sum-coeff (λ p → coeff p t) refl (λ p q → coeff-+ p q t) g

sumF-single : ∀ {n} (g : Fin.Fin n → Fin (suc N)) (c : Fin.Fin n) → (∀ a → a ≢ c → g a ≡ 𝟘) → sumF g ≡ g c
sumF-single {suc n} g Fin.zero h = P.trans (P.cong (g Fin.zero ⊕_) (SF.sum-zero {n} {λ i → g (Fin.suc i)} (λ i → h (Fin.suc i) (λ ()))))
  (F.+-identityʳ _)
sumF-single {suc n} g (Fin.suc c) h = P.trans (P.cong₂ _⊕_ (h Fin.zero (λ ()))
  (sumF-single (λ i → g (Fin.suc i)) c (λ a ne → h (Fin.suc a) (λ q → ne (FinP.suc-injective q)))))
  (F.+-identityˡ _)

sh-const-eq : ∀ a c → coeff (sh a (const c)) a ≡ c
sh-const-eq zero c = refl
sh-const-eq (suc a) c = sh-const-eq a c

sh-const-ne : ∀ a c t → a ≢ t → coeff (sh a (const c)) t ≡ 𝟘
sh-const-ne zero c zero ne = ⊥-elim (ne refl)
sh-const-ne zero c (suc t) ne = refl
sh-const-ne (suc a) c zero ne = refl
sh-const-ne (suc a) c (suc t) ne = sh-const-ne a c t (λ q → ne (P.cong suc q))

------------------------------------------------------------------------
-- Expansion of a polynomial of degree below n in the basis X^a, a < n.

expand-P : ∀ (q : P) (n : ℕ) → (∀ i → n ≤ i → coeff q i ≡ 𝟘) →
  q ≈ₚ sumP (λ (a : Fin.Fin n) → sh (Fin.toℕ a) (const (coeff q (Fin.toℕ a))))
expand-P q n van = coeffs λ t → P.sym (P.trans (coeff-sumP (λ (a : Fin.Fin n) → sh (Fin.toℕ a) (const (coeff q (Fin.toℕ a)))) t) (sumF-eq t))
  where
  sumF-eq : ∀ t → sumF (λ (a : Fin.Fin n) → coeff (sh (Fin.toℕ a) (const (coeff q (Fin.toℕ a)))) t) ≡ coeff q t
  sumF-eq t with t NP.<? n
  ... | yes lt = P.trans step (P.cong (coeff q) ta)
    where
    a₀ : Fin.Fin n
    a₀ = Fin.fromℕ< lt
    ta : Fin.toℕ a₀ ≡ t
    ta = FinP.toℕ-fromℕ< lt
    others : ∀ a → a ≢ a₀ → coeff (sh (Fin.toℕ a) (const (coeff q (Fin.toℕ a)))) t ≡ 𝟘
    others a ne = sh-const-ne (Fin.toℕ a) _ t (λ q′ → ne (FinP.toℕ-injective (P.trans q′ (P.sym ta))))
    step : sumF (λ (a : Fin.Fin n) → coeff (sh (Fin.toℕ a) (const (coeff q (Fin.toℕ a)))) t) ≡ coeff q (Fin.toℕ a₀)
    step = P.trans (sumF-single _ a₀ others)
      (P.trans (P.cong (λ i → coeff (sh (Fin.toℕ a₀) (const (coeff q (Fin.toℕ a₀)))) i) (P.sym ta))
        (sh-const-eq (Fin.toℕ a₀) (coeff q (Fin.toℕ a₀))))
  ... | no ¬lt = P.trans (SF.sum-zero {n} {λ a → coeff (sh (Fin.toℕ a) (const (coeff q (Fin.toℕ a)))) t}
      (λ a → sh-const-ne (Fin.toℕ a) _ t (ne a))) (P.sym (van t ge))
    where
    ge : n ≤ t
    ge = NP.≮⇒≥ ¬lt
    ne : ∀ a → Fin.toℕ a ≢ t
    ne a q = NP.<-irrefl refl (NP.<-≤-trans (FinP.toℕ<n a) (P.subst (n ≤_) (P.sym q) ge))

------------------------------------------------------------------------
-- Constants act on component 0 only.

pe : P → V
pe a = a • 1v

1v-ne : ∀ (j : Fin.Fin (suc m′)) → j ≢ Fin.zero → 1v j ≡ []
1v-ne Fin.zero ne = ⊥-elim (ne refl)
1v-ne (Fin.suc _) _ = refl

pe-zero-j : ∀ p (j : Fin.Fin (suc m′)) → j ≢ Fin.zero → (p *ₚ 1v j) ≈ₚ []
pe-zero-j p j ne = P.subst (λ q → (p *ₚ q) ≈ₚ []) (P.sym (1v-ne j ne)) (PR.zeroʳ p)

act-pe : ∀ p (u : V) c → act (pe p) u c ≈ₚ (p *ₚ u c)
act-pe p u c = ≈-trans (sumP-single (λ j → (pe p j • mu^ (Fin.toℕ j) u) c) Fin.zero
    (λ j ne → zero-* _ (pe-zero-j p j ne)))
  (PR.*-cong (PR.*-identityʳ p) PR.refl)

-- x^i y^j with x^i = sh i (const 1) and y^j = mu^ j 1v.
mono : ℕ → Fin.Fin (suc m′) → V
mono i j = act (pe (sh i (const 𝟙))) (mu^ (Fin.toℕ j) 1v)

mul-sh : ∀ i c W → const c *ₚ (sh i (const 𝟙) *ₚ W) ≈ₚ (sh i (const c) *ₚ W)
mul-sh i c W = ≈-trans (PR.sym (PR.*-assoc (const c) (sh i (const 𝟙)) W)) (PR.*-cong step PR.refl)
  where
  step : const c *ₚ sh i (const 𝟙) ≈ₚ sh i (const c)
  step = ≈-trans (PR.*-comm (const c) (sh i (const 𝟙)))
    (≈-trans (sh-* i (const 𝟙) (const c)) (sh-cong i (PR.*-identityˡ (const c))))

------------------------------------------------------------------------
-- The weight-k part of one row y^j.

Σv-cong : ∀ {n} {g h : Fin.Fin n → V} → (∀ i → g i ≋ h i) → Σv g ≋ Σv h
Σv-cong {n} {g} {h} e c = sumP-cong (λ i → g i c) (λ i → h i c) (λ i → e i c)

term-eq : ∀ (k : ℕ) (q : P) (j : Fin.Fin (suc m′)) → (∀ i → suc k ≤ i → coeff q i ≡ 𝟘) →
  (q • mu^ (Fin.toℕ j) 1v) ≋ Σv (λ (i : Fin.Fin (suc k)) → const (coeff q (Fin.toℕ i)) • mono (Fin.toℕ i) j)
term-eq k q j van c = ≈-sym (≈-trans e1 (≈-trans e2 (≈-trans e3 e4)))
  where
  W : P
  W = mu^ (Fin.toℕ j) 1v c
  e1 : sumP (λ (i : Fin.Fin (suc k)) → const (coeff q (Fin.toℕ i)) *ₚ mono (Fin.toℕ i) j c)
    ≈ₚ sumP (λ (i : Fin.Fin (suc k)) → const (coeff q (Fin.toℕ i)) *ₚ (sh (Fin.toℕ i) (const 𝟙) *ₚ W))
  e1 = sumP-cong (λ (i : Fin.Fin (suc k)) → const (coeff q (Fin.toℕ i)) *ₚ mono (Fin.toℕ i) j c) (λ (i : Fin.Fin (suc k)) → const (coeff q (Fin.toℕ i)) *ₚ (sh (Fin.toℕ i) (const 𝟙) *ₚ W)) (λ (i : Fin.Fin (suc k)) → PR.*-cong (≈-refl {const (coeff q (Fin.toℕ i))}) (act-pe (sh (Fin.toℕ i) (const 𝟙)) (mu^ (Fin.toℕ j) 1v) c))
  e2 : sumP (λ (i : Fin.Fin (suc k)) → const (coeff q (Fin.toℕ i)) *ₚ (sh (Fin.toℕ i) (const 𝟙) *ₚ W))
    ≈ₚ sumP (λ (i : Fin.Fin (suc k)) → sh (Fin.toℕ i) (const (coeff q (Fin.toℕ i))) *ₚ W)
  e2 = sumP-cong (λ (i : Fin.Fin (suc k)) → const (coeff q (Fin.toℕ i)) *ₚ (sh (Fin.toℕ i) (const 𝟙) *ₚ W)) (λ (i : Fin.Fin (suc k)) → sh (Fin.toℕ i) (const (coeff q (Fin.toℕ i))) *ₚ W) (λ (i : Fin.Fin (suc k)) → mul-sh (Fin.toℕ i) (coeff q (Fin.toℕ i)) W)
  e3 : sumP (λ (i : Fin.Fin (suc k)) → sh (Fin.toℕ i) (const (coeff q (Fin.toℕ i))) *ₚ W)
    ≈ₚ (sumP (λ (i : Fin.Fin (suc k)) → sh (Fin.toℕ i) (const (coeff q (Fin.toℕ i)))) *ₚ W)
  e3 = ≈-sym (*-distribʳ-sum W (λ (i : Fin.Fin (suc k)) → sh (Fin.toℕ i) (const (coeff q (Fin.toℕ i)))))
  e4 : (sumP (λ (i : Fin.Fin (suc k)) → sh (Fin.toℕ i) (const (coeff q (Fin.toℕ i)))) *ₚ W) ≈ₚ (q *ₚ W)
  e4 = PR.*-cong (≈-sym (expand-P q (suc k) van)) PR.refl

------------------------------------------------------------------------
-- Coefficients of weight above k vanish.

t≤t*sm : ∀ t → t ≤ t * suc m′
t≤t*sm t = P.subst (t ≤_) (P.sym (NP.*-suc t m′)) (NP.m≤m+n t (t * m′))

tail-zero : ∀ (k : ℕ) (v : V) → ν v ≤ k → ∀ (j : Fin.Fin (suc m′)) (t : ℕ) → suc k ≤ t → coeff (v j) t ≡ 𝟘
tail-zero k v νk j t le with coeff (v j) t FinP.≟ 𝟘
... | yes z = z
... | no nz = ⊥-elim (NP.n≮n k (NP.≤-trans le (NP.≤-trans (t≤t*sm t)
    (NP.≤-trans (NP.m≤n+m (t * suc m′) (Fin.toℕ j * d)) (NP.≤-trans (ν-monomial v j t nz) νk)))))

heavy-zero : ∀ (k : ℕ) (v : V) → ν v ≤ k → ∀ (j : Fin.Fin (suc m′)) (i : ℕ) →
  k < Fin.toℕ j * d + i * suc m′ → coeff (v j) i ≡ 𝟘
heavy-zero k v νk j i lt with coeff (v j) i FinP.≟ 𝟘
... | yes z = z
... | no nz = ⊥-elim (NP.n≮n k (NP.<-≤-trans lt (NP.≤-trans (ν-monomial v j i nz) νk)))

------------------------------------------------------------------------
-- Spanning.

span : ∀ (k : ℕ) (v : V) → ν v ≤ k →
  (∀ (j : Fin.Fin (suc m′)) (i : ℕ) → k < Fin.toℕ j * d + i * suc m′ → coeff (v j) i ≡ 𝟘) ×
  (v ≋ Σv (λ (j : Fin.Fin (suc m′)) → Σv (λ (i : Fin.Fin (suc k)) → const (coeff (v j) (Fin.toℕ i)) • mono (Fin.toℕ i) j)))
span k v νk = (λ j i → heavy-zero k v νk j i) ,
  λ c → ≈-trans (expand v c) (Σv-cong (λ j → term-eq k (v j) j (tail-zero k v νk j)) c)
