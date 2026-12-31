{-# OPTIONS --safe --without-K #-}
-- Monomial bases of the pole spaces R_k = {v : ν v ≤ k} of y^m = f(x) (`Curves.TwoMapSuperelliptic`), for every k.
--
-- Notation: the monomial x^i y^j has weight wt j i = j·d + i·m, with m = suc m′ and 0 ≤ j < m.
-- A grid c : Grid k assigns a coefficient c j i ∈ F to each pair (j, i) with j < m and i ≤ k, and
-- `Expand k c` is the combination Σ_{j,i} c_{j,i} x^i y^j.  The grid is admissible when c vanishes outside
-- {(j, i) : wt j i ≤ k}  (`Supp`).
--
-- Results.
--   `span-basis`    every v ∈ R_k is Expand k c for an admissible grid c              (spanning)
--   `member`        Expand k c ∈ R_k for every admissible grid c                       (the monomials lie in R_k)
--   `independent`   Expand k c = 0 implies c = 0 on the whole grid                      (linear independence)
--   `dim-mono`      a ≤ b maps the admissible monomials of R_a injectively into those of R_b, by x^i y^j ↦ x^i y^j
--                   (the basis of R_a is a subset of the basis of R_b; dimension is monotone)
--   `lead-product`  ν(x^i y^j · x^i′ y^j′) = wt(j, i) + wt(j′, i′), with leading coefficient 1 (leading monomials multiply)
--
-- Consequences for the associated graded ring are in `Curves.PoleSpaceAlgebra` (`R-mul`, `R-lower-mul`).
--
-- Reuse: spanning from `Curves.SuperellipticQuotientSpan.span` (heavy coefficients vanish), the identification
-- x^i y^j = Σ with the monomial of `Curves.TwoMapSuperellipticBound` and `Curves.SuperellipticQuotientIso.mu^-e`,
-- the weight injectivity `Curves.SemigroupMembership.rep-unique`, and the pole order of `Curves.PoleSpaceAlgebra`.
-- The genus g of the semigroup ⟨m, d⟩ does not enter these statements.  The count #{admissible pairs} = k + 1 − g
-- is not proved here.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; s≤s; z≤n)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

module Curves.PoleSpaceBasis {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Data.Fin.Properties using (_≟_)
open import Curves.TwoMapSuperelliptic isField inverse nontrivial m′ d d>0 cop f₀ f₀-below
open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; 0#; 1#; Poly; module _∣_; _∣_)
open import Algebra.Polynomial.DegreeBound isField as DB using (below; vanish; below-mono; below-+; below-*; below-cong)
open import Algebra.Polynomial.Degree isField _≟_ using (Degree; degree-at)
open import Curves.PoleSpaceAlgebra isField inverse nontrivial m′ d d>0 cop f₀ f₀-below
  using (below→ν≤; ν-act-≤)
open DB.Decidable _≟_ using (degree-below)
F : CommutativeRing _ _
F = record { isCommutativeRing = isField }
module F = CommutativeRing F
module PR = CommutativeRing polyRing
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Data.List.Base using ([])
import Data.Fin.Base as Fin
import Data.Fin.Properties as FinP
import Data.Nat.Properties as NP
open import Algebra.Properties.Monoid.Sum F.+-monoid using () renaming (sum to sumF)
open import Algebra.Properties.Monoid.Sum PR.+-monoid using () renaming (sum to sumP)
import Curves.FinSumHom F.+-monoid as SF
import Curves.SuperellipticQuotientSpan isField inverse nontrivial m′ d d>0 cop f₀ f₀-below as QS
import Curves.SuperellipticQuotientIso isField inverse nontrivial m′ d d>0 cop f₀ f₀-below as ISO
import Curves.TwoMapSuperellipticBound isField inverse nontrivial m′ d d>0 cop f₀ f₀-below as TMB
open import Curves.SemigroupMembership (suc m′) d (s≤s z≤n) cop using (rep-unique)


------------------------------------------------------------------------
-- Weights, grids and the expansion.

wt : Fin (suc m′) → ℕ → ℕ
wt j i = Fin.toℕ j * d + i * suc m′

Grid : ℕ → Set
Grid k = Fin (suc m′) → Fin (suc k) → Fin (suc N)

-- The grid is admissible: it vanishes at every (j, i) with wt j i > k.
Supp : (k : ℕ) → Grid k → Set
Supp k c = ∀ j i → ¬ (wt j (Fin.toℕ i) ≤ k) → c j i ≡ 𝟘

-- Σ_{j,i} c_{j,i} · x^i y^j, with the monomials of `Curves.SuperellipticQuotientSpan`.
Expand : (k : ℕ) → Grid k → V
Expand k c = Σv (λ j → Σv (λ i → const (c j i) • QS.mono (Fin.toℕ i) j))

------------------------------------------------------------------------
-- Norms of monomials.

mono-eq′ : ∀ a j c → QS.mono a j c ≈ₚ (sh a (const 𝟙) *ₚ e j c)
mono-eq′ a j c = PR.trans (QS.act-pe (sh a (const 𝟙)) (mu^ (Fin.toℕ j) 1v) c)
  (PR.*-cong (PR.refl {sh a (const 𝟙)}) (ISO.mu^-e (Fin.toℕ j) j refl c))

mono-eq : ∀ a j → QS.mono a j ≋ TMB.mono a j
mono-eq a j c = mono-eq′ a j c

Nm-mono : ∀ a j → Nm (QS.mono a j) ≈ₚ sh (wt j a) (const 𝟙)
Nm-mono a j = PR.trans (Nm-cong (mono-eq a j)) (TMB.Nm-mono a j)

scal-sh : ∀ a w → const a *ₚ sh w (const 𝟙) ≈ₚ sh w (const a)
scal-sh a w = PR.trans (PR.*-comm (const a) (sh w (const 𝟙)))
  (PR.trans (sh-* w (const 𝟙) (const a)) (sh-cong w (PR.*-identityˡ (const a))))

Nm-scaled : ∀ a j i → Nm (const a • QS.mono i j) ≈ₚ sh (wt j i) (const a)
Nm-scaled a j i = PR.trans (Nm-scale (const a) (QS.mono i j))
  (PR.trans (PR.*-cong (σ-const a) (Nm-mono i j)) (scal-sh a (wt j i)))

-- Nm is additive on finite sums of vectors.
Nm-Σv : ∀ {n} (g : Fin n → V) → Nm (Σv g) ≈ₚ sumP (λ a → Nm (g a))
Nm-Σv {zero} g = sumP-zero (term 0v) (λ j → sh-[] (Fin.toℕ j * d))
Nm-Σv {suc n} g = PR.trans (Nm-+ (g Fin.zero) (Σv (λ i → g (Fin.suc i))))
  (PR.+-congˡ {Nm (g Fin.zero)} (Nm-Σv (λ i → g (Fin.suc i))))

Nm-Expand : ∀ k (c : Grid k) →
  Nm (Expand k c) ≈ₚ sumP (λ j → sumP (λ i → sh (wt j (Fin.toℕ i)) (const (c j i))))
Nm-Expand k c = PR.trans (Nm-Σv (λ j → Σv (λ i → const (c j i) • QS.mono (Fin.toℕ i) j)))
  (sumP-cong _ _ (λ j → PR.trans (Nm-Σv (λ i → const (c j i) • QS.mono (Fin.toℕ i) j))
    (sumP-cong _ _ (λ i → Nm-scaled (c j i) j (Fin.toℕ i)))))


------------------------------------------------------------------------
-- Weight injectivity and the coefficients of Nm(Expand c).

wt-inj : ∀ {j j′ : Fin (suc m′)} {i i′ : ℕ} → wt j i ≡ wt j′ i′ → j ≡ j′ × i ≡ i′
wt-inj {j} {j′} {i} {i′} eq with rep-unique {i} {i′} {Fin.toℕ j} {Fin.toℕ j′} (FinP.toℕ<n j) (FinP.toℕ<n j′)
  (trans (sym (NP.+-comm (Fin.toℕ j * d) (i * suc m′))) (trans eq (NP.+-comm (Fin.toℕ j′ * d) (i′ * suc m′))))
... | pj , pi = FinP.toℕ-injective pj , pi

coeff-Nm-Expand : ∀ k (c : Grid k) j′ i′ → coeff (Nm (Expand k c)) (wt j′ (Fin.toℕ i′)) ≡ c j′ i′
coeff-Nm-Expand k c j′ i′ = trans (at (Nm-Expand k c) t)
  (trans (QS.coeff-sumP (λ j → sumP (λ i → sh (wt j (Fin.toℕ i)) (const (c j i)))) t)
  (trans (SF.sum-cong (λ j → QS.coeff-sumP (λ i → sh (wt j (Fin.toℕ i)) (const (c j i))) t))
  (trans (QS.sumF-single (λ j → sumF (λ i → T j i)) j′ (λ j ne → inner-zero j ne))
  (trans (QS.sumF-single (λ i → T j′ i) i′ (λ i ne → off-at i ne))
         (QS.sh-const-eq t (c j′ i′))))))
  where
  t : ℕ
  t = wt j′ (Fin.toℕ i′)
  T : Fin (suc m′) → Fin (suc k) → Fin (suc N)
  T j i = coeff (sh (wt j (Fin.toℕ i)) (const (c j i))) t
  -- a term with (j, i) ≠ (j′, i′) has a different weight
  off : ∀ j i → ¬ (j ≡ j′ × Fin.toℕ i ≡ Fin.toℕ i′) → T j i ≡ 𝟘
  off j i ne = QS.sh-const-ne (wt j (Fin.toℕ i)) (c j i) t (λ eq → ne (wt-inj eq))
  inner-zero : ∀ j → ¬ (j ≡ j′) → sumF (λ i → T j i) ≡ 𝟘
  inner-zero j ne = SF.sum-zero (λ i → off j i (λ p → ne (proj₁ p)))
  off-at : ∀ i → ¬ (i ≡ i′) → T j′ i ≡ 𝟘
  off-at i ne = off j′ i (λ p → ne (FinP.toℕ-injective (proj₂ p)))

------------------------------------------------------------------------
-- Auxiliary Below lemmas.

const-below : ∀ c → Below isField (const c) 1
const-below c = below λ { zero () ; (suc i) _ → refl }

zero-term : ∀ n (a : Fin (suc N)) → a ≡ 𝟘 → ∀ l → Below isField (sh n (const a)) l
zero-term n a refl l = below-cong (PR.sym (PR.trans (sh-cong n zc) (sh-[] n))) (below λ _ _ → refl)
  where
  zc : const 𝟘 ≈ₚ []
  zc = coeffs λ { zero → refl ; (suc i) → refl }

sumP-below : ∀ {l} (g : Fin l → Poly isField) {n} → (∀ i → Below isField (g i) n) → Below isField (sumP g) n
sumP-below {zero} g h = below λ i _ → refl
sumP-below {suc l} g h = below-+ (h Fin.zero) (sumP-below (λ i → g (Fin.suc i)) (λ i → h (Fin.suc i)))

sh-mul : ∀ a b p q → sh a p *ₚ sh b q ≈ₚ sh (a + b) (p *ₚ q)
sh-mul a b p q = PR.trans (sh-* a p (sh b q)) (PR.trans (sh-cong a step) (PR.reflexive (sh-sh a b (p *ₚ q))))
  where
  step : p *ₚ sh b q ≈ₚ sh b (p *ₚ q)
  step = PR.trans (PR.*-comm p (sh b q)) (PR.trans (sh-* b q p) (sh-cong b (PR.*-comm q p)))

------------------------------------------------------------------------
-- Independence: Expand k c = 0 forces every coefficient to vanish.

independent : ∀ k (c : Grid k) → Expand k c ≋ 0v → ∀ j i → c j i ≡ 𝟘
independent k c eq j i = trans (sym (coeff-Nm-Expand k c j i)) (at z (wt j (Fin.toℕ i)))
  where
  z : Nm (Expand k c) ≈ₚ []
  z = PR.trans (Nm-cong eq) (sumP-zero (term 0v) (λ j → sh-[] (Fin.toℕ j * d)))

------------------------------------------------------------------------
-- Membership: admissible combinations lie in R_k.

member : ∀ k (c : Grid k) → Supp k c → ν (Expand k c) ≤ k
member k c supp = below→ν≤ {Expand k c} {k} (below-cong (PR.sym (Nm-Expand k c))
  (sumP-below _ (λ j → sumP-below _ (λ i → mem-term-below j i))))
  where
  mem-term-below : ∀ j i → Below isField (sh (wt j (Fin.toℕ i)) (const (c j i))) (suc k)
  mem-term-below j i with wt j (Fin.toℕ i) NP.≤? k
  ... | yes adm = below-mono (NP.≤-trans (NP.≤-reflexive (NP.+-comm (wt j (Fin.toℕ i)) 1)) (s≤s adm))
                    (sh-below (wt j (Fin.toℕ i)) (const-below (c j i)))
  ... | no ¬adm = zero-term _ _ (supp j i ¬adm) (suc k)

------------------------------------------------------------------------
-- Spanning: every element of R_k is an admissible combination.

span-basis : ∀ k (v : V) → ν v ≤ k → Σ (Grid k) (λ c → Supp k c × (v ≋ Expand k c))
span-basis k v νk = (λ j i → coeff (v j) (Fin.toℕ i)) , supp , proj₂ sp
  where
  sp = QS.span k v νk
  supp : Supp k (λ j i → coeff (v j) (Fin.toℕ i))
  supp j i ¬adm = proj₁ sp j (Fin.toℕ i) (NP.≰⇒> ¬adm)

------------------------------------------------------------------------
-- Dimension monotonicity: the admissible monomials of R_a are admissible monomials of R_b.

dim-mono : ∀ {a b} → a ≤ b → ∀ j (i : Fin (suc a)) → wt j (Fin.toℕ i) ≤ a →
  Σ (Fin (suc b)) (λ i′ → (Fin.toℕ i′ ≡ Fin.toℕ i) × (wt j (Fin.toℕ i′) ≤ b))
dim-mono {a} {b} le j i adm = Fin.inject≤ i (s≤s le) , FinP.toℕ-inject≤ i (s≤s le) ,
  NP.≤-trans (NP.≤-reflexive (cong (wt j) (FinP.toℕ-inject≤ i (s≤s le)))) (NP.≤-trans adm le)

------------------------------------------------------------------------
-- Leading monomials multiply.

lead-product : ∀ i j i′ j′ →
  ν (act (QS.mono i j) (QS.mono i′ j′)) ≡ wt j i + wt j′ i′ ×
  coeff (Nm (act (QS.mono i j) (QS.mono i′ j′))) (wt j i + wt j′ i′) ≡ 𝟙
lead-product i j i′ j′ = ν-eq , lc-eq
  where
  a = wt j i
  b = wt j′ i′
  u = QS.mono i j
  v = QS.mono i′ j′
  Bu : Below isField (Nm u) (suc a)
  Bu = below-cong (PR.sym (Nm-mono i j)) (below-mono (NP.≤-reflexive (NP.+-comm a 1)) (sh-below a (const-below 𝟙)))
  Bv : Below isField (Nm v) (suc b)
  Bv = below-cong (PR.sym (Nm-mono i′ j′)) (below-mono (NP.≤-reflexive (NP.+-comm b 1)) (sh-below b (const-below 𝟙)))
  res = Nm-act u v a b Bu Bv
  r = proj₁ res
  eq : Nm (act u v) ≈ₚ (Nm u *ₚ Nm v +ₚ r)
  eq = proj₁ (proj₂ res)
  low : Below isField r (a + b)
  low = proj₂ (proj₂ res)
  prodN : Nm u *ₚ Nm v ≈ₚ sh (a + b) (const 𝟙)
  prodN = PR.trans (PR.*-cong (Nm-mono i j) (Nm-mono i′ j′))
    (PR.trans (sh-mul a b (const 𝟙) (const 𝟙)) (sh-cong (a + b) (PR.*-identityˡ (const 𝟙))))
  Nact : Nm (act u v) ≈ₚ (sh (a + b) (const 𝟙) +ₚ r)
  Nact = PR.trans eq (PR.+-congʳ {r} prodN)
  lc-eq : coeff (Nm (act u v)) (a + b) ≡ 𝟙
  lc-eq = trans (at Nact (a + b))
    (trans (coeff-+ (sh (a + b) (const 𝟙)) r (a + b))
      (trans (cong₂ _⊕_ (QS.sh-const-eq (a + b) 𝟙) (vanish low (a + b) (NP.≤-refl)))
        (F.+-identityʳ 𝟙)))
  nz : coeff (Nm (act u v)) (a + b) ≢ 𝟘
  nz z = nontrivial (trans (sym lc-eq) z)
  Bact : Below isField (Nm (act u v)) (suc (a + b))
  Bact = below-cong (PR.sym Nact) (below-+
    (below-mono (NP.≤-reflexive (NP.+-comm (a + b) 1)) (sh-below (a + b) (const-below 𝟙)))
    (below-mono (NP.n≤1+n (a + b)) low))
  Dg : Degree (Nm (act u v)) (a + b)
  Dg = degree-at nz (λ n lt → vanish Bact n lt)
  ν-eq : ν (act u v) ≡ a + b
  ν-eq = ν-degree (act u v) Dg
