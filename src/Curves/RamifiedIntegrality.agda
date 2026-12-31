{-# OPTIONS --safe --without-K #-}
-- The Eisenstein step of the integral closure of R = F[x][y]/(y^m − f) at a prime p dividing f exactly once.
--
-- Setting as in `Curves.RamifiedPlaceOrder`: p ∈ F[x] prime, f = u·p with p ∤ u, and
--     ord_P (Σ_{j<m} v_j y^j) = min_j (m·v_p(v_j) + j)
-- is a discrete valuation on R (`Ord-act`).
--
-- `Ord≥m-Div`: ord_P h ≥ m ⇒ p divides every coordinate h_j.
--
-- Result (`integral-Div`). Let h ∈ R satisfy
--     hⁿ + Σ_{k<n} c_k·hᵏ = 0      with pⁿ⁻ᵏ ∣ c_k  (c_k ∈ F[x]).
-- Then p divides every coordinate h_j.  This is the case h = f·w of a monic equation
-- wⁿ + Σ b_k wᵏ = 0 for w ∈ Frac R: multiplying by fⁿ gives c_k = b_k·fⁿ⁻ᵏ, and p ∣ f.
--
-- Proof. If h ≠ 0 let w = ord_P h.  If w ≥ m then every coordinate has weight e·m + j ≥ m with j < m, so e ≥ 1.
-- If w < m then ord_P(hⁿ) = n·w, while every other term has p-weight ≥ (n − k)·m + k·w > n·w (`LoB`, a lower
-- bound on all coordinates).  A sum whose first term has order a and whose rest is bounded below by b > a is not 0.
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Proposition 3.7.3 (Kummer
-- extensions; y is a uniformizer at the totally ramified place over p).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; Σ)
open import Data.Sum.Base using (_⊎_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Curves.DecDomain using (DecDomain)

module Curves.RamifiedIntegrality {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  (Dom : DecDomain (Algebra.Polynomial.Base.polyRing isField))
  (p : Poly isField) (p≉0 : ¬ CommutativeRing._≈_ (Algebra.Polynomial.Base.polyRing isField) p
                                (CommutativeRing.0# (Algebra.Polynomial.Base.polyRing isField)))
  where

open import Algebra.Polynomial.Base isField using (polyRing)
private module PR = CommutativeRing polyRing
open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (P; V; _≋_; _⊞_; _•_; 0v; 1v; Σv; act; f)
open import Curves.PlaceValuation polyRing Dom p p≉0 using (Div; B; Ex; B-≤; B-+; B-cong; B-zero; B-neg; B-*; Ex-notB)
open import Curves.PlaceValuationStrict polyRing Dom p p≉0 using (Ex→B)
import Curves.RamifiedPlaceOrder isField inverse nontrivial m′ d d>0 f₀ f₀-below Dom p p≉0 as RPO
open DecDomain Dom using (dec)
open import Data.Nat.Base using (zero; _+_; _*_; _∸_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (zero; suc; toℕ)
open import Data.Fin.Properties using (toℕ<n; all?)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (yes; no)
import Relation.Binary.PropositionalEquality as Eq
open Eq using (refl)

private
  m : ℕ
  m = suc m′

-- Powers in R.
pwv : V → ℕ → V
pwv h zero = 1v
pwv h (suc k) = act h (pwv h k)

module _ (euclid : ∀ x y → Div (PR._*_ x y) → Div x ⊎ Div y)
         (u : P) (f≈ : f PR.≈ PR._*_ u p) (u-prime : ¬ Div u)
         (val : ∀ x → ¬ x PR.≈ PR.0# → Σ ℕ λ e → Ex e x) where

  private
    Ord : ℕ → V → Set
    Ord = RPO.At.Ord euclid u f≈ u-prime val
    Low : ℕ → V → Fin m → Set
    Low = RPO.At.Low euclid u f≈ u-prime val
    Ord-one : Ord 0 1v
    Ord-one = RPO.At.Ord-one euclid u f≈ u-prime val
    Ord-act : ∀ {k n a v} → Ord k a → Ord n v → Ord (k + n) (act a v)
    Ord-act = RPO.At.Ord-act euclid u f≈ u-prime val
    Ord-exists : ∀ v → ¬ v ≋ 0v → Σ ℕ λ n → Ord n v
    Ord-exists = RPO.At.Ord-exists euclid u f≈ u-prime val

  ------------------------------------------------------------------
  -- Lower bounds on the weights of all coordinates.

  -- Grades occur in B only under pⁿ, which does not determine them: they are explicit here.
  private
    Bz : ∀ n → B n PR.0#
    Bz n = B-zero euclid {n}
    Bc : ∀ n {x y} → x PR.≈ y → B n x → B n y
    Bc n = B-cong euclid {n}
    B+ : ∀ n {x y} → B n x → B n y → B n (PR._+_ x y)
    B+ n = B-+ euclid {n}
    Bneg : ∀ n {x} → B n x → B n (PR.-_ x)
    Bneg n = B-neg euclid {n}
    B* : ∀ a b {x y} → B a x → B b y → B (a + b) (PR._*_ x y)
    B* a b = B-* euclid {a} {b}
    B≤ : ∀ k n {x} → k ≤ n → B n x → B k x
    B≤ k n = B-≤ euclid {k} {n}

  LoB : ℕ → V → Set
  LoB b v = ∀ j → Σ ℕ λ e → B e (v j) × b ≤ e * m + toℕ j

  private
    b≤bm : ∀ b j → b ≤ b * m + j
    b≤bm b j = NP.≤-trans (NP.m≤m*n b m) (NP.m≤m+n (b * m) j)

  LoB-zero₀ : ∀ {b x} (j : Fin m) → x PR.≈ PR.0# → Σ ℕ λ e → B e x × b ≤ e * m + toℕ j
  LoB-zero₀ {b} j z = b , Bc b (PR.sym z) (Bz b) , b≤bm b (toℕ j)

  LoB-zero : ∀ {b} → LoB b 0v
  LoB-zero j = LoB-zero₀ j PR.refl

  LoB-+ : ∀ {b s t} → LoB b s → LoB b t → LoB b (s ⊞ t)
  LoB-+ ls lt j with ls j | lt j
  ... | (e₁ , x₁ , le₁) | (e₂ , x₂ , le₂) with NP.≤-total e₁ e₂
  ...   | inj₁ e₁≤e₂ = e₁ , B+ e₁ x₁ (B≤ e₁ e₂ e₁≤e₂ x₂) , le₁
  ...   | inj₂ e₂≤e₁ = e₂ , B+ e₂ (B≤ e₂ e₁ e₂≤e₁ x₁) x₂ , le₂

  LoB-Σ : ∀ {b n} (g : Fin n → V) → (∀ k → LoB b (g k)) → LoB b (Σv g)
  LoB-Σ {n = zero} g h = LoB-zero
  LoB-Σ {n = suc n} g h = LoB-+ {s = g zero} (h zero) (LoB-Σ (λ k → g (suc k)) (λ k → h (suc k)))

  LoB-scale : ∀ {e b c v} → B e c → LoB b v → LoB (e * m + b) (c • v)
  LoB-scale {e} {b} xc lv j with lv j
  ... | (e′ , x′ , le) = e + e′ , B* e e′ xc x′ ,
        Eq.subst (e * m + b ≤_) (Eq.trans (Eq.sym (NP.+-assoc (e * m) (e′ * m) (toℕ j)))
                                 (Eq.cong (_+ toℕ j) (Eq.sym (NP.*-distribʳ-+ m e e′))))
                 (NP.+-monoʳ-≤ (e * m) le)

  LoB-mono : ∀ {a b v} → a ≤ b → LoB b v → LoB a v
  LoB-mono a≤b lv j with lv j
  ... | (e , x , le) = e , x , NP.≤-trans a≤b le

  Ord⇒LoB : ∀ {n v} → Ord n v → LoB n v
  Ord⇒LoB (l , _) j with l j
  ... | inj₁ z = LoB-zero₀ j z
  ... | inj₂ (e , x , le) = e , Ex→B e x , le

  -- A sum whose first summand has order a and whose rest is bounded below by b > a is non-zero.
  Ord-LoB-nonzero : ∀ {a b s t} → Ord a s → LoB b t → a < b → ¬ (s ⊞ t) ≋ 0v
  Ord-LoB-nonzero {a} {b} {s} {t} (_ , j , e , x , q) lt a<b z with lt j
  ... | (e′ , x′ , le) = Ex-notB euclid {e} x (Bc (suc e) back (B+ (suc e) zero-sum (Bneg (suc e) (B≤ (suc e) e′ e<e′ x′))))
    where
    e<e′ : e < e′
    e<e′ = NP.*-cancelʳ-< m e e′ (NP.+-cancelʳ-< (toℕ j) (e * m) (e′ * m)
             (Eq.subst (_< e′ * m + toℕ j) q (NP.<-≤-trans a<b le)))
    zero-sum : B (suc e) (PR._+_ (s j) (t j))
    zero-sum = Bc (suc e) (PR.sym (z j)) (Bz (suc e))
    back : PR._+_ (PR._+_ (s j) (t j)) (PR.-_ (t j)) PR.≈ s j
    back = PR.trans (PR.+-assoc (s j) (t j) (PR.-_ (t j)))
             (PR.trans (PR.+-congˡ {s j} (PR.-‿inverseʳ (t j))) (PR.+-identityʳ (s j)))

  Ord-pwv : ∀ {w h} → Ord w h → ∀ k → Ord (k * w) (pwv h k)
  Ord-pwv o zero = Ord-one
  Ord-pwv o (suc k) = Ord-act o (Ord-pwv o k)

  ------------------------------------------------------------------
  -- The Eisenstein step.

  private
    gap : ∀ n k w → k < n → w < m → n * w < (n ∸ k) * m + k * w
    gap n k w k<n w<m with NP.m≤n⇒∃[o]m+o≡n (NP.<⇒≤ k<n)
    ... | (o , refl) with o
    ...   | zero = ⊥-elim (NP.<-irrefl (Eq.sym (NP.+-identityʳ k)) k<n)
    ...   | suc r = Eq.subst₂ _<_ (Eq.sym (NP.*-distribʳ-+ w k (suc r)))
                (Eq.cong (λ t → t * m + k * w) (Eq.sym (NP.m+n∸m≡n k (suc r))))
                (Eq.subst (_< suc r * m + k * w) (NP.+-comm (suc r * w) (k * w))
                  (NP.+-monoˡ-< (k * w) (NP.*-monoʳ-< (suc r) w<m)))

    weight≥m : ∀ {w e} (j : Fin m) → m ≤ w → w ≤ e * m + toℕ j → 1 ≤ e
    weight≥m {e = zero} j m≤w le = ⊥-elim (NP.<⇒≱ (toℕ<n j) (NP.≤-trans m≤w le))
    weight≥m {e = suc e} j _ _ = s≤s z≤n

    B1⇒Div : ∀ {x} → B 1 x → Div x
    B1⇒Div (y , e) = y , PR.trans e (PR.*-congˡ {y} (PR.*-identityʳ p))

  -- Order at least m at the ramified place forces p into every coordinate: weight e·m + j ≥ m with j < m gives e ≥ 1.
  Ord≥m-Div : ∀ {w h} → Ord w h → m ≤ w → ∀ j → Div (h j)
  Ord≥m-Div {w} {h} o m≤w j = coordinate (Data.Product.Base.proj₁ o j)
    where
    coordinate : Low w h j → Div (h j)
    coordinate (inj₁ z) = B1⇒Div (Bc 1 (PR.sym z) (Bz 1))
    coordinate (inj₂ (e , x , le)) = B1⇒Div (B≤ 1 e (weight≥m j m≤w le) (Ex→B e x))

  integral-Div : ∀ (h : V) n (c : Fin n → P) → (∀ k → B (n ∸ toℕ k) (c k)) →
                 pwv h n ⊞ Σv (λ k → c k • pwv h (toℕ k)) ≋ 0v → ∀ j → Div (h j)
  integral-Div h n c bc eq with all? (λ j → dec (h j))
  ... | yes z = λ j → B1⇒Div (Bc 1 (PR.sym (z j)) (Bz 1))
  ... | no nz with Ord-exists h (λ z → nz z)
  ...   | (w , o) with NP.<-≤-connex w m
  ...     | inj₂ m≤w = Ord≥m-Div o m≤w
  ...     | inj₁ w<m = ⊥-elim (Ord-LoB-nonzero (Ord-pwv o n) rest NP.≤-refl eq)
    where
    term : ∀ k → LoB (suc (n * w)) (c k • pwv h (toℕ k))
    term k = LoB-mono (gap n (toℕ k) w (toℕ<n k) w<m)
               (LoB-scale {n ∸ toℕ k} (bc k) (Ord⇒LoB (Ord-pwv o (toℕ k))))
    rest : LoB (suc (n * w)) (Σv (λ k → c k • pwv h (toℕ k)))
    rest = LoB-Σ _ term
