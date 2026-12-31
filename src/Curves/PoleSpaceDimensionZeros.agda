{-# OPTIONS --safe --without-K #-}
-- Distinct zeros of a function in Vₜ on y^m = f(x), with no coprimality of m and d.
--
-- Write Δ = gcd(m, d), m = Δ·q, d = Δ·d′.  Under `CompositeRank.Primitive m f` the coordinate ring has no zero
-- divisors (`Curves.SuperellipticDomain`).
--
-- Result (`zeros≤`).  A non-zero h ∈ Vₜ vanishing at n distinct affine points satisfies n ≤ t.
--
-- Proof.  For each point P_a an interpolant e_a = Π_{b≠a} ℓ_ab with e_a(P_b) = δ_ab, where ℓ_ab is
-- (x − x_b)/(x_a − x_b) or (y − y_b)/(y_a − y_b); so e_a ∈ V_{n(m+d)}.  Take K = Δ·n·(m+d).  The n functions e_a
-- and the dim V_K functions h·w (w ∈ V_K) lie in V_{K+t} and are linearly independent: evaluation at P_a kills
-- h·w and isolates e_a, and then h·Σλw = 0 forces Σλw = 0.  Hence n + dim V_K ≤ dim V_{K+t} ≤ dim V_K + t
-- (`Curves.PoleSpaceDimension.growth`, Δ ∣ K).  This is the argument of `Curves.TwoMapPoleSpace.zeros≤order`
-- with the pole order replaced by the coordinate dimension count.
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Theorem 1.4.11.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_; _*_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.PoleSpaceDimensionZeros {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
open import Curves.SuperellipticPoint isField inverse nontrivial m′ d d>0 f₀ f₀-below using (ι; OnCurve; module Eval)
open import Curves.PoleSpaceDimensionWeight isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (In; In-mono; In-0; In-⊞; In-Σv; In-mu; In-act; σ-below)
open import Curves.PoleSpaceDimensionBasis isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (dim; emb; emb-In; emb-inj; emb-onto; emb-combo; emb-cong; dim-eq)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; 0#; 1#; Poly; module _∣_; _∣_)
open import Algebra.Polynomial.DegreeBound isField as DB using (vanish; below; below-cong; below-*)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (zero; _+_; _∸_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NP
import Data.Fin.Base as Fin
open import Data.Fin.Base using (toℕ; _↑ˡ_; _↑ʳ_; splitAt)
open import Data.Fin.Properties using (_≟_; splitAt-↑ˡ; splitAt-↑ʳ; join-splitAt)
open import Data.Sum.Base using (inj₁; inj₂; [_,_]′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using ([]; _∷_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
import Relation.Binary.PropositionalEquality as P
import Curves.OddPlace {N} isField inverse nontrivial as OP
import Curves.CompositeRank {N} isField inverse nontrivial as CR
import Curves.PolynomialDegree Ring OP.dom as D1
import Curves.SuperellipticDomain isField inverse nontrivial m′ d d>0 f₀ f₀-below as Dom
open import LinearAlgebra.WideKernel isField inverse nontrivial using (wide-kernel)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Kernel)

private
  m : ℕ
  m = suc m′
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  module Fd = CommutativeRing Fld
  module PR = CommutativeRing polyRing
  F′ = Fin (suc N)

open import Algebra.Properties.Monoid.Sum Fd.+-monoid using () renaming (sum to sumF)
open import Algebra.Properties.Monoid.Sum PR.+-monoid using () renaming (sum to sumP)
import Curves.FinSumHom Fd.+-monoid as SF
import Curves.FinSumHom PR.+-monoid as SP
open SP.Into Fd.+-monoid using () renaming (sum-hom to sum-coeff)

------------------------------------------------------------------------
-- Linear combinations.

combo : ∀ {K} → (Fin K → F′) → (Fin K → V) → V
combo z vec = Σv (λ k → const (z k) • vec k)

private
  coeff-const* : ∀ a p n → coeff (const a *ₚ p) n ≡ a ⊗ coeff p n
  coeff-const* a p n = P.trans (coeff-+ (a · p) (𝟘 ∷ [] *ₚ p) n)
    (P.trans (P.cong₂ _⊕_ (coeff-· a p n) (tail n)) (Fd.+-identityʳ _))
    where
    tail : ∀ n → coeff (𝟘 ∷ ([] *ₚ p)) n ≡ 𝟘
    tail zero = P.refl
    tail (suc n) = P.refl

coeff-combo : ∀ {K} (z : Fin K → F′) vec j n → coeff (combo z vec j) n ≡ sumF (λ k → z k ⊗ coeff (vec k j) n)
coeff-combo z vec j n = P.trans (sum-coeff (λ p → coeff p n) P.refl (λ p q → coeff-+ p q n) (λ k → const (z k) *ₚ vec k j))
  (SF.sum-cong (λ k → coeff-const* (z k) (vec k j) n))

-- Linear combinations commute with multiplication; unit vectors δ.
open import Curves.RowNullDet Fld using (sum-single)

act-Σv : ∀ h {K} (g : Fin K → V) → act h (Σv g) ≋ Σv (λ k → act h (g k))
act-Σv h {zero} g = R≋.trans (Linear.cong (act-linear h) (λ _ → PR.refl)) (R≋.trans (Linear.scale (act-linear h) [] 0v) (λ _ → PR.refl))
  where module R≋ = CommutativeRing R
act-Σv h {suc K} g = R≋.trans (Linear.add (act-linear h) (g Fin.zero) (Σv (λ k → g (Fin.suc k))))
                              (λ c → PR.+-congˡ (act-Σv h (λ k → g (Fin.suc k)) c))
  where module R≋ = CommutativeRing R

act-combo : ∀ h {K} (z : Fin K → F′) w → act h (combo z w) ≋ combo z (λ k → act h (w k))
act-combo h z w = R≋.trans (act-Σv h (λ k → const (z k) • w k)) (λ c → sumP-cong (λ k → act h (const (z k) • w k) c) (λ k → (const (z k) • act h (w k)) c) (λ k → Linear.scale (act-linear h) (const (z k)) (w k) c))
  where module R≋ = CommutativeRing R

δ : ∀ {D} → Fin D → Fin D → F′
δ k a with a ≟ k
... | yes _ = 𝟙
... | no _ = 𝟘

pick : ∀ {D} (z : Fin D → F′) a → sumF (λ c → z c ⊗ δ c a) ≡ z a
pick z a = P.trans (sum-single (λ c → z c ⊗ δ c a) a off) (P.trans (P.cong (z a ⊗_) (on-a a)) (Fd.*-identityʳ (z a)))
  where
  on-a : ∀ a → δ a a ≡ 𝟙
  on-a a with a ≟ a
  ... | yes _ = P.refl
  ... | no ne = ⊥-elim (ne P.refl)
  off : ∀ c → c ≢ a → z c ⊗ δ c a ≡ 𝟘
  off c ne with a ≟ c
  ... | yes e = ⊥-elim (ne (P.sym e))
  ... | no _ = Fd.zeroʳ (z c)


-- More vectors than the dimension of V_T are dependent.
module _ (T : ℕ) {K : ℕ} (vec : Fin K → V) (I : ∀ k → In T (vec k)) where
  private
    c : Fin K → Fin (dim T) → F′
    c k = proj₁ (emb-onto T (vec k) (I k))

    M : Matrix (dim T) K
    M a k = c k a

    finish : (Σ (Fin K → F′) λ z → Kernel M z × Σ (Fin K) λ k → z k ≢ 𝟘) →
             Σ (Fin K → F′) λ z → combo z vec ≋ 0v × Σ (Fin K) λ k → z k ≢ 𝟘
    finish (z , ker , k , zk) = z , zero-combo , k , zk
      where
      kerF : ∀ a → sumF (λ k → z k ⊗ c k a) ≡ 𝟘
      kerF a = P.trans (SF.sum-cong (λ k → Fd.*-comm (z k) (c k a))) (ker a)
      zero-combo : combo z vec ≋ 0v
      zero-combo j = coeffs λ n → P.trans (coeff-combo z vec j n) (P.trans
        (SF.sum-cong (λ k → P.cong (z k ⊗_) (at (proj₂ (emb-onto T (vec k) (I k)) j) n)))
        (P.trans (P.sym (emb-combo T z c j n)) (P.trans (at (emb-cong T kerF j) n) (emb-combo T {0} (λ ()) (λ ()) j n))))

  dependent : dim T < K → Σ (Fin K → F′) λ z → combo z vec ≋ 0v × Σ (Fin K) λ k → z k ≢ 𝟘
  dependent lt = finish (wide-kernel M lt)

------------------------------------------------------------------------
-- x, y and constants: weights and values.

xR yR : V
xR = sh 1 (const 𝟙) • 1v
yR = mu 1v

private
  zero-term : ∀ n {p} k → p ≈ₚ [] → Below isField (sh n (σ p)) k
  zero-term n k z = below-cong (PR.sym (PR.trans (sh-cong n (σ-cong z)) (sh-[] n))) (below λ i _ → P.refl)

  const-below : ∀ a → Below isField (const a) 1
  const-below a = below λ { (suc i) _ → P.refl ; zero () }

  In-scaled1 : ∀ p k → Below isField p (suc k) → In (k ℕ.* m) (p • 1v)
  In-scaled1 p k B Fin.zero = σ-below (p *ₚ const 𝟙) k (below-cong (PR.sym (PR.*-identityʳ p)) B)
  In-scaled1 p k B (Fin.suc j) = zero-term (suc (toℕ j) ℕ.* d) (suc (k ℕ.* m)) (PR.zeroʳ p)

In-ι : ∀ c → In 0 (ι c)
In-ι c = In-scaled1 (const c) 0 (const-below c)

In-x : In m xR
In-x = P.subst (λ w → In w xR) (NP.*-identityˡ m) (In-scaled1 (sh 1 (const 𝟙)) 1 (below λ { (suc (suc i)) _ → P.refl ; zero () ; (suc zero) (s≤s ()) }))

In-1 : In 0 1v
In-1 Fin.zero = σ-below (const 𝟙) 0 (const-below 𝟙)
In-1 (Fin.suc j) = zero-term (suc (toℕ j) ℕ.* d) 1 PR.refl

In-y : In d yR
In-y = In-mu {0} {1v} In-1

------------------------------------------------------------------------
-- Lines and products.

line : V → F′ → F′ → V
line g b c = act (ι c) (g ⊞ ι (⊖ b))

In-line : ∀ {w} g b c → In w g → In w (line g b c)
In-line {w} g b c G = In-act {0} {w} {ι c} {g ⊞ ι (⊖ b)} (In-ι c) (In-⊞ {w} {g} {ι (⊖ b)} G (In-mono {0} {w} {ι (⊖ b)} z≤n (In-ι (⊖ b))))

prodR : ∀ {k} → (Fin k → V) → V
prodR {zero} g = 1v
prodR {suc k} g = act (g Fin.zero) (prodR (λ i → g (Fin.suc i)))

prodF : ∀ {k} → (Fin k → F′) → F′
prodF {zero} g = 𝟙
prodF {suc k} g = g Fin.zero ⊗ prodF (λ i → g (Fin.suc i))

In-prod : ∀ {k w} (g : Fin k → V) → (∀ i → In w (g i)) → In (k ℕ.* w) (prodR g)
In-prod {zero} g G = In-1
In-prod {suc k} {w} g G = In-act {w} {k ℕ.* w} {g Fin.zero} {prodR (λ i → g (Fin.suc i))} (G Fin.zero) (In-prod (λ i → g (Fin.suc i)) (λ i → G (Fin.suc i)))

prodF-one : ∀ {k} (g : Fin k → F′) → (∀ i → g i ≡ 𝟙) → prodF g ≡ 𝟙
prodF-one {zero} g _ = P.refl
prodF-one {suc k} g e = P.trans (P.cong₂ _⊗_ (e Fin.zero) (prodF-one (λ i → g (Fin.suc i)) (λ i → e (Fin.suc i)))) (Fd.*-identityʳ 𝟙)

prodF-zero : ∀ {k} (g : Fin k → F′) c → g c ≡ 𝟘 → prodF g ≡ 𝟘
prodF-zero g Fin.zero z = P.trans (P.cong (_⊗ prodF (λ i → g (Fin.suc i))) z) (Fd.zeroˡ _)
prodF-zero g (Fin.suc c) z = P.trans (P.cong (g Fin.zero ⊗_) (prodF-zero (λ i → g (Fin.suc i)) c z)) (Fd.zeroʳ _)

module Values (x y : F′) (on : OnCurve (x , y)) where
  open Eval x y on

  ev-x : ev xR ≡ x
  ev-x = P.trans (ev-scale (sh 1 (const 𝟙)) 1v) (P.trans (P.cong (E ⊗_) ev-1) (P.trans (Fd.*-identityʳ E)
           (P.trans (Fd.+-identityˡ _) (P.trans (P.cong (x ⊗_) (P.trans (P.cong (𝟙 ⊕_) (Fd.zeroʳ x)) (Fd.+-identityʳ 𝟙)))
           (Fd.*-identityʳ x)))))
    where
    E = eval (sh 1 (const 𝟙)) x

  ev-y : ev yR ≡ y
  ev-y = P.trans (ev-mu 1v) (P.trans (P.cong (y ⊗_) ev-1) (Fd.*-identityʳ y))

  ev-prod : ∀ {k} (g : Fin k → V) → ev (prodR g) ≡ prodF (λ i → ev (g i))
  ev-prod {zero} g = ev-1
  ev-prod {suc k} g = P.trans (ev-act (g Fin.zero) (prodR (λ i → g (Fin.suc i)))) (P.cong (ev (g Fin.zero) ⊗_) (ev-prod (λ i → g (Fin.suc i))))

  ev-line : ∀ g b c → ev (line g b c) ≡ c ⊗ (ev g ⊕ (⊖ b))
  ev-line g b c = P.trans (ev-act (ι c) (g ⊞ ι (⊖ b))) (P.cong₂ _⊗_ (ev-ι′ c) (P.trans (ev-+ g (ι (⊖ b))) (P.cong (ev g ⊕_) (ev-ι′ (⊖ b)))))

------------------------------------------------------------------------
-- The factor ℓ_pq: 1 at p, 0 at q.

private
  diff≢0 : ∀ {a b} → a ≢ b → a ⊕ (⊖ b) ≢ 𝟘
  diff≢0 {a} {b} ne z = ne (P.trans (P.sym (Fd.+-identityʳ a)) (P.trans (P.cong (a ⊕_) (P.sym (Fd.-‿inverseˡ b)))
    (P.trans (P.sym (Fd.+-assoc a (⊖ b) b)) (P.trans (P.cong (_⊕ b) z) (Fd.+-identityˡ b)))))

  inv : ∀ a → a ≢ 𝟘 → F′
  inv a nz = proj₁ (inverse a nz)

  inv-l : ∀ a nz → inv a nz ⊗ a ≡ 𝟙
  inv-l a nz = P.trans (Fd.*-comm (inv a nz) a) (proj₂ (inverse a nz))

  self : ∀ c a nz → c ≡ a → inv a nz ⊗ c ≡ 𝟙
  self c a nz P.refl = inv-l a nz

  gone : ∀ c b → c ⊗ (b ⊕ (⊖ b)) ≡ 𝟘
  gone c b = P.trans (P.cong (c ⊗_) (Fd.-‿inverseʳ b)) (Fd.zeroʳ c)

factor : (p q : F′ × F′) → p ≢ q → V
factor (xa , ya) (xb , yb) ne with xa ≟ xb
... | no nx = line xR xb (inv (xa ⊕ (⊖ xb)) (diff≢0 nx))
... | yes ex = line yR yb (inv (ya ⊕ (⊖ yb)) (diff≢0 (λ ey → ne (P.cong₂ _,_ ex ey))))

factor-In : ∀ p q ne → In (m + d) (factor p q ne)
factor-In (xa , ya) (xb , yb) ne with xa ≟ xb
... | no nx = In-line xR xb _ (In-mono {m} {m + d} {xR} (NP.m≤m+n m d) In-x)
... | yes ex = In-line yR yb _ (In-mono {d} {m + d} {yR} (NP.m≤n+m d m) In-y)

factor-p : ∀ p q ne (on : OnCurve p) → Eval.ev (proj₁ p) (proj₂ p) on (factor p q ne) ≡ 𝟙
factor-p (xa , ya) (xb , yb) ne on with xa ≟ xb
... | no nx = P.trans (Values.ev-line xa ya on xR xb _) (self _ _ (diff≢0 nx) (P.cong (_⊕ (⊖ xb)) (Values.ev-x xa ya on)))
... | yes ex = P.trans (Values.ev-line xa ya on yR yb _) (self _ _ _ (P.cong (_⊕ (⊖ yb)) (Values.ev-y xa ya on)))

factor-q : ∀ p q ne (on : OnCurve q) → Eval.ev (proj₁ q) (proj₂ q) on (factor p q ne) ≡ 𝟘
factor-q (xa , ya) (xb , yb) ne on with xa ≟ xb
... | no nx = P.trans (Values.ev-line xb yb on xR xb c) (P.trans (P.cong (λ w → c ⊗ (w ⊕ (⊖ xb))) (Values.ev-x xb yb on)) (gone c xb))
  where c = inv (xa ⊕ (⊖ xb)) (diff≢0 nx)
... | yes ex = P.trans (Values.ev-line xb yb on yR yb c) (P.trans (P.cong (λ w → c ⊗ (w ⊕ (⊖ yb))) (Values.ev-y xb yb on)) (gone c yb))
  where c = inv (ya ⊕ (⊖ yb)) (diff≢0 (λ ey → ne (P.cong₂ _,_ ex ey)))

------------------------------------------------------------------------
-- Interpolants at n distinct points.

-- dim V_(K+t) ≤ dim V_K + t when Δ ∣ K (`Curves.PoleSpaceDimension.growth`).
module Step (Δ q d′ : ℕ) (Δ>0 : 0 < Δ) (m≡ : m ≡ Δ ℕ.* q) (d≡ : d ≡ Δ ℕ.* d′) (cop : Coprime q d′) where
  open import Curves.PoleSpaceDimension m d Δ q d′ (s≤s z≤n) Δ>0 m≡ d≡ cop using (growth)
  open import Curves.PoleSpaceDimensionCount m d (s≤s z≤n) using (Σ<; count; Σ<-split; Σ<-cong)
  open import Data.Nat.Divisibility using (_∣_)

  dim-step : ∀ K t → Δ ∣ K → dim (K + t) ≤ dim K + t
  dim-step K t ΔK = P.subst (_≤ dim K + t) (P.sym eq)
      (NP.+-monoʳ-≤ (dim K) (P.subst (_≤ t) (P.sym shift) (growth K t ΔK)))
    where
    shift : Σ< (λ j → count (suc K + j)) t ≡ Σ< (λ j → count (K + suc j)) t
    shift = Σ<-cong t (λ j _ → P.cong count (P.sym (NP.+-suc K j)))
    eq : dim (K + t) ≡ dim K + Σ< (λ j → count (suc K + j)) t
    eq = P.trans (dim-eq (K + t)) (P.trans (Σ<-split count (suc K) t) (P.cong (_+ Σ< (λ j → count (suc K + j)) t) (P.sym (dim-eq K))))

module Interpolation {n : ℕ} (pts : Fin n → F′ × F′) (on : ∀ a → OnCurve (pts a))
                     (distinct : ∀ a b → pts a ≡ pts b → a ≡ b) where

  evP : Fin n → V → F′
  evP a = Eval.ev (proj₁ (pts a)) (proj₂ (pts a)) (on a)

  fac : Fin n → Fin n → V
  fac a b with a ≟ b
  ... | yes _ = 1v
  ... | no ne = factor (pts a) (pts b) (λ e → ne (distinct a b e))

  interp : Fin n → V
  interp a = prodR (fac a)

  interp-In : ∀ a → In (n ℕ.* (m + d)) (interp a)
  interp-In a = In-prod (fac a) fac-In
    where
    fac-In : ∀ b → In (m + d) (fac a b)
    fac-In b with a ≟ b
    ... | yes _ = In-mono {0} {m + d} {1v} z≤n In-1
    ... | no ne = factor-In (pts a) (pts b) _

  interp-self : ∀ a → evP a (interp a) ≡ 𝟙
  interp-self a = P.trans (Values.ev-prod (proj₁ (pts a)) (proj₂ (pts a)) (on a) (fac a)) (prodF-one _ one)
    where
    one : ∀ b → evP a (fac a b) ≡ 𝟙
    one b with a ≟ b
    ... | yes _ = Eval.ev-1 (proj₁ (pts a)) (proj₂ (pts a)) (on a)
    ... | no ne = factor-p (pts a) (pts b) _ (on a)

  interp-other : ∀ a c → a ≢ c → evP c (interp a) ≡ 𝟘
  interp-other a c ac = P.trans (Values.ev-prod (proj₁ (pts c)) (proj₂ (pts c)) (on c) (fac a)) (prodF-zero _ c zero-c)
    where
    zero-c : evP c (fac a c) ≡ 𝟘
    zero-c with a ≟ c
    ... | yes e = ⊥-elim (ac e)
    ... | no ne = factor-q (pts a) (pts c) _ (on c)

  ----------------------------------------------------------------------
  -- The count.

  module Count (Δ q d′ : ℕ) (Δ>0 : 0 < Δ) (m≡ : m ≡ Δ ℕ.* q) (d≡ : d ≡ Δ ℕ.* d′) (cop : Coprime q d′)
               {d₁} (df : D1.Degree f d₁) (prim : CR.Primitive m f) where

    open import Curves.PoleSpaceDimension m d Δ q d′ (s≤s z≤n) Δ>0 m≡ d≡ cop using (growth)
    open import Curves.PoleSpaceDimensionCount m d (s≤s z≤n) using (Σ<; count; Σ<-split; Σ<-cong)
    open import Data.Nat.Divisibility using (_∣_; n∣m*n; m∣m*n)
    open Step Δ q d′ Δ>0 m≡ d≡ cop using (dim-step)

    private
      sumF-split : ∀ a b (g : Fin (a + b) → F′) → sumF g ≡ sumF (λ i → g (i ↑ˡ b)) ⊕ sumF (λ j → g (a ↑ʳ j))
      sumF-split zero b g = P.sym (Fd.+-identityˡ _)
      sumF-split (suc a) b g = P.trans (P.cong (g Fin.zero ⊕_) (sumF-split a b (λ i → g (Fin.suc i)))) (P.sym (Fd.+-assoc _ _ _))

      ev-combo : ∀ a {K} (z : Fin K → F′) vec → evP a (combo z vec) ≡ sumF (λ k → z k ⊗ evP a (vec k))
      ev-combo a z vec = P.trans (Eval.ev-Σ x y (on a) (λ k → const (z k) • vec k)) (SF.sum-cong (λ k → P.trans (Eval.ev-scale x y (on a) (const (z k)) (vec k))
                           (P.cong (_⊗ evP a (vec k)) (eval-const (z k) x))))
        where x = proj₁ (pts a) ; y = proj₂ (pts a)

    zeros≤ : ∀ t h → In t h → ¬ (h ≋ 0v) → (∀ a → evP a h ≡ 𝟘) → n ≤ t
    zeros≤ t h hI nh vanish = NP.+-cancelˡ-≤ D n t (P.subst (_≤ D + t) (NP.+-comm n D)
                                (NP.≤-trans (NP.≮⇒≥ absurd) (dim-step K t ΔK)))
      where
      W0 = n ℕ.* (m + d)
      K = Δ ℕ.* W0
      T = K + t
      D = dim K
      ΔK : Δ ∣ K
      ΔK = m∣m*n W0
      hw : Fin D → V
      hw b = act h (emb K (δ b))
      vec : Fin (n + D) → V
      vec k = [ interp , hw ]′ (splitAt n k)
      vec-In : ∀ k → In T (vec k)
      vec-In k = go (splitAt n k)
        where
        go : ∀ s → In T ([ interp , hw ]′ s)
        go (inj₁ a) = In-mono {W0} {T} {interp a} (NP.≤-trans (NP.m≤n*m W0 Δ {{ℕ.>-nonZero Δ>0}}) (NP.m≤m+n K t)) (interp-In a)
        go (inj₂ b) = P.subst (λ w → In w (hw b)) (NP.+-comm t K) (In-act {t} {K} {h} {emb K (δ b)} hI (emb-In K (δ b)))
      vec-l : ∀ a → vec (a ↑ˡ D) ≡ interp a
      vec-l a = P.cong [ interp , hw ]′ (splitAt-↑ˡ n a D)
      vec-r : ∀ b → vec (n ↑ʳ b) ≡ hw b
      vec-r b = P.cong [ interp , hw ]′ (splitAt-↑ʳ n D b)

      absurd : ¬ (dim T < n + D)
      absurd lt = contra (dependent T vec vec-In lt)
        where
       contra : (Σ (Fin (n + D) → F′) λ z → combo z vec ≋ 0v × Σ (Fin (n + D)) λ k → z k ≢ 𝟘) → ⊥
       contra (z , cz , k , zk) = zk (z-zero k)
        where
        z₁ : Fin n → F′
        z₁ a = z (a ↑ˡ D)
        z₂ : Fin D → F′
        z₂ b = z (n ↑ʳ b)

        second-ev : ∀ a → sumF (λ c → z₂ c ⊗ evP a (vec (n ↑ʳ c))) ≡ 𝟘
        second-ev a = SF.sum-zero (λ c → P.trans (P.cong (λ v → z₂ c ⊗ evP a v) (vec-r c))
          (P.trans (P.cong (z₂ c ⊗_) (P.trans (Eval.ev-act (proj₁ (pts a)) (proj₂ (pts a)) (on a) h (emb K (δ c)))
            (P.trans (P.cong (_⊗ evP a (emb K (δ c))) (vanish a)) (Fd.zeroˡ _)))) (Fd.zeroʳ (z₂ c))))

        z₁-zero : ∀ a → z₁ a ≡ 𝟘
        z₁-zero a = P.sym (P.trans (P.sym (Eval.ev-0 (proj₁ (pts a)) (proj₂ (pts a)) (on a)))
          (P.trans (P.sym (Eval.ev-cong (proj₁ (pts a)) (proj₂ (pts a)) (on a) cz))
          (P.trans (ev-combo a z vec) (P.trans (sumF-split n D _)
          (P.trans (P.cong₂ _⊕_ first (second-ev a)) (Fd.+-identityʳ _))))))
          where
          first : sumF (λ b → z₁ b ⊗ evP a (vec (b ↑ˡ D))) ≡ z₁ a
          first = P.trans (sum-single _ a (λ b ne → P.trans (P.cong (λ v → z₁ b ⊗ evP a v) (vec-l b))
                    (P.trans (P.cong (z₁ b ⊗_) (interp-other b a ne)) (Fd.zeroʳ (z₁ b)))))
                  (P.trans (P.cong (λ v → z₁ a ⊗ evP a v) (vec-l a)) (P.trans (P.cong (z₁ a ⊗_) (interp-self a)) (Fd.*-identityʳ _)))

        B : combo z₂ hw ≋ 0v
        B j = coeffs λ i → P.trans (coeff-combo z₂ hw j i) (P.trans (P.sym (sec i)) (P.trans (P.sym (Fd.+-identityˡ _))
          (P.trans (P.cong (_⊕ sumF (λ c → z (n ↑ʳ c) ⊗ coeff (vec (n ↑ʳ c) j) i)) (P.sym (fst i))) (P.trans (P.sym (sumF-split n D (λ k → z k ⊗ coeff (vec k j) i)))
          (P.trans (P.sym (coeff-combo z vec j i)) (at (cz j) i))))))
          where
          fst : ∀ i → sumF (λ (b : Fin n) → z (b ↑ˡ D) ⊗ coeff (vec (b ↑ˡ D) j) i) ≡ 𝟘
          fst i = SF.sum-zero {n} {λ (b : Fin n) → z (b ↑ˡ D) ⊗ coeff (vec (b ↑ˡ D) j) i}
            (λ b → P.trans (P.cong (_⊗ coeff (vec (b ↑ˡ D) j) i) (z₁-zero b)) (Fd.zeroˡ (coeff (vec (b ↑ˡ D) j) i)))
          sec : ∀ i → sumF (λ c → z (n ↑ʳ c) ⊗ coeff (vec (n ↑ʳ c) j) i) ≡ sumF (λ c → z₂ c ⊗ coeff (hw c j) i)
          sec i = SF.sum-cong (λ c → P.cong (λ v → z₂ c ⊗ coeff (v j) i) (vec-r c))

        w0 : V
        w0 = combo z₂ (λ c → emb K (δ c))

        C : w0 ≋ 0v
        C = Dom.no-zero-divisor df prim h w0 (λ j → PR.trans (act-combo h z₂ (λ c → emb K (δ c)) j) (B j)) nh

        Dz : emb K (λ a → sumF (λ c → z₂ c ⊗ δ c a)) ≋ 0v
        Dz j = coeffs λ i → P.trans (emb-combo K z₂ (λ c → δ c) j i)
                 (P.trans (P.sym (coeff-combo z₂ (λ c → emb K (δ c)) j i)) (at (C j) i))

        z₂-zero : ∀ b → z₂ b ≡ 𝟘
        z₂-zero b = P.trans (P.sym (pick z₂ b)) (emb-inj K _ Dz b)

        z-zero : ∀ k → z k ≡ 𝟘
        z-zero k = go (splitAt n k) (join-splitAt n D k)
          where
          go : ∀ s → Fin.join n D s ≡ k → z k ≡ 𝟘
          go (inj₁ a) e = P.trans (P.cong z (P.sym e)) (z₁-zero a)
          go (inj₂ b) e = P.trans (P.cong z (P.sym e)) (z₂-zero b)
