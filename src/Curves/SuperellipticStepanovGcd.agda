{-# OPTIONS --safe --without-K #-}
-- The Bombieri–Stepanov bound for y^m = f(x) over F_q, q = s², for any Δ = gcd(m, d):
--
--     N + 1 ≤ q + (2g + Δ)·s,
--
-- N the number of affine points, g the constant of `Curves.PoleSpaceGenus` (dim Vₜ ≥ t + 1 − g for Δ ∣ t).
--
-- Hypotheses: F = Fin q a field; m ≥ 1, f = X^d + f₀ monic of degree d > 0; m = Δq′, d = Δd′ with gcd(q′, d′) = 1;
-- f primitive (`CompositeRank.Primitive m f`: y^m − f is irreducible in the sense used there); p prime, p = 0 in F,
-- s = p^e, q = s·s; s > (g+1)(g+Δ); and (m − 1)·d ≤ s + 2g.  The last hypothesis is used only to get
-- dim V_T ≤ T + 1 − g at T = sℓ + b (`PoleSpaceGenus.upper` needs T ≥ (m − 1)d).
--
-- Result (`Stepanov.Bound.bound`): for n distinct affine points, n + 1 ≤ s·s + (g + g + Δ)·s.
-- `Stepanov.bound′` and `Stepanov.affine-bound` (the enumerated list of all affine points) replace
-- (m − 1)·d ≤ s + 2g by m + Δ ≤ s + 2, using `PoleSpaceGenus.genus-lower` (2g ≥ (m − 1)d − m − Δ + 2).
-- Some such condition is needed by this proof: for d = 1, g = 0 and s > Δ = 1 does not bound m.
-- `Stepanov.bound-size` and `affine-bound-size` need only s > (g+1)(g+Δ), for every d > 0.  For d ≥ 2,
-- `genus-lower` gives m ≤ 2g + Δ, hence m + Δ ≤ 2(g + Δ) < s when g ≥ 1; when g = 0 it gives
-- (m − 1)d + 2 ≤ m + Δ ≤ m + d, so m ≤ 2 and Δ < s; either way m + Δ ≤ s + 2 and `bound′` applies.  For d = 1,
-- f = X + c and x = y^m − c is determined by y, so n ≤ q directly (`bound′` is not used).
-- Here g is the pole-space genus; it can exceed the geometric genus (y² = x³ over F₅: g = 1, normalization genus 0).
--
-- Proof.  Take ℓ, b ∈ ΔN from `Curves.StepanovParametersGcd` (ℓ < s) and the coordinate bases u of V_ℓ, v of V_b.
-- (1) A(c) = Σ c_ij u_i^s v_j ∈ V_{sℓ+b}; dim V_{sℓ+b} < dim V_ℓ · dim V_b gives c ≠ 0 with A(c) = 0 (`dependent`).
-- (2) With z_i = Σ_j c_ij v_j ∈ V_b put h = Σ_i u_i z_i^s ∈ V_{ℓ+sb}.  At every F-point P, Frobenius in F and
--     a^q = a give h(P)^s = Σ_i u_i(P)^s z_i(P) = A(c)(P) = 0, so h(P) = 0.
-- (3) If h ≠ 0, `zeros≤` gives n ≤ ℓ + sb.  If h = 0: z_i^s = (z_i − z_i(P))^s + z_i(P)^s (Frobenius in R), so
--     w_P = Σ_i z_i(P)^s u_i = h − Σ_i u_i (z_i − z_i(P))^s ∈ V_ℓ vanishes to order s at P (`vanish-pow`); as ℓ < s,
--     `local-bound` forces w_P = 0, so z_i(P) = 0 for all i and P.  Some z_i ≠ 0 since c ≠ 0, and `zeros≤`
--     gives n ≤ b.  The two cases are combined by decidability of n ≤ ℓ + sb, so the proof is constructive.
-- (4) `StepanovParametersGcd.count` turns n ≤ ℓ + sb into n + 1 ≤ s² + (2g + Δ)s.
-- Unlike `Curves.TwoMapBound` no pole-order valuation is used: step (3) replaces the injectivity of the second
-- map B by the local multiplicity bound, which holds for any Δ.
--
-- Sources: S. A. Stepanov, Izv. Akad. Nauk SSSR Ser. Mat. 33 (1969) 1171–1181; E. Bombieri, Séminaire Bourbaki
-- 1972/73, Exp. 430, https://www.numdam.org/item/SB_1972-1973__15__234_0/ ; W. M. Schmidt, Equations over Finite
-- Fields, LNM 536 (1976), Ch. I–II (the multiplicity form of the argument); H. Stichtenoth, Algebraic Function
-- Fields and Codes, 2nd ed., GTM 254, Theorem 5.2.3.  For squarefree f the Hasse–Weil bound
-- N + 1 ≤ q + 1 + 2g′√q with the true genus 2g′ = (m−1)(d−1) − Δ + 1 is stronger; this result is the elementary
-- Stepanov–Bombieri form with g ≥ g′.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.SuperellipticStepanovGcd {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
open import Curves.SuperellipticPoint isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (ι; ι-hom; OnCurve; act-const; module Eval)
open import Curves.PoleSpaceDimensionWeight isField inverse nontrivial m′ d d>0 f₀ f₀-below using (In; In-Σv; In-act)
open import Curves.PoleSpaceDimensionBasis isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (dim; dim-eq; emb; emb-In; emb-inj; emb-combo)
open import Curves.PoleSpaceDimensionZeros isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (combo; coeff-combo; pick; In-ι; In-1; dependent; module Interpolation) renaming (δ to δV)
import Curves.LocalJetBound isField inverse nontrivial m′ d d>0 f₀ f₀-below as LJB
import Curves.SuperellipticJet isField inverse nontrivial m′ d d>0 f₀ f₀-below as Jet
import Curves.SuperellipticJetValue isField inverse nontrivial m′ d d>0 f₀ f₀-below as JV
open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; 0#; 1#; Poly; module _∣_; _∣_)
open import Algebra.Polynomial.DegreeBound isField using (below-cong; below-zero; below) renaming (vanish to vanish-coeff)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Nat.Base as ℕ using (zero; _+_; _*_; _∸_; _≤_; s≤s; z≤n; _^_)
import Data.Nat.Properties as NP
open import Data.Nat.Coprimality using (Coprime)
open import Data.Nat.Primality using (Prime)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Fin.Base using (toℕ; combine; remQuot)
open import Data.Fin.Properties using (_≟_; remQuot-combine; combine-remQuot; injective⇒≤)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_; yes; no; Dec)
import Relation.Binary.PropositionalEquality as P
import Curves.OddPlace {N} isField inverse nontrivial as OP
import Curves.CompositeRank {N} isField inverse nontrivial as CR
import Curves.PolynomialDegree Ring OP.dom as D1
open import Curves.StepanovEvaluationMany {N} isField inverse nontrivial using (fermat)
open import Curves.UniqueLookup using (lookup-injective)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_; length; lookup; filter; allFin; cartesianProduct)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.Unique.Propositional.Properties as UP
open import Data.List.Membership.Propositional.Properties using (∈-lookup)

private
  m : ℕ
  m = suc m′
  F′ = Fin (suc N)
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  module Fd = CommutativeRing Fld
  module PR = CommutativeRing polyRing
  module R = CommutativeRing R
  module ιh = IsRingHomomorphism ι-hom

open import Algebra.Properties.Monoid.Sum Fd.+-monoid using () renaming (sum to sumF)
open import Algebra.Properties.Monoid.Sum R.+-monoid using () renaming (sum to sumR)
open import Algebra.Properties.Semiring.Sum Fd.semiring using (*-distribˡ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum R.+-commutativeMonoid using (∑-distrib-+)
open import Algebra.Properties.Semiring.Exp Fd.semiring using () renaming (_^_ to _^ᶠ_; ^-assocʳ to ^ᶠ-assoc)
open import Algebra.Properties.Semiring.Exp R.semiring using (^-congˡ) renaming (_^_ to _^R_)
open import Algebra.Properties.CommutativeSemiring.Exp Fd.commutativeSemiring using () renaming (^-distrib-* to ^ᶠ-distrib-*)
open import Algebra.Properties.Semiring.Mult Fd.semiring using () renaming (_×_ to _×ᶠ_)
open import Algebra.Properties.Semiring.Mult R.semiring using () renaming (_×_ to _×ᴿ_)
import Curves.FinSumHom Fd.+-monoid as SF
import Curves.FinSumHom R.+-monoid as SR
import Algebra.FinSumBlocks Fd.+-monoid as FSB
import Curves.FrobeniusPower R as FPR
import Curves.FrobeniusPower Fld as FPF

------------------------------------------------------------------------
-- Generic facts: weights, bases, powers, sums.

private
  In-cong : ∀ {t} v w → v ≋ w → In t v → In t w
  In-cong {t} v w e B j = below-cong (sh-cong (toℕ j * d) (σ-cong (e j))) (B j)

  In-combo : ∀ {t K} (z : Fin K → F′) (vec : Fin K → V) → (∀ k → In t (vec k)) → In t (combo z vec)
  In-combo {t} z vec I = In-Σv (λ k → const (z k) • vec k)
    (λ k → In-cong (act (ι (z k)) (vec k)) (const (z k) • vec k) (act-const (const (z k)) (vec k))
             (In-act {0} {t} {ι (z k)} {vec k} (In-ι (z k)) (I k)))

  In-pow : ∀ {t w} n → In t w → In (n * t) (w ^R n)
  In-pow zero B = In-1
  In-pow {t} {w} (suc n) B = In-act {t} {n * t} {w} {w ^R n} B (In-pow n B)

  -- The coordinate vectors of Vₜ are linearly independent.
  indep : ∀ t (c : Fin (dim t) → F′) → combo c (λ k → emb t (δV k)) ≋ 0v → ∀ k → c k ≡ 𝟘
  indep t c C k = P.trans (P.sym (pick c k)) (emb-inj t _ Dz k)
    where
    Dz : emb t (λ a → sumF (λ l → c l ⊗ δV l a)) ≋ 0v
    Dz j = coeffs λ n → P.trans (emb-combo t c (λ l → δV l) j n)
             (P.trans (P.sym (coeff-combo c (λ l → emb t (δV l)) j n)) (at (C j) n))

  -- Σv is the monoid sum of R.
  Σv≋ : ∀ {n} (g : Fin n → V) → Σv g ≋ sumR g
  Σv≋ {zero} g j = PR.refl
  Σv≋ {suc n} g j = PR.+-congˡ (Σv≋ (λ i → g (Fin.suc i)) j)
    where import Data.Fin.Base as Fin

  combo≋ : ∀ {K} (z : Fin K → F′) vec → combo z vec ≋ sumR (λ k → vec k R.* ι (z k))
  combo≋ {K} z vec = R.trans (Σv≋ (λ k → const (z k) • vec k))
    (SR.sum-cong {K} {λ k → const (z k) • vec k} {λ k → vec k R.* ι (z k)}
      (λ k → R.trans (R.sym (act-const (const (z k)) (vec k))) (R.*-comm (ι (z k)) (vec k))))

  ι-pow : ∀ a n → ι a ^R n R.≈ ι (a ^ᶠ n)
  ι-pow a zero = R.sym ιh.1#-homo
  ι-pow a (suc n) = R.trans (R.*-congˡ {ι a} (ι-pow a n)) (R.sym (ιh.*-homo a (a ^ᶠ n)))

  -- F has no nilpotents.
  root-zero : ∀ a n → a ^ᶠ n ≡ 𝟘 → a ≡ 𝟘
  root-zero a zero h = ⊥-elim (nontrivial h)
  root-zero a (suc n) h = go (a ≟ 𝟘)
    where
    go : Dec (a ≡ 𝟘) → a ≡ 𝟘
    go (yes a0) = a0
    go (no a≢0) = root-zero a n (P.trans (P.sym (Fd.*-identityˡ (a ^ᶠ n)))
      (P.trans (P.cong (_⊗ (a ^ᶠ n)) (P.sym (P.trans (Fd.*-comm a′ a) (proj₂ (inverse a a≢0)))))
      (P.trans (Fd.*-assoc a′ a (a ^ᶠ n)) (P.trans (P.cong (a′ ⊗_) h) (Fd.zeroʳ a′)))))
      where a′ = proj₁ (inverse a a≢0)

  stable : ∀ {a} → ¬ ¬ (a ≡ 𝟘) → a ≡ 𝟘
  stable {a} nn = go (a ≟ 𝟘)
    where
    go : Dec (a ≡ 𝟘) → a ≡ 𝟘
    go (yes e) = e
    go (no ne) = ⊥-elim (nn ne)

------------------------------------------------------------------------
-- Evaluation at a point.

module Ev (x₀ y₀ : F′) (on : OnCurve (x₀ , y₀)) where
  open Eval x₀ y₀ on public using (ev; ev-cong; ev-+; ev-0; ev-act; ev-ι; ev-Σ; ev-scale)

  ev-pow : ∀ w n → ev (w ^R n) ≡ ev w ^ᶠ n
  ev-pow w zero = Eval.ev-1 x₀ y₀ on
  ev-pow w (suc n) = P.trans (ev-act w (w ^R n)) (P.cong (ev w ⊗_) (ev-pow w n))

  ev-sum : ∀ {n} (g : Fin n → V) → ev (sumR g) ≡ sumF (λ i → ev (g i))
  ev-sum {zero} g = ev-0
  ev-sum {suc n} g = P.trans (ev-+ (g Fin.zero) (sumR (λ i → g (Fin.suc i)))) (P.cong (ev (g Fin.zero) ⊕_) (ev-sum (λ i → g (Fin.suc i))))
    where import Data.Fin.Base as Fin

  ev-combo : ∀ {K} (z : Fin K → F′) vec → ev (combo z vec) ≡ sumF (λ k → z k ⊗ ev (vec k))
  ev-combo z vec = P.trans (ev-Σ (λ k → const (z k) • vec k))
    (SF.sum-cong (λ k → P.trans (ev-scale (const (z k)) (vec k)) (P.cong (_⊗ ev (vec k)) (eval-const (z k) x₀))))

------------------------------------------------------------------------
-- Jets: vanishing to order s is closed under the ring operations.

module Vanish (x₀ y₀ : F′) (s : ℕ) where
  open Jet x₀ y₀ s public using (Vanishes; vanish-*)
  open Jet x₀ y₀ s using (Q; J; J-hom)
  private
    module Q = CommutativeRing Q
    module JH = IsRingHomomorphism J-hom

  vanish-cong : ∀ {x y} → x ≋ y → Vanishes x → Vanishes y
  vanish-cong e v = Q.trans (JH.⟦⟧-cong (R.sym e)) v

  vanish-0 : Vanishes 0v
  vanish-0 = JH.0#-homo

  vanish-+ : ∀ {x y} → Vanishes x → Vanishes y → Vanishes (x ⊞ y)
  vanish-+ {x} {y} vx vy = Q.trans (JH.+-homo x y) (Q.trans (Q.+-cong vx vy) (Q.+-identityˡ Q.0#))

  vanish-sum : ∀ {n} (g : Fin n → V) → (∀ i → Vanishes (g i)) → Vanishes (sumR g)
  vanish-sum {zero} g _ = vanish-0
  vanish-sum {suc n} g v = vanish-+ (v Fin.zero) (vanish-sum (λ i → g (Fin.suc i)) (λ i → v (Fin.suc i)))
    where import Data.Fin.Base as Fin

  -- x + y and x vanish, so y vanishes.
  vanish-diff : ∀ {x y} → Vanishes (x ⊞ y) → Vanishes x → Vanishes y
  vanish-diff {x} {y} vxy vx = Q.trans (Q.sym (Q.+-identityˡ (J y)))
    (Q.trans (Q.+-cong (Q.sym vx) (Q.refl {J y})) (Q.trans (Q.sym (JH.+-homo x y)) vxy))

  vanish-*ˡ : ∀ u {w} → Vanishes w → Vanishes (u R.* w)
  vanish-*ˡ u {w} vw = vanish-cong (R.*-comm w u) (vanish-* w u vw)

------------------------------------------------------------------------
-- The bound.

module Stepanov (Δ q d′ : ℕ) (Δ>0 : 0 < Δ) (m≡ : m ≡ Δ * q) (d≡ : d ≡ Δ * d′) (cop : Coprime q d′)
                {d₁} (df : D1.Degree f d₁) (prim : CR.Primitive m f)
                (s p e : ℕ) (prime : Prime p) (char : p ×ᶠ 𝟙 ≡ 𝟘) (power : s ≡ p ^ e) (square : suc N ≡ s * s) where

  open import Curves.PoleSpaceGenus m d Δ q d′ (s≤s z≤n) d>0 Δ>0 m≡ d≡ cop public using (g; T₀)
  open import Curves.PoleSpaceGenus m d Δ q d′ (s≤s z≤n) d>0 Δ>0 m≡ d≡ cop using (lower; upper; genus-lower)

  private
    ι-times : ∀ n → n ×ᴿ R.1# R.≈ ι (n ×ᶠ 𝟙)
    ι-times zero = R.sym ιh.0#-homo
    ι-times (suc n) = R.trans (R.+-cong (R.sym ιh.1#-homo) (ι-times n)) (R.sym (ιh.+-homo 𝟙 (n ×ᶠ 𝟙)))

    char-R : p ×ᴿ R.1# R.≈ R.0#
    char-R = R.trans (ι-times p) (R.trans (ιh.⟦⟧-cong char) ιh.0#-homo)

    frobR : ∀ x y → (x ⊞ y) ^R s R.≈ x ^R s ⊞ y ^R s
    frobR = P.subst (λ t → ∀ x y → (x ⊞ y) ^R t R.≈ x ^R t ⊞ y ^R t) (P.sym power) (FPR.frobenius-power prime char-R e)

    frobF : ∀ x y → (x ⊕ y) ^ᶠ s ≡ (x ^ᶠ s) ⊕ (y ^ᶠ s)
    frobF = P.subst (λ t → ∀ x y → (x ⊕ y) ^ᶠ t ≡ (x ^ᶠ t) ⊕ (y ^ᶠ t)) (P.sym power) (FPF.frobenius-power prime char e)

    fermat-ss : ∀ a → a ^ᶠ (s * s) ≡ a
    fermat-ss a = P.trans (P.cong (a ^ᶠ_) (P.sym square)) (fermat a)

  module Bound (large : suc g * (g + Δ) < s) (T₀≤ : T₀ ≤ s + (g + g)) where

    open import Curves.StepanovParametersGcd g s Δ Δ>0 large using (ℓ; b; Δ∣ℓ; Δ∣b; ℓ<s; b-low; surplus; s>0)
      renaming (count to final-count)

    private
      sumF-frob : ∀ {n} (h : Fin n → F′) → sumF h ^ᶠ s ≡ sumF (λ i → h i ^ᶠ s)
      sumF-frob = FPF.Sum.frob-sum s s>0 frobF

      Dℓ Db : ℕ
      Dℓ = dim ℓ
      Db = dim b

      u : Fin Dℓ → V
      u i = emb ℓ (δV i)
      v : Fin Db → V
      v j = emb b (δV j)

      Avec : Fin (Dℓ * Db) → V
      Avec x = (u (proj₁ (remQuot {Dℓ} Db x)) ^R s) R.* v (proj₂ (remQuot {Dℓ} Db x))

      Avec-combine : ∀ i j → Avec (combine i j) ≡ (u i ^R s) R.* v j
      Avec-combine i j = P.cong (λ r → (u (proj₁ r) ^R s) R.* v (proj₂ r)) (remQuot-combine i j)

      In-Avec : ∀ x → In (s * ℓ + b) (Avec x)
      In-Avec x = In-act {s * ℓ} {b} {u (proj₁ (remQuot {Dℓ} Db x)) ^R s} {v (proj₂ (remQuot {Dℓ} Db x))}
        (In-pow s (emb-In ℓ _)) (emb-In b _)

      T₀≤T : T₀ ≤ s * ℓ + b
      T₀≤T = NP.≤-trans T₀≤ (NP.≤-trans b-low (NP.m≤n+m b (s * ℓ)))

      surplus′ : dim (s * ℓ + b) < Dℓ * Db
      surplus′ = surplus {Dℓ} {Db} {dim (s * ℓ + b)}
        (P.subst (λ w → suc ℓ ≤ w + g) (P.sym (dim-eq ℓ)) (lower ℓ Δ∣ℓ))
        (P.subst (λ w → suc b ≤ w + g) (P.sym (dim-eq b)) (lower b Δ∣b))
        (P.subst (λ w → w + g ≤ suc (s * ℓ + b)) (P.sym (dim-eq (s * ℓ + b))) (upper (s * ℓ + b) T₀≤T))

    ----------------------------------------------------------------
    -- The auxiliary function of a coefficient array c.

    module Kernel (c : Fin Dℓ → Fin Db → F′) where

      Z : Fin Dℓ → V
      Z i = combo (c i) v

      h : V
      h = sumR (λ i → u i R.* (Z i ^R s))

      In-Z : ∀ i → In b (Z i)
      In-Z i = In-combo (c i) v (λ j → emb-In b _)

      In-h : In (ℓ + s * b) h
      In-h = In-cong (Σv (λ i → u i R.* (Z i ^R s))) h (Σv≋ (λ i → u i R.* (Z i ^R s)))
        (In-Σv (λ i → u i R.* (Z i ^R s)) (λ i → In-act {ℓ} {s * b} {u i} {Z i ^R s} (emb-In ℓ _) (In-pow s (In-Z i))))

      -- h(P)^s = A(c)(P).
      module Value (x₀ y₀ : F′) (on : OnCurve (x₀ , y₀)) where
        open Ev x₀ y₀ on

        h-pow : ev h ^ᶠ s ≡ sumF (λ i → sumF (λ j → c i j ⊗ ev ((u i ^R s) R.* v j)))
        h-pow = P.trans (P.cong (_^ᶠ s) (ev-sum (λ i → u i R.* (Z i ^R s))))
          (P.trans (sumF-frob (λ i → ev (u i R.* (Z i ^R s)))) (SF.sum-cong term))
          where
          term : ∀ i → ev (u i R.* (Z i ^R s)) ^ᶠ s ≡ sumF (λ j → c i j ⊗ ev ((u i ^R s) R.* v j))
          term i = begin
            ev (u i R.* (Z i ^R s)) ^ᶠ s
              ≡⟨ P.cong (_^ᶠ s) (P.trans (ev-act (u i) (Z i ^R s)) (P.cong (ev (u i) ⊗_) (ev-pow (Z i) s))) ⟩
            (ev (u i) ⊗ (ev (Z i) ^ᶠ s)) ^ᶠ s
              ≡⟨ ^ᶠ-distrib-* (ev (u i)) (ev (Z i) ^ᶠ s) s ⟩
            (ev (u i) ^ᶠ s) ⊗ ((ev (Z i) ^ᶠ s) ^ᶠ s)
              ≡⟨ P.cong ((ev (u i) ^ᶠ s) ⊗_) (P.trans (^ᶠ-assoc (ev (Z i)) s s) (fermat-ss (ev (Z i)))) ⟩
            (ev (u i) ^ᶠ s) ⊗ ev (Z i)
              ≡⟨ P.cong ((ev (u i) ^ᶠ s) ⊗_) (ev-combo (c i) v) ⟩
            (ev (u i) ^ᶠ s) ⊗ sumF (λ j → c i j ⊗ ev (v j))
              ≡⟨ *-distribˡ-sum (ev (u i) ^ᶠ s) (λ j → c i j ⊗ ev (v j)) ⟩
            sumF (λ j → (ev (u i) ^ᶠ s) ⊗ (c i j ⊗ ev (v j)))
              ≡⟨ SF.sum-cong swap ⟩
            sumF (λ j → c i j ⊗ ev ((u i ^R s) R.* v j)) ∎
            where
            open P.≡-Reasoning
            swap : ∀ j → (ev (u i) ^ᶠ s) ⊗ (c i j ⊗ ev (v j)) ≡ c i j ⊗ ev ((u i ^R s) R.* v j)
            swap j = P.trans (P.sym (Fd.*-assoc _ _ _)) (P.trans (P.cong (_⊗ ev (v j)) (Fd.*-comm _ _))
              (P.trans (Fd.*-assoc _ _ _) (P.cong (c i j ⊗_) (P.sym (P.trans (ev-act (u i ^R s) (v j))
                (P.cong (_⊗ ev (v j)) (ev-pow (u i) s)))))))

        vanish : ∀ (z : Fin (Dℓ * Db) → F′) → (∀ i j → z (combine i j) ≡ c i j) → combo z Avec ≋ 0v → ev h ≡ 𝟘
        vanish z zc A0 = root-zero (ev h) s (P.trans h-pow (P.trans (SF.sum-cong (λ i → SF.sum-cong (λ j →
            P.cong₂ _⊗_ (P.sym (zc i j)) (P.cong ev (P.sym (Avec-combine i j))))))
          (P.trans (P.sym (FSB.sum-* Dℓ Db (λ x → z x ⊗ ev (Avec x))))
          (P.trans (P.sym (ev-combo z Avec)) (P.trans (ev-cong A0) ev-0)))))

      -- If h = 0, then every z_i vanishes at every point.
      module Local (x₀ y₀ : F′) (on : OnCurve (x₀ , y₀)) (h0 : h ≋ 0v) where
        open Ev x₀ y₀ on
        open Vanish x₀ y₀ s
        open JV.Value x₀ y₀ s on using (vanish-pow)

        private
          ez : Fin Dℓ → F′
          ez i = ev (Z i)

          Y : Fin Dℓ → V
          Y i = (Z i ⊞ ι (⊖ ez i)) ^R s

          w : V
          w = combo (λ i → ez i ^ᶠ s) u

          split-Z : ∀ i → Z i ^R s R.≈ Y i ⊞ ι (ez i ^ᶠ s)
          split-Z i = R.trans (^-congˡ s back) (R.trans (frobR _ _) (R.+-congˡ (ι-pow (ez i) s)))
            where
            back : Z i R.≈ (Z i ⊞ ι (⊖ ez i)) ⊞ ι (ez i)
            back = R.sym (R.trans (R.+-assoc (Z i) _ _) (R.trans (R.+-congˡ (R.trans (R.sym (ιh.+-homo (⊖ ez i) (ez i)))
              (R.trans (ιh.⟦⟧-cong (Fd.-‿inverseˡ (ez i))) ιh.0#-homo))) (R.+-identityʳ (Z i))))

          h-split : h R.≈ sumR (λ i → u i R.* Y i) ⊞ sumR (λ i → u i R.* ι (ez i ^ᶠ s))
          h-split = R.trans (SR.sum-cong {Dℓ} {λ i → u i R.* (Z i ^R s)} {λ i → u i R.* Y i ⊞ u i R.* ι (ez i ^ᶠ s)}
              (λ i → R.trans (R.*-congˡ {u i} (split-Z i)) (R.distribˡ (u i) (Y i) (ι (ez i ^ᶠ s)))))
            (∑-distrib-+ (λ i → u i R.* Y i) (λ i → u i R.* ι (ez i ^ᶠ s)))

          w-vanishes : Vanishes w
          w-vanishes = vanish-cong (R.sym (combo≋ (λ i → ez i ^ᶠ s) u))
            (vanish-diff (vanish-cong h-split (vanish-cong (R.sym h0) vanish-0))
              (vanish-sum _ (λ i → vanish-*ˡ (u i) (vanish-pow (Z i)))))

          -- w ≠ 0 would contradict ℓ < s.
          w-zero-coeffs : ∀ i → ez i ≡ 𝟘
          w-zero-coeffs i = stable λ nz → NP.<⇒≱ ℓ<s (LJB.Bound.local-bound Δ q d′ Δ>0 m≡ d≡ cop df prim x₀ y₀ on s ℓ w
            (In-combo _ u (λ k → emb-In ℓ _)) (λ w0 → nz (root-zero (ez i) s (indep ℓ (λ k → ez k ^ᶠ s) w0 i))) w-vanishes)

        z-zero : ∀ i → ev (Z i) ≡ 𝟘
        z-zero = w-zero-coeffs

    ----------------------------------------------------------------
    -- Assembly.

    bound : ∀ {n} (pts : Fin n → F′ × F′) (on : ∀ a → OnCurve (pts a)) (distinct : ∀ a a′ → pts a ≡ pts a′ → a ≡ a′) →
            suc n ≤ s * s + (g + g + Δ) * s
    bound {n} pts on distinct = final-count n (decide (n NP.≤? ℓ + s * b))
      where
      open Interpolation pts on distinct using (evP)
      open Interpolation.Count pts on distinct Δ q d′ Δ>0 m≡ d≡ cop df prim using (zeros≤)

      ker = dependent (s * ℓ + b) Avec In-Avec surplus′
      z = proj₁ ker
      A0 = proj₁ (proj₂ ker)
      k₀ = proj₁ (proj₂ (proj₂ ker))
      zk₀ = proj₂ (proj₂ (proj₂ ker))

      c : Fin Dℓ → Fin Db → F′
      c i j = z (combine i j)
      open Kernel c

      h-vanish : ∀ a → evP a h ≡ 𝟘
      h-vanish a = Value.vanish (proj₁ (pts a)) (proj₂ (pts a)) (on a) z (λ i j → P.refl) A0

      b≤ : b ≤ ℓ + s * b
      b≤ = NP.≤-trans (NP.m≤n*m b s {{ℕ.>-nonZero s>0}}) (NP.m≤n+m (s * b) ℓ)

      -- Under ¬ (n ≤ ℓ + sb): h = 0, every z_i = 0, so c = 0, contradicting c k₀ ≠ 0.
      absurd : ¬ (n ≤ ℓ + s * b) → ⊥
      absurd big = h≠0 h0-case
        where
        h≠0 : ¬ ¬ (h ≋ 0v)
        h≠0 nh = big (zeros≤ (ℓ + s * b) h In-h nh h-vanish)
        h0-case : h ≋ 0v → ⊥
        h0-case h0 = zk₀ (P.trans (P.cong z (P.sym (combine-remQuot {Dℓ} Db k₀))) (c-zero _ _))
          where
          Z-zero : ∀ i → ¬ ¬ (Z i ≋ 0v)
          Z-zero i nz = big (NP.≤-trans (zeros≤ b (Z i) (In-Z i) nz
            (λ a → Local.z-zero (proj₁ (pts a)) (proj₂ (pts a)) (on a) h0 i)) b≤)
          c-zero : ∀ i j → c i j ≡ 𝟘
          c-zero i j = stable λ ne → Z-zero i (λ Z0 → ne (indep b (c i) Z0 j))

      decide : Dec (n ≤ ℓ + s * b) → n ≤ ℓ + s * b
      decide (yes le) = le
      decide (no big) = ⊥-elim (absurd big)

  ------------------------------------------------------------------
  -- Without the hypothesis (m − 1)d ≤ s + 2g.

  -- (m − 1)d ≤ s + 2g follows from m + Δ ≤ s + 2 by `genus-lower` (2g ≥ (m − 1)d − m − Δ + 2).
  T₀≤-from : m + Δ ≤ s + 2 → T₀ ≤ s + (g + g)
  T₀≤-from small = NP.+-cancelʳ-≤ 2 T₀ (s + (g + g))
    (NP.≤-trans genus-lower (NP.≤-trans (NP.+-monoʳ-≤ (g + g) small) (NP.≤-reflexive (ring (g + g) s))))
    where
    ring : ∀ G s → G + (s + 2) ≡ s + G + 2
    ring = solve-∀

  bound′ : suc g * (g + Δ) < s → m + Δ ≤ s + 2 →
           ∀ {n} (pts : Fin n → F′ × F′) (on : ∀ a → OnCurve (pts a)) (distinct : ∀ a a′ → pts a ≡ pts a′ → a ≡ a′) →
           suc n ≤ s * s + (g + g + Δ) * s
  bound′ large small = Bound.bound large (T₀≤-from small)

  -- All affine points, enumerated.
  onCurve? : (z : F′ × F′) → Dec (OnCurve z)
  onCurve? (x , y) = (y ^ᶠ m) ≟ eval f x

  affine : List (F′ × F′)
  affine = filter onCurve? (cartesianProduct (allFin (suc N)) (allFin (suc N)))

  affine-bound : suc g * (g + Δ) < s → m + Δ ≤ s + 2 → suc (length affine) ≤ s * s + (g + g + Δ) * s
  affine-bound large small = bound′ large small (lookup affine)
    (λ i → All.lookup (AllP.all-filter onCurve? (cartesianProduct (allFin (suc N)) (allFin (suc N)))) (∈-lookup i))
    (lookup-injective unique)
    where
    unique : Unique affine
    unique = UP.filter⁺ onCurve? (UP.cartesianProduct⁺ (UP.allFin⁺ (suc N)) (UP.allFin⁺ (suc N)))


  ------------------------------------------------------------------
  -- Under the size condition s > (g+1)(g+Δ) alone, for every d > 0.

  private
    Δ≤d : Δ ≤ d
    Δ≤d = go d′ d≡
      where
      go : ∀ k → d ≡ Δ * k → Δ ≤ d
      go zero e = ⊥-elim (NP.<-irrefl (P.sym (P.trans e (NP.*-zeroʳ Δ))) d>0)
      go (suc k) e = P.subst (Δ ≤_) (P.sym e) (NP.m≤m*n Δ (suc k))

  -- For d ≥ 2: 2g ≥ (m − 1)d − m − Δ + 2 and s > (g+1)(g+Δ) give m + Δ ≤ s + 2.
  -- g ≥ 1: m ≤ 2g + Δ, so m + Δ ≤ 2(g + Δ) ≤ (g+1)(g+Δ) < s.  g = 0: (m − 1)d + 2 ≤ m + Δ ≤ m + d forces m ≤ 2,
  -- and Δ < s.
  size-small : ∀ G k D Δ s → 2 ≤ D → Δ ≤ D → suc G * (G + Δ) < s → k * D + 2 ≤ (G + G) + (suc k + Δ) →
               suc k + Δ ≤ s + 2
  size-small G k D Δ s 2≤D Δ≤D large low = cases G large low
    where
    k≤ : ∀ G → k * D + 2 ≤ (G + G) + (suc k + Δ) → suc k ≤ G + G + Δ
    k≤ G low = NP.+-cancelˡ-≤ (suc k) (suc k) (G + G + Δ) (NP.≤-trans (NP.≤-reflexive (r₁ k))
           (NP.≤-trans (NP.+-monoˡ-≤ 2 (NP.*-monoʳ-≤ k 2≤D)) (NP.≤-trans low (NP.≤-reflexive (r₂ G k Δ)))))
      where
      r₁ : ∀ k → suc k + suc k ≡ k * 2 + 2
      r₁ = solve-∀
      r₂ : ∀ G k Δ → G + G + (suc k + Δ) ≡ suc k + (G + G + Δ)
      r₂ = solve-∀
    cases : ∀ G → suc G * (G + Δ) < s → k * D + 2 ≤ (G + G) + (suc k + Δ) → suc k + Δ ≤ s + 2
    cases zero lg lw = m≤2 k lw
      where
      Δ<s : Δ < s
      Δ<s = P.subst (_< s) (NP.+-identityʳ Δ) lg
      tail : 2 + Δ ≤ s + 2
      tail = P.subst (2 + Δ ≤_) (NP.+-comm 2 s) (NP.+-monoʳ-≤ 2 (NP.<⇒≤ Δ<s))
      m≤2 : ∀ k → k * D + 2 ≤ suc k + Δ → suc k + Δ ≤ s + 2
      m≤2 zero _ = NP.≤-trans (NP.+-monoˡ-≤ Δ (s≤s z≤n)) tail
      m≤2 (suc zero) _ = tail
      m≤2 (suc (suc j)) lw′ = ⊥-elim (absurd D 2≤D (NP.≤-trans lw′ (NP.+-monoʳ-≤ (3 + j) Δ≤D)))
        where
        absurd : ∀ D → 2 ≤ D → suc (suc j) * D + 2 ≤ 3 + j + D → ⊥
        absurd (suc (suc e)) (s≤s (s≤s z≤n)) le = NP.<-irrefl P.refl (NP.<-≤-trans
          (NP.≤-trans (s≤s (NP.m≤m+n (j + e + 5) (j * e + j + e))) (NP.≤-reflexive (r₃ j e)))
          (NP.≤-trans le (NP.≤-reflexive (r₆ j e))))
          where
          r₃ : ∀ j e → suc (j + e + 5 + (j * e + j + e)) ≡ suc (suc j) * suc (suc e) + 2
          r₃ = solve-∀
          r₆ : ∀ j e → 3 + j + suc (suc e) ≡ j + e + 5
          r₆ = solve-∀
    cases (suc G′) lg lw = NP.≤-trans (NP.≤-trans step (NP.<⇒≤ lg)) (NP.m≤m+n s 2)
      where
      step : suc k + Δ ≤ suc (suc G′) * (suc G′ + Δ)
      step = NP.≤-trans (NP.+-monoˡ-≤ Δ (k≤ (suc G′) lw)) (NP.≤-trans (NP.≤-reflexive (r₄ G′ Δ))
               (NP.≤-trans (NP.m≤m+n _ (G′ * (suc G′ + Δ))) (NP.≤-reflexive (r₅ G′ Δ))))
        where
        r₄ : ∀ G Δ → suc G + suc G + Δ + Δ ≡ (suc G + Δ) + (suc G + Δ)
        r₄ = solve-∀
        r₅ : ∀ G Δ → (suc G + Δ) + (suc G + Δ) + G * (suc G + Δ) ≡ suc (suc G) * (suc G + Δ)
        r₅ = solve-∀

  -- For d = 1, f = X + c: the point (x, y) is determined by y, so n ≤ q.
  private
    lin-x : d ≡ 1 → ∀ x x′ → eval f x ≡ eval f x′ → x ≡ x′
    lin-x d1 x x′ e = P.trans (P.sym (strip x)) (P.trans (P.cong (_⊕ (⊖ c)) (P.trans (P.sym (f-at x)) (P.trans e (f-at x′)))) (strip x′))
      where
      B1 : Below isField f₀ 1
      B1 = P.subst (Below isField f₀) d1 f₀-below
      c = eval f₀ 𝟘
      const-f₀ : ∀ p → Below isField p 1 → ∀ x → eval p x ≡ eval p 𝟘
      const-f₀ [] _ x = P.refl
      const-f₀ (a ∷ r) B x = P.cong (a ⊕_) (P.trans (P.cong (x ⊗_) (eval-zero {r} x r0)) (P.trans (Fd.zeroʳ x)
        (P.sym (P.trans (P.cong (𝟘 ⊗_) (eval-zero {r} 𝟘 r0)) (Fd.zeroʳ 𝟘)))))
        where
        r0 : r ≈ₚ []
        r0 = below-zero {r} (below λ i le → vanish-coeff B (suc i) (s≤s le))
      X-at : ∀ x → eval (sh 1 (const 𝟙)) x ≡ x
      X-at x = P.trans (Fd.+-identityˡ _) (P.trans (P.cong (x ⊗_) (P.trans (P.cong (𝟙 ⊕_) (Fd.zeroʳ x)) (Fd.+-identityʳ 𝟙)))
        (Fd.*-identityʳ x))
      f-at : ∀ x → eval f x ≡ x ⊕ c
      f-at x = P.trans (eval-+ (sh d (const 𝟙)) f₀ x) (P.cong₂ _⊕_ (P.trans (P.cong (λ k → eval (sh k (const 𝟙)) x) d1) (X-at x))
        (const-f₀ f₀ B1 x))
      strip : ∀ x → (x ⊕ c) ⊕ (⊖ c) ≡ x
      strip x = P.trans (Fd.+-assoc x c (⊖ c)) (P.trans (P.cong (x ⊕_) (Fd.-‿inverseʳ c)) (Fd.+-identityʳ x))

    bound-linear : d ≡ 1 → 0 < s → ∀ {n} (pts : Fin n → F′ × F′) (on : ∀ a → OnCurve (pts a))
                   (distinct : ∀ a a′ → pts a ≡ pts a′ → a ≡ a′) → suc n ≤ s * s + (g + g + Δ) * s
    bound-linear d1 s>0 {n} pts on distinct = NP.≤-trans (s≤s n≤) (NP.≤-trans (NP.≤-reflexive (NP.+-comm 1 (s * s)))
        (NP.+-monoʳ-≤ (s * s) (NP.*-mono-≤ {1} {g + g + Δ} {1} {s} (NP.≤-trans Δ>0 (NP.m≤n+m Δ (g + g))) s>0)))
      where
      inj : ∀ a a′ → proj₂ (pts a) ≡ proj₂ (pts a′) → a ≡ a′
      inj a a′ ey = distinct a a′ (P.cong₂ _,_
        (lin-x d1 _ _ (P.trans (P.sym (on a)) (P.trans (P.cong (_^ᶠ m) ey) (on a′)))) ey)
      n≤ : n ≤ s * s
      n≤ = P.subst (n ≤_) square (injective⇒≤ {f = λ a → proj₂ (pts a)} (λ {a} {a′} → inj a a′))

  -- The Stepanov bound for every d > 0 under s > (g+1)(g+Δ) alone.
  bound-size : suc g * (g + Δ) < s →
               ∀ {n} (pts : Fin n → F′ × F′) (on : ∀ a → OnCurve (pts a)) (distinct : ∀ a a′ → pts a ≡ pts a′ → a ≡ a′) →
               suc n ≤ s * s + (g + g + Δ) * s
  bound-size large = by-degree (d NP.≤? 1)
    where
    s>0 : 0 < s
    s>0 = NP.≤-<-trans z≤n large
    by-degree : Dec (d ≤ 1) → ∀ {n} (pts : Fin n → F′ × F′) (on : ∀ a → OnCurve (pts a))
                (distinct : ∀ a a′ → pts a ≡ pts a′ → a ≡ a′) → suc n ≤ s * s + (g + g + Δ) * s
    by-degree (yes d≤1) = bound-linear (NP.≤-antisym d≤1 d>0) s>0
    by-degree (no d≰1) = bound′ large (size-small g m′ d Δ s (NP.≰⇒> d≰1) Δ≤d large genus-lower)

  affine-bound-size : suc g * (g + Δ) < s → suc (length affine) ≤ s * s + (g + g + Δ) * s
  affine-bound-size large = bound-size large (lookup affine)
    (λ i → All.lookup (AllP.all-filter onCurve? (cartesianProduct (allFin (suc N)) (allFin (suc N)))) (∈-lookup i))
    (lookup-injective (UP.filter⁺ onCurve? (UP.cartesianProduct⁺ (UP.allFin⁺ (suc N)) (UP.allFin⁺ (suc N)))))
