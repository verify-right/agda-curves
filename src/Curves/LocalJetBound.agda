{-# OPTIONS --safe --without-K #-}
-- The local multiplicity bound for y^m = f(x), any gcd(m, d):
--     h ∈ Vₜ, h ≠ 0, h vanishes to order s at an affine point P   ⇒   s ≤ t        (`Bound.local-bound`).
--
-- Under `CompositeRank.Primitive m f`, with m = Δq, d = Δd′, gcd(q, d′) = 1.  "Vanishes to order s" is
-- `Curves.SuperellipticJet.Vanishes`: J h = 0 in Q = T₀/(g), J the Taylor map at P = (a, b).
--
-- Proof.  Take K = Δ·(s − 1)·(m + d) and W = V_{K+t}.  The matrices of `Curves.LocalJetCount` are
--   E : F^D → F^W,  columns the functions E_c = (x − a)ⁱ (y − b)ʲ, i + j < s,        D = s(s + 1)/2,
--   H : F^{dim V_K} → F^W,  columns h·w for a basis w of V_K,
--   J : F^W → F^D,  columns the jet coordinates of a basis of W (`Curves.SuperellipticJetCoordinates.crd`),
--   B : F^S → F^D,  columns the coordinates of g·tᵏuⁱvʲ, k < s − 1,                  S = (s − 1)s/2,
-- and C, F′ the coordinates of the witnesses W in J(E_c) = (tu)ⁱ(tv)ʲ + g·W and J(h·w) = 0 + g·W
-- (`AtPoint.Q-coords`).  J(E_c) = (tu)ⁱ(tv)ʲ because J(x − a) = tu and J(y − b) = tv, and these monomials have
-- unit coordinate vectors; J(h·w) = J(h)·J(w) = 0.  H is injective because R has no zero divisors
-- (`Curves.SuperellipticDomain`).  So D + dim V_K ≤ dim V_{K+t} + S (`LocalJetCount.Columns.count`), and
-- D − S = s, dim V_{K+t} − dim V_K ≤ t (`PoleSpaceDimensionZeros.Step.dim-step`) give s ≤ t.
--
-- Reference: W. M. Schmidt, Equations over Finite Fields, LNM 536 (1976), Chapter I, Lemma 3A (the multiplicity
-- of a zero is at most the pole order); H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254,
-- Theorem 1.4.11 (deg of the zero divisor ≤ deg of the pole divisor) is the statement this specializes.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.LocalJetBound {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
open import Curves.SuperellipticPoint isField inverse nontrivial m′ d d>0 f₀ f₀-below using (ι; OnCurve; act-const)
open import Curves.PoleSpaceDimensionWeight isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (In; In-mono; In-⊞; In-act)
open import Curves.PoleSpaceDimensionBasis isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (dim; emb; emb-In; emb-inj; emb-onto; emb-combo; emb-cong)
open import Curves.PoleSpaceDimensionZeros isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (combo; coeff-combo; act-combo; pick; In-x; In-y; In-ι; In-1; xR; yR; module Step)
  renaming (δ to δV)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; 0#; 1#; Poly; module _∣_; _∣_)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Nat.Base as ℕ using (zero; _+_; _∸_; _≤_; s≤s; z≤n; pred)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; m∣m*n)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using ([]; _∷_)
open import Data.Fin.Properties using (_≟_)
import Data.Fin.Base as Fin
open import Relation.Nullary using (¬_; yes; no; Dec)
import Relation.Binary.PropositionalEquality as P
import Curves.OddPlace {N} isField inverse nontrivial as OP
import Curves.CompositeRank {N} isField inverse nontrivial as CR
import Curves.PolynomialDegree Ring OP.dom as D1
import Curves.SuperellipticDomain isField inverse nontrivial m′ d d>0 f₀ f₀-below as Dom
open import Curves.LocalJetCount isField inverse nontrivial using (module Columns; _⊙_; δ; δ-same; δ-other)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; dot)

private
  m : ℕ
  m = suc m′
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  module Fd = CommutativeRing Fld
  module PR = CommutativeRing polyRing
  module R = CommutativeRing R
  F′ = Fin (suc N)

open import Algebra.Properties.Monoid.Sum Fd.+-monoid using () renaming (sum to sumF)
import Curves.FinSumHom Fd.+-monoid as SF

module Bound (Δ q d′ : ℕ) (Δ>0 : 0 < Δ) (m≡ : m ≡ Δ ℕ.* q) (d≡ : d ≡ Δ ℕ.* d′) (cop : Coprime q d′)
             {d₁} (df : D1.Degree f d₁) (prim : CR.Primitive m f)
             (a b : F′) (on : OnCurve (a , b)) (s : ℕ) where

  open import Curves.SuperellipticJet isField inverse nontrivial m′ d d>0 f₀ f₀-below a b s
    using (T; T₀; Q; J; J-hom; J-x; J-y; J-const; Vanishes; vanish-*; φ; κ; κ₀; κ-hom; t·; u; v; tu-graded; tv-graded; X₀;
           g; g₀)
  open import Curves.SuperellipticJetCoordinates isField inverse nontrivial m′ d d>0 f₀ f₀-below a b s
    using (crd; D; mono; mono-graded; monoC; crd-mono-same; crd-mono-other; cf-sum; cf-κ; D-suc; iOf; jOf; kOf; ij≡k;
           kOf<; module AtPoint)
  open AtPoint on using (B; Q-coords)
  open Step Δ q d′ Δ>0 m≡ d≡ cop using (dim-step)
  import Polynomial.ModIdeal as MI

  private
    module T = CommutativeRing T
    module Q = CommutativeRing Q
    module MQ = MI T₀ g₀
    module JH = IsRingHomomorphism J-hom
    module κh = IsRingHomomorphism κ-hom
    open import Algebra.Properties.Monoid.Sum T.+-monoid using () renaming (sum to sumT)
    open import Algebra.Properties.Monoid.Sum Q.+-monoid using () renaming (sum to sumQ)
    open import Algebra.Properties.Semiring.Exp R.semiring using () renaming (_^_ to _^R_)
    open import Algebra.Properties.Semiring.Exp Q.semiring using () renaming (_^_ to _^Q_)
    open import Algebra.Properties.Semiring.Exp T.semiring using () renaming (_^_ to _^T_)
    open import Polynomial.IntegerSolver T using (solve; _:=_; _:+_; _:*_; :-_; con)
    open import Data.Integer.Base using (+_)

    ------------------------------------------------------------------
    -- Jets of x − a, y − b and of the monomials in them.

    xa yb : V
    xa = xR ⊞ ι (⊖ a)
    yb = yR ⊞ ι (⊖ b)

    tuQ tvQ : Q.Carrier
    tuQ = t· u , tu-graded
    tvQ = t· v , tv-graded

    -- φ(c) = κ c, and (κ c + w) + φ(−c) = w, in T.
    φ-const : ∀ c → proj₁ (φ (c ∷ [])) T.≈ κ c
    φ-const c = T.trans (T.+-cong (T.refl {κ c}) (T.zeroʳ X₀)) (T.+-identityʳ (κ c))

    cancel : ∀ c w → (κ c T.+ w) T.+ proj₁ (φ ((⊖ c) ∷ [])) T.≈ w
    cancel c w = T.trans (T.+-cong (T.refl {κ c T.+ w}) (φ-const (⊖ c)))
      (T.trans (solve 3 (λ k w k′ → (k :+ w) :+ k′ := (k :+ k′) :+ w) T.refl (κ c) w (κ (⊖ c)))
      (T.trans (T.+-cong (T.trans (T.sym (κh.+-homo c (⊖ c))) (T.trans (T.reflexive (P.cong κ (Fd.-‿inverseʳ c))) κh.0#-homo))
        (T.refl {w})) (T.+-identityˡ w)))

    J-ι : ∀ c → J (ι c) Q.≈ φ (c ∷ [])
    J-ι c = J-const (c ∷ [])

    J-xa : J xa Q.≈ tuQ
    J-xa = Q.trans (JH.+-homo xR (ι (⊖ a))) (Q.trans (Q.+-cong J-x (J-ι (⊖ a))) (MQ.lift (cancel a (t· u))))

    J-yb : J yb Q.≈ tvQ
    J-yb = Q.trans (JH.+-homo yR (ι (⊖ b))) (Q.trans (Q.+-cong J-y (J-ι (⊖ b))) (MQ.lift (cancel b (t· v))))

    J-pow : ∀ x n → J (x ^R n) Q.≈ J x ^Q n
    J-pow x zero = JH.1#-homo
    J-pow x (suc n) = Q.trans (JH.*-homo x (x ^R n)) (Q.*-cong (Q.refl {J x}) (J-pow x n))

    pow-cong : ∀ {x y} → x Q.≈ y → ∀ n → x ^Q n Q.≈ y ^Q n
    pow-cong e zero = Q.refl
    pow-cong e (suc n) = Q.*-cong e (pow-cong e n)

    pow-proj : ∀ (x : Q.Carrier) n → proj₁ (x ^Q n) T.≈ proj₁ x ^T n
    pow-proj x zero = T.refl
    pow-proj x (suc n) = T.*-cong (T.refl {proj₁ x}) (pow-proj x n)

    -- The function (x − a)ⁱ (y − b)ʲ of index c, and its jet.
    Ec : Fin (D s) → V
    Ec c = (xa ^R iOf {s} c) R.* (yb ^R jOf {s} c)

    monoQ : Fin (D s) → Q.Carrier
    monoQ c = monoC s c , mono-graded (iOf {s} c) (jOf {s} c)

    J-Ec : ∀ c → J (Ec c) Q.≈ monoQ c
    J-Ec c = Q.trans (JH.*-homo (xa ^R i) (yb ^R j)) (Q.trans (Q.*-cong (Q.trans (J-pow xa i) (pow-cong J-xa i))
      (Q.trans (J-pow yb j) (pow-cong J-yb j))) (MQ.lift (T.*-cong (pow-proj tuQ i) (pow-proj tvQ j))))
      where
      i = iOf {s} c
      j = jOf {s} c

    -- Linear combinations.
    proj-sum : ∀ {n} (z : Fin n → Q.Carrier) → proj₁ (sumQ z) ≡ sumT (λ w → proj₁ (z w))
    proj-sum {zero} z = P.refl
    proj-sum {suc n} z = P.cong (proj₁ (z Fin.zero) T.+_) (proj-sum (λ w → z (Fin.suc w)))

    J-Σv : ∀ {n} (h : Fin n → V) → J (Σv h) Q.≈ sumQ (λ k → J (h k))
    J-Σv {zero} h = JH.0#-homo
    J-Σv {suc n} h = Q.trans (JH.+-homo (h Fin.zero) (Σv (λ k → h (Fin.suc k)))) (Q.+-cong (Q.refl {J (h Fin.zero)}) (J-Σv (λ k → h (Fin.suc k))))

    J-scale : ∀ c w → J (const c • w) Q.≈ κ₀ c Q.* J w
    J-scale c w = Q.trans (JH.⟦⟧-cong (R.sym (act-const (const c) w))) (Q.trans (JH.*-homo (const c • 1v) w)
      (Q.*-cong (Q.trans (J-const (const c)) (MQ.lift (φ-const c))) (Q.refl {J w})))

    J-combo : ∀ {n} (z : Fin n → F′) vec → J (combo z vec) Q.≈ sumQ (λ k → κ₀ (z k) Q.* J (vec k))
    J-combo z vec = Q.trans (J-Σv (λ k → const (z k) • vec k)) (sum-congQ (λ k → J-scale (z k) (vec k)))
      where
      import Curves.FinSumHom Q.+-monoid as SQ
      sum-congQ = SQ.sum-cong

  ----------------------------------------------------------------------
  -- The matrices, for h ∈ Vₜ vanishing to order s.

  module _ (t : ℕ) (h : V) (hI : In t h) (nh : ¬ (h ≋ 0v)) (van : Vanishes h) where

    private
      K₀ = Δ ℕ.* (pred s ℕ.* (m + d))
      Wt = K₀ + t
      Wd = dim Wt
      Kd = dim K₀

      ΔK : Δ ∣ K₀
      ΔK = m∣m*n (pred s ℕ.* (m + d))

      In-pow : ∀ {w x} → In w x → ∀ n → In (n ℕ.* w) (x ^R n)
      In-pow {w} {x} I zero = In-1
      In-pow {w} {x} I (suc n) = In-act {w} {n ℕ.* w} {x} {x ^R n} I (In-pow I n)

      xa-In : In (m + d) xa
      xa-In = In-⊞ {m + d} {xR} {ι (⊖ a)} (In-mono {m} {m + d} {xR} (NP.m≤m+n m d) In-x) (In-mono {0} {m + d} {ι (⊖ a)} z≤n (In-ι (⊖ a)))

      yb-In : In (m + d) yb
      yb-In = In-⊞ {m + d} {yR} {ι (⊖ b)} (In-mono {d} {m + d} {yR} (NP.m≤n+m d m) In-y) (In-mono {0} {m + d} {ι (⊖ b)} z≤n (In-ι (⊖ b)))

      Ec-In : ∀ c → In Wt (Ec c)
      Ec-In c = In-mono {iOf {s} c ℕ.* (m + d) + jOf {s} c ℕ.* (m + d)} {Wt} {Ec c} le
        (In-act {iOf {s} c ℕ.* (m + d)} {jOf {s} c ℕ.* (m + d)} {xa ^R iOf {s} c} {yb ^R jOf {s} c}
          (In-pow xa-In (iOf {s} c)) (In-pow yb-In (jOf {s} c)))
        where
        k≤ : kOf {s} c ≤ pred s
        k≤ = NP.<⇒≤pred (kOf< {s} c)
        le : iOf {s} c ℕ.* (m + d) + jOf {s} c ℕ.* (m + d) ≤ Wt
        le = P.subst (_≤ Wt) (P.trans (P.cong (ℕ._* (m + d)) (P.sym (ij≡k {s} c))) (NP.*-distribʳ-+ (m + d) (iOf {s} c) (jOf {s} c)))
          (NP.≤-trans (NP.*-monoˡ-≤ (m + d) k≤) (NP.≤-trans (NP.m≤n*m (pred s ℕ.* (m + d)) Δ {{ℕ.>-nonZero Δ>0}}) (NP.m≤m+n K₀ t)))

      hb : Fin Kd → V
      hb k = act h (emb K₀ (δV k))

      hb-In : ∀ k → In Wt (hb k)
      hb-In k = P.subst (λ w → In w (hb k)) (NP.+-comm t K₀) (In-act {t} {K₀} {h} {emb K₀ (δV k)} hI (emb-In K₀ (δV k)))

      cE : Fin (D s) → Fin Wd → F′
      cE c = proj₁ (emb-onto Wt (Ec c) (Ec-In c))

      cH : Fin Kd → Fin Wd → F′
      cH k = proj₁ (emb-onto Wt (hb k) (hb-In k))

      -- Coordinates of Q-combinations of the jets of the basis of V_W.
      combQ : (Fin Wd → F′) → Q.Carrier
      combQ z = sumQ (λ w → κ₀ (z w) Q.* J (emb Wt (δV w)))

      emb-combo′ : ∀ z → emb Wt z ≋ combo z (λ w → emb Wt (δV w))
      emb-combo′ z j = coeffs λ n → P.trans (at (emb-cong Wt (λ x → P.sym (pick z x)) j) n)
        (P.trans (emb-combo Wt z (λ w → δV w) j n) (P.sym (coeff-combo z (λ w → emb Wt (δV w)) j n)))

      combQ-J : ∀ z → combQ z Q.≈ J (emb Wt z)
      combQ-J z = Q.sym (Q.trans (JH.⟦⟧-cong (emb-combo′ z)) (J-combo z (λ w → emb Wt (δV w))))

    Jm : Matrix (D s) Wd
    Jm i w = crd s (proj₁ (J (emb Wt (δV w)))) i

    Em : Matrix Wd (D s)
    Em w c = cE c w

    Hm : Matrix Wd Kd
    Hm w k = cH k w

    private
      col : ∀ z i → dot (Jm i) z ≡ crd s (proj₁ (combQ z)) i
      col z i = P.sym (P.trans (P.cong (λ X → crd s X i) (proj-sum (λ w → κ₀ (z w) Q.* J (emb Wt (δV w)))))
        (P.trans (cf-sum (λ w → κ (z w) T.* proj₁ (J (emb Wt (δV w)))) (kOf {s} i) (iOf {s} i) (jOf {s} i))
          (SF.sum-cong λ w → P.trans (cf-κ (z w) (proj₁ (J (emb Wt (δV w)))) (kOf {s} i) (iOf {s} i) (jOf {s} i))
            (Fd.*-comm (z w) (Jm i w)))))

      eqE : ∀ c → combQ (cE c) Q.≈ monoQ c
      eqE c = Q.trans (combQ-J (cE c)) (Q.trans (JH.⟦⟧-cong (R.sym (proj₂ (emb-onto Wt (Ec c) (Ec-In c))))) (J-Ec c))

      eqH : ∀ k → combQ (cH k) Q.≈ Q.0#
      eqH k = Q.trans (combQ-J (cH k)) (Q.trans (JH.⟦⟧-cong (R.sym (proj₂ (emb-onto Wt (hb k) (hb-In k)))))
        (vanish-* h (emb K₀ (δV k)) van))

    Cm : Matrix (D (pred s)) (D s)
    Cm c′ c = crd (pred s) (proj₁ (MQ.witness (eqE c))) c′

    Fm : Matrix (D (pred s)) Kd
    Fm c′ k = crd (pred s) (proj₁ (MQ.witness (eqH k))) c′

    private
      crd-δ-dec : ∀ c i → Dec (i ≡ c) → crd s (monoC s c) i ≡ δ c i
      crd-δ-dec c i (yes P.refl) = P.trans (crd-mono-same s c) (P.sym (δ-same c))
      crd-δ-dec c i (no ne) = P.trans (crd-mono-other s c i (λ e → ne (P.sym e))) (P.sym (δ-other c i (λ e → ne (P.sym e))))

      bridge : ∀ {n} (r w : Fin n → F′) → sumF (λ j → r j ⊗ w j) ≡ dot r w
      bridge r w = P.refl

      JEc : ∀ c i → (Jm ⊙ Em) i c ≡ δ c i ⊕ (B ⊙ Cm) i c
      JEc c i = P.trans (col (cE c) i) (P.trans (Q-coords (eqE c) i)
        (P.cong₂ _⊕_ (crd-δ-dec c i (i ≟ c)) (bridge (B i) (λ c′ → Cm c′ c))))

      JHc : ∀ k i → (Jm ⊙ Hm) i k ≡ (B ⊙ Fm) i k
      JHc k i = P.trans (col (cH k) i) (P.trans (Q-coords (eqH k) i)
        (P.trans (Fd.+-identityˡ _) (bridge (B i) (λ c′ → Fm c′ k))))

      H-inj : ∀ w → (∀ x → dot (Hm x) w ≡ 𝟘) → ∀ k → w k ≡ 𝟘
      H-inj w hw k = P.trans (P.sym (pick w k)) (emb-inj K₀ _ Dz k)
        where
        Bz : combo w hb ≋ 0v
        Bz j = coeffs λ n → P.trans (coeff-combo w hb j n) (P.trans
          (SF.sum-cong (λ l → P.cong (w l ⊗_) (at (proj₂ (emb-onto Wt (hb l) (hb-In l)) j) n)))
          (P.trans (P.sym (emb-combo Wt w cH j n))
          (P.trans (at (emb-cong Wt (λ x → P.trans (SF.sum-cong (λ l → Fd.*-comm (w l) (cH l x))) (hw x)) j) n)
            (emb-combo Wt {0} (λ ()) (λ ()) j n))))
        Cz : combo w (λ l → emb K₀ (δV l)) ≋ 0v
        Cz = Dom.no-zero-divisor df prim h _ (λ j → PR.trans (act-combo h w (λ l → emb K₀ (δV l)) j) (Bz j)) nh
        Dz : emb K₀ (λ x → sumF (λ l → w l ⊗ δV l x)) ≋ 0v
        Dz j = coeffs λ n → P.trans (emb-combo K₀ w (λ l → δV l) j n)
                 (P.trans (P.sym (coeff-combo w (λ l → emb K₀ (δV l)) j n)) (at (Cz j) n))

      count : D s + Kd ≤ Wd + D (pred s)
      count = Columns.count Em Hm Jm B Cm Fm JEc JHc H-inj

      finish : ∀ n → D n + Kd ≤ Wd + D (pred n) → n ≤ t
      finish zero _ = z≤n
      finish (suc n) le = NP.+-cancelˡ-≤ (D n + Kd) (suc n) t (NP.≤-trans step₁ step₂)
        where
        eq : D n + suc n + Kd ≡ D n + Kd + suc n
        eq = P.trans (NP.+-assoc (D n) (suc n) Kd) (P.trans (P.cong (ℕ._+_ (D n)) (NP.+-comm (suc n) Kd)) (P.sym (NP.+-assoc (D n) Kd (suc n))))
        step₁ : D n + Kd + suc n ≤ Wd + D n
        step₁ = P.subst (_≤ Wd + D n) eq (P.subst (λ x → x + Kd ≤ Wd + D n) (D-suc n) le)
        step₂ : Wd + D n ≤ D n + Kd + t
        step₂ = NP.≤-trans (NP.+-monoˡ-≤ (D n) (dim-step K₀ t ΔK))
          (NP.≤-reflexive (P.trans (NP.+-comm (Kd + t) (D n)) (P.sym (NP.+-assoc (D n) Kd t))))

    -- The local multiplicity bound.
    local-bound : s ≤ t
    local-bound = finish s count
