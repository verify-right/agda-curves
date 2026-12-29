{-# OPTIONS --safe --without-K #-}
-- Stepanov's auxiliary polynomial over F_q, q = mE + 1, for y^m = f(x).
--
-- Setting. F = Fin q is a field with q = mE + 1, m ≥ 1. f ∈ F[X] has degree d with gcd(m, d) = 1; c ∈ F. For grids
-- w i : Fin L → Fin K → F, i < m (`Curves.StepanovEvaluationMany`), put
--     W = Σ_{i<m} Σ_{l<L} Σ_{j<K} w i l j · f^(iE) X^j X^(l q).
--
-- Result (`auxiliary-polynomial`). If M ≤ E, M·(M·d + K + L) < m·L·K and m·(K ∸ 1) + m·d < q, there is a grid w with
--   * W ≠ 0, and
--   * (H_k W)(x) = 0 for all k < M and all x ∈ F with f(x)^E = c and f(x) ≠ 0,
-- where H_k is the k-th Hasse derivative.
--
-- Proof. (1) f(x)^k (H_k W)(x) = (Σ w P)(x) with polynomials P of degree < M·d + K + L, since f(x)^(iE) = c^i
-- (`Curves.StepanovEvaluationMany.Grids.low-eval`). (2) These are M·(M·d + K + L) linear conditions on the m·L·K
-- unknowns; `Curves.PolynomialKernelMany.kernel-grids` gives a nonzero solution w. Then the right side is zero, so
-- f(x)^k (H_k W)(x) = 0 and f(x) ≠ 0 gives (H_k W)(x) = 0. (3) W = Σ_i U_i(X, X^q) f^(iE), U_i = `rows (w i)`
-- (`Curves.StepanovSubstitutionMany`), so `Curves.StepanovIndependence.independence` gives W ≠ 0.
--
-- Source: W. M. Schmidt, Equations over Finite Fields: An Elementary Approach, LNM 536, Ch. I §3 and Ch. II.
-- The case m = 2 is `Curves.StepanovAuxiliary`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Curves.StepanovAuxiliaryMany {m E : ℕ}
  {_⊕_ _⊗_ : Fin (suc (m * E)) → Fin (suc (m * E)) → Fin (suc (m * E))}
  {⊖_ : Fin (suc (m * E)) → Fin (suc (m * E))} {𝟘 𝟙 : Fin (suc (m * E))}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
open import Algebra.Polynomial.DegreeBound isField using (Below; below; vanish; below-*; below-mono)
open import Algebra.Polynomial.HasseDeriv isField using (hasse; hasse-below; hasse-cong)
import Algebra.Polynomial.HasseClearing isField as HC
open import Polynomial.ListTaylor Ring using (pow)
import Polynomial.XqDigits Ring as D
import Polynomial.ListRing Ring as LR
import Polynomial.ListRing polyRing as LY
open import Curves.DecDomain Ring using (DecDomain)
import Curves.StepanovEvaluationMany {m * E} isField inverse nontrivial as SE
import Curves.StepanovSubstitutionMany {m * E} isField inverse nontrivial as SS
open import Algebra.Properties.Monoid.Sum (CommutativeRing.+-monoid polyRing) using () renaming (sum to sumP)
import Curves.PolynomialKernelMany {SE.q} isField inverse nontrivial as PK
import LinearAlgebra.FieldIntegral isField inverse as FI
import Curves.TabulatePolynomial (CommutativeRing.+-monoid Ring) as TF
import Curves.TabulatePolynomial (CommutativeRing.+-monoid polyRing) as TY
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Ring) using (_^_; ^-assocʳ)
open import Data.Nat.Base as ℕ using (_≤_; _<_; _∸_)
import Data.Nat.Properties as ℕP
open ℕP using (_≤?_; _<?_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base as Fin using (toℕ)
open import Data.Fin.Properties using (toℕ<n; _≟_; fromℕ<-toℕ)
open import Data.List.Base using (List; []; _∷_; tabulate)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; Σ; ∃)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_])
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
private module F = CommutativeRing Ring

q : ℕ
q = SE.q

-- F is a decidable integral domain.
dom : DecDomain
dom = record { dec = λ a → a ≟ 𝟘 ; integral = FI.integral }

import Curves.PolynomialDegree Ring dom as D1
import Curves.PolynomialDegree polyRing D1.polyDomain as D2
import Curves.StepanovNonvanishing Ring dom as NV
import Curves.StepanovIndependence Ring dom as SI

------------------------------------------------------------------------
-- Independence of the terms U_i(X, X^q) f^(iE): the hypothesis that replaces gcd(m, deg f) = 1.

-- No nonzero family U₀, …, U_{m−1} of small X-degree has Σ U_i(X, X^q) f^(iE) = 0.
Indep : Poly → ℕ → Set
Indep f d = ∀ K (U : ℕ → LY.Poly) → (∀ i → i ℕ.< m → D.Below (suc K) (U i)) → m * K + m * d ℕ.< suc (m * E) →
  (Σ ℕ λ i → i ℕ.< m × ¬ (U i LY.≈ₚ [])) → ¬ D1.Zero (SI.sumTerms (SI.term (suc (m * E)) E f U) m)

-- `Curves.StepanovIndependence.independence`: the case gcd(m, d) = 1.
indep-coprime : ∀ f {d} → D1.Degree f d → Coprime m d → Indep f d
indep-coprime f {d} Df cop K U b small nz = SI.independence m d E K f U cop Df b small nz

------------------------------------------------------------------------
-- Small facts.

below-· : ∀ a {p n} → Below p n → Below (a · p) n
below-· a {p} B = below λ i le → trans (coeff-· a p i) (trans (cong (a ⊗_) (vanish B i le)) (F.zeroʳ a))

-- k d + j + (l + 1) ≤ M d + K + L for k < M, j < K, l < L.
bound-arith : ∀ {M K L} d (k : Fin.Fin M) (j : Fin.Fin K) (l : Fin.Fin L) →
  toℕ k * d + toℕ j + suc (toℕ l) ≤ M * d + K + L
bound-arith {M} {K} {L} d k j l = ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-assoc (toℕ k * d) (toℕ j) (suc (toℕ l))))
  (ℕP.≤-trans (ℕP.+-mono-≤ (ℕP.*-monoˡ-≤ d (ℕP.<⇒≤ (toℕ<n k)))
      (ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-suc (toℕ j) (toℕ l))) (ℕP.+-mono-≤ (toℕ<n j) (ℕP.<⇒≤ (toℕ<n l)))))
    (ℕP.≤-reflexive (sym (ℕP.+-assoc (M * d) K L))))

K≤suc∸ : ∀ K {i} → suc (K ∸ 1) ≤ i → K ≤ i
K≤suc∸ ℕ.zero le = ℕ.z≤n
K≤suc∸ (suc K) le = le

pow-eq : ∀ n p → NV.pow n p ≈ₚ pow p n
pow-eq ℕ.zero p = ≈-refl
pow-eq (suc n) p = *-congʳ p (pow-eq n p)

pow-nonzero : ∀ n {a} → a ≢ 𝟘 → a ^ n ≢ 𝟘
pow-nonzero ℕ.zero a≢0 h = nontrivial h
pow-nonzero (suc n) a≢0 = FI.integral a≢0 (pow-nonzero n a≢0)

-- f(x)^(i E) = c^i when f(x)^E = c.
pow-iE : ∀ a i → (a ^ E) ^ i ≡ a ^ (i * E)
pow-iE a i = trans (^-assocʳ a E i) (cong (a ^_) (ℕP.*-comm E i))

rows-below : ∀ {L K} (g : Fin.Fin L → Fin.Fin K → Fin.Fin q) j i → K ≤ i →
  coeff (LY.coeff (SS.rows g) j) i ≡ 𝟘
rows-below {ℕ.zero} g j i le = refl
rows-below {suc L} g ℕ.zero i le = TF.coeff-tabulate-high (g Fin.zero) i le
rows-below {suc L} g (suc j) i le = rows-below (λ l → g (Fin.suc l)) j i le

zero-entry : ∀ {L K} (g : Fin.Fin L → Fin.Fin K → Fin.Fin q) l j → D2.Zero (SS.rows g) → g l j ≡ 𝟘
zero-entry g l j Z = trans (sym (TF.coeff-tabulate (g l) j))
  (trans (at (≈-sym (TY.coeff-tabulate (λ l → tabulate (g l)) l)) (toℕ j)) (trans (at (LY.at Z (toℕ l)) (toℕ j)) refl))

------------------------------------------------------------------------
-- Sums over Fin n and the descending sums of `Curves.StepanovIndependence`.

private module PR = CommutativeRing polyRing

import Curves.FinSumHom (CommutativeRing.+-monoid polyRing) as SP

≡⇒≈ : ∀ {a b : Poly} → a ≡ b → a ≈ₚ b
≡⇒≈ refl = ≈-refl

sumTerms-suc : ∀ (T : ℕ → Poly) n → SI.sumTerms T (suc n) ≈ₚ T 0 +ₚ SI.sumTerms (λ i → T (suc i)) n
sumTerms-suc T ℕ.zero = ≈-refl
sumTerms-suc T (suc n) = ≈-trans (+-cong {T (suc n)} ≈-refl (sumTerms-suc T n))
  (≈-trans (≈-sym (PR.+-assoc (T (suc n)) (T 0) (SI.sumTerms (λ i → T (suc i)) n)))
    (≈-trans (+-cong {T (suc n) +ₚ T 0} (PR.+-comm (T (suc n)) (T 0)) ≈-refl)
      (PR.+-assoc (T 0) (T (suc n)) (SI.sumTerms (λ i → T (suc i)) n))))

fin-sum : ∀ (T : ℕ → Poly) n → sumP (λ (i : Fin.Fin n) → T (toℕ i)) ≈ₚ SI.sumTerms T n
fin-sum T ℕ.zero = ≈-refl
fin-sum T (suc n) = ≈-trans (+-cong {T 0} ≈-refl (fin-sum (λ i → T (suc i)) n)) (≈-sym (sumTerms-suc T n))

------------------------------------------------------------------------
-- The auxiliary polynomial.

module _ (f : Poly) {d : ℕ} (Df : D1.Degree f d) (ind : Indep f d) (1≤m : 1 ≤ m) (c : Fin.Fin q) where

  Fb : Below f (suc d)
  Fb = below (λ i le → D1.above Df i le)

  open HC.Powers f Fb using (clearing)

  -- f^k H_k(f^n X^j) = f^n B for k ≤ n, and for n = 0 with B = f^k H_k(X^j).
  Bn : ℕ → ℕ → ℕ → Poly
  Bn n k j with k ≤? n
  ... | yes k≤n = proj₁ (clearing k n j k≤n)
  ... | no _ = pow f k *ₚ hasse k (pow X j)

  Bn-below : ∀ n k j → Below (Bn n k j) (suc (k * d + j))
  Bn-below n k j with k ≤? n
  ... | yes k≤n = proj₁ (proj₂ (clearing k n j k≤n))
  ... | no _ = below-mono (ℕP.≤-reflexive (ℕP.+-suc (k * d) j))
    (below-* {p = pow f k} {q = hasse k (pow X j)} {m = k * d} {n = suc j}
      (HC.pow-below f Fb k) (hasse-below k (HC.X-below j)))

  Bn-clear : ∀ n k j → (k ≤ n ⊎ n ≡ 0) → pow f k *ₚ hasse k (pow f n *ₚ pow X j) ≈ₚ pow f n *ₚ Bn n k j
  Bn-clear n k j h with k ≤? n
  ... | yes k≤n = proj₂ (proj₂ (clearing k n j k≤n))
  Bn-clear n k j (inj₁ k≤n) | no ¬k≤n = ⊥-elim (¬k≤n k≤n)
  Bn-clear .0 k j (inj₂ refl) | no _ = ≈-trans (*-congʳ (pow f k) (hasse-cong k (*-identityˡ (pow X j))))
    (≈-sym (*-identityˡ (pow f k *ₚ hasse k (pow X j))))

  nexp : Fin.Fin m → ℕ
  nexp i = toℕ i * E

  cval : Fin.Fin m → Fin.Fin q
  cval i = c ^ toℕ i

  Bm : Fin.Fin m → ℕ → ℕ → Poly
  Bm i = Bn (nexp i)

  module _ {L K M : ℕ} (M≤E : M ≤ E) where
    E≤q : E ≤ q
    E≤q = ℕP.≤-trans (ℕP.≤-trans (ℕP.≤-reflexive (sym (ℕP.+-identityʳ E))) (ℕP.*-monoˡ-≤ E 1≤m)) (ℕP.n≤1+n _)

    k≤n : ∀ (i : Fin.Fin m) k → k < M → k ≤ nexp i ⊎ nexp i ≡ 0
    k≤n i k k<M with toℕ i
    ... | ℕ.zero = inj₂ refl
    ... | suc t = inj₁ (ℕP.≤-trans (ℕP.<⇒≤ (ℕP.<-≤-trans k<M M≤E)) (ℕP.m≤m+n E (t * E)))

    open SE.Grids f m nexp cval Bm {L} {K} {M} (ℕP.≤-trans M≤E E≤q)
      (λ i k j k<M → Bn-clear (nexp i) k j (k≤n i k k<M))
      using (P; low-eval)

    below-P : ∀ (i : Fin.Fin m) (k : Fin.Fin M) (j : Fin.Fin K) (l : Fin.Fin L) →
      Below (P i l j k) (M * d + K + L)
    below-P i k j l = below-mono (bound-arith d k j l)
      (below-· (cval i) (below-* {p = Bm i (toℕ k) (toℕ j)} {q = pow X (toℕ l)}
        {m = toℕ k * d + toℕ j} {n = suc (toℕ l)} (Bn-below (nexp i) (toℕ k) (toℕ j)) (HC.X-below (toℕ l))))

    vanishing-at : ∀ (w : Fin.Fin m → Fin.Fin L → Fin.Fin K → Fin.Fin q) (k : Fin.Fin M) →
      (sumP (λ i → sumP (λ l → sumP (λ j → w i l j · P i l j k))) ≈ₚ []) →
      ∀ x → eval f x ^ E ≡ c → eval f x ≢ 𝟘 → eval (hasse (toℕ k) (SE.Wm f m nexp cval Bm w)) x ≡ 𝟘
    vanishing-at w k V x hx fx≢0 with eval (hasse (toℕ k) (SE.Wm f m nexp cval Bm w)) x ≟ 𝟘
    ... | yes e = e
    ... | no ne = ⊥-elim (FI.integral (pow-nonzero (toℕ k) fx≢0) ne product-zero)
      where
      product-zero : (eval f x ^ toℕ k) ⊗ eval (hasse (toℕ k) (SE.Wm f m nexp cval Bm w)) x ≡ 𝟘
      product-zero = trans (cong (λ t → t ⊗ eval (hasse (toℕ k) (SE.Wm f m nexp cval Bm w)) x) (sym (SE.eval-pow f (toℕ k) x)))
        (trans (sym (eval-* (pow f (toℕ k)) (hasse (toℕ k) (SE.Wm f m nexp cval Bm w)) x))
          (trans (low-eval w k x (λ i → trans (sym (pow-iE (eval f x) (toℕ i))) (cong (_^ toℕ i) hx))) (eval-cong x V)))

    -- The Y-polynomials U_i = rows (w i), and zero for i ≥ m.
    Uw : (Fin.Fin m → Fin.Fin L → Fin.Fin K → Fin.Fin q) → ℕ → LY.Poly
    Uw w i with i <? m
    ... | yes p = SS.rows (w (Fin.fromℕ< p))
    ... | no _ = []

    Uw-at : ∀ w (i : Fin.Fin m) → Uw w (toℕ i) ≡ SS.rows (w i)
    Uw-at w i with toℕ i <? m
    ... | yes p = cong (λ t → SS.rows (w t)) (fromℕ<-toℕ i p)
    ... | no ¬p = ⊥-elim (¬p (toℕ<n i))

    Wm≈ : ∀ w → SE.Wm f m nexp cval Bm w ≈ₚ SI.sumTerms (SI.term q E f (Uw w)) m
    Wm≈ w = ≈-trans (SP.sum-cong λ i → ≈-trans (SS.Wn≈subst f (nexp i) (w i))
        (≈-trans (*-congʳ (D.subst q (SS.rows (w i))) (≈-sym (pow-eq (nexp i) f)))
          (*-congˡ (NV.pow (nexp i) f) (≡⇒≈ (cong (D.subst q) (sym (Uw-at w i)))))))
      (fin-sum (SI.term q E f (Uw w)) m)

    nonvanishing-W : m * (K ∸ 1) + m * d < q → ∀ (w : Fin.Fin m → Fin.Fin L → Fin.Fin K → Fin.Fin q) i l j →
      w i l j ≢ 𝟘 → ¬ (SE.Wm f m nexp cval Bm w ≈ₚ [])
    nonvanishing-W small w i l j nz h =
      ind (K ∸ 1) (Uw w) bounds small (toℕ i , toℕ<n i , nonzero) (≈-trans (≈-sym (Wm≈ w)) h)
      where
      bounds : ∀ t → t < m → D.Below (suc (K ∸ 1)) (Uw w t)
      bounds t t<m with t <? m
      ... | yes p = λ j′ i′ le → rows-below (w (Fin.fromℕ< p)) j′ i′ (K≤suc∸ K le)
      ... | no ¬p = ⊥-elim (¬p t<m)
      nonzero : ¬ (Uw w (toℕ i) LY.≈ₚ [])
      nonzero Z = nz (zero-entry (w i) l j (subst (D2.Zero) (Uw-at w i) Z))

    Result : Set
    Result = Σ (Fin.Fin m → Fin.Fin L → Fin.Fin K → Fin.Fin q) λ w →
        ¬ (SE.Wm f m nexp cval Bm w ≈ₚ [])
        × (∀ (k : Fin.Fin M) x → eval f x ^ E ≡ c → eval f x ≢ 𝟘 →
            eval (hasse (toℕ k) (SE.Wm f m nexp cval Bm w)) x ≡ 𝟘)

    Kernel : Set
    Kernel = Σ (Fin.Fin m → Fin.Fin L → Fin.Fin K → Fin.Fin q) λ w →
      (∀ k → sumP (λ i → sumP (λ l → sumP (λ j → w i l j · P i l j k))) ≈ₚ [])
      × Σ (Fin.Fin m) λ i → Σ (Fin.Fin L) λ l → Σ (Fin.Fin K) λ j → w i l j ≢ 𝟘

    finish : m * (K ∸ 1) + m * d < q → Kernel → Result
    finish small (w , vz , i , l , j , nz) = w , nonvanishing-W small w i l j nz ,
      (λ k x hx fx → vanishing-at w k (vz k) x hx fx)

    -- The auxiliary polynomial exists.
    auxiliary-polynomial : M * (M * d + K + L) < m * (L * K) → m * (K ∸ 1) + m * d < q → Result
    auxiliary-polynomial cap small = finish small (PK.kernel-grids {m} {L} {K} {M} {M * d + K + L} P (λ i l j k → below-P i k j l) cap)
