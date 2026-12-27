{-# OPTIONS --safe --without-K #-}
-- Stepanov's auxiliary polynomial over F_q, q = 2E + 1 (step 5 of the proof of the Weil bound for y² = f(x)).
--
-- Setting. F = Fin q is a field with q = 2E + 1. f ∈ F[X] is monic of degree d and not of the form v²/u² (`NonSquare`).
-- c ∈ F. For grids u, v : Fin L → Fin K → F put (`Curves.StepanovEvaluation`)
--     W = Σ_{l<L} Σ_{j<K} (u l j + f^E v l j) X^j X^(l q).
--
-- Result (`auxiliary-polynomial`). If M ≤ E, M·(M·d + K + L) < 2·L·K and 2(K ∸ 1) + d < q, there are u, v with
--   * W ≠ 0, and
--   * (H_k W)(x) = 0 for all k < M and all x ∈ F with f(x)^E = c and f(x) ≠ 0,
-- where H_k is the k-th Hasse derivative.
--
-- Proof. (1) f^k H_k(W)(x) = (Σ u Pᵤ + Σ v Pᵥ)(x) with polynomials Pᵤ, Pᵥ of degree < M·d + K + L
-- (`Curves.StepanovEvaluation.Grids.low-eval`); they are bounded below. (2) These are M·(M·d + K + L) linear conditions
-- on the 2LK unknowns; `Curves.PolynomialKernel.kernel-grids` gives a nonzero solution (u, v) when there are more
-- unknowns than conditions. Then the right side is the zero polynomial, so f(x)^k H_k(W)(x) = 0 and f(x) ≠ 0 gives
-- H_k(W)(x) = 0 (F has no zero divisors). (3) W = U(X, X^q) + f^E V(X, X^q) (`Curves.StepanovSubstitution`), so
-- `Curves.StepanovNonvanishing.nonvanishing` gives W ≠ 0 from (u, v) ≠ 0.
--
-- Source: Lean `stepanov_aux_poly_ne_zero` in google-deepmind/formal-papers, PaperLib/NumberTheory/LegendreSymbol/Stepanov.lean
-- (rev a83cc06f); W. M. Schmidt, Equations over Finite Fields: An Elementary Approach, Ch. I, §3.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Curves.StepanovAuxiliary {E : ℕ}
  {_⊕_ _⊗_ : Fin (suc (E + E)) → Fin (suc (E + E)) → Fin (suc (E + E))}
  {⊖_ : Fin (suc (E + E)) → Fin (suc (E + E))} {𝟘 𝟙 : Fin (suc (E + E))}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
open import Algebra.Polynomial.DegreeBound isField using (Below; below; vanish; below-*; below-mono)
open import Algebra.Polynomial.HasseDeriv isField using (hasse; hasse-below)
import Algebra.Polynomial.HasseClearing isField as HC
open import Polynomial.ListTaylor Ring using (pow)
import Polynomial.XqDigits Ring as D
import Polynomial.ListRing Ring as LR
import Polynomial.ListRing polyRing as LY
open import Curves.DecDomain Ring using (DecDomain)
import Curves.StepanovEvaluation {E} isField inverse nontrivial as SE
import Curves.StepanovSubstitution {E} isField inverse nontrivial as SS
open import Algebra.Properties.Monoid.Sum (CommutativeRing.+-monoid polyRing) using () renaming (sum to sumP)
import Curves.PolynomialKernel {SE.q} isField inverse nontrivial as PK
import LinearAlgebra.FieldIntegral isField inverse as FI
import Curves.TabulatePolynomial (CommutativeRing.+-monoid Ring) as TF
import Curves.TabulatePolynomial (CommutativeRing.+-monoid polyRing) as TY
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Ring) using (_^_)
open import Data.Nat.Base as ℕ using (_*_; _≤_; _<_; _∸_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base as Fin using (toℕ)
open import Data.Fin.Properties using (toℕ<n; _≟_)
open import Data.List.Base using (List; []; _∷_; tabulate)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; Σ)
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

------------------------------------------------------------------------
-- Degree bounds for the polynomials of the linear system.

below-· : ∀ a {p n} → Below p n → Below (a · p) n
below-· a {p} B = below λ i le → trans (coeff-· a p i) (trans (cong (a ⊗_) (vanish B i le)) (F.zeroʳ a))

-- k d + j + (l + 1) ≤ M d + K + L for k < M, j < K, l < L.
bound-arith : ∀ {M K L} d (k : Fin.Fin M) (j : Fin.Fin K) (l : Fin.Fin L) →
  toℕ k * d + toℕ j + suc (toℕ l) ≤ M * d + K + L
bound-arith {M} {K} {L} d k j l = ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-assoc (toℕ k * d) (toℕ j) (suc (toℕ l))))
  (ℕP.≤-trans (ℕP.+-mono-≤ (ℕP.*-monoˡ-≤ d (ℕP.<⇒≤ (toℕ<n k)))
      (ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-suc (toℕ j) (toℕ l))) (ℕP.+-mono-≤ (toℕ<n j) (ℕP.<⇒≤ (toℕ<n l)))))
    (ℕP.≤-reflexive (sym (ℕP.+-assoc (M * d) K L))))

------------------------------------------------------------------------
-- Tables, powers and nonzero entries.

K≤suc∸ : ∀ K {i} → suc (K ∸ 1) ≤ i → K ≤ i
K≤suc∸ ℕ.zero le = ℕ.z≤n
K≤suc∸ (suc K) le = le

pow-eq : ∀ n p → NV.pow n p ≈ₚ pow p n
pow-eq ℕ.zero p = ≈-refl
pow-eq (suc n) p = *-congʳ p (pow-eq n p)

pow-nonzero : ∀ n {a} → a ≢ 𝟘 → a ^ n ≢ 𝟘
pow-nonzero ℕ.zero a≢0 h = nontrivial h
pow-nonzero (suc n) a≢0 = FI.integral a≢0 (pow-nonzero n a≢0)

rows-below : ∀ {L K} (g : Fin.Fin L → Fin.Fin K → Fin.Fin q) j i → K ≤ i →
  coeff (LY.coeff (SS.rows g) j) i ≡ 𝟘
rows-below {ℕ.zero} g j i le = refl
rows-below {suc L} g ℕ.zero i le = TF.coeff-tabulate-high (g Fin.zero) i le
rows-below {suc L} g (suc j) i le = rows-below (λ l → g (Fin.suc l)) j i le

zero-entry : ∀ {L K} (g : Fin.Fin L → Fin.Fin K → Fin.Fin q) l j → D2.Zero (SS.rows g) → g l j ≡ 𝟘
zero-entry g l j Z = trans (sym (TF.coeff-tabulate (g l) j))
  (trans (at (≈-sym (TY.coeff-tabulate (λ l → tabulate (g l)) l)) (toℕ j)) (trans (at (LY.at Z (toℕ l)) (toℕ j)) refl))

------------------------------------------------------------------------
-- The auxiliary polynomial.

module _ (f : Poly) {d : ℕ} (Df : D1.Degree f d) (mon : coeff f d ≡ 𝟙) (NS : NV.NonSquare f) (c : Fin.Fin q) where

  Fb : Below f (suc d)
  Fb = below (λ i le → D1.above Df i le)

  module _ {L K M : ℕ} (M≤E : M ≤ E) where
    open SE.Grids f Fb c {L} {K} {M} M≤E using (Pᵤ; Pᵥ; k≤E; low-eval)

    N : ℕ
    N = M * d + K + L

    below-Pᵤ : ∀ (k : Fin.Fin M) (j : Fin.Fin K) (l : Fin.Fin L) → Below ((pow f (toℕ k) *ₚ hasse (toℕ k) (pow X (toℕ j))) *ₚ pow X (toℕ l))
                              ((toℕ k * d + toℕ j) ℕ.+ suc (toℕ l))
    below-Pᵤ k j l = below-* {p = pow f (toℕ k) *ₚ hasse (toℕ k) (pow X (toℕ j))} {q = pow X (toℕ l)}
      {m = toℕ k * d + toℕ j} {n = suc (toℕ l)} first (HC.X-below (toℕ l))
      where
      first : Below (pow f (toℕ k) *ₚ hasse (toℕ k) (pow X (toℕ j))) (suc (toℕ k * d + toℕ j))
      first = below-mono (ℕP.≤-reflexive (ℕP.+-suc (toℕ k * d) (toℕ j)))
        (below-* {p = pow f (toℕ k)} {q = hasse (toℕ k) (pow X (toℕ j))} {m = toℕ k * d} {n = suc (toℕ j)}
          (HC.pow-below f Fb (toℕ k)) (hasse-below (toℕ k) (HC.X-below (toℕ j))))

    below-Pᵥ : ∀ (k : Fin.Fin M) (j : Fin.Fin K) (l : Fin.Fin L) → Below (SE.Bk f Fb c (toℕ k) (toℕ j) (k≤E k) *ₚ pow X (toℕ l)) ((toℕ k * d + toℕ j) ℕ.+ suc (toℕ l))
    below-Pᵥ k j l = below-* {p = SE.Bk f Fb c (toℕ k) (toℕ j) (k≤E k)} {q = pow X (toℕ l)}
      {m = toℕ k * d + toℕ j} {n = suc (toℕ l)} (SE.Bk-below f Fb c (toℕ k) (toℕ j) (k≤E k)) (HC.X-below (toℕ l))

    bᵤ : ∀ (l : Fin.Fin L) (j : Fin.Fin K) (k : Fin.Fin M) → Below (Pᵤ l j k) N
    bᵤ l j k = below-mono (bound-arith d k j l) (below-Pᵤ k j l)

    bᵥ : ∀ (l : Fin.Fin L) (j : Fin.Fin K) (k : Fin.Fin M) → Below (Pᵥ l j k) N
    bᵥ l j k = below-mono (bound-arith d k j l) (below-· c (below-Pᵥ k j l))

    vanishing-at : ∀ (u v : Fin.Fin L → Fin.Fin K → Fin.Fin q) (k : Fin.Fin M) →
      ((sumP (λ l → sumP (λ j → u l j · Pᵤ l j k)) +ₚ sumP (λ l → sumP (λ j → v l j · Pᵥ l j k))) ≈ₚ []) →
      ∀ x → eval f x ^ E ≡ c → eval f x ≢ 𝟘 → eval (hasse (toℕ k) (SE.Wu f Fb c u +ₚ SE.Wv f Fb c v)) x ≡ 𝟘
    vanishing-at u v k V x hx fx≢0 with eval (hasse (toℕ k) (SE.Wu f Fb c u +ₚ SE.Wv f Fb c v)) x ≟ 𝟘
    ... | yes e = e
    ... | no ne = ⊥-elim (FI.integral (pow-nonzero (toℕ k) fx≢0) ne product-zero)
      where
      W = SE.Wu f Fb c u +ₚ SE.Wv f Fb c v
      product-zero : (eval f x ^ toℕ k) ⊗ eval (hasse (toℕ k) W) x ≡ 𝟘
      product-zero = trans (cong (λ t → t ⊗ eval (hasse (toℕ k) W) x) (sym (SE.eval-pow f (toℕ k) x)))
        (trans (sym (eval-* (pow f (toℕ k)) (hasse (toℕ k) W) x))
          (trans (low-eval u v k x hx) (eval-cong x V)))

    frobNV : NV.pow q f ≈ₚ D.subst q (D.lift f)
    frobNV = ≈-trans (pow-eq q f) (SS.frob f)

    nonvanishing-W : (d + (K ∸ 1)) + (K ∸ 1) < q → ∀ (u v : Fin.Fin L → Fin.Fin K → Fin.Fin q) l j → (u l j ≢ 𝟘 ⊎ v l j ≢ 𝟘) →
      ¬ (SE.Wu f Fb c u +ₚ SE.Wv f Fb c v ≈ₚ [])
    nonvanishing-W small u v l j nz h =
      NV.nonvanishing f d Df mon E q (K ∸ 1) refl frobNV NS small (SS.rows u) (SS.rows v)
        (λ j i le → rows-below u j i (K≤suc∸ K le)) (λ j i le → rows-below v j i (K≤suc∸ K le)) pair (≈-trans (≈-sym W≈) h)
      where
      pair : ¬ (D2.Zero (SS.rows u) × D2.Zero (SS.rows v))
      pair (Zu , Zv) = [ (λ ne → ne (zero-entry u l j Zu)) , (λ ne → ne (zero-entry v l j Zv)) ] nz
      W≈ : SE.Wu f Fb c u +ₚ SE.Wv f Fb c v ≈ₚ D.subst q (SS.rows u) +ₚ (NV.pow E f *ₚ D.subst q (SS.rows v))
      W≈ = +-cong (SS.Wu≈subst f Fb c u)
        (≈-trans (SS.Wv≈ f Fb c v) (≈-trans (*-congʳ (pow f E) (SS.Wu≈subst f Fb c v)) (*-congˡ (D.subst q (SS.rows v)) (≈-sym (pow-eq E f)))))

    -- The auxiliary polynomial exists.
    auxiliary-polynomial : M * N < L * K + L * K → (d + (K ∸ 1)) + (K ∸ 1) < q →
      Σ (Fin.Fin L → Fin.Fin K → Fin.Fin q) λ u → Σ (Fin.Fin L → Fin.Fin K → Fin.Fin q) λ v →
        ¬ (SE.Wu f Fb c u +ₚ SE.Wv f Fb c v ≈ₚ [])
        × (∀ (k : Fin.Fin M) x → eval f x ^ E ≡ c → eval f x ≢ 𝟘 →
            eval (hasse (toℕ k) (SE.Wu f Fb c u +ₚ SE.Wv f Fb c v)) x ≡ 𝟘)
    auxiliary-polynomial cap small = finish (PK.kernel-grids Pᵤ Pᵥ bᵤ bᵥ cap)
      where
      finish : (Σ (Fin.Fin L → Fin.Fin K → Fin.Fin q) λ u → Σ (Fin.Fin L → Fin.Fin K → Fin.Fin q) λ v →
          (∀ k → (sumP (λ l → sumP (λ j → u l j · Pᵤ l j k)) +ₚ sumP (λ l → sumP (λ j → v l j · Pᵥ l j k))) ≈ₚ [])
          × Σ (Fin.Fin L) λ l → Σ (Fin.Fin K) λ j → (u l j ≢ 𝟘 ⊎ v l j ≢ 𝟘)) →
        Σ (Fin.Fin L → Fin.Fin K → Fin.Fin q) λ u → Σ (Fin.Fin L → Fin.Fin K → Fin.Fin q) λ v →
          ¬ (SE.Wu f Fb c u +ₚ SE.Wv f Fb c v ≈ₚ [])
          × (∀ (k : Fin.Fin M) x → eval f x ^ E ≡ c → eval f x ≢ 𝟘 →
              eval (hasse (toℕ k) (SE.Wu f Fb c u +ₚ SE.Wv f Fb c v)) x ≡ 𝟘)
      finish (u , v , vz , l , j , nz) = u , v , nonvanishing-W small u v l j nz ,
        (λ k x hx fx → vanishing-at u v k (vz k) x hx fx)
