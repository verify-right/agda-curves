{-# OPTIONS --safe --without-K #-}
-- The prime element π = p·1 of the coordinate ring R = F[x][y]/(y^m − f) at a non-zero polynomial p ∈ F[x]:
-- the hypotheses `cancel`, `dec-D` and `dec0` of `Curves.IdempotentPlaceOrder` for R and π.
--
-- Results.
--   `cancel`   π·a = π·b ⇒ a = b: π·a = p·a coordinatewise (`SuperellipticDomain.act-ι`), and F[x] is a domain;
--   `π^-ι`     πʲ = pʲ·1;
--   `D⇔`       a ∈ πʲR ⇔ pʲ divides every coordinate a_c;
--   `dec-D`    so πʲR-membership is decidable (`Curves.PolynomialDivision.dec∣`);
--   `dec0`     a = 0 is decidable;
--   `Bound.bound`  for p irreducible (`MonogenicField.Irreducible`, as in `FiniteFieldTower`), f primitive (`Curves.CompositeRank.Primitive`) and e ∉ πR: every g ≠ 0 has
--              g·g* = πᵏ·u with e·u ∉ πR. Here g·g* = N(g) ≠ 0 (`SuperellipticDomain.norm-conj`, `N-nonzero`),
--              N(g) = pᵏ·q with p ∤ q (`valuation`, k ≤ deg N(g)), u = q, and p ∣ q·e_c gives p ∣ e_c (Euclid).
-- No assumption on p beyond p ≠ 0. Reference: R is free over F[x] with basis 1, y, …, y^{m−1}, so
-- R/πʲR = (F[x]/pʲ)^m; S. Lang, Algebra, GTM 211, Ch. III, §4 (free modules).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.SuperellipticPlaceData {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
open import Curves.SuperellipticDomain isField inverse nontrivial m′ d d>0 f₀ f₀-below using (ι; ι-hom; act-ι)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; 0#; 1#; Poly)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Nat.Base as ℕ using (zero; _≤_)
import Data.Nat.Properties as NP
open import Data.Fin.Properties using (_≟_; all?)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as Eq
open import Data.List.Base using ([])
open import Data.Sum.Base using (inj₁; inj₂; [_,_]′)
open import Relation.Nullary using (¬_; Dec)
open import Relation.Nullary.Decidable using (map′)
import Algebra.Polynomial.Degree isField _≟_ as PD
import LinearAlgebra.FieldIntegral isField inverse as FI
import Curves.PolynomialDivision isField _≟_ inverse as PDiv
import Algebra.Polynomial.MonogenicField isField _≟_ inverse as MF
import Curves.OddPlace {N} isField inverse nontrivial as OP
import Curves.CompositeRank {N} isField inverse nontrivial as CR
import Curves.PolynomialDegree Ring OP.dom as D1

private
  module PR = CommutativeRing polyRing
  module R = CommutativeRing R
  module PDD = PD.Domain FI.integral
  open IsRingHomomorphism ι-hom using (*-homo; 1#-homo)

module At (p : P) (p≠0 : ¬ p ≈ₚ []) where

  π : V
  π = ι p

  cancel : ∀ {a b} → act π a ≋ act π b → a ≋ b
  cancel e c = PDD.cancel p p≠0 (PR.trans (PR.sym (act-ι p _ c)) (PR.trans (e c) (act-ι p _ c)))

  open import Curves.IdempotentPlaceOrder R π cancel public using (π^; D; dv)

  -- Polynomial powers.
  _^ₚ_ : P → ℕ → P
  q ^ₚ zero = PR.1#
  q ^ₚ suc j = q *ₚ (q ^ₚ j)

  ^-nonzero : ∀ j → ¬ (p ^ₚ j) ≈ₚ []
  ^-nonzero zero z = nontrivial (at z 0)
  ^-nonzero (suc j) z with PDD.zero-product p (p ^ₚ j) z
  ... | inj₁ zp = p≠0 zp
  ... | inj₂ zq = ^-nonzero j zq

  π^-ι : ∀ j → π^ j ≋ ι (p ^ₚ j)
  π^-ι zero = R.sym 1#-homo
  π^-ι (suc j) = R.trans (R.*-congˡ {π} (π^-ι j)) (R.sym (*-homo p (p ^ₚ j)))

  D⇔ : ∀ j v → (D j v → ∀ c → (p ^ₚ j) ∣ v c) × ((∀ c → (p ^ₚ j) ∣ v c) → D j v)
  D⇔ j v = to , from
    where
    to : D j v → ∀ c → (p ^ₚ j) ∣ v c
    to (dv w h) c = divides (w c) (PR.trans (h c) (PR.trans (R.*-congʳ {w} (π^-ι j) c)
                      (PR.trans (act-ι (p ^ₚ j) w c) (PR.*-comm (p ^ₚ j) (w c)))))
    from : (∀ c → (p ^ₚ j) ∣ v c) → D j v
    from h = dv (λ c → _∣_.quotient (h c)) λ c → PR.trans (_∣_.equation (h c))
      (PR.trans (PR.*-comm _ (p ^ₚ j)) (PR.sym (PR.trans (R.*-congʳ {λ c → _∣_.quotient (h c)} (π^-ι j) c)
        (act-ι (p ^ₚ j) _ c))))

  dec-D : ∀ j v → Dec (D j v)
  dec-D j v = let (to , from) = D⇔ j v in
    map′ from to (all? λ c → PDiv.dec∣ (p ^ₚ j) (v c) (^-nonzero j))

  dec0 : ∀ a → Dec (a ≋ 0v)
  dec0 a = all? λ c → a c PD.≈? []

  ------------------------------------------------------------------
  -- The `bound` hypothesis, for p irreducible and e ∉ πR.

  private
    ∣-respˡ : ∀ {a b x} → a ≈ₚ b → a ∣ x → b ∣ x
    ∣-respˡ e (divides q h) = divides q (PR.trans h (PR.*-congˡ {q} e))

  module Bound {e′} (I : MF.Irreducible p e′)
               {d′} (df : D1.Degree f d′) (prim : CR.Primitive (suc m′) f) where

    open import Curves.SuperellipticDomain isField inverse nontrivial m′ d d>0 f₀ f₀-below using (norm-conj; N-nonzero) renaming (Norm to Nm)
    open import Curves.IdempotentPlaceOrder R π cancel using (search)

    private
      dp = suc e′
      Dp : PD.Degree p dp
      Dp = MF.Irreducible.f-degree I
      dp≥1 : 1 ≤ dp
      dp≥1 = ℕ.s≤s ℕ.z≤n

    pow-degree : ∀ j → PD.Degree (p ^ₚ j) (j ℕ.* dp)
    pow-degree zero = PD.degree-at nontrivial λ { (suc n) _ → Eq.refl }
    pow-degree (suc j) = PDD.degree-* Dp (pow-degree j)

    -- pʲ ∣ a ≠ 0 forces j ≤ deg a.
    pow-bound : ∀ j {a da} → PD.Degree a da → (p ^ₚ j) ∣ a → j ≤ da
    pow-bound j {a} Da (divides k h) with PD.view k
    ... | PD.zero-poly zk = ⊥-elim (PD.degree-nonzero Da (PR.trans h (PR.trans (PR.*-congʳ {p ^ₚ j} zk) (PR.zeroˡ (p ^ₚ j)))))
    ... | PD.degree dk Dk _ = Eq.subst (j ≤_) (PD.degree-unique (PDD.degree-* Dk (pow-degree j)) (PD.degree-cong h Da))
           (NP.≤-trans (NP.≤-trans (NP.≤-reflexive (Eq.sym (NP.*-identityʳ j))) (NP.*-monoʳ-≤ j dp≥1)) (NP.m≤n+m (j ℕ.* dp) dk))

    -- n ≠ 0 is pᵏ·q with p ∤ q.
    valuation : ∀ n → ¬ n ≈ₚ [] → Σ ℕ λ k → Σ P λ q → (n ≈ₚ (p ^ₚ k) *ₚ q) × ¬ p ∣ q
    valuation n nz with PD.view n
    ... | PD.zero-poly z = ⊥-elim (nz z)
    ... | PD.degree dn Dn _ with search (λ j → (p ^ₚ j) ∣ n) (λ j → PDiv.dec∣ (p ^ₚ j) n (^-nonzero j))
           (divides n (PR.sym (PR.*-identityʳ n))) dn (λ h → NP.<-irrefl Eq.refl (pow-bound (suc dn) Dn h))
    ...   | k , _ , divides q h , nk = k , q , PR.trans h (PR.*-comm q (p ^ₚ k)) , λ { (divides s hs) →
            nk (divides s (PR.trans h (PR.trans (PR.*-congʳ hs)
              (PR.trans (PR.*-assoc s p (p ^ₚ k)) PR.refl)))) }

    private
      norm-eq : ∀ g g* n k q → act g g* ≋ ι n → n ≈ₚ (p ^ₚ k) *ₚ q → act g g* ≋ act (π^ k) (ι q)
      norm-eq g g* n k q hg hn = R.trans hg (R.trans (λ c → PR.*-congʳ hn)
        (R.trans (*-homo (p ^ₚ k) q) (R.*-congʳ {ι q} (R.sym (π^-ι k)))))

      -- p·r ∣ q·x with r = 1 and p ∤ q gives p ∣ x (Euclid's lemma).
      euclid₁ : ∀ q x → ¬ p ∣ q → (p ^ₚ 1) ∣ q *ₚ x → p ∣ x
      euclid₁ q x p∤q h = [ (λ pq → ⊥-elim (p∤q pq)) , (λ px → px) ]′
        (MF.euclid-lemma q x I (∣-respˡ (PR.*-identityʳ p) h))

      scalar-D : ∀ e q → D 1 (act e (ι q)) → D 1 (q • e)
      scalar-D e q (dv w h) = dv w (R.trans (R.sym (R.trans (R.*-comm e (ι q)) (act-ι q e))) h)

      -- e·q ∈ πR with p ∤ q gives e ∈ πR, coordinatewise.
      unit-part : ∀ e q → ¬ D 1 e → ¬ p ∣ q → ¬ D 1 (act e (ι q))
      unit-part e q e∉ p∤q d = e∉ (proj₂ (D⇔ 1 e) λ c → ∣-respˡ (PR.sym (PR.*-identityʳ p))
        (euclid₁ q (e c) p∤q (proj₁ (D⇔ 1 (q • e)) (scalar-D e q d) c)))

      bound′ : (e : V) → ¬ D 1 e → ∀ g n → Σ V (λ g* → act g g* ≋ ι n) →
               (Σ ℕ λ k → Σ P λ q → (n ≈ₚ (p ^ₚ k) *ₚ q) × ¬ p ∣ q) →
               Σ ℕ λ c → Σ V λ g* → Σ V λ u → (act g g* ≋ act (π^ c) u) × ¬ D 1 (act e u)
      bound′ e e∉ g n (g* , hg) (k , q , hn , p∤q) = k , g* , ι q , norm-eq g g* n k q hg hn , unit-part e q e∉ p∤q

    bound : (e : V) → ¬ D 1 e → ∀ g → ¬ g ≋ 0v →
            Σ ℕ λ c → Σ V λ g* → Σ V λ u → (act g g* ≋ act (π^ c) u) × ¬ D 1 (act e u)
    bound e e∉ g g≠0 = bound′ e e∉ g (Nm df prim g) (norm-conj df prim g) (valuation (Nm df prim g) (N-nonzero df prim g g≠0))
