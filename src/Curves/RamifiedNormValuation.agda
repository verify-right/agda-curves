{-# OPTIONS --safe --without-K #-}
-- At a totally ramified place the norm has valuation equal to the order: v_p(N g) = ord_P g.
--
-- Setting. R = F[x][y]/(y^m − f), f primitive (`Curves.CompositeRank.Primitive`); p ∈ F[x] prime, f = u·p with
-- p ∤ u. Over p lies one place P, totally ramified with residue degree 1 (`Curves.RamifiedPlaceOrder`), and
-- ord_P (Σ_j g_j y^j) = min_j (m·v_p(g_j) + j).
--
-- Result (`norm-valuation`). If ord_P g = n then v_p(N(g)) = n, where N(g) = det of the norm matrix
-- (`Curves.SuperellipticDomain.Norm`). This is the ramified case of the norm formula
-- v_p(N g) = Σ_{P | p} f(P|p)·ord_P g.
-- Proof. The norm matrix has entries g_{j−k} for k ≤ j and g_{j+m−k}·f otherwise. With vᵢ = v_p(gᵢ) and
-- wᵢ = m·vᵢ + i, the weight of the minimizing coordinate is ord_P g and the weights of distinct i < m differ;
-- `Curves.ValuationDeterminant.det-Ex` gives v_p(det) = min wᵢ.
-- Reference: J. Neukirch, Algebraic Number Theory, GTM 322, Ch. I, Prop. 8.2 (norm and valuations);
-- H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Proposition 3.7.3(b).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; Σ)
open import Data.Sum.Base using (_⊎_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Curves.DecDomain using (DecDomain)

module Curves.RamifiedNormValuation {N : ℕ}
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
open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below using (P; V; f)
open import Curves.SuperellipticDomain isField inverse nontrivial m′ d d>0 f₀ f₀-below using (Norm; Norm-M)
open import Curves.PlaceValuation polyRing Dom p p≉0 using (Div; B; Ex; pp)
open import Curves.PlaceValuationStrict polyRing Dom p p≉0 using (Ex-nonzero; Ex-unique)
open import Curves.RamifiedPlaceOrder isField inverse nontrivial m′ d d>0 f₀ f₀-below Dom p p≉0 using (module At)
import Curves.CompositeRank {N} isField inverse nontrivial as CR
import Curves.OddPlace {N} isField inverse nontrivial as OP
open import Algebra.Polynomial.Base isField using (Ring)
import Curves.PolynomialDegree Ring OP.dom as D1
open import Data.Nat.Base using (zero; _+_; _*_; _≤_)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (_%_; [m+kn]%n≡m%n; m<n⇒m%n≡m)
open import Data.Fin.Base using (toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ<n; toℕ-fromℕ<; fromℕ<-toℕ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using ([])
open import Relation.Nullary using (yes; no; Dec)
import Relation.Binary.PropositionalEquality as Eq

private
  m : ℕ
  m = suc m′

module _ (euclid : ∀ x y → Div (PR._*_ x y) → Div x ⊎ Div y)
         (u : P) (f≈ : f PR.≈ PR._*_ u p) (u-prime : ¬ Div u)
         (val : ∀ x → ¬ x PR.≈ PR.0# → Σ ℕ λ e → Ex e x)
         {d′} (df : D1.Degree f d′) (prim : CR.Primitive m f) where

  open At euclid u f≈ u-prime val using (Ord; Low; Hit)
  import Curves.ValuationDeterminant polyRing Dom p p≉0 as VD

  private
    p∤1 : ¬ Div PR.1#
    p∤1 (y , e) = u-prime (PR._*_ u y , PR.trans (PR.sym (PR.*-identityʳ u)) (PR.trans (PR.*-congˡ {u} e) (PR.sym (PR.*-assoc u y p))))

    Ex-1 : Ex 0 PR.1#
    Ex-1 = PR.1# , PR.sym (PR.*-identityˡ PR.1#) , p∤1

    Ex-f : Ex 1 f
    Ex-f = u , PR.trans f≈ (PR.*-congˡ {u} (PR.sym (PR.*-identityʳ p))) , u-prime

    -- The weights m·e + i of distinct i < m differ.
    w-mod : ∀ e i → i < m → (i + e * m) % m ≡ i
    w-mod e i lt = Eq.trans ([m+kn]%n≡m%n i e m) (m<n⇒m%n≡m lt)

    module _ (g : V) (n : ℕ) (o : Ord n g) where
      -- The exponent of the coordinate j, or n for a zero coordinate.
      vL : ∀ {j} → Low n g j → ℕ
      vL (inj₁ _) = n
      vL (inj₂ (e , _)) = e

      vF : Fin m → ℕ
      vF j = vL (proj₁ o j)

      U : ℕ → P
      U i with i NP.<? m
      ... | yes q = g (fromℕ< q)
      ... | no _ = []

      v : ℕ → ℕ
      v i with i NP.<? m
      ... | yes q = vF (fromℕ< q)
      ... | no _ = 0

      U-at : ∀ j → U (toℕ j) PR.≈ g j
      U-at j with toℕ j NP.<? m
      ... | yes q = PR.reflexive (Eq.cong g (fromℕ<-toℕ j q))
      ... | no ¬q = ⊥-elim (¬q (toℕ<n j))

      v-at : ∀ j → v (toℕ j) ≡ vF j
      v-at j with toℕ j NP.<? m
      ... | yes q = Eq.cong vF (fromℕ<-toℕ j q)
      ... | no ¬q = ⊥-elim (¬q (toℕ<n j))

      -- Read i < m as toℕ j.
      at-lt : ∀ {ℓ} (Q : ℕ → Set ℓ) → (∀ j → Q (toℕ j)) → ∀ i → i < m → Q i
      at-lt Q h i lt = Eq.subst Q (toℕ-fromℕ< lt) (h (fromℕ< lt))

      w : ℕ → ℕ
      w i = m * v i + 1 * i

      B-L : ∀ {j} (l : Low n g j) → B (vL l) (g j)
      B-L (inj₁ z) = PR.0# , PR.trans z (PR.sym (PR.zeroˡ (pp n)))
      B-L (inj₂ (e , (y , ey , _) , _)) = y , ey

      Ub : ∀ i → i < m → B (v i) (U i)
      Ub = at-lt (λ i → B (v i) (U i)) λ j → Eq.subst (λ t → B t (U (toℕ j))) (Eq.sym (v-at j))
        (let (y , ey) = B-L (proj₁ o j) in y , PR.trans (U-at j) ey)

      j₀ = proj₁ (proj₂ o)
      hit = proj₂ (proj₂ o)
      e₀ = proj₁ hit
      i₀ = toℕ j₀

      vL-hit : ∀ (l : Low n g j₀) → vL l ≡ e₀
      vL-hit (inj₁ z) = ⊥-elim (Ex-nonzero euclid e₀ (proj₁ (proj₂ hit)) z)
      vL-hit (inj₂ (e , ex , _)) = Ex-unique euclid e e₀ ex (proj₁ (proj₂ hit))

      v₀ : v i₀ ≡ e₀
      v₀ = Eq.trans (v-at j₀) (vL-hit (proj₁ o j₀))

      U₀ : Ex (v i₀) (U i₀)
      U₀ = Eq.subst (λ t → Ex t (U i₀)) (Eq.sym v₀)
        (let (y , ey , ny) = proj₁ (proj₂ hit) in y , PR.trans (U-at j₀) ey , ny)

      w₀ : w i₀ ≡ n
      w₀ = Eq.trans (Eq.cong₂ _+_ (Eq.trans (Eq.cong (m *_) v₀) (NP.*-comm m e₀)) (NP.*-identityˡ i₀))
        (Eq.sym (proj₂ (proj₂ hit)))

      min-L : ∀ j (l : Low n g j) → n ≤ m * vL l + 1 * toℕ j
      min-L j (inj₁ _) = NP.≤-trans (NP.m≤m+n n (m′ * n)) (NP.m≤m+n (m * n) (1 * toℕ j))
      min-L j (inj₂ (e , _ , le)) = Eq.subst (n ≤_) (Eq.cong₂ _+_ (NP.*-comm e m) (Eq.sym (NP.*-identityˡ (toℕ j)))) le

      min : ∀ i → i < m → w i₀ ≤ w i
      min = at-lt (λ i → w i₀ ≤ w i) λ j → Eq.subst (_≤ w (toℕ j)) (Eq.sym w₀)
        (Eq.subst (λ t → n ≤ m * t + 1 * toℕ j) (Eq.sym (v-at j)) (min-L j (proj₁ o j)))

      winj : ∀ i i′ → i < m → i′ < m → w i ≡ w i′ → i ≡ i′
      winj i i′ lt lt′ e = Eq.trans (Eq.sym (w-mod (v i) i lt))
        (Eq.trans (Eq.cong (_% m) (Eq.trans (form i) (Eq.trans e (Eq.sym (form i′))))) (w-mod (v i′) i′ lt′))
        where
        form : ∀ k → k + v k * m ≡ w k
        form k = Eq.trans (NP.+-comm k (v k * m)) (Eq.cong₂ _+_ (NP.*-comm (v k) m) (Eq.sym (NP.*-identityˡ k)))

  -- v_p(N g) = ord_P g.
  norm-valuation : ∀ g {n} → Ord n g → Ex n (Norm df prim g)
  norm-valuation g {n} o = Eq.subst (λ t → Ex t (Norm df prim g)) (w₀ g n o)
    (let (y , ey , ny) = VD.det-Ex euclid p∤1 m′ 1 (v g n o) (U g n o) PR.1# f (i₀ g n o) Ex-1 Ex-f
           (Ub g n o) (U₀ g n o) (toℕ<n (j₀ g n o)) (w g n o) (λ _ → Eq.refl) (min g n o) (winj g n o)
     in y , PR.trans (Norm-M df prim g (U g n o) (U-at g n o)) ey , ny)
