{-# OPTIONS --safe --without-K #-}
-- The order of vanishing at a ramified affine place of y^m = f(x).
--
-- Setting. R = F[x][y]/(y^m − f) as F[x]^m (`Curves.SuperellipticRing`). p ∈ F[x] is prime (Euclid property) and
-- divides f exactly once: f = u·p with p ∤ u (true for every prime factor of a squarefree f). Over p there is one place P
-- of R, totally ramified: y is a uniformizer and ord_P p = m. With v_p the p-adic valuation of F[x],
--     ord_P (Σ_{j<m} v_j y^j) = min_j (m·v_p(v_j) + j)    over the j with v_j ≠ 0.
-- The weights m·e + j of distinct j < m are distinct, so no cancellation happens among the terms.
--
-- `Ord n v` says ord_P v = n: every non-zero coordinate has weight ≥ n and one has weight n.
-- Results.
--   `Ord-unique`, `Ord-cong`;
--   `Ord-mu`     ord_P (y·v) = ord_P v + 1  (each weight rises by one; the wrap-around term is multiplied by f, v_p f = 1);
--   `Ord-scale`  ord_P (c·v) = m·v_p c + ord_P v for c ∈ F[x];
--   `Ord-+`      ord_P s < ord_P t  ⇒  ord_P (s + t) = ord_P s;
--   `Ord-exists` every v ≠ 0 has an order;
--   `Ord-act`    ord_P (a·v) = ord_P a + ord_P v.
--   `Ord-y`      ord_P y = 1.
-- So ord_P is a discrete valuation on R with values in ℕ, and y is a uniformizer.
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Proposition 3.7.3(b)
-- (Kummer extensions: places with gcd(m, v_P(f)) = 1 are totally ramified).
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

module Curves.RamifiedPlaceOrder {N : ℕ}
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
  using (P; V; _≋_; _⊞_; _•_; 0v; 1v; Σv; mu; mu^; act; f; expand)
open import Curves.PlaceValuation polyRing Dom p p≉0 using (Div; B; Ex; B-≤; B-+)
open import Curves.PlaceValuationStrict polyRing Dom p p≉0 using (Ex→B; Ex-*′; Ex-nonzero; Ex-unique; Ex-+; B-Ex)
open DecDomain Dom using (dec)
open import Data.Nat.Base using (zero; _+_; _*_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (_%_; [m+kn]%n≡m%n; m<n⇒m%n≡m)
open import Data.Fin.Base using (zero; suc; toℕ; fromℕ; inject₁)
open import Data.Fin.Properties using (toℕ<n; toℕ-fromℕ; toℕ-inject₁; toℕ-injective; all?)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
import Relation.Binary.PropositionalEquality as Eq
open Eq using (refl)

private
  m : ℕ
  m = suc m′

module At (euclid : ∀ x y → Div (PR._*_ x y) → Div x ⊎ Div y)
         (u : P) (f≈ : f PR.≈ PR._*_ u p) (u-prime : ¬ Div u)
         (val : ∀ x → ¬ x PR.≈ PR.0# → Σ ℕ λ e → Ex e x) where

  ------------------------------------------------------------------
  -- Orders.

  Low : ℕ → V → Fin m → Set
  Low n v j = v j PR.≈ PR.0# ⊎ Σ ℕ λ e → Ex e (v j) × n ≤ e * m + toℕ j

  Hit : ℕ → V → Fin m → Set
  Hit n v j = Σ ℕ λ e → Ex e (v j) × n ≡ e * m + toℕ j

  Ord : ℕ → V → Set
  Ord n v = (∀ j → Low n v j) × Σ (Fin m) (Hit n v)

  private
    Ex-cong : ∀ e {x y} → x PR.≈ y → Ex e x → Ex e y
    Ex-cong e x≈y (a , ex , na) = a , PR.trans (PR.sym x≈y) ex , na

    Ex-f : Ex 1 f
    Ex-f = u , PR.trans f≈ (PR.*-congˡ {u} (PR.sym (PR.*-identityʳ p))) , u-prime

  Ord-unique : ∀ {a b v} → Ord a v → Ord b v → a ≡ b
  Ord-unique {a} {b} (la , ja , ea , xa , qa) (lb , jb , eb , xb , qb) =
    NP.≤-antisym (bound la jb eb xb qb) (bound lb ja ea xa qa)
    where
    bound : ∀ {s t v} → (∀ j → Low s v j) → ∀ j e → Ex e (v j) → t ≡ e * m + toℕ j → s ≤ t
    bound l j e x q with l j
    ... | inj₁ z = ⊥-elim (Ex-nonzero euclid e x z)
    ... | inj₂ (e′ , x′ , le) rewrite Ex-unique euclid e′ e x′ x = Eq.subst (_ ≤_) (Eq.sym q) le

  Ord-cong : ∀ {n v w} → v ≋ w → Ord n v → Ord n w
  Ord-cong {n} {v} {w} v≋w (l , j , e , x , q) = low , j , e , Ex-cong e (v≋w j) x , q
    where
    low : ∀ i → Low n w i
    low i with l i
    ... | inj₁ z = inj₁ (PR.trans (PR.sym (v≋w i)) z)
    ... | inj₂ (e′ , x′ , le) = inj₂ (e′ , Ex-cong e′ (v≋w i) x′ , le)

  ------------------------------------------------------------------
  -- Multiplication by y.

  private
    last-or-inject : ∀ {k} (j : Fin (suc k)) → toℕ j ≡ k ⊎ Σ (Fin k) λ i → j ≡ inject₁ i
    last-or-inject {zero} zero = inj₁ refl
    last-or-inject {suc k} zero = inj₂ (zero , refl)
    last-or-inject {suc k} (suc j) with last-or-inject j
    ... | inj₁ q = inj₁ (Eq.cong suc q)
    ... | inj₂ (i , q) = inj₂ (suc i , Eq.cong suc q)

    wrap : ∀ e → e * m + m′ + 1 ≡ suc e * m + 0
    wrap e = Eq.trans (NP.+-assoc (e * m) m′ 1) (Eq.trans (Eq.cong (e * m +_) (NP.+-comm m′ 1))
             (Eq.trans (NP.+-comm (e * m) m) (Eq.sym (NP.+-identityʳ (m + e * m)))))

    shift : ∀ e (i : Fin m′) → e * m + toℕ (inject₁ i) + 1 ≡ e * m + toℕ (suc {m′} i)
    shift e i = Eq.trans (NP.+-assoc (e * m) _ 1) (Eq.cong (e * m +_) (Eq.trans (NP.+-comm (toℕ (inject₁ i)) 1)
                (Eq.cong suc (toℕ-inject₁ i))))

  Ord-mu : ∀ {n v} → Ord n v → Ord (suc n) (mu v)
  Ord-mu {n} {v} (l , j , e , x , q) = low , hit (last-or-inject j)
    where
    low : ∀ i → Low (suc n) (mu v) i
    low zero with l (fromℕ m′)
    ... | inj₁ z = inj₁ (PR.trans (PR.*-congˡ {f} z) (PR.zeroʳ f))
    ... | inj₂ (e′ , x′ , le) = inj₂ (suc e′ , Ex-*′ euclid 1 e′ Ex-f x′ ,
          Eq.subst (suc n ≤_) (Eq.trans (NP.+-comm 1 (e′ * m + toℕ (fromℕ m′)))
            (Eq.trans (Eq.cong (λ t → e′ * m + t + 1) (toℕ-fromℕ m′)) (wrap e′))) (s≤s le))
    low (suc i) with l (inject₁ i)
    ... | inj₁ z = inj₁ z
    ... | inj₂ (e′ , x′ , le) = inj₂ (e′ , x′ ,
          Eq.subst (suc n ≤_) (Eq.trans (NP.+-comm 1 (e′ * m + toℕ (inject₁ i))) (shift e′ i)) (s≤s le))
    hit : toℕ j ≡ m′ ⊎ Σ (Fin m′) (λ i → j ≡ inject₁ i) → Σ (Fin m) (Hit (suc n) (mu v))
    hit (inj₁ t) = zero , suc e , Ex-*′ euclid 1 e Ex-f (Eq.subst (λ k → Ex e (v k)) (toℕ-injective (Eq.trans t (Eq.sym (toℕ-fromℕ m′)))) x) ,
      Eq.trans (Eq.cong suc q) (Eq.trans (NP.+-comm 1 _) (Eq.trans (Eq.cong (λ k → e * m + k + 1) t) (wrap e)))
    hit (inj₂ (i , refl)) = suc i , e , x , Eq.trans (Eq.cong suc q) (Eq.trans (NP.+-comm 1 _) (shift e i))

  Ord-mu^ : ∀ k {n v} → Ord n v → Ord (k + n) (mu^ k v)
  Ord-mu^ zero o = o
  Ord-mu^ (suc k) o = Ord-mu (Ord-mu^ k o)

  ------------------------------------------------------------------
  -- Scalars from F[x].

  private
    scale-weight : ∀ e n t → n ≤ t → e * m + n ≤ e * m + t
    scale-weight e n t = NP.+-monoʳ-≤ (e * m)

    regroup : ∀ e e′ j → e * m + (e′ * m + j) ≡ (e + e′) * m + j
    regroup e e′ j = Eq.trans (Eq.sym (NP.+-assoc (e * m) (e′ * m) j)) (Eq.cong (_+ j) (Eq.sym (NP.*-distribʳ-+ m e e′)))

  Ord-scale : ∀ {e c n v} → Ex e c → Ord n v → Ord (e * m + n) (c • v)
  Ord-scale {e} {c} {n} {v} xc (l , j , e′ , x , q) = low , j , e + e′ , Ex-*′ euclid e e′ xc x ,
    Eq.trans (Eq.cong (e * m +_) q) (regroup e e′ (toℕ j))
    where
    low : ∀ i → Low (e * m + n) (c • v) i
    low i with l i
    ... | inj₁ z = inj₁ (PR.trans (PR.*-congˡ {c} z) (PR.zeroʳ c))
    ... | inj₂ (e″ , x″ , le) = inj₂ (e + e″ , Ex-*′ euclid e e″ xc x″ ,
          Eq.subst (e * m + n ≤_) (regroup e e″ (toℕ i)) (scale-weight e n (e″ * m + toℕ i) le))

  ------------------------------------------------------------------
  -- Strict triangle law.

  Ord-+ : ∀ {a b s t} → Ord a s → Ord b t → a < b → Ord a (s ⊞ t)
  Ord-+ {a} {b} {s} {t} (ls , j , e , x , q) (lt , _) a<b = low , j , hit (lt j)
    where
    low : ∀ i → Low a (s ⊞ t) i
    low i with ls i | lt i
    ... | inj₁ zs | inj₁ zt = inj₁ (PR.trans (PR.+-cong zs zt) (PR.+-identityˡ PR.0#))
    ... | inj₁ zs | inj₂ (e₂ , x₂ , le₂) =
          inj₂ (e₂ , Ex-cong e₂ (PR.trans (PR.sym (PR.+-identityˡ (t i))) (PR.+-congʳ (PR.sym zs))) x₂ ,
                NP.≤-trans (NP.<⇒≤ a<b) le₂)
    ... | inj₂ (e₁ , x₁ , le₁) | inj₁ zt =
          inj₂ (e₁ , Ex-cong e₁ (PR.trans (PR.sym (PR.+-identityʳ (s i))) (PR.+-congˡ (PR.sym zt))) x₁ , le₁)
    ... | inj₂ (e₁ , x₁ , le₁) | inj₂ (e₂ , x₂ , le₂) with dec (PR._+_ (s i) (t i))
    ...   | yes z = inj₁ z
    ...   | no nz with val _ nz
    ...     | (w , xw) with NP.≤-total e₁ e₂
    ...       | inj₁ e₁≤e₂ = inj₂ (w , xw , NP.≤-trans le₁
                 (NP.+-monoˡ-≤ (toℕ i) (NP.*-monoˡ-≤ m (B-Ex euclid e₁ w (B-+ euclid {e₁} (Ex→B e₁ x₁) (B-≤ euclid {e₁} {e₂} e₁≤e₂ (Ex→B e₂ x₂))) xw))))
    ...       | inj₂ e₂≤e₁ = inj₂ (w , xw , NP.≤-trans (NP.≤-trans (NP.<⇒≤ a<b) le₂)
                 (NP.+-monoˡ-≤ (toℕ i) (NP.*-monoˡ-≤ m (B-Ex euclid e₂ w (B-+ euclid {e₂} (B-≤ euclid {e₂} {e₁} e₂≤e₁ (Ex→B e₁ x₁)) (Ex→B e₂ x₂)) xw))))
    hit : Low b t j → Hit a (s ⊞ t) j
    hit (inj₁ zt) = e , Ex-cong e (PR.trans (PR.sym (PR.+-identityʳ (s j))) (PR.+-congˡ (PR.sym zt))) x , q
    hit (inj₂ (e′ , x′ , le)) = e , Ex-+ euclid e e′ x x′ e<e′ , q
      where
      e<e′ : e < e′
      e<e′ = NP.*-cancelʳ-< m e e′ (NP.+-cancelʳ-< (toℕ j) (e * m) (e′ * m)
               (Eq.subst (_< e′ * m + toℕ j) q (NP.<-≤-trans a<b le)))

  Ord-nonzero : ∀ {n v} → Ord n v → ¬ v ≋ 0v
  Ord-nonzero (_ , j , e , x , _) z = Ex-nonzero euclid e x (z j)

  ------------------------------------------------------------------
  -- A sum of terms with pairwise distinct orders has the least of these orders.

  Least : ∀ {k} → (Fin k → V) → (Fin k → ℕ) → Set
  Least {k} g w = (∀ j → g j ≋ 0v) ⊎
    Σ ℕ λ n → Ord n (Σv g) × (∀ j → Ord (w j) (g j) → n ≤ w j) × Σ (Fin k) λ j → Ord (w j) (g j) × n ≡ w j

  least : ∀ {k} (g : Fin k → V) (w : Fin k → ℕ) → (∀ j → g j ≋ 0v ⊎ Ord (w j) (g j)) →
          (∀ i j → w i ≡ w j → i ≡ j) → Least g w
  least {zero} g w h inj = inj₁ (λ ())
  least {suc k} g w h inj = step (h zero) (least (λ j → g (suc j)) (λ j → w (suc j)) (λ j → h (suc j))
                                             (λ i j q → Data.Fin.Properties.suc-injective (inj (suc i) (suc j) q)))
    where
    open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
    import Data.Fin.Properties
    T : V
    T = Σv (λ j → g (suc j))
    step : g zero ≋ 0v ⊎ Ord (w zero) (g zero) → Least (λ j → g (suc j)) (λ j → w (suc j)) → Least g w
    step (inj₁ z) (inj₁ zs) = inj₁ λ { zero → z ; (suc j) → zs j }
    step (inj₁ z) (inj₂ (n , o , mn , j , oj , q)) =
      inj₂ (n , Ord-cong (λ c → PR.trans (PR.sym (PR.+-identityˡ (T c))) (PR.+-congʳ (PR.sym (z c)))) o ,
            (λ { zero o₀ → ⊥-elim (Ord-nonzero o₀ z) ; (suc i) oi → mn i oi }) , suc j , oj , q)
    step (inj₂ o₀) (inj₁ zs) =
      inj₂ (w zero , Ord-cong (λ c → PR.trans (PR.sym (PR.+-identityʳ (g zero c))) (PR.+-congˡ (PR.sym (zs₀ c)))) o₀ ,
            (λ { zero _ → NP.≤-refl ; (suc i) oi → ⊥-elim (Ord-nonzero oi (zs i)) }) , zero , o₀ , refl)
      where
      zs₀ : T ≋ 0v
      zs₀ c = sum-zero (λ j → g (suc j)) zs c
        where
        sum-zero : ∀ {k} (g : Fin k → V) → (∀ j → g j ≋ 0v) → Σv g ≋ 0v
        sum-zero {zero} g zs c = PR.refl
        sum-zero {suc k} g zs c = PR.trans (PR.+-cong (zs zero c) (sum-zero (λ j → g (suc j)) (λ j → zs (suc j)) c))
                                           (PR.+-identityˡ PR.0#)
    step (inj₂ o₀) (inj₂ (n , o , mn , j , oj , q)) with NP.<-cmp (w zero) n
    ... | tri< lt _ _ = inj₂ (w zero , Ord-+ o₀ o lt ,
            (λ { zero _ → NP.≤-refl ; (suc i) oi → NP.≤-trans (NP.<⇒≤ lt) (mn i oi) }) , zero , o₀ , refl)
    ... | tri≈ _ eq _ = ⊥-elim (Data.Fin.Properties.0≢1+n (inj zero (suc j) (Eq.trans eq q)))
    ... | tri> _ _ gt = inj₂ (n , Ord-cong (λ c → PR.+-comm (T c) (g zero c)) (Ord-+ o o₀ gt) ,
            (λ { zero _ → NP.<⇒≤ gt ; (suc i) oi → mn i oi }) , suc j , oj , q)

  ------------------------------------------------------------------
  -- Terms c·μ^j(v) of a product.

  Choice : P → Set
  Choice x = x PR.≈ PR.0# ⊎ Σ ℕ λ e → Ex e x

  choice : ∀ x → Choice x
  choice x with dec x
  ... | yes z = inj₁ z
  ... | no nz = inj₂ (val x nz)

  wt : ∀ {x} → Choice x → ℕ
  wt (inj₁ _) = 0
  wt (inj₂ (e , _)) = e

  wt-Ex : ∀ e {x} → Ex e x → (c : Choice x) → wt c ≡ e
  wt-Ex e x (inj₁ z) = ⊥-elim (Ex-nonzero euclid e x z)
  wt-Ex e x (inj₂ (e′ , x′)) = Ex-unique euclid e′ e x′ x

  term : ∀ {x n M} → Ord n M → (c : Choice x) → x • M ≋ 0v ⊎ Ord (wt c * m + n) (x • M)
  term {x} {M = M} o (inj₁ z) = inj₁ (λ c → PR.trans (PR.*-congʳ z) (PR.zeroˡ (M c)))
  term o (inj₂ (e , xe)) = inj₂ (Ord-scale {e} xe o)

  private
    residue : ∀ e e′ (i j : Fin m) n → e * m + (toℕ i + n) ≡ e′ * m + (toℕ j + n) → i ≡ j
    residue e e′ i j n q = toℕ-injective (Eq.trans (Eq.sym (m<n⇒m%n≡m (toℕ<n i)))
      (Eq.trans (Eq.sym ([m+kn]%n≡m%n (toℕ i) e m)) (Eq.trans (Eq.cong (_% m) core)
      (Eq.trans ([m+kn]%n≡m%n (toℕ j) e′ m) (m<n⇒m%n≡m (toℕ<n j))))))
      where
      re : ∀ a t → a * m + (t + n) ≡ (t + a * m) + n
      re a t = Eq.trans (Eq.sym (NP.+-assoc (a * m) t n)) (Eq.cong (_+ n) (NP.+-comm (a * m) t))
      core : toℕ i + e * m ≡ toℕ j + e′ * m
      core = NP.+-cancelʳ-≡ n _ _ (Eq.trans (Eq.sym (re e (toℕ i))) (Eq.trans q (re e′ (toℕ j))))

  -- The order of the sum Σ_j c_j·μ^j(M) for any family c.
  family : ∀ (c : Fin m → P) {n M} → Ord n M →
    Least (λ j → c j • mu^ (toℕ j) M) (λ j → wt (choice (c j)) * m + (toℕ j + n))
  family c {n} {M} o = least (λ j → c j • mu^ (toℕ j) M) (λ j → wt (choice (c j)) * m + (toℕ j + n))
    (λ j → term (Ord-mu^ (toℕ j) o) (choice (c j)))
    (λ i j q → residue (wt (choice (c i))) (wt (choice (c j))) i j n q)

  ------------------------------------------------------------------
  -- Every non-zero element has an order, and orders add under products.

  private
    one-prime : ¬ Div PR.1#
    one-prime (z , h) = u-prime (PR._*_ u z , PR.trans (PR.sym (PR.*-identityʳ u))
      (PR.trans (PR.*-congˡ {u} h) (PR.sym (PR.*-assoc u z p))))

  Ord-one : Ord 0 1v
  Ord-one = low , zero , 0 , (PR.1# , PR.sym (PR.*-identityʳ PR.1#) , one-prime) , refl
    where
    low : ∀ j → Low 0 1v j
    low zero = inj₂ (0 , (PR.1# , PR.sym (PR.*-identityʳ PR.1#) , one-prime) , z≤n)
    low (suc j) = inj₁ PR.refl

  Ord-exists : ∀ v → ¬ v ≋ 0v → Σ ℕ λ n → Ord n v
  Ord-exists v nz with family v Ord-one
  ... | inj₁ zs = ⊥-elim (nz (λ c → PR.trans (expand v c) (sum-zero _ zs c)))
    where
    sum-zero : ∀ {k} (g : Fin k → V) → (∀ j → g j ≋ 0v) → Σv g ≋ 0v
    sum-zero {zero} g zs c = PR.refl
    sum-zero {suc k} g zs c = PR.trans (PR.+-cong (zs zero c) (sum-zero (λ j → g (suc j)) (λ j → zs (suc j)) c))
                                       (PR.+-identityˡ PR.0#)
  ... | inj₂ (n , o , _) = n , Ord-cong (λ c → PR.sym (expand v c)) o

  private
    nonzero-term : ∀ e {x n M} → Ex e x → Ord n M → (c : Choice x) → Ord (wt c * m + n) (x • M)
    nonzero-term e xe o (inj₁ z) = ⊥-elim (Ex-nonzero euclid e xe z)
    nonzero-term e xe o (inj₂ (e′ , x)) = Ord-scale {e′} x o

  Ord-act : ∀ {k n a v} → Ord k a → Ord n v → Ord (k + n) (act a v)
  Ord-act {k} {n} {a} {v} (la , j₀ , e₀ , x₀ , q₀) ov with family a ov
  ... | inj₁ zs = ⊥-elim (Ord-nonzero (nonzero-term e₀ x₀ (Ord-mu^ (toℕ j₀) ov) (choice (a j₀))) (zs j₀))
  ... | inj₂ (N , o , mn , j , oj , q) = Eq.subst (λ t → Ord t (act a v)) (NP.≤-antisym upper lower) o
    where
    split : ∀ e i → e * m + (toℕ i + n) ≡ (e * m + toℕ i) + n
    split e i = Eq.sym (NP.+-assoc (e * m) (toℕ i) n)
    upper : N ≤ k + n
    upper = Eq.subst (N ≤_) (Eq.trans (Eq.cong (λ t → t * m + (toℕ j₀ + n)) (wt-Ex e₀ x₀ (choice (a j₀))))
              (Eq.trans (split e₀ j₀) (Eq.cong (_+ n) (Eq.sym q₀))))
              (mn j₀ (nonzero-term e₀ x₀ (Ord-mu^ (toℕ j₀) ov) (choice (a j₀))))
    lower : k + n ≤ N
    lower with la j
    ... | inj₁ z = ⊥-elim (Ord-nonzero oj (λ c → PR.trans (PR.*-congʳ z) (PR.zeroˡ (mu^ (toℕ j) v c))))
    ... | inj₂ (e , x , le) = Eq.subst (k + n ≤_)
          (Eq.sym (Eq.trans q (Eq.trans (Eq.cong (λ t → t * m + (toℕ j + n)) (wt-Ex e x (choice (a j)))) (split e j))))
          (NP.+-monoˡ-≤ n le)

  -- y is a uniformizer.
  Ord-y : Ord 1 (mu 1v)
  Ord-y = Ord-mu Ord-one
