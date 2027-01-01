{-# OPTIONS --safe --without-K #-}
-- The trace-dual basis of the local basis bⱼ = y^j/x^⌈jd/m⌉ at infinity, for y^m = f(x), m ≥ 2, gcd(m, d) = 1.
--
-- Assumption `tame`: m·1 ≠ 0 in F[x], that is char F ∤ m.  Put minv = 1/(m·1) ∈ k(x) and
--     b#ⱼ = minv · bⱼ⁻¹,
-- which is x^⌈jd/m⌉·e#ⱼ for the dual basis e#ⱼ = y^(−j)/m of 1, y, …, y^(m−1) (`Curves.SuperellipticTraceDual`).
--
-- Results, with Tr : K → k(x) of `Curves.SuperellipticFunctionFieldTrace`, for i, j < m:
--   `dual-same`    Tr (bᵢ·b#ᵢ) = 1;
--   `dual-other`   Tr (bᵢ·b#ⱼ) = 0 for i ≠ j.
-- Proof: bᵢ·bⱼ⁻¹ = x^cⱼ·yⁱ / (x^cᵢ·y^j).  Multiplying numerator and denominator by y^(m−j) (for j > 0) and using
-- y^m = f gives Tr (bᵢ·bⱼ⁻¹) = x^cⱼ·TrR (y^(i+m−j)) / (x^cᵢ·f), and TrR (y^k) = m·(y^k)₀ is m·f for k = m and 0 for
-- 0 < k < 2m, k ≠ m (`y-pow-zero`, `y-pow-m`, `y-pow-high`).
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Def. 3.6.1, Prop. 3.6.2 (dual
-- basis), Prop. 3.7.3 (Kummer extensions).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.SuperellipticTraceDualInfinity {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (n d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc (suc n)) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (zero; _+_; _∸_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (zero; suc; toℕ; fromℕ; fromℕ<; inject₁)
open import Data.Fin.Properties using (toℕ-fromℕ<)
open import Data.List.Base using ([])
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Algebra.Polynomial.Base isField using (_≈ₚ_; polyRing; X; at)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Curves.SuperellipticRing isField inverse nontrivial (suc n) d d>0 f₀ f₀-below
  using (P; V; _≋_; 0v; 1v; _•_; act; act-cong; act-comm; act-one; act-mu; act-mu^; act-linear; Linear; mu; mu^; R; f)
open import Curves.SuperellipticFunctionField isField inverse nontrivial (suc n) d d>0 cop f₀ f₀-below
  using (Frac; _/_[_]; num; den; den≉0; _*ᶠ_; inv; pow; x; y; K) renaming (ι to ιK)
open import Curves.SuperellipticDomain isField inverse nontrivial (suc n) d d>0 f₀ f₀-below
  using (ι-hom) renaming (ι to ιR)
open import Curves.SuperellipticFunctionFieldTrace isField inverse nontrivial (suc n) d d>0 cop f₀ f₀-below
  using (module Q; emb; Tr; Tr-rep; Tr-cong; Tr-scale)
open import Curves.SuperellipticTraceRing isField inverse nontrivial (suc n) d d>0 f₀ f₀-below
  using (TrR; trace-R; trace-•; toEl; toEl-at; mulYⁱ; mulYⁱ-toEl; _×_; sumTo)
open import Curves.SuperellipticInfinityBasis isField inverse nontrivial n d d>0 cop f₀ f₀-below
  using (b; b-NonZero)
open import Curves.SuperellipticDifferentInfinity n d cop using (m; ceil)
open import Polynomial.IntegerSolver polyRing using (solve; _:=_; _:+_; _:*_)
import Curves.SuperellipticTrace
open import Data.Fin.Properties using (toℕ<n)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Curves.SuperellipticFunctionField isField inverse nontrivial (suc n) d d>0 cop f₀ f₀-below
  using (pow-NonZero; x≉0)
import Curves.OddPlace {N} isField inverse nontrivial as OP
open import Algebra.Polynomial.Base isField using (Ring)
import Curves.PolynomialDegree Ring OP.dom as D1
open import Curves.SuperellipticDomain isField inverse nontrivial (suc n) d d>0 f₀ f₀-below using (f-degree)

private
  module PR = CommutativeRing polyRing
  module R = CommutativeRing R
  module KR = CommutativeRing K
  module H = IsRingHomomorphism ι-hom
  module T = Curves.SuperellipticTrace PR._*_ PR._+_ PR.0# PR.1# m f


------------------------------------------------------------------------
-- Ring facts.

private
  act-ι : ∀ c w → act (ιR c) w ≋ c • w
  act-ι c w = R.trans (act-comm (ιR c) w) (R.trans (Linear.scale (act-linear w) c 1v) (λ j → PR.*-congˡ {c} (act-one w j)))

  ι-* : ∀ p q → act (ιR p) (ιR q) ≋ ιR (p PR.* q)
  ι-* p q = R.sym (H.*-homo p q)

  mu-cong : ∀ {u v} → u ≋ v → mu u ≋ mu v
  mu-cong e zero    = PR.*-congˡ {f} (e (fromℕ (suc n)))
  mu-cong e (suc j) = e (inject₁ j)

  mu^-cong : ∀ k {u v} → u ≋ v → mu^ k u ≋ mu^ k v
  mu^-cong zero    e = e
  mu^-cong (suc k) e = mu-cong (mu^-cong k e)

  mu^-+ : ∀ a c v → mu^ (a + c) v ≡ mu^ a (mu^ c v)
  mu^-+ zero    c v = P.refl
  mu^-+ (suc a) c v = P.cong mu (mu^-+ a c v)

  -- yᵃ·yᶜ = y^(a+c).
  y-* : ∀ a c → act (mu^ a 1v) (mu^ c 1v) ≋ mu^ (a + c) 1v
  y-* a c = R.trans (act-mu^ (mu^ a 1v) c 1v) (R.trans (mu^-cong c (act-one (mu^ a 1v)))
    (R.reflexive (P.trans (P.sym (mu^-+ c a 1v)) (P.cong (λ t → mu^ t 1v) (NP.+-comm c a)))))

  TrR-cong : ∀ {u v} → u ≋ v → TrR u ≈ₚ TrR v
  TrR-cong {u} {v} e = PR.trans (trace-R u) (PR.trans (×-cong m (e zero)) (PR.sym (trace-R v)))
    where
    ×-cong : ∀ k {a c} → a ≈ₚ c → k × a ≈ₚ k × c
    ×-cong zero    _ = PR.refl
    ×-cong (suc k) q = PR.+-cong q (×-cong k q)

  TrR-ι : ∀ p w → TrR (act (ιR p) w) ≈ₚ p PR.* TrR w
  TrR-ι p w = PR.trans (TrR-cong (act-ι p w)) (trace-• p w)

  ×-zero : ∀ k → k × PR.0# ≈ₚ []
  ×-zero zero    = PR.refl
  ×-zero (suc k) = PR.trans (PR.+-identityˡ _) (×-zero k)

  ×-cong′ : ∀ k {a c} → a ≈ₚ c → k × a ≈ₚ k × c
  ×-cong′ zero    _ = PR.refl
  ×-cong′ (suc k) q = PR.+-cong q (×-cong′ k q)

  -- k × a = (k × 1)·a.
  ×-1 : ∀ k a → k × a ≈ₚ (k × PR.1#) PR.* a
  ×-1 zero    a = PR.sym (PR.zeroˡ a)
  ×-1 (suc k) a = PR.trans (PR.+-cong (PR.sym (PR.*-identityˡ a)) (×-1 k a)) (PR.sym (PR.distribʳ a PR.1# (k × PR.1#)))

------------------------------------------------------------------------
-- The constant coefficient of y^k.

private
  toEl-1v-pos : ∀ k → 0 < k → (lt : k < m) → toEl 1v k ≡ []
  toEl-1v-pos k 0<k lt = P.trans (P.cong (toEl 1v) (P.sym (toℕ-fromℕ< lt))) (P.trans (toEl-at 1v (fromℕ< lt)) (top (fromℕ< lt) (toℕ-fromℕ< lt)))
    where
    top : ∀ (j : Fin m) → toℕ j ≡ k → 1v j ≡ []
    top zero    eq = ⊥-elim (NP.<⇒≢ 0<k eq)
    top (suc _) _  = P.refl

  -- (y^k)₀ as the coefficient function at 0.
  y-at : ∀ k → mu^ k 1v zero ≡ mulYⁱ k (toEl 1v) 0
  y-at k = P.sym (P.trans (mulYⁱ-toEl k 1v zero) (toEl-at (mu^ k 1v) zero))

  mulYⁱ-+ : ∀ a c z → mulYⁱ (a + c) z ≡ mulYⁱ a (mulYⁱ c z)
  mulYⁱ-+ zero    c z = P.refl
  mulYⁱ-+ (suc a) c z = P.cong T.mulY (mulYⁱ-+ a c z)

  -- (y^k)₀ = 0 for 0 < k < m.
  y-low : ∀ k → 0 < k → k < m → mulYⁱ k (toEl 1v) 0 ≈ₚ []
  y-low k 0<k lt = PR.trans (PR.reflexive (P.trans (T.pair-pos k (toEl 1v) 0<k (NP.<⇒≤ lt))
      (P.cong (f PR.*_) (toEl-1v-pos (m ∸ k) (NP.m<n⇒0<n∸m lt) (NP.∸-monoʳ-< 0<k (NP.<⇒≤ lt))))))
    (PR.zeroʳ f)

y-pow-zero : ∀ k → 0 < k → k < m → mu^ k 1v zero ≈ₚ []
y-pow-zero k 0<k lt = PR.trans (PR.reflexive (y-at k)) (y-low k 0<k lt)

y-pow-m : mu^ m 1v zero ≈ₚ f
y-pow-m = PR.trans (PR.reflexive (P.trans (y-at m) (P.trans (T.pair-pos m (toEl 1v) (s≤s z≤n) NP.≤-refl)
  (P.trans (P.cong (λ t → f PR.* toEl 1v t) (NP.n∸n≡0 m)) (P.cong (f PR.*_) (toEl-at 1v zero)))))) (PR.*-identityʳ f)

y-pow-high : ∀ r → 0 < r → r < m → mu^ (m + r) 1v zero ≈ₚ []
y-pow-high r 0<r lt = PR.trans (PR.reflexive (P.trans (y-at (m + r)) (P.trans (P.cong (λ g → g 0) (mulYⁱ-+ m r (toEl 1v)))
    (P.trans (T.pair-pos m (mulYⁱ r (toEl 1v)) (s≤s z≤n) NP.≤-refl) (P.cong (λ t → f PR.* mulYⁱ r (toEl 1v) t) (NP.n∸n≡0 m))))))
  (PR.trans (PR.*-congˡ {f} (y-low r 0<r lt)) (PR.zeroʳ f))

-- y^m = f in R.
y-m : mu^ m 1v ≋ ιR f
y-m j = PR.reflexive (P.trans (P.sym (toEl-at (mu^ m 1v) j)) (P.trans (P.sym (mulYⁱ-toEl m 1v j))
  (P.trans (T.mulY-low m (toEl 1v) (toℕ j) (toℕ<n j) NP.≤-refl)
  (P.cong (f PR.*_) (P.trans (P.cong (toEl 1v) (NP.m+n∸n≡m (toℕ j) m)) (toEl-at 1v j))))))

------------------------------------------------------------------------
-- Powers of x and y, and the basis bⱼ as a fraction.

-- Xᶜ in F[x].
Xp : ℕ → P
Xp zero    = PR.1#
Xp (suc c) = X PR.* Xp c

private
  y-step : ∀ w → act (mu 1v) w ≋ mu w
  y-step w = R.trans (act-comm (mu 1v) w) (R.trans (act-mu w 1v) (mu-cong (act-one w)))

  pow-y : ∀ i → num (pow y i) ≋ mu^ i 1v
  pow-y zero    = R.refl
  pow-y (suc i) = R.trans (Linear.cong (act-linear (mu 1v)) (pow-y i)) (y-step (mu^ i 1v))

  pow-den : ∀ v i → den (pow (ιK v) i) ≋ 1v
  pow-den v zero    = R.refl
  pow-den v (suc i) = R.trans (Linear.cong (act-linear 1v) (pow-den v i)) (act-one 1v)

  pow-x : ∀ c → num (pow x c) ≋ ιR (Xp c)
  pow-x zero    = R.sym H.1#-homo
  pow-x (suc c) = R.trans (Linear.cong (act-linear (ιR X)) (pow-x c)) (ι-* X (Xp c))

  ιR-zero : ∀ {p} → p ≈ₚ [] → ιR p ≋ 0v
  ιR-zero {p} h j = PR.trans (PR.*-congʳ {1v j} h) (PR.zeroˡ (1v j))

  Xp-nz : ∀ c → ¬ (Xp c ≈ₚ [])
  Xp-nz c h = pow-NonZero {x} x≉0 c (R.trans (pow-x c) (ιR-zero h))

  f-nz : ¬ (f ≈ₚ [])
  f-nz = D1.degree-nonzero f-degree

  num-b : ∀ i → num (b i) ≋ mu^ i 1v
  num-b i = R.trans (act-cong {num (pow y i)} {mu^ i 1v} {den (pow x (ceil i))} {1v} (pow-y i) (pow-den _ (ceil i))) (act-one (mu^ i 1v))

  den-b : ∀ i → den (b i) ≋ ιR (Xp (ceil i))
  den-b i = R.trans (act-cong {den (pow y i)} {1v} {num (pow x (ceil i))} {ιR (Xp (ceil i))} (pow-den _ i) (pow-x (ceil i))) (R.*-identityˡ (ιR (Xp (ceil i))))

  -- (a·p)·q = p·(a·q).
  swap : ∀ a p q → act (act a p) q ≋ act p (act a q)
  swap a p q = R.trans (R.*-congʳ (R.*-comm a p)) (R.*-assoc p a q)

  -- Tr z = Tr of its eta expansion, through Tr-cong (so that Tr is not unfolded).
  eta : ∀ z → Tr z Q.≈ᶠ Tr (num z / den z [ den≉0 z ])
  eta z = Tr-cong {z} {num z / den z [ den≉0 z ]} (KR.refl {z})

  -- The quotient bᵢ/bⱼ.
  Bq : ℕ → ℕ → Frac
  Bq i j = b i *ᶠ inv (b j) (b-NonZero j)

  tr-0 : ∀ i → Tr (Bq i 0) Q.≈ᶠ ((Xp (ceil 0) PR.* TrR (mu^ i 1v)) Q./ Xp (ceil i) [ Xp-nz (ceil i) ])
  tr-0 i = Q.K.trans (eta (Bq i 0)) (Q.K.trans
    (Tr-rep (num (Bq i 0)) (den (Bq i 0)) (den≉0 (Bq i 0)) 1v (Xp (ceil i)) (Xp-nz (ceil i))
      (R.trans (act-one (act (den (b i)) (num (b 0)))) (R.trans (act-cong {den (b i)} {ιR (Xp (ceil i))} {num (b 0)} {1v} (den-b i) (num-b 0))
        (act-one (ιR (Xp (ceil i)))))))
    (Q.frac-eq (PR.*-congʳ (PR.trans (TrR-cong {act (act (num (b i)) (den (b 0))) 1v} {act (ιR (Xp (ceil 0))) (mu^ i 1v)}
      (R.trans (act-one (act (num (b i)) (den (b 0)))) (R.trans (act-cong {num (b i)} {mu^ i 1v} {den (b 0)} {ιR (Xp (ceil 0))} (num-b i) (den-b 0))
      (act-comm (mu^ i 1v) (ιR (Xp (ceil 0))))))) (TrR-ι (Xp (ceil 0)) (mu^ i 1v))))))

  tr-pos : ∀ i j → j Data.Nat.Base.≤ m →
    Tr (Bq i j) Q.≈ᶠ ((Xp (ceil j) PR.* TrR (mu^ (i + (m ∸ j)) 1v)) Q./ (Xp (ceil i) PR.* f) [ D1.integralₚ (Xp-nz (ceil i)) f-nz ])
  tr-pos i j j≤m = Q.K.trans (eta (Bq i j)) (Q.K.trans
    (Tr-rep (num (Bq i j)) (den (Bq i j)) (den≉0 (Bq i j)) (mu^ (m ∸ j) 1v) (Xp (ceil i) PR.* f) (D1.integralₚ (Xp-nz (ceil i)) f-nz)
      (R.trans (R.*-congʳ {mu^ (m ∸ j) 1v} (act-cong {den (b i)} {ιR (Xp (ceil i))} {num (b j)} {mu^ j 1v} (den-b i) (num-b j))) (R.trans (R.*-assoc (ιR (Xp (ceil i))) (mu^ j 1v) (mu^ (m ∸ j) 1v))
      (R.trans (R.*-congˡ {ιR (Xp (ceil i))} (R.trans (y-* j (m ∸ j)) (R.trans (R.reflexive (P.cong (λ t → mu^ t 1v) (NP.m+[n∸m]≡n j≤m))) y-m)))
      (ι-* (Xp (ceil i)) f)))))
    (Q.frac-eq (PR.*-congʳ (PR.trans (TrR-cong {act (act (num (b i)) (den (b j))) (mu^ (m ∸ j) 1v)} {act (ιR (Xp (ceil j))) (mu^ (i + (m ∸ j)) 1v)}
      (R.trans (R.*-congʳ {mu^ (m ∸ j) 1v} (act-cong {num (b i)} {mu^ i 1v} {den (b j)} {ιR (Xp (ceil j))} (num-b i) (den-b j)))
      (R.trans (swap (mu^ i 1v) (ιR (Xp (ceil j))) (mu^ (m ∸ j) 1v)) (R.*-congˡ {ιR (Xp (ceil j))} (y-* i (m ∸ j))))))
      (TrR-ι (Xp (ceil j)) (mu^ (i + (m ∸ j)) 1v))))))

  -- TrR (y^k) = 0 when (y^k)₀ = 0.
  TrR-vanish : ∀ k → mu^ k 1v zero ≈ₚ [] → TrR (mu^ k 1v) ≈ₚ []
  TrR-vanish k h = PR.trans (trace-R (mu^ k 1v)) (PR.trans (×-cong′ m h) (×-zero m))

------------------------------------------------------------------------
-- The dual basis.

module _ (tame : ¬ (m × PR.1# ≈ₚ [])) where

  minv : Q.Frac
  minv = PR.1# Q./ (m × PR.1#) [ tame ]

  b# : ℕ → Frac
  b# j = emb minv *ᶠ inv (b j) (b-NonZero j)

  -- The trace is a parameter here, so that Agda cannot unfold it.
  module ByTrace (T : Frac → Q.Frac)
    (T-cong : ∀ {z w} → z KR.≈ w → T z Q.≈ᶠ T w)
    (T-scale : ∀ s z → T (emb s *ᶠ z) Q.≈ᶠ (s Q.*ᶠ T z))
    (T-0 : ∀ i → T (Bq i 0) Q.≈ᶠ ((Xp (ceil 0) PR.* TrR (mu^ i 1v)) Q./ Xp (ceil i) [ Xp-nz (ceil i) ]))
    (T-pos : ∀ i j → j Data.Nat.Base.≤ m → T (Bq i j) Q.≈ᶠ ((Xp (ceil j) PR.* TrR (mu^ (i + (m ∸ j)) 1v)) Q./ (Xp (ceil i) PR.* f) [ D1.integralₚ (Xp-nz (ceil i)) f-nz ]))
    where

    private
      M = m × PR.1#

      pull : ∀ i j → T (b i *ᶠ b# j) Q.≈ᶠ (minv Q.*ᶠ T (Bq i j))
      pull i j = Q.K.trans (T-cong {b i *ᶠ b# j} {emb minv *ᶠ Bq i j}
          (KR.trans (KR.sym (KR.*-assoc (b i) (emb minv) (inv (b j) (b-NonZero j))))
            (KR.trans (KR.*-congʳ {inv (b j) (b-NonZero j)} (KR.*-comm (b i) (emb minv))) (KR.*-assoc (emb minv) (b i) (inv (b j) (b-NonZero j))))))
        (T-scale minv (Bq i j))

      -- (1·a)·1 = 1·c from a = c.
      unit-l : ∀ a c → a ≈ₚ c → (PR.1# PR.* a) PR.* PR.1# ≈ₚ PR.1# PR.* c
      unit-l a c e = PR.trans (PR.*-identityʳ _) (PR.trans (PR.*-identityˡ a) (PR.trans e (PR.sym (PR.*-identityˡ c))))

      -- A fraction p/q with p ≈ 0 is 0.
      vanish : ∀ {p q} (nq : ¬ (q ≈ₚ [])) → p ≈ₚ [] → minv Q.*ᶠ (p Q./ q [ nq ]) Q.≈ᶠ Q.0ᶠ
      vanish {p} {q} nq h = Q.K.trans (Q.K.*-congˡ {minv} (Q.zero-num {p Q./ q [ nq ]} h)) (Q.K.zeroʳ minv)

    dual-same : ∀ i → i < m → T (b i *ᶠ b# i) Q.≈ᶠ Q.1ᶠ
    dual-same zero _ = Q.K.trans (pull 0 0) (Q.K.trans (Q.K.*-congˡ {minv} (T-0 0))
      (Q.frac-eq (PR.trans (PR.*-congʳ (PR.*-congˡ {PR.1#} (PR.*-congˡ {Xp (ceil 0)} (trace-R 1v))))
        (unit-l (Xp (ceil 0) PR.* M) (M PR.* Xp (ceil 0)) (PR.*-comm (Xp (ceil 0)) M)))))
    dual-same (suc i′) i<m = Q.K.trans (pull i i) (Q.K.trans (Q.K.*-congˡ {minv} (T-pos i i (NP.<⇒≤ i<m)))
      (Q.frac-eq (PR.trans (PR.*-congʳ (PR.*-congˡ {PR.1#} (PR.*-congˡ {Xp (ceil i)} tr)))
        (unit-l (Xp (ceil i) PR.* (M PR.* f)) (M PR.* (Xp (ceil i) PR.* f))
          (solve 3 (λ p M g → p :* (M :* g) := M :* (p :* g)) PR.refl (Xp (ceil i)) M f)))))
      where
      i = suc i′
      tr : TrR (mu^ (i + (m ∸ i)) 1v) ≈ₚ M PR.* f
      tr = PR.trans (TrR-cong (R.reflexive (P.cong (λ t → mu^ t 1v) (NP.m+[n∸m]≡n (NP.<⇒≤ i<m)))))
        (PR.trans (trace-R (mu^ m 1v)) (PR.trans (×-cong′ m y-pow-m) (×-1 m f)))

    dual-other : ∀ i j → i < m → j < m → i ≢ j → T (b i *ᶠ b# j) Q.≈ᶠ Q.0ᶠ
    dual-other i zero i<m _ i≢j = Q.K.trans (pull i 0) (Q.K.trans (Q.K.*-congˡ {minv} (T-0 i))
      (vanish (Xp-nz (ceil i)) (PR.trans (PR.*-congˡ {Xp (ceil 0)} (TrR-vanish i (y-pow-zero i (NP.n≢0⇒n>0 i≢j) i<m))) (PR.zeroʳ (Xp (ceil 0))))))
    dual-other i (suc j′) i<m j<m i≢j = Q.K.trans (pull i j) (Q.K.trans (Q.K.*-congˡ {minv} (T-pos i j (NP.<⇒≤ j<m)))
      (vanish (D1.integralₚ (Xp-nz (ceil i)) f-nz) (PR.trans (PR.*-congˡ {Xp (ceil j)} (TrR-vanish k (w0 (NP.<-cmp i j)))) (PR.zeroʳ (Xp (ceil j))))))
      where
      j = suc j′
      k = i + (m ∸ j)
      0<m∸j : 0 < m ∸ j
      0<m∸j = NP.m<n⇒0<n∸m j<m
      w0 : _ → mu^ k 1v zero ≈ₚ []
      w0 (tri< i<j _ _) = y-pow-zero k (NP.<-≤-trans 0<m∸j (NP.m≤n+m (m ∸ j) i))
        (P.subst (k <_) (NP.m+[n∸m]≡n (NP.<⇒≤ j<m)) (NP.+-monoˡ-< (m ∸ j) i<j))
      w0 (tri≈ _ i≡j _) = ⊥-elim (i≢j i≡j)
      w0 (tri> _ _ j<i) = PR.trans (PR.reflexive (P.cong (λ t → mu^ t 1v zero) eq))
          (y-pow-high r (NP.m<n⇒0<n∸m j<i) (NP.≤-<-trans (NP.m∸n≤m i j) i<m))
        where
        r = i ∸ j
        eq : k ≡ m + r
        eq = P.trans (P.cong (_+ (m ∸ j)) (P.sym (NP.m+[n∸m]≡n (NP.<⇒≤ j<i))))
          (P.trans (NP.+-assoc j r (m ∸ j)) (P.trans (P.cong (j +_) (NP.+-comm r (m ∸ j)))
          (P.trans (P.sym (NP.+-assoc j (m ∸ j) r)) (P.cong (_+ r) (NP.m+[n∸m]≡n (NP.<⇒≤ j<m))))))

  private module G = ByTrace Tr (λ {z} {w} e → Tr-cong {z} {w} e) Tr-scale tr-0 tr-pos

  dual-same : ∀ i → i < m → Tr (b i *ᶠ b# i) Q.≈ᶠ Q.1ᶠ
  dual-same = G.dual-same

  dual-other : ∀ i j → i < m → j < m → i ≢ j → Tr (b i *ᶠ b# j) Q.≈ᶠ Q.0ᶠ
  dual-other = G.dual-other
