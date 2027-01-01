{-# OPTIONS --safe --without-K #-}
-- Coordinates of the function field K of y^m = f(x) over k(x) in the basis 1, y, …, y^(m−1).
--
-- For z = a/b ∈ K put coord z j = (a·b*)_j / N b, with b* the conjugate and N b = b·b* the norm
-- (`Curves.SuperellipticDomain`); k(x) = `Q` of `Curves.SuperellipticFunctionFieldTrace`.
--
-- Results.
--   `coord-rep`    if b·u = n with n ∈ F[x] nonzero, then coord (a/b) j = (a·u)_j / n: any such u computes coord;
--   `coord-cong`   coord is well defined on K;
--   `coord-+`, `coord-scale`   coord is k(x)-linear (s ∈ k(x) acts on K through `emb`);
--   `coord-ι`      coord (v/1) j = v_j / 1, so coord (yʲ) is the j-th unit vector (`Curves.SuperellipticRing.expand`);
--   `coord-zero`   coord z = 0 implies z = 0.
-- So coord : K → k(x)^m is an injective k(x)-linear map sending y^j to the j-th unit vector: an isomorphism of
-- k(x)-vector spaces, and 1, y, …, y^(m−1) is a k(x)-basis of K.
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Prop. 3.7.3 ([K : k(x)] = m for
-- Kummer extensions); S. Lang, Algebra, GTM 211, Ch. V, §1 (a basis of a finite extension).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.SuperellipticFunctionFieldCoordinates {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.List.Base using ([])
open import Relation.Nullary using (¬_)
open import Algebra.Polynomial.Base isField using (_≈ₚ_; polyRing; at)
open import Function.Base using (_∘_)
open import Data.Fin.Base using (zero)
open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (V; _≋_; 0v; 1v; _•_; act; act-congˡ; act-comm; act-linear; act-one; R; Linear)
open import Curves.SuperellipticFunctionField isField inverse nontrivial m′ d d>0 cop f₀ f₀-below
  using (Frac; _/_[_]; num; den; den≉0; _≈ᶠ_; _+ᶠ_; _*ᶠ_; 0ᶠ; zero-num) renaming (ι to ιK)
open import Curves.SuperellipticDomain isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (norm; conj; conj-eq; norm-nonzero; no-zero-divisor; f-degree; ι-hom) renaming (ι to ιR)
open import Curves.SuperellipticFunctionFieldTrace isField inverse nontrivial m′ d d>0 cop f₀ f₀-below
  using (module Q; emb)
import Curves.OddPlace {N} isField inverse nontrivial as OP
open import Algebra.Polynomial.Base isField using (Ring)
import Curves.PolynomialDegree Ring OP.dom as D1
import Curves.CoprimePrimitive {N} isField inverse nontrivial as CP
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Polynomial.IntegerSolver R using (solve; _:=_; _:+_; _:*_)

private
  m : ℕ
  m = suc m′
  module PR = CommutativeRing polyRing
  module R = CommutativeRing R
  module H = IsRingHomomorphism ι-hom

  prim = CP.coprime-primitive m f-degree cop

  N≠0 : ∀ b → ¬ (b ≋ 0v) → ¬ (norm b ≈ₚ [])
  N≠0 = norm-nonzero f-degree prim

  act-ι : ∀ c w → act (ιR c) w ≋ c • w
  act-ι c w = R.trans (act-comm (ιR c) w) (R.trans (Linear.scale (act-linear w) c 1v) (λ j → PR.*-congˡ {c} (act-one w j)))

  ι-* : ∀ p q → act (ιR p) (ιR q) ≋ ιR (p PR.* q)
  ι-* p q = R.sym (H.*-homo p q)

  ιR-nz : ∀ {q} → ¬ (q ≈ₚ []) → ¬ (ιR q ≋ 0v)
  ιR-nz {q} nq z = nq (PR.trans (PR.sym (PR.*-identityʳ q)) (z zero))

  -- q·v = p·w in R gives v_j·q = w_j·p in F[x].
  cross-at : ∀ v w p q → act (ιR q) v ≋ act (ιR p) w → ∀ j → v j PR.* q ≈ₚ w j PR.* p
  cross-at v w p q e j = PR.trans (PR.*-comm (v j) q) (PR.trans (PR.sym (act-ι q v j))
    (PR.trans (e j) (PR.trans (act-ι p w j) (PR.*-comm p (w j)))))

------------------------------------------------------------------------
-- Coordinates.

coord : Frac → Fin m → Q.Frac
coord z j = act (num z) (conj (den z)) j Q./ norm (den z) [ N≠0 (den z) (den≉0 z) ]

coord-rep : ∀ a b nb u n (nn : ¬ (n ≈ₚ [])) → act b u ≋ ιR n →
  ∀ j → coord (a / b [ nb ]) j Q.≈ᶠ (act a u j Q./ n [ nn ])
coord-rep a b nb u n nn e = Q.frac-eq ∘ cross-at (act a (conj b)) (act a u) (norm b) n (R.trans
  (act-congˡ (act a (conj b)) (R.sym e))
  (R.trans (solve 4 (λ b u a c → (b :* u) :* (a :* c) := (b :* c) :* (a :* u)) R.refl b u a (conj b))
  (act-congˡ (act a u) (conj-eq b))))

coord-cong : ∀ {z w} → z ≈ᶠ w → ∀ j → coord z j Q.≈ᶠ coord w j
coord-cong {a / b [ nb ]} {a′ / b′ [ nb′ ]} e = λ j → Q.frac-eq (cross-at (act a (conj b)) (act a′ (conj b′)) (norm b) (norm b′)
  (R.trans (act-congˡ (act a (conj b)) (R.sym (conj-eq b′)))
  (R.trans (solve 4 (λ a c a′ c′ → (a′ :* c′) :* (a :* c) := (a :* a′) :* (c :* c′)) R.refl a (conj b) b′ (conj b′))
  (R.trans (act-congˡ (act (conj b) (conj b′)) (cross e))
  (R.trans (solve 4 (λ a′ b c c′ → (a′ :* b) :* (c :* c′) := (b :* c) :* (a′ :* c′)) R.refl a′ b (conj b) (conj b′))
  (act-congˡ (act a′ (conj b′)) (conj-eq b))))))
  j)
  where open _≈ᶠ_

coord-+ : ∀ z w j → coord (z +ᶠ w) j Q.≈ᶠ (coord z j Q.+ᶠ coord w j)
coord-+ (a / b [ nb ]) (c / e [ ne ]) j = Q.K.trans
  (coord-rep (R._+_ (act a e) (act c b)) (act b e) (den≉0 ((a / b [ nb ]) +ᶠ (c / e [ ne ]))) (act (conj b) (conj e))
    (norm b PR.* norm e) nn den-eq j)
  (Q.frac-eq (PR.*-congʳ num-eq))
  where
  nn : ¬ (norm b PR.* norm e ≈ₚ [])
  nn = D1.integralₚ (N≠0 b nb) (N≠0 e ne)
  den-eq : act (act b e) (act (conj b) (conj e)) ≋ ιR (norm b PR.* norm e)
  den-eq = R.trans (solve 4 (λ b e c c′ → (b :* e) :* (c :* c′) := (b :* c) :* (e :* c′)) R.refl b e (conj b) (conj e))
    (R.trans (R.*-cong (conj-eq b) (conj-eq e)) (ι-* (norm b) (norm e)))
  num-eq : act (R._+_ (act a e) (act c b)) (act (conj b) (conj e)) j
           ≈ₚ act a (conj b) j PR.* norm e PR.+ act c (conj e) j PR.* norm b
  num-eq = PR.trans (R.trans
      (solve 6 (λ a b c e x y → (a :* e :+ c :* b) :* (x :* y) := (e :* y) :* (a :* x) :+ (b :* x) :* (c :* y)) R.refl
        a b c e (conj b) (conj e))
      (R.+-cong (act-congˡ (act a (conj b)) (conj-eq e)) (act-congˡ (act c (conj e)) (conj-eq b))) j)
    (PR.+-cong (PR.trans (act-ι (norm e) (act a (conj b)) j) (PR.*-comm (norm e) _))
               (PR.trans (act-ι (norm b) (act c (conj e)) j) (PR.*-comm (norm b) _)))

coord-scale : ∀ s z j → coord (emb s *ᶠ z) j Q.≈ᶠ (s Q.*ᶠ coord z j)
coord-scale (p Q./ q [ nq ]) (a / b [ nb ]) j = Q.K.trans
  (coord-rep (act (ιR p) a) (act (ιR q) b) (den≉0 (emb (p Q./ q [ nq ]) *ᶠ (a / b [ nb ]))) (conj b) (q PR.* norm b)
    (D1.integralₚ nq (N≠0 b nb))
    (R.trans (R.*-assoc (ιR q) b (conj b)) (R.trans (R.*-congˡ {ιR q} (conj-eq b)) (ι-* q (norm b)))) j)
  (Q.frac-eq (PR.*-congʳ (PR.trans (R.*-assoc (ιR p) a (conj b) j) (act-ι p (act a (conj b)) j))))

coord-ι : ∀ v j → coord (ιK v) j Q.≈ᶠ Q.ι (v j)
coord-ι v j = Q.K.trans (coord-rep v 1v (den≉0 (ιK v)) 1v PR.1# one≢0 (R.trans (act-one 1v) (R.sym H.1#-homo)) j)
  (Q.frac-eq (PR.*-congʳ (act-one v j)))
  where
  one≢0 : ¬ (PR.1# ≈ₚ [])
  one≢0 z = nontrivial (at z 0)

coord-zero : ∀ z → (∀ j → coord z j Q.≈ᶠ Q.0ᶠ) → z ≈ᶠ 0ᶠ
coord-zero (a / b [ nb ]) h = zero-num a≈0
  where
  ab*≈0 : act a (conj b) ≋ 0v
  ab*≈0 j = Q.num-zero (h j)
  b*≉0 : ¬ (conj b ≋ 0v)
  b*≉0 z = ιR-nz (N≠0 b nb) (R.trans (R.sym (conj-eq b)) (R.trans (R.*-congˡ {b} z) (R.zeroʳ b)))
  a≈0 : a ≋ 0v
  a≈0 = no-zero-divisor f-degree prim (conj b) a (R.trans (act-comm (conj b) a) ab*≈0) b*≉0
