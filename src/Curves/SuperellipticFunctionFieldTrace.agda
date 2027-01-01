{-# OPTIONS --safe --without-K #-}
-- The trace of the function field K of y^m = f(x) over k(x).
--
-- k(x) is the fraction field of F[x] (`Curves.SuperellipticFunctionFieldFraction` over F[x] with the degree as pole
-- order, `Curves.PolynomialDegreeValuation`, so `Q.ord` is ord∞ (a/b) = deg b − deg a),
-- K that of R = F[x]^m (`Curves.SuperellipticFunctionField`).  For a/b ∈ K put
--     Tr (a/b) = TrR (a·b*) / N b,
-- with TrR the trace of R over F[x] (`Curves.SuperellipticTraceRing`), N b ≠ 0 the norm and b* the conjugate,
-- b·b* = N b (`Curves.SuperellipticDomain.conj-eq`).
--
-- Results.
--   `Tr-rep`    if b·u = n with n ∈ F[x] nonzero, then Tr (a/b) = TrR (a·u) / n: any such u gives the trace;
--   `Tr-cong`   Tr is well defined on K;
--   `Tr-+`      Tr (z + w) = Tr z + Tr w;
--   `Tr-scale`  Tr (s·z) = s·Tr z for s ∈ k(x), embedded in K by `emb`;
--   `Tr-ι`      Tr (v/1) = TrR v / 1;
--   `ν-ι`       ν (ι p) = deg p · m for p ≠ 0, ν the pole order of R (`Curves.TwoMapSuperelliptic`);
--   `ord-emb`   ord (emb s) = m · ord∞ s for s ≠ 0: P∞ has ramification index m over x = ∞.
-- gcd(m, d) = 1 makes f primitive (`Curves.CoprimePrimitive`), which gives N b ≠ 0.
--
-- Reference: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Def. 3.6.1 (trace of a
-- finite separable extension); S. Lang, Algebra, GTM 211, Ch. VI, §5 (trace via the regular representation).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.SuperellipticFunctionFieldTrace {N : ℕ}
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
import Relation.Binary.PropositionalEquality as P
open import Algebra.Polynomial.Base isField using (_≈ₚ_; polyRing; const)
open import Curves.WeightedBasisValuation using (Valuation)
import Curves.SuperellipticFunctionFieldFraction
open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (P; V; _≋_; 0v; 1v; _•_; act; act-congˡ; act-comm; act-linear; act-one; R; f; Linear; mu^; sumP-cong)
open import Curves.SuperellipticFunctionField isField inverse nontrivial m′ d d>0 cop f₀ f₀-below
  using (Frac; _/_[_]; num; den; den≉0; _≈ᶠ_; _+ᶠ_; _*ᶠ_; dec-zeroₚ; ord)
  renaming (ι to ιK)
open import Curves.SuperellipticDomain isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (norm; conj; conj-eq; norm-nonzero; f-degree; ι-hom) renaming (ι to ιR)
open import Curves.SuperellipticTraceRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
  using (TrR; trace-+; trace-•)
import Curves.OddPlace {N} isField inverse nontrivial as OP
open import Algebra.Polynomial.Base isField using (Ring; at)
import Curves.PolynomialDegree Ring OP.dom as D1
import Curves.CoprimePrimitive {N} isField inverse nontrivial as CP
open import Data.Fin.Base using (zero; suc; toℕ)
open import Data.Nat.Base using (_*_; _≤_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (+_)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Product.Base using (_,_)
open import Data.Empty using (⊥-elim)
open import Algebra.Polynomial.Base isField using (coeff)
open import Data.Fin.Properties using (_≟_)
open import Algebra.Polynomial.Degree isField _≟_ using (leading; above)
open import Curves.PolynomialDegreeValuation isField inverse using (degreeValuation; deg; has-degree)
import Curves.TwoMapSuperelliptic as SS
open SS isField inverse nontrivial m′ d d>0 cop f₀ f₀-below using (ν-monomial; ν-attained) renaming (ν to νK)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Polynomial.IntegerSolver R using (solve; _:=_; _:+_; _:*_)

private
  m : ℕ
  m = suc m′
  module PR = CommutativeRing polyRing
  module R = CommutativeRing R
  module H = IsRingHomomorphism ι-hom

  N≠0 : ∀ b → ¬ (b ≋ 0v) → ¬ (norm b ≈ₚ [])
  N≠0 = norm-nonzero f-degree (CP.coprime-primitive m f-degree cop)

  one≢0 : ¬ (const 𝟙 ≈ₚ [])
  one≢0 z = nontrivial (at z 0)

-- k(x), the fraction field of F[x], with ord∞ = `Q.ord`.
module Q = Curves.SuperellipticFunctionFieldFraction polyRing degreeValuation dec-zeroₚ one≢0

------------------------------------------------------------------------
-- The ring trace and multiplication by F[x].

private
  TrR-cong : ∀ {u v} → u ≋ v → TrR u ≈ₚ TrR v
  TrR-cong {u} {v} e = sumP-cong (λ i → act u (mu^ (toℕ i) 1v) i) (λ i → act v (mu^ (toℕ i) 1v) i)
    (λ i → act-congˡ (mu^ (toℕ i) 1v) e i)

  act-ι : ∀ c w → act (ιR c) w ≋ c • w
  act-ι c w = R.trans (act-comm (ιR c) w) (R.trans (Linear.scale (act-linear w) c 1v) (λ j → PR.*-congˡ {c} (act-one w j)))

  TrR-ι : ∀ c v → TrR (act (ιR c) v) ≈ₚ c PR.* TrR v
  TrR-ι c v = PR.trans (TrR-cong (act-ι c v)) (trace-• c v)

  -- TrR v · c = TrR (c·v).
  TrR-scaleʳ : ∀ v c → TrR v PR.* c ≈ₚ TrR (act (ιR c) v)
  TrR-scaleʳ v c = PR.trans (PR.*-comm (TrR v) c) (PR.sym (TrR-ι c v))

  ι-* : ∀ p q → act (ιR p) (ιR q) ≋ ιR (p PR.* q)
  ι-* p q = R.sym (H.*-homo p q)

  ιR-nz : ∀ {q} → ¬ (q ≈ₚ []) → ¬ (ιR q ≋ 0v)
  ιR-nz {q} nq z = nq (PR.trans (PR.sym (PR.*-identityʳ q)) (z zero))

  -- If b·u = n then TrR (a·b*)·n = TrR (a·u)·N b.
  rep-eq : ∀ a b u n → act b u ≋ ιR n → TrR (act a (conj b)) PR.* n ≈ₚ TrR (act a u) PR.* norm b
  rep-eq a b u n e = PR.trans (TrR-scaleʳ (act a (conj b)) n) (PR.trans (TrR-cong (R.trans
      (act-congˡ (act a (conj b)) (R.sym e))
      (R.trans (solve 4 (λ b u a c → (b :* u) :* (a :* c) := (b :* c) :* (a :* u)) R.refl b u a (conj b))
      (act-congˡ (act a u) (conj-eq b)))))
    (PR.sym (TrR-scaleʳ (act a u) (norm b))))

------------------------------------------------------------------------
-- The trace of K over k(x).

Tr : Frac → Q.Frac
Tr z = TrR (act (num z) (conj (den z))) Q./ norm (den z) [ N≠0 (den z) (den≉0 z) ]

Tr-rep : ∀ a b nb u n (nn : ¬ (n ≈ₚ [])) → act b u ≋ ιR n → Tr (a / b [ nb ]) Q.≈ᶠ (TrR (act a u) Q./ n [ nn ])
Tr-rep a b nb u n nn e = Q.frac-eq (rep-eq a b u n e)

Tr-cong : ∀ {z w} → z ≈ᶠ w → Tr z Q.≈ᶠ Tr w
Tr-cong {a / b [ nb ]} {a′ / b′ [ nb′ ]} e = Q.frac-eq (PR.trans (TrR-scaleʳ (act a (conj b)) (norm b′))
  (PR.trans (TrR-cong (R.trans (act-congˡ (act a (conj b)) (R.sym (conj-eq b′)))
    (R.trans (solve 4 (λ a c a′ c′ → (a′ :* c′) :* (a :* c) := (a :* a′) :* (c :* c′)) R.refl a (conj b) b′ (conj b′))
    (R.trans (act-congˡ (act (conj b) (conj b′)) (cross e))
    (R.trans (solve 4 (λ a′ b c c′ → (a′ :* b) :* (c :* c′) := (b :* c) :* (a′ :* c′)) R.refl a′ b (conj b) (conj b′))
    (act-congˡ (act a′ (conj b′)) (conj-eq b)))))))
  (PR.sym (TrR-scaleʳ (act a′ (conj b′)) (norm b)))))
  where open _≈ᶠ_

Tr-+ : ∀ z w → Tr (z +ᶠ w) Q.≈ᶠ (Tr z Q.+ᶠ Tr w)
Tr-+ (a / b [ nb ]) (c / e [ ne ]) = Q.K.trans
  (Tr-rep (R._+_ (act a e) (act c b)) (act b e) (den≉0 ((a / b [ nb ]) +ᶠ (c / e [ ne ]))) (act (conj b) (conj e)) (norm b PR.* norm e) nn den-eq)
  (Q.frac-eq (PR.*-congʳ num-eq))
  where
  nn : ¬ (norm b PR.* norm e ≈ₚ [])
  nn = D1.integralₚ (N≠0 b nb) (N≠0 e ne)
  den-eq : act (act b e) (act (conj b) (conj e)) ≋ ιR (norm b PR.* norm e)
  den-eq = R.trans (solve 4 (λ b e c c′ → (b :* e) :* (c :* c′) := (b :* c) :* (e :* c′)) R.refl b e (conj b) (conj e))
    (R.trans (R.*-cong (conj-eq b) (conj-eq e)) (ι-* (norm b) (norm e)))
  num-eq : TrR (act (R._+_ (act a e) (act c b)) (act (conj b) (conj e)))
           ≈ₚ TrR (act a (conj b)) PR.* norm e PR.+ TrR (act c (conj e)) PR.* norm b
  num-eq = PR.trans (TrR-cong (R.trans
      (solve 6 (λ a b c e x y → (a :* e :+ c :* b) :* (x :* y) := (e :* y) :* (a :* x) :+ (b :* x) :* (c :* y)) R.refl
        a b c e (conj b) (conj e))
      (R.+-cong (act-congˡ (act a (conj b)) (conj-eq e)) (act-congˡ (act c (conj e)) (conj-eq b)))))
    (PR.trans (trace-+ (act (ιR (norm e)) (act a (conj b))) (act (ιR (norm b)) (act c (conj e)))) (PR.sym (PR.+-cong (TrR-scaleʳ (act a (conj b)) (norm e)) (TrR-scaleʳ (act c (conj e)) (norm b)))))

-- k(x) inside K.
emb : Q.Frac → Frac
emb s = ιR (Q.num s) / ιR (Q.den s) [ ιR-nz (Q.den≉0 s) ]

Tr-scale : ∀ s z → Tr (emb s *ᶠ z) Q.≈ᶠ (s Q.*ᶠ Tr z)
Tr-scale (p Q./ q [ nq ]) (a / b [ nb ]) = Q.K.trans
  (Tr-rep (act (ιR p) a) (act (ιR q) b) (den≉0 (emb (p Q./ q [ nq ]) *ᶠ (a / b [ nb ]))) (conj b) (q PR.* norm b) (D1.integralₚ nq (N≠0 b nb))
    (R.trans (R.*-assoc (ιR q) b (conj b)) (R.trans (R.*-congˡ {ιR q} (conj-eq b)) (ι-* q (norm b)))))
  (Q.frac-eq (PR.*-congʳ (PR.trans (TrR-cong (R.*-assoc (ιR p) a (conj b))) (TrR-ι p (act a (conj b))))))

Tr-ι : ∀ v → Tr (ιK v) Q.≈ᶠ Q.ι (TrR v)
Tr-ι v = Q.K.trans (Tr-rep v 1v (den≉0 (ιK v)) 1v PR.1# one≢0 (R.trans (act-one 1v) (R.sym H.1#-homo)))
  (Q.frac-eq (PR.*-congʳ (TrR-cong (act-one v))))

------------------------------------------------------------------------
-- Orders at infinity: ord_K (emb s) = m · ord∞ s.

ν-ι : ∀ p → ¬ (p ≈ₚ []) → νK (ιR p) ≡ deg p * m
ν-ι p np = NP.≤-antisym upper lower
  where
  D = has-degree p np
  c0 : ∀ a → coeff (ιR p zero) a ≡ coeff p a
  c0 a = at (PR.*-identityʳ p) a
  lower : deg p * m ≤ νK (ιR p)
  lower = ν-monomial (ιR p) zero (deg p) (λ z → leading D (P.trans (P.sym (c0 (deg p))) z))
  upper : νK (ιR p) ≤ deg p * m
  upper with ν-attained (ιR p) (ιR-nz np)
  ... | zero , a , h , eq = P.subst (_≤ deg p * m) (P.sym eq)
          (NP.*-monoˡ-≤ m (NP.≮⇒≥ λ lt → h (P.trans (c0 a) (above D a lt))))
  ... | suc j , a , h , eq = ⊥-elim (h (at (PR.zeroʳ p) a))

ord-emb : ∀ s → Q.NonZero s → ord (emb s) ≡ + m ℤ.* Q.ord s
ord-emb s ns = P.trans (P.cong₂ (λ a b → + a ℤ.- + b) (ν-ι (Q.den s) (Q.den≉0 s)) (ν-ι (Q.num s) ns))
  (P.trans (P.cong₂ ℤ._-_ (ℤP.pos-* (deg (Q.den s)) m) (ℤP.pos-* (deg (Q.num s)) m))
    (S.solve 3 (λ k a b → a S.:* k S.:- b S.:* k S.:= k S.:* (a S.:- b)) P.refl (+ m) (+ deg (Q.den s)) (+ deg (Q.num s))))
  where module S = +-*-Solver
