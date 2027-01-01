{-# OPTIONS --safe --without-K #-}
-- The coordinate ring of y^m = f(x) has no zero divisors when f is not an l-th power times a constant for any
-- prime l ∣ m (`Curves.CompositeRank.Primitive`).  No coprimality of m and d.
--
-- Results.
--   `conj-eq`          h·h* = N h in R, where N h = det of the norm matrix of h (`norm`) and h* = Σ_l y^l·adj(M)_{l0}
--                      (`conj`), from (r·M)·adj M = det M·r for the row r = (y^j) (`Curves.RowNullDet.row-adj`);
--   `norm-nonzero`     h ≠ 0 ⇒ N h ≠ 0 (`CompositeRank.at-point`), for primitive f;
--   `no-zero-divisor`  in R = F[x][y]/(y^m − f) (`Curves.SuperellipticRing`), h·w = 0 and h ≠ 0 imply w = 0.
--
-- Proof. Let M be the norm matrix of h = Σ h_i y^i over F[x] (`Curves.NormMatrix.M`, F₁ = 1, F₂ = f), and map it
-- into R along ι : F[x] → R.  With y^m = f the row (y^j)_j satisfies Σ_j y^j M_jl = y^l·h (`NormMatrix.null-row`),
-- so the row (y^j·w)_j is killed by M once h·w = 0.  Hence ι(det M)·w = 0 (`Curves.RowNullDet.row-null`, k = 0),
-- that is det M·w_j = 0 in F[x] for every coordinate.  If w ≠ 0 then det M = 0, and `CompositeRank.at-point`
-- (with g = 1) gives h = 0.
--
-- Reference: the norm of a Kummer extension as determinant of the regular representation, S. Lang, Algebra,
-- GTM 211, Ch. VI, §5 and Ch. VI, Theorem 9.1 (irreducibility of X^m − a).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.SuperellipticDomain {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; 0#; 1#; Poly; module _∣_; _∣_)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Nat.Base as ℕ using (zero)
import Data.Nat.Properties as NP
import Data.Fin.Base as Fin
open import Data.Product.Base using (Σ; _,_)
open import Data.Fin.Base using (toℕ; fromℕ; fromℕ<; inject₁)
open import Data.Fin.Properties using (_≟_; toℕ<n; fromℕ<-toℕ; fromℕ≢inject₁; inject₁-injective; toℕ-inject₁)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.List.Base using ([])
open import Relation.Nullary using (¬_; yes; no)
import Relation.Binary.PropositionalEquality as P
import Curves.OddPlace {N} isField inverse nontrivial as OP
import Curves.CompositeRank {N} isField inverse nontrivial as CR
import Curves.PolynomialDegree Ring OP.dom as D1
open import Matrix.Determinant polyRing using (det)
open import Matrix.Adjugate R using (adj)
open import Algebra.Polynomial.DegreeBound isField using (vanish)
import Curves.NormMatrix R as NR
import Curves.NormMatrix polyRing as NP′

private
  m : ℕ
  m = suc m′
  module PR = CommutativeRing polyRing
  module R = CommutativeRing R
  import Algebra.Properties.Ring PR.ring as PRP

open import Algebra.Properties.Monoid.Sum PR.+-monoid using () renaming (sum to sumP)

------------------------------------------------------------------------
-- Constants, y and its powers.

ι : P → V
ι c = c • 1v

-- Multiplication by a constant is scalar multiplication.
act-ι : ∀ c w → act (ι c) w ≋ c • w
act-ι c w k = PR.trans (sumP-single {m} (λ j → ι c j *ₚ mu^ (toℕ j) w k) Fin.zero others)
                       (PR.*-congʳ (PR.*-identityʳ c))
  where
  others : ∀ j → j ≢ Fin.zero → ι c j *ₚ mu^ (toℕ j) w k ≈ₚ []
  others Fin.zero ne = ⊥-elim (ne P.refl)
  others (Fin.suc j) _ = PR.trans (PR.*-congʳ {mu^ (suc (toℕ j)) w k} (PR.zeroʳ c)) (PR.zeroˡ (mu^ (suc (toℕ j)) w k))

ι-hom : IsRingHomomorphism PR.rawRing R.rawRing ι
ι-hom = record
  { isSemiringHomomorphism = record
    { isNearSemiringHomomorphism = record
      { +-isMonoidHomomorphism = record
        { isMagmaHomomorphism = record
          { isRelHomomorphism = record { cong = λ e j → PR.*-congʳ e }
          ; homo = λ a b j → PR.distribʳ (1v j) a b }
        ; ε-homo = λ j → PR.zeroˡ (1v j) }
      ; *-homo = λ a b j → PR.trans (PR.*-assoc a b (1v j)) (PR.sym (act-ι a (ι b) j)) }
    ; 1#-homo = λ j → PR.*-identityˡ (1v j) }
  ; -‿homo = λ a j → PR.sym (PRP.-‿distribˡ-* a (1v j)) }

private
  mu-cong : ∀ {u v} → u ≋ v → mu u ≋ mu v
  mu-cong p Fin.zero = PR.*-congˡ {f} (p (fromℕ m′))
  mu-cong p (Fin.suc j) = p (inject₁ j)

  y : V
  y = mu 1v

  act-y : ∀ v → act y v ≋ mu v
  act-y v i = PR.trans (act-comm y v i) (PR.trans (act-mu v 1v i) (mu-cong (act-one v) i))

  e-same : ∀ j → e j j ≡ const 𝟙
  e-same j with j ≟ j
  ... | yes _ = P.refl
  ... | no ne = ⊥-elim (ne P.refl)

  e-other : ∀ j c → c ≢ j → e j c ≡ []
  e-other j c ne with c ≟ j
  ... | yes q = ⊥-elim (ne q)
  ... | no _ = P.refl

  mu-e : ∀ j → mu (e (inject₁ j)) ≋ e (Fin.suc j)
  mu-e j Fin.zero = PR.trans (PR.*-congˡ {f} (PR.reflexive (e-other (inject₁ j) (fromℕ m′) fromℕ≢inject₁))) (PR.zeroʳ f)
  mu-e j (Fin.suc c) with c ≟ j
  ... | yes P.refl = PR.reflexive (e-same (inject₁ c))
  ... | no ne = PR.reflexive (e-other (inject₁ j) (inject₁ c) (λ q → ne (inject₁-injective q)))

  mu^-e : ∀ n j → toℕ j ≡ n → mu^ n 1v ≋ e j
  mu^-e zero Fin.zero _ Fin.zero = PR.refl
  mu^-e zero Fin.zero _ (Fin.suc c) = PR.refl
  mu^-e (suc n) (Fin.suc j) q c =
    PR.trans (mu-cong (mu^-e n (inject₁ j) (P.trans (toℕ-inject₁ j) (NP.suc-injective q))) c) (mu-e j c)


  pw-y : ∀ k → NR.pw y k ≋ mu^ k 1v
  pw-y zero = R.refl
  pw-y (suc k) i = PR.trans (act-y _ i) (mu-cong (pw-y k) i)

  -- y^m = f.
  y^m : NR.pw y m ≋ ι f
  y^m i = PR.trans (pw-y m i) (PR.trans (mu-cong (mu^-e m′ (fromℕ m′) (Data.Fin.Properties.toℕ-fromℕ m′)) i) (last i))
    where
    import Data.Fin.Properties
    last : ∀ i → mu (e (fromℕ m′)) i ≈ₚ ι f i
    last Fin.zero = PR.reflexive (P.cong (f *ₚ_) (e-same (fromℕ m′)))
    last (Fin.suc c) = PR.trans (PR.reflexive (e-other (fromℕ m′) (inject₁ c) (λ q → fromℕ≢inject₁ (P.sym q))))
                                (PR.sym (PR.zeroʳ f))

  open import Algebra.Properties.CommutativeMonoid.Sum R.+-commutativeMonoid using () renaming (sum to sumR)
  open import Algebra.Properties.Semiring.Sum R.semiring using () renaming (*-distribˡ-sum to R-distribˡ-sum)

  sumR-coord : ∀ {n} (G : Fin n → V) c → sumR G c ≈ₚ sumP (λ j → G j c)
  sumR-coord {zero} G c = PR.refl
  sumR-coord {suc n} G c = PR.+-congˡ (sumR-coord (λ j → G (Fin.suc j)) c)

------------------------------------------------------------------------
-- No zero divisors.

private
  module _ (h : V) where
    U : ℕ → P
    U i with i NP.<? m
    ... | yes p = h (fromℕ< p)
    ... | no _ = []

    U-at : ∀ j → U (toℕ j) ≈ₚ h j
    U-at j with toℕ j NP.<? m
    ... | yes p = PR.reflexive (P.cong h (fromℕ<-toℕ j p))
    ... | no ¬p = ⊥-elim (¬p (toℕ<n j))

    -- Σ_i ι(h_i)·y^i = h.
    h-sum : NR.ΣN m (λ i → act (ι (U i)) (NR.pw y i)) ≋ h
    h-sum c = PR.trans (PR.sym (NR.sum-ΣN m (λ i → act (ι (U i)) (NR.pw y i)) c))
      (PR.trans (sumR-coord {m} (λ j → act (ι (U (toℕ j))) (NR.pw y (toℕ j))) c)
      (PR.trans (sumP-cong {m} (λ j → act (ι (U (toℕ j))) (NR.pw y (toℕ j)) c) (λ j → h j *ₚ mu^ (toℕ j) 1v c) (λ j → PR.trans (act-ι (U (toℕ j)) (NR.pw y (toℕ j)) c)
                   (PR.*-cong (U-at j) (pw-y (toℕ j) c))))
      (PR.sym (expand h c))))

    Mp = NP′.M {m} U (const 𝟙) f
    MR = NR.M {m} (λ i → ι (U i)) (ι (const 𝟙)) (ι f)

    F₂≈ : ι f ≋ act (ι (const 𝟙)) (NR.pw y m)
    F₂≈ c = PR.sym (PR.trans (act-ι (const 𝟙) (NR.pw y m) c) (PR.trans (PR.*-identityˡ _) (y^m c)))

    module _ (w : V) (hw : act h w ≋ 0v) where
      r : Fin m → V
      r j = act (NR.pw y (toℕ j)) w

      col : ∀ l → sumR (λ j → act (r j) (MR j l)) R.≈ R.0#
      col l = R.trans (sum-cong {m} (λ j → R.trans (R.*-congʳ {MR j l} (R.*-comm (NR.pw y (toℕ j)) w))
                                               (R.*-assoc w (NR.pw y (toℕ j)) (MR j l))))
              (R.trans (R.sym (R-distribˡ-sum {m} w (λ j → act (NR.pw y (toℕ j)) (MR j l))))
              (R.trans (R.*-congˡ {w} (NR.null-row {m} (λ i → ι (U i)) (ι (const 𝟙)) (ι f) y l F₂≈))
              (R.trans (R.*-congˡ {w} (R.*-congˡ {Xl} h-sum))
              (R.trans (R.*-comm w (act Xl h)) (R.trans (R.*-assoc Xl h w) (R.trans (R.*-congˡ {Xl} hw) (R.zeroʳ Xl)))))))
        where
        open import Algebra.Properties.CommutativeMonoid.Sum R.+-commutativeMonoid using () renaming (sum-cong-≋ to sum-cong)
        Xl = act (ι (const 𝟙)) (NR.pw y (toℕ l))

      det-kills : act (ι (det Mp)) w ≋ 0v
      det-kills = R.trans (R.*-comm (ι (det Mp)) w) (R.trans (R.*-congʳ {ι (det Mp)} (R.sym (R.*-identityˡ w)))
                    (R.trans (R.*-congˡ {r Fin.zero} (NH.det-M-hom {m} U (const 𝟙) f)) (RN.row-null MR r col Fin.zero)))
        where
        import Curves.NormMatrixHom polyRing R ι ι-hom as NH
        import Curves.RowNullDet R as RN

      coord : ∀ c → det Mp *ₚ w c ≈ₚ []
      coord c = PR.trans (PR.sym (act-ι (det Mp) w c)) (det-kills c)


------------------------------------------------------------------------
-- The norm and the conjugate.

-- N h = det of the norm matrix of h over F[x].
norm : V → P
norm h = det (Mp h)

-- h* = Σ_l y^l·adj(M)_{l0}, computed in R.
conj : V → V
conj h = sumR (λ (l : Fin m) → act (NR.pw y (toℕ l)) (adj (MR h) l Fin.zero))

-- h·h* = N h.
conj-eq : ∀ h → act h (conj h) ≋ ι (norm h)
conj-eq h = R.trans (R-distribˡ-sum {m} h (λ l → act (NR.pw y (toℕ l)) (col0 l)))
  (R.trans (sum-cong {m} step)
  (R.trans (RN.row-adj (MR h) row Fin.zero)
  (R.trans (R.*-identityˡ _) (R.sym (NH.det-M-hom {m} (U h) (const 𝟙) f)))))
  where
  import Curves.NormMatrixHom polyRing R ι ι-hom as NH
  import Curves.RowNullDet R as RN
  open import Algebra.Properties.CommutativeMonoid.Sum R.+-commutativeMonoid using () renaming (sum-cong-≋ to sum-cong)
  col0 : Fin m → V
  col0 l = adj (MR h) l Fin.zero
  row : Fin m → V
  row j = NR.pw y (toℕ j)
  step : ∀ l → act h (act (row l) (col0 l)) R.≈ act (sumR (λ j → act (row j) (MR h j l))) (col0 l)
  step l = R.trans (R.sym (R.*-assoc h (row l) (col0 l))) (R.*-congʳ {col0 l}
    (R.trans (R.*-comm h (row l)) (R.trans (R.*-congʳ {h} (R.sym one))
    (R.sym (R.trans (NR.null-row {m} (λ i → ι (U h i)) (ι (const 𝟙)) (ι f) y l (F₂≈ h)) (R.*-congˡ {Xl} (h-sum h)))))))
    where
    Xl = act (ι (const 𝟙)) (row l)
    one : Xl R.≈ row l
    one c = PR.trans (act-ι (const 𝟙) (row l) c) (PR.*-identityˡ (row l c))

-- f = x^d + f₀ has degree d.
f-degree : D1.Degree f d
f-degree = D1.degree-at lead high
  where
  module F = CommutativeRing Ring
  shd : ∀ i → coeff (sh d (const 𝟙)) (d ℕ.+ i) ≡ coeff (const 𝟙) i
  shd = sh-coeff d (const 𝟙)
  fsplit : ∀ n → coeff f n ≡ coeff (sh d (const 𝟙)) n ⊕ coeff f₀ n
  fsplit n = coeff-+ (sh d (const 𝟙)) f₀ n
  lead : coeff f d ≢ 𝟘
  lead z = nontrivial (P.trans (P.sym (F.+-identityʳ 𝟙)) (P.trans (P.cong₂ _⊕_ (P.trans (P.sym (shd 0)) (P.cong (coeff (sh d (const 𝟙))) (NP.+-identityʳ d)))
    (P.sym (vanish f₀-below d NP.≤-refl))) (P.trans (P.sym (fsplit d)) z)))
  high : ∀ n → d < n → coeff f n ≡ 𝟘
  high n lt = P.trans (fsplit n) (P.trans (P.cong₂ _⊕_ hi (vanish f₀-below n (NP.<⇒≤ lt))) (F.+-identityʳ 𝟘))
    where
    hi : coeff (sh d (const 𝟙)) n ≡ 𝟘
    hi = P.subst (λ n → coeff (sh d (const 𝟙)) n ≡ 𝟘) (P.trans (NP.+-suc d (proj₁ ex)) (proj₂ ex)) (shd (suc (proj₁ ex)))
      where ex = NP.m≤n⇒∃[o]m+o≡n lt

module _ {d′} (df : D1.Degree f d′) (prim : CR.Primitive m f) where

  -- h ≠ 0 ⇒ N h ≠ 0.
  norm-nonzero : ∀ h → ¬ (h ≋ 0v) → ¬ (norm h ≈ₚ [])
  norm-nonzero h nh z = nh (λ j → PR.trans (PR.sym (U-at h j))
          (CR.at-point m′ f df prim (U h) 𝟙 nontrivial f PR.refl z (toℕ j) (toℕ<n j)))

  no-zero-divisor : ∀ h w → act h w ≋ 0v → ¬ (h ≋ 0v) → w ≋ 0v
  no-zero-divisor h w hw nh c with D1.decZero (det (Mp h)) | D1.decZero (w c)
  ... | _ | yes z = z
  ... | yes z | no _ = ⊥-elim (norm-nonzero h nh z)
  ... | no nz | no nw = ⊥-elim (D1.integralₚ nz nw (coord h w hw c))

  -- The norm N(h) = det M_h ∈ F[x] of h = Σ h_i y^i (`Norm`), and h·h* = N(h) with h* = (r·adj M_h)_0 for the row
  -- r = (y^j)_j (`Curves.RowNullDet.row-eigen`; r·M_h = h·r is `NormMatrix.null-row`).
  Norm : V → P
  Norm h = det (Mp h)

  norm : ∀ h → Σ V λ h* → act h h* ≋ ι (Norm h)
  norm h = sumR (λ l → act (ys l) (adj MRh l Fin.zero)) , eq
    where
    open import Matrix.Adjugate R using (adj)
    import Curves.NormMatrixHom polyRing R ι ι-hom as NH
    import Curves.RowNullDet R as RN
    open import Matrix.Determinant R using () renaming (det to detR)
    MRh = MR h
    ys : Fin m → V
    ys j = NR.pw y (toℕ j)
    ycol : ∀ l → sumR (λ j → act (ys j) (MRh j l)) R.≈ act h (ys l)
    ycol l = R.trans (NR.null-row {m} (λ i → ι (U h i)) (ι (const 𝟙)) (ι f) y l (F₂≈ h))
      (R.trans (R.*-cong {act (ι (const 𝟙)) (ys l)} {ys l} (R.trans (R.*-congʳ {ys l} (λ j → PR.*-identityˡ (1v j))) (R.*-identityˡ (ys l)))
                         (h-sum h))
      (R.*-comm (ys l) h))
    eq : act h (sumR (λ l → act (ys l) (adj MRh l Fin.zero))) ≋ ι (Norm h)
    eq = R.trans (RN.row-eigen MRh ys h ycol Fin.zero) (R.trans (R.*-identityˡ (detR MRh)) (R.sym (NH.det-M-hom {m} (U h) (const 𝟙) f)))

  -- The norm is the norm determinant of any padding U′ of the coordinates of h.
  Norm-M : ∀ h (U′ : ℕ → P) → (∀ j → U′ (toℕ j) ≈ₚ h j) → Norm h ≈ₚ det (NP′.M {m} U′ (const 𝟙) f)
  Norm-M h U′ e = det-cong {m} (λ j k → entry≈ (toℕ j) (toℕ k) (toℕ<n j) (toℕ<n k))
    where
    open import Matrix.Determinant polyRing using (det-cong)
    open import Curves.CyclicIndex using (δ<; δ-lt)
    open import Relation.Nullary using (Dec)
    open import Data.Fin.Properties using (toℕ-fromℕ<)
    U≈ : ∀ i → i ℕ.< m → U h i ≈ₚ U′ i
    U≈ i lt = PR.trans (PR.reflexive (P.cong (U h) (P.sym (toℕ-fromℕ< lt)))) (PR.trans (U-at h (fromℕ< lt))
      (PR.sym (PR.trans (PR.reflexive (P.cong U′ (P.sym (toℕ-fromℕ< lt)))) (e (fromℕ< lt)))))
    entry≈ : ∀ j k → j ℕ.< m → k ℕ.< m → NP′.entry (U h) (const 𝟙) f m j k ≈ₚ NP′.entry U′ (const 𝟙) f m j k
    entry≈ j k j<m k<m = go (k NP.≤? j)
      where
      go : Dec (k ℕ.≤ j) → NP′.entry (U h) (const 𝟙) f m j k ≈ₚ NP′.entry U′ (const 𝟙) f m j k
      go (yes le) = PR.trans (PR.reflexive (NP′.entry-ge (U h) (const 𝟙) f m j k le))
        (PR.trans (PR.*-congʳ (U≈ (j ℕ.∸ k) (NP.≤-<-trans (NP.m∸n≤m j k) j<m))) (PR.reflexive (P.sym (NP′.entry-ge U′ (const 𝟙) f m j k le))))
      go (no gt) = PR.trans (PR.reflexive (NP′.entry-lt (U h) (const 𝟙) f m j k gt))
        (PR.trans (PR.*-congʳ (U≈ (j ℕ.+ m ℕ.∸ k) (P.subst (ℕ._< m) (δ-lt m j k gt) (δ< m j k j<m k<m))))
          (PR.reflexive (P.sym (NP′.entry-lt U′ (const 𝟙) f m j k gt))))

  N-nonzero : ∀ h → ¬ (h ≋ 0v) → ¬ (Norm h ≈ₚ [])
  N-nonzero h nh z = nh (λ j → PR.trans (PR.sym (U-at h j))
    (CR.at-point m′ f df prim (U h) 𝟙 nontrivial f PR.refl z (toℕ j) (toℕ<n j)))
