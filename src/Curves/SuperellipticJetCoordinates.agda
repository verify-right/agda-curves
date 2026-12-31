{-# OPTIONS --safe --without-K #-}
-- Coordinates of jets, and the coordinates of multiples of the local equation g.
--
-- An element X of T = F[u, v][t]/(tˢ) (`Curves.SuperellipticJet`) has the coefficients cf X k i j of tᵏ uⁱ vʲ
-- (`cf`).  The jet monomials are mono i j = (tu)ⁱ (tv)ʲ, with cf (mono i j) = δ at (i + j, i, j) (`mono-hit`,
-- `mono-miss`).  Index the pairs (k, i) with i ≤ k < n by Fin D(n), D(n) = 1 + 2 + ⋯ + n = n(n+1)/2 (`D`,
-- `decode`, with inverse `Basis.pos`); the coordinates of X are crd n X c = cf X k i (k − i) (`crd`).
--
-- Results.
--   `expand`     a homogeneous X of degree 0 satisfies X = Σ_c crd n X c · mono_c  mod tⁿ, since its other
--                coefficients vanish (`graded-off`);
--   `g-low`      g has no constant term, because b^m = f(a) (hypothesis `on`), so g·X mod tˢ depends only on
--                X mod tˢ⁻¹ (`g-shift`);
--   `g-coords`   for W of degree 0:  crd s (g·W) = B · crd (s − 1) W, with B the D(s) × D(s − 1) matrix whose
--                columns are crd s (g · mono_c).
-- So the image of g·T₀ in the jet coordinates F^D(s) lies in the span of D(s − 1) = D(s) − s columns
-- (`D-suc`).  These are the matrices B of `Curves.LocalJetCount`.
-- Reference: W. M. Schmidt, Equations over Finite Fields, LNM 536 (1976), Chapter I, §3 (dimension of the space of
-- jets modulo the curve equation).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)

module Curves.SuperellipticJetCoordinates {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  (a b : Fin (suc N)) (s : ℕ)
  where

open import Algebra.Polynomial.Base isField using (Ring; eval)
open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below using (f)
import Polynomial.ModIdeal as MI
open import Curves.SuperellipticJet isField inverse nontrivial m′ d d>0 f₀ f₀-below a b s
  using (M; T; u; v; t·; κ; g; Graded; G₁; G₂; G₃; tu-graded; tv-graded; X₀; Y₀; φT; g-graded; Q; T₀; g₀)
open import Curves.PoleSpaceDimensionBasis isField inverse nontrivial m′ d d>0 f₀ f₀-below using (tot; pos; tot-Σ<)
open import Polynomial.Multivariate Ring using (Multi; embed; var)
import Polynomial.ListRing as LR
import Polynomial.ListTruncated as LT
open import Curves.GradedPolynomial using (module Lift; trivial; Grading)
open import Data.Nat.Base as ℕ using (zero; _+_; _∸_; _≤_; s≤s; z≤n; pred)
import Data.Nat.Properties as NP
import Data.Fin.Base as Fin
open import Data.Fin.Base using (toℕ; fromℕ<; _↑ˡ_; _↑ʳ_; splitAt)
open import Data.Fin.Properties using (toℕ-fromℕ<; toℕ-injective; join-splitAt; splitAt-↑ˡ; splitAt-↑ʳ)
import Data.Fin.Properties as FinP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using ([]; _∷_)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base as ℤ using (+_; -[1+_])
import Data.Integer.Properties as ℤP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Nullary using (¬_; yes; no; Dec)
import Relation.Binary.PropositionalEquality as P
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Polynomial.MkHom using (module MkHom)

private
  F′ = Fin (suc N)
  m : ℕ
  m = suc m′
  module Q = CommutativeRing Q
  module MQ = MI T₀ g₀
  module T = CommutativeRing T
  module M = CommutativeRing M
  module M₁ = CommutativeRing (Multi 1)
  module Rg = CommutativeRing Ring
  module L₀ = LR Ring
  module L₁ = LR (Multi 1)
  module L₂ = LR M
  module G₃ = Grading G₃

------------------------------------------------------------------------
-- Coefficients of products with a constant or with t·w, in any ring.

private
  module Lvl {c ℓ} (A : CommutativeRing c ℓ) where
    open CommutativeRing A hiding (zero)
    open LR A using (coeff; coeff-+; coeff-·; _*ₚ_; const)

    const* : ∀ x p n → coeff (const x *ₚ p) n ≈ x * coeff p n
    const* x p zero = trans (coeff-+ (LR._·_ A x p) (0# ∷ []) zero) (trans (+-cong (coeff-· x p zero) refl) (+-identityʳ _))
    const* x p (suc n) = trans (coeff-+ (LR._·_ A x p) (0# ∷ []) (suc n)) (trans (+-cong (coeff-· x p (suc n)) refl) (+-identityʳ _))

    sh0 : ∀ w p → coeff ((0# ∷ w ∷ []) *ₚ p) zero ≈ 0#
    sh0 w p = trans (coeff-+ (LR._·_ A 0# p) (0# ∷ ((w ∷ []) *ₚ p)) zero) (trans (+-cong (trans (coeff-· 0# p zero) (zeroˡ _)) refl) (+-identityʳ 0#))

    sh : ∀ w p n → coeff ((0# ∷ w ∷ []) *ₚ p) (suc n) ≈ w * coeff p n
    sh w p n = trans (coeff-+ (LR._·_ A 0# p) (0# ∷ ((w ∷ []) *ₚ p)) (suc n)) (trans (+-cong (trans (coeff-· 0# p (suc n)) (zeroˡ _)) (const* w p n))
      (+-identityˡ _))

  module V₀ = Lvl Ring
  module V₁ = Lvl (Multi 1)
  module V₂ = Lvl M

------------------------------------------------------------------------
-- The coefficient of tᵏ uⁱ vʲ.

cf : T.Carrier → ℕ → ℕ → ℕ → F′
cf X k i j = L₀.coeff (L₁.coeff (L₂.coeff X k) i) j

-- Coefficientwise equality.
cf-≈ₚ : ∀ {X Y} → L₂._≈ₚ_ X Y → ∀ k i j → cf X k i j ≡ cf Y k i j
cf-≈ₚ e k i j = L₀.at (L₁.at (L₂.at e k) i) j

cf-≈ : ∀ {n X Y} → LT._≈[_]_ M X n Y → ∀ k → k < n → ∀ i j → cf X k i j ≡ cf Y k i j
cf-≈ e k lt i j = L₀.at (L₁.at (LT.low e k lt) i) j

≈-cf : ∀ {n X Y} → (∀ k → k < n → ∀ i j → cf X k i j ≡ cf Y k i j) → LT._≈[_]_ M X n Y
≈-cf h = LT.agree λ k lt → L₁.coeffs λ i → L₀.coeffs λ j → h k lt i j

cf-+ : ∀ X Y k i j → cf (X T.+ Y) k i j ≡ cf X k i j ⊕ cf Y k i j
cf-+ X Y k i j = P.trans (L₀.at (L₁.at (L₂.coeff-+ X Y k) i) j)
  (P.trans (L₀.at (L₁.coeff-+ (L₂.coeff X k) (L₂.coeff Y k) i) j) (L₀.coeff-+ (L₁.coeff (L₂.coeff X k) i) (L₁.coeff (L₂.coeff Y k) i) j))

cf-κ : ∀ w X k i j → cf (κ w T.* X) k i j ≡ w ⊗ cf X k i j
cf-κ w X k i j = P.trans (L₀.at (L₁.at (V₂.const* (embed 2 w) X k) i) j)
  (P.trans (L₀.at (V₁.const* (embed 1 w) (L₂.coeff X k) i) j) (V₀.const* w (L₁.coeff (L₂.coeff X k) i) j))

private
  open import Algebra.Properties.Monoid.Sum T.+-monoid using () renaming (sum to sumT)
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  module Fd = CommutativeRing Fld
  open import Algebra.Properties.Monoid.Sum Fd.+-monoid using () renaming (sum to sumF)
  import Curves.FinSumHom T.+-monoid as ST
  import Curves.FinSumHom Fd.+-monoid as SF
  open import Algebra.Properties.Semiring.Exp Fd.semiring using () renaming (_^_ to _^ᶠ_)

cf-sum : ∀ {n} (Z : Fin n → T.Carrier) k i j → cf (sumT Z) k i j ≡ sumF (λ c → cf (Z c) k i j)
cf-sum Z k i j = ST.Into.sum-hom Fd.+-monoid (λ X → cf X k i j) P.refl (λ X Y → cf-+ X Y k i j) Z

------------------------------------------------------------------------
-- Multiplication by tu and tv shifts the coefficients.

private
  tw-0 : ∀ w X i j → cf (t· w T.* X) zero i j ≡ 𝟘
  tw-0 w X i j = L₀.at (L₁.at (V₂.sh0 w X) i) j

  tu-sh : ∀ X k i j → cf (t· u T.* X) (suc k) (suc i) j ≡ cf X k i j
  tu-sh X k i j = P.trans (L₀.at (L₁.at (V₂.sh u X k) (suc i)) j)
    (P.trans (L₀.at (V₁.sh M₁.1# (L₂.coeff X k) i) j) (P.trans (V₀.const* 𝟙 (L₁.coeff (L₂.coeff X k) i) j) (Rg.*-identityˡ _)))

  tu-0 : ∀ X k j → cf (t· u T.* X) k zero j ≡ 𝟘
  tu-0 X zero j = tw-0 u X zero j
  tu-0 X (suc k) j = P.trans (L₀.at (L₁.at (V₂.sh u X k) zero) j) (L₀.at (V₁.sh0 M₁.1# (L₂.coeff X k)) j)

  tv-sh : ∀ X k i j → cf (t· v T.* X) (suc k) i (suc j) ≡ cf X k i j
  tv-sh X k i j = P.trans (L₀.at (L₁.at (V₂.sh v X k) i) (suc j))
    (P.trans (L₀.at (V₁.const* (var {1} Fin.zero) (L₂.coeff X k) i) (suc j))
      (P.trans (V₀.sh 𝟙 (L₁.coeff (L₂.coeff X k) i) j) (Rg.*-identityˡ _)))

  tv-0 : ∀ X k i → cf (t· v T.* X) k i zero ≡ 𝟘
  tv-0 X zero i = tw-0 v X i zero
  tv-0 X (suc k) i = P.trans (L₀.at (L₁.at (V₂.sh v X k) i) zero)
    (P.trans (L₀.at (V₁.const* (var {1} Fin.zero) (L₂.coeff X k) i) zero) (V₀.sh0 𝟙 (L₁.coeff (L₂.coeff X k) i)))

------------------------------------------------------------------------
-- Jet monomials.

open import Algebra.Properties.Semiring.Exp T.semiring using (_^_)

mono : ℕ → ℕ → T.Carrier
mono i j = (t· u ^ i) T.* (t· v ^ j)

mono-graded : ∀ i j → Graded (mono i j)
mono-graded i j = G₃.Hom-* (pw tu-graded i) (pw tv-graded j)
  where
  pw : ∀ {x} → Graded x → ∀ n → Graded (x ^ n)
  pw h zero = G₃.Hom-1
  pw h (suc n) = G₃.Hom-* h (pw h n)

private
  shiftu : ∀ i j → L₂._≈ₚ_ (mono (suc i) j) (t· u T.* mono i j)
  shiftu i j = L₂.*-assoc (t· u) (t· u ^ i) (t· v ^ j)

  shiftv : ∀ j → L₂._≈ₚ_ (mono zero (suc j)) (t· v T.* mono zero j)
  shiftv j = L₂.≈-trans (L₂.*-identityˡ _) (L₂.*-congʳ (t· v) (L₂.≈-sym (L₂.*-identityˡ _)))

mono-hit : ∀ i j → cf (mono i j) (i + j) i j ≡ 𝟙
mono-hit (suc i) j = P.trans (cf-≈ₚ (shiftu i j) (suc (i + j)) (suc i) j) (P.trans (tu-sh (mono i j) (i + j) i j) (mono-hit i j))
mono-hit zero (suc j) = P.trans (cf-≈ₚ (shiftv j) (suc j) zero (suc j)) (P.trans (tv-sh (mono zero j) j zero j) (mono-hit zero j))
mono-hit zero zero = cf-≈ₚ (L₂.*-identityˡ T.1#) zero zero zero

mono-miss : ∀ i j k i′ j′ → ¬ (k ≡ i + j × i′ ≡ i × j′ ≡ j) → cf (mono i j) k i′ j′ ≡ 𝟘
mono-miss (suc i) j k i′ j′ ne = P.trans (cf-≈ₚ (shiftu i j) k i′ j′) (go k i′ ne)
  where
  go : ∀ k i′ → ¬ (k ≡ suc i + j × i′ ≡ suc i × j′ ≡ j) → cf (t· u T.* mono i j) k i′ j′ ≡ 𝟘
  go zero i′ ne = tw-0 u (mono i j) i′ j′
  go (suc k) zero ne = tu-0 (mono i j) (suc k) j′
  go (suc k) (suc i′) ne = P.trans (tu-sh (mono i j) k i′ j′)
    (mono-miss i j k i′ j′ λ { (e₁ , e₂ , e₃) → ne (P.cong suc e₁ , P.cong suc e₂ , e₃) })
mono-miss zero (suc j) k i′ j′ ne = P.trans (cf-≈ₚ (shiftv j) k i′ j′) (go k j′ ne)
  where
  go : ∀ k j′ → ¬ (k ≡ suc j × i′ ≡ zero × j′ ≡ suc j) → cf (t· v T.* mono zero j) k i′ j′ ≡ 𝟘
  go zero j′ ne = tw-0 v (mono zero j) i′ j′
  go (suc k) zero ne = tv-0 (mono zero j) (suc k) i′
  go (suc k) (suc j′) ne = P.trans (tv-sh (mono zero j) k i′ j′)
    (mono-miss zero j k i′ j′ λ { (e₁ , e₂ , e₃) → ne (P.cong suc e₁ , e₂ , P.cong suc e₃) })
mono-miss zero zero k i′ j′ ne = P.trans (cf-≈ₚ (L₂.*-identityˡ T.1#) k i′ j′) (go k i′ j′ ne)
  where
  go : ∀ k i′ j′ → ¬ (k ≡ 0 × i′ ≡ 0 × j′ ≡ 0) → cf T.1# k i′ j′ ≡ 𝟘
  go zero zero zero ne = ⊥-elim (ne (P.refl , P.refl , P.refl))
  go zero zero (suc j′) ne = P.refl
  go zero (suc i′) j′ ne = P.refl
  go (suc k) i′ j′ ne = P.refl

------------------------------------------------------------------------
-- A homogeneous element of degree 0 has only the coefficients with i + j = k.

private
  module H₁ = Lift Ring (trivial Ring) (+ 1)
  module H₂ = Lift (Multi 1) G₁ (+ 1)
  module H₃ = Lift M G₂ -[1+ 0 ]

  deg : ∀ k i j → ((+ 0 ℤ.- -[1+ 0 ] ℤ.* + k) ℤ.- + 1 ℤ.* + i) ℤ.- + 1 ℤ.* + j ≡ + 0 → i + j ≡ k
  deg k i j e = P.sym (ℤP.+-injective (P.trans (ℤP.i-j≡0⇒i≡j (+ k) (+ i ℤ.+ + j) (P.trans (P.sym (lemma (+ k) (+ i) (+ j))) e))
                                                (P.sym (ℤP.pos-+ i j))))
    where
    lemma : ∀ (k i j : ℤ.ℤ) → ((+ 0 ℤ.- -[1+ 0 ] ℤ.* k) ℤ.- + 1 ℤ.* i) ℤ.- + 1 ℤ.* j ≡ k ℤ.- (i ℤ.+ j)
    lemma = solve-∀

graded-off : ∀ {X} → Graded X → ∀ k i j → i + j ≢ k → cf X k i j ≡ 𝟘
graded-off h k i j ne = H₁.coeff-hom (H₂.coeff-hom (H₃.coeff-hom h k) i) j (λ z → ne (deg k i j z))

------------------------------------------------------------------------
-- Indices: Fin (D n) ≅ {(k, i) : i ≤ k < n}.

D : ℕ → ℕ
D n = tot suc n

Idx : (ℕ → ℕ) → ℕ → Set
Idx r n = Σ ℕ λ k → Σ (k < n) λ _ → Fin (r k)

private
  step : ∀ {r n} → Idx (λ k → r (suc k)) n → Idx r (suc n)
  step (k , lt , i) = suc k , s≤s lt , i

decode : ∀ r n → Fin (tot r n) → Idx r n
decode r (suc n) c = dec (splitAt (r 0) c)
  where
  dec : Fin (r 0) ⊎ Fin (tot (λ k → r (suc k)) n) → Idx r (suc n)
  dec (inj₁ i) = 0 , s≤s z≤n , i
  dec (inj₂ e) = step (decode (λ k → r (suc k)) n e)

private
  pos′ : ∀ r n → Idx r n → Fin (tot r n)
  pos′ r n (k , lt , i) = pos r n k lt i

  pos′-step : ∀ r n x → pos′ r (suc n) (step x) ≡ r 0 ↑ʳ pos′ (λ k → r (suc k)) n x
  pos′-step r n (k , lt , i) = P.refl

pos-decode : ∀ r n c → pos′ r n (decode r n c) ≡ c
pos-decode r (suc n) c with splitAt (r 0) c in eq
... | inj₁ i = P.trans (P.cong (Fin.join (r 0) _) (P.sym eq)) (join-splitAt (r 0) _ c)
... | inj₂ e = P.trans (pos′-step r n (decode (λ k → r (suc k)) n e))
  (P.trans (P.cong (r 0 ↑ʳ_) (pos-decode (λ k → r (suc k)) n e))
  (P.trans (P.cong (Fin.join (r 0) _) (P.sym eq)) (join-splitAt (r 0) _ c)))

decode-pos : ∀ r n k lt i → decode r n (pos r n k lt i) ≡ (k , lt , i)
decode-pos r (suc n) zero (s≤s z≤n) i with splitAt (r 0) (i ↑ˡ tot (λ k → r (suc k)) n) | splitAt-↑ˡ (r 0) i (tot (λ k → r (suc k)) n)
... | .(inj₁ i) | P.refl = P.refl
decode-pos r (suc n) (suc k) (s≤s lt) i with splitAt (r 0) (r 0 ↑ʳ pos (λ k → r (suc k)) n k lt i)
                                           | splitAt-↑ʳ (r 0) (tot (λ k → r (suc k)) n) (pos (λ k → r (suc k)) n k lt i)
... | .(inj₂ (pos (λ k → r (suc k)) n k lt i)) | P.refl = P.cong step (decode-pos (λ k → r (suc k)) n k lt i)

-- The parts of an index: degree k, exponent i of u, exponent k − i of v.
kOf iOf jOf : ∀ {n} → Fin (D n) → ℕ
kOf {n} c = proj₁ (decode suc n c)
iOf {n} c = toℕ (proj₂ (proj₂ (decode suc n c)))
jOf {n} c = kOf {n} c ∸ iOf {n} c

kOf< : ∀ {n} (c : Fin (D n)) → kOf {n} c < n
kOf< {n} c = proj₁ (proj₂ (decode suc n c))

ij≡k : ∀ {n} (c : Fin (D n)) → iOf {n} c + jOf {n} c ≡ kOf {n} c
ij≡k {n} c = NP.m+[n∸m]≡n (NP.≤-pred (FinP.toℕ<n (proj₂ (proj₂ (decode suc n c)))))

-- Two indices with the same (k, i) are equal.
index-unique : ∀ {n} (c c′ : Fin (D n)) → kOf {n} c ≡ kOf {n} c′ → iOf {n} c ≡ iOf {n} c′ → c ≡ c′
index-unique {n} c c′ ek ei = P.trans (P.sym (pos-decode suc n c)) (P.trans (go (decode suc n c) (decode suc n c′) ek ei)
  (pos-decode suc n c′))
  where
  go : ∀ (x y : Σ ℕ λ k → Σ (k < n) λ _ → Fin (suc k)) → proj₁ x ≡ proj₁ y →
       toℕ (proj₂ (proj₂ x)) ≡ toℕ (proj₂ (proj₂ y)) → pos′ suc n x ≡ pos′ suc n y
  go (k , lt , i) (.k , lt′ , i′) P.refl e = P.cong₂ (pos suc n k) (NP.<-irrelevant lt lt′) (toℕ-injective e)

-- The index of (k, i).
index : ∀ {n} k i → k < n → i ≤ k → Fin (D n)
index {n} k i lt le = pos suc n k lt (fromℕ< (s≤s le))

kOf-index : ∀ {n} k i lt le → kOf {n} (index k i lt le) ≡ k
kOf-index {n} k i lt le = P.cong proj₁ (decode-pos suc n k lt (fromℕ< (s≤s le)))

iOf-index : ∀ {n} k i lt le → iOf {n} (index k i lt le) ≡ i
iOf-index {n} k i lt le = P.trans (P.cong (λ x → toℕ (proj₂ (proj₂ x))) (decode-pos suc n k lt (fromℕ< (s≤s le))))
  (toℕ-fromℕ< (s≤s le))

D-suc : ∀ n → D (suc n) ≡ D n + suc n
D-suc n = P.trans (tot-Σ< suc (suc n)) (P.cong (_+ suc n) (P.sym (tot-Σ< suc n)))

------------------------------------------------------------------------
-- Coordinates and the expansion of homogeneous elements.

crd : ∀ n → T.Carrier → Fin (D n) → F′
crd n X c = cf X (kOf {n} c) (iOf {n} c) (jOf {n} c)

monoC : ∀ n → Fin (D n) → T.Carrier
monoC n c = mono (iOf {n} c) (jOf {n} c)

-- The coordinates of a monomial form a unit vector.
crd-mono-same : ∀ n c → crd n (monoC n c) c ≡ 𝟙
crd-mono-same n c = P.subst (λ z → cf (monoC n c) z (iOf {n} c) (jOf {n} c) ≡ 𝟙) (ij≡k {n} c) (mono-hit (iOf {n} c) (jOf {n} c))

crd-mono-other : ∀ n c c′ → c ≢ c′ → crd n (monoC n c) c′ ≡ 𝟘
crd-mono-other n c c′ ne = mono-miss (iOf {n} c) (jOf {n} c) (kOf {n} c′) (iOf {n} c′) (jOf {n} c′)
  λ { (e₁ , e₂ , e₃) → ne (index-unique {n} c c′ (P.trans (P.sym (ij≡k {n} c)) (P.sym e₁)) (P.sym e₂)) }

private
  open import Curves.RowNullDet Fld using (sum-single)

  -- jOf of an index with (k, i) = (i + j, i) is j.
  jOf-at : ∀ {n} (c : Fin (D n)) {k i j} → kOf {n} c ≡ k → iOf {n} c ≡ i → i + j ≡ k → jOf {n} c ≡ j
  jOf-at c {k} {i} {j} ek ei e = P.trans (P.cong₂ _∸_ ek ei) (P.trans (P.cong (_∸ i) (P.sym e)) (NP.m+n∸m≡n i j))

private
  term : ∀ n → T.Carrier → ℕ → ℕ → ℕ → Fin (D n) → F′
  term n X k i j c = crd n X c ⊗ cf (monoC n c) k i j

  expand-miss : ∀ n X → Graded X → ∀ k i j → i + j ≢ k → sumF (term n X k i j) ≡ cf X k i j
  expand-miss n X h k i j ne = P.trans (SF.sum-zero zero-c) (P.sym (graded-off h k i j ne))
    where
    zero-c : ∀ c → term n X k i j c ≡ 𝟘
    zero-c c = P.trans (P.cong (crd n X c ⊗_) (mono-miss (iOf {n} c) (jOf {n} c) k i j λ { (e₁ , e₂ , e₃) →
        ne (P.trans (P.cong₂ _+_ e₂ e₃) (P.sym e₁)) })) (Fd.zeroʳ (crd n X c))

  expand-hit : ∀ n X k (lt : k < n) i j → i + j ≡ k → sumF (term n X k i j) ≡ cf X k i j
  expand-hit n X k lt i j e = P.trans (sum-single (term n X k i j) c₀ other) (P.trans (P.cong₂ _⊗_ crd₀ hit) (Fd.*-identityʳ _))
    where
    le : i ≤ k
    le = P.subst (i ≤_) e (NP.m≤m+n i j)
    c₀ : Fin (D n)
    c₀ = index {n} k i lt le
    kc₀ : kOf {n} c₀ ≡ k
    kc₀ = kOf-index {n} k i lt le
    ic₀ : iOf {n} c₀ ≡ i
    ic₀ = iOf-index {n} k i lt le
    jc₀ : jOf {n} c₀ ≡ j
    jc₀ = jOf-at {n} c₀ kc₀ ic₀ e
    crd₀ : crd n X c₀ ≡ cf X k i j
    crd₀ = P.trans (P.cong (λ k′ → cf X k′ (iOf {n} c₀) (jOf {n} c₀)) kc₀) (P.cong₂ (cf X k) ic₀ jc₀)
    hit : cf (monoC n c₀) k i j ≡ 𝟙
    hit = P.trans (P.cong₂ (λ i′ j′ → cf (mono i′ j′) k i j) ic₀ jc₀) (P.subst (λ z → cf (mono i j) z i j ≡ 𝟙) e (mono-hit i j))
    other : ∀ c → c ≢ c₀ → term n X k i j c ≡ 𝟘
    other c ne = P.trans (P.cong (crd n X c ⊗_) (mono-miss (iOf {n} c) (jOf {n} c) k i j λ { (e₁ , e₂ , e₃) →
        ne (index-unique {n} c c₀ (P.trans (P.trans (P.sym (ij≡k {n} c)) (P.sym e₁)) (P.sym kc₀)) (P.trans (P.sym e₂) (P.sym ic₀))) }))
      (Fd.zeroʳ (crd n X c))

  expand-at : ∀ n X → Graded X → ∀ k → k < n → ∀ i j → sumF (term n X k i j) ≡ cf X k i j
  expand-at n X h k lt i j = case (i + j NP.≟ k)
    where
    case : Dec (i + j ≡ k) → sumF (term n X k i j) ≡ cf X k i j
    case (yes e) = expand-hit n X k lt i j e
    case (no ne) = expand-miss n X h k i j ne

expand : ∀ n X → Graded X → LT._≈[_]_ M X n (sumT (λ c → κ (crd n X c) T.* monoC n c))
expand n X h = ≈-cf λ k lt i j → P.sym (P.trans (cf-sum (λ c → κ (crd n X c) T.* monoC n c) k i j) (P.trans
  (SF.sum-cong {D n} {λ c → cf (κ (crd n X c) T.* monoC n c) k i j} {term n X k i j}
    (λ c → cf-κ (crd n X c) (monoC n c) k i j)) (expand-at n X h k lt i j)))

------------------------------------------------------------------------
-- The constant term ε X = cf X 0 0 0 is a ring map.

ε : T.Carrier → F′
ε X = cf X 0 0 0

private
  module Hd {c ℓ} (A : CommutativeRing c ℓ) where
    open CommutativeRing A hiding (zero)
    open LR A using (coeff; coeff-+; coeff-·; _*ₚ_; _+ₚ_; const)
    hd* : ∀ p q → coeff (p *ₚ q) 0 ≈ coeff p 0 * coeff q 0
    hd* [] q = sym (zeroˡ _)
    hd* (x ∷ p) q = trans (coeff-+ (LR._·_ A x q) (0# ∷ p *ₚ q) 0) (trans (+-cong (coeff-· x q 0) refl) (+-identityʳ _))
  module D₀ = Hd Ring
  module D₁ = Hd (Multi 1)
  module D₂ = Hd M

ε-* : ∀ X Y → ε (X T.* Y) ≡ ε X ⊗ ε Y
ε-* X Y = P.trans (L₀.at (L₁.at (D₂.hd* X Y) 0) 0)
  (P.trans (L₀.at (D₁.hd* (L₂.coeff X 0) (L₂.coeff Y 0)) 0) (D₀.hd* (L₁.coeff (L₂.coeff X 0) 0) (L₁.coeff (L₂.coeff Y 0) 0)))

ε-hom : IsRingHomomorphism (CommutativeRing.rawRing (LR.polyRing M)) Fd.rawRing ε
ε-hom = Mk.isRingHom
  where module Mk = MkHom (LR.polyRing M) Fld ε (λ e → cf-≈ₚ e 0 0 0) (λ X Y → cf-+ X Y 0 0 0) ε-* P.refl

ε-pow : ∀ X n → ε (X ^ n) ≡ ε X ^ᶠ n
ε-pow X zero = P.refl
ε-pow X (suc n) = P.trans (ε-* X (X ^ n)) (P.cong (ε X ⊗_) (ε-pow X n))

-- A homogeneous element without constant term lies in t·T, and its s-th power vanishes.
private
  low-0 : ∀ {X} → Graded X → ε X ≡ 𝟘 → L₁._≈ₚ_ (L₂.coeff X 0) M.0#
  low-0 {X} h e = L₁.coeffs λ i → L₀.coeffs λ j → go i j
    where
    go : ∀ i j → cf X 0 i j ≡ 𝟘
    go zero zero = e
    go zero (suc j) = graded-off h 0 0 (suc j) (λ ())
    go (suc i) j = graded-off h 0 (suc i) j (λ ())

-- tX: shifting by one degree of t.
t-split : ∀ {X} → L₁._≈ₚ_ (L₂.coeff X 0) M.0# → L₂._≈ₚ_ X (M.0# ∷ L₂.tl X)
t-split {X} e = L₂.≈-trans (L₂.split X) (L₂.cons-cong e L₂.≈-refl)

low-pow : ∀ {X} → Graded X → ε X ≡ 𝟘 → ∀ n → LT._≈[_]_ M (X ^ n) n T.0#
low-pow h e zero = LT.agree λ k ()
low-pow {X} h e (suc n) = LT.agree go
  where
  sp : L₂._≈ₚ_ (X ^ suc n) (M.0# ∷ (L₂.tl X T.* X ^ n))
  sp = L₂.≈-trans (L₂.*-congˡ (X ^ n) (t-split {X} (low-0 {X} h e))) (L₂.shift-* (L₂.tl X) (X ^ n))
  rest : LT._≈[_]_ M (L₂.tl X T.* X ^ n) n T.0#
  rest = LT.trans′ M {n} (LT.*-cong′ M n (LT.refl′ M {n} {L₂.tl X}) (low-pow {X} h e n)) (LT.lift M {n} (L₂.*-zeroʳ (L₂.tl X)))
  go : ∀ k → k < suc n → L₁._≈ₚ_ (L₂.coeff (X ^ suc n) k) (L₂.coeff T.0# k)
  go zero _ = L₂.at sp 0
  go (suc k) (s≤s lt) = L₁.≈-trans (L₂.at sp (suc k)) (LT.low rest k lt)

------------------------------------------------------------------------
-- At a point of the curve, g has no constant term.

module AtPoint (on : b ^ᶠ m ≡ eval f a) where

  private
    εX₀ : ε X₀ ≡ a
    εX₀ = P.trans (cf-+ (κ a) (t· u) 0 0 0) (Fd.+-identityʳ a)

    εY₀ : ε Y₀ ≡ b
    εY₀ = P.trans (cf-+ (κ b) (t· v) 0 0 0) (Fd.+-identityʳ b)

  -- ε (p(a + tu)) = p(a).
  ε-φ : ∀ p → ε (φT p) ≡ eval p a
  ε-φ [] = P.refl
  ε-φ (c ∷ p) = P.trans (cf-+ (κ c) (X₀ T.* φT p) 0 0 0)
    (P.cong (c ⊕_) (P.trans (ε-* X₀ (φT p)) (P.cong₂ _⊗_ εX₀ (ε-φ p))))

  ε-g : ε g ≡ 𝟘
  ε-g = P.trans (cf-+ (Y₀ ^ m) (T.- φT f) 0 0 0) (P.trans (P.cong₂ _⊕_ (P.trans (ε-pow Y₀ m) (P.cong (_^ᶠ m) εY₀))
          (P.trans (IsRingHomomorphism.-‿homo ε-hom (φT f)) (P.cong ⊖_ (ε-φ f))))
        (P.trans (P.cong (_⊕ (⊖ eval f a)) on) (Fd.-‿inverseʳ (eval f a))))

  private
    g-split : ∀ X → L₂._≈ₚ_ (g T.* X) (M.0# ∷ (L₂.tl g T.* X))
    g-split X = L₂.≈-trans (L₂.*-congˡ X (t-split {g} (low-0 {g} g-graded ε-g))) (L₂.shift-* (L₂.tl g) X)

  -- g·X mod tⁿ⁺¹ depends only on X mod tⁿ.
  g-shift : ∀ {n X Y} → LT._≈[_]_ M X n Y → LT._≈[_]_ M (g T.* X) (suc n) (g T.* Y)
  g-shift {n} {X} {Y} e = LT.agree go
    where
    rest : LT._≈[_]_ M (L₂.tl g T.* X) n (L₂.tl g T.* Y)
    rest = LT.*-cong′ M n (LT.refl′ M {n} {L₂.tl g}) e
    go : ∀ k → k < suc n → L₁._≈ₚ_ (L₂.coeff (g T.* X) k) (L₂.coeff (g T.* Y) k)
    go zero _ = L₁.≈-trans (L₂.at (g-split X) 0) (L₁.≈-sym (L₂.at (g-split Y) 0))
    go (suc k) (s≤s lt) = L₁.≈-trans (L₂.at (g-split X) (suc k)) (L₁.≈-trans (LT.low rest k lt) (L₁.≈-sym (L₂.at (g-split Y) (suc k))))

  private
    g-shift-pred : ∀ n {X Y} → LT._≈[_]_ M X (pred n) Y → LT._≈[_]_ M (g T.* X) n (g T.* Y)
    g-shift-pred zero e = LT.agree λ k ()
    g-shift-pred (suc n) e = g-shift e

  --------------------------------------------------------------------
  -- The matrix B : F^D(s−1) → F^D(s) of the multiples of g.

  B : Fin (D s) → Fin (D (pred s)) → F′
  B a c = crd s (g T.* monoC (pred s) c) a

  g-coords : ∀ W → Graded W → ∀ a → crd s (g T.* W) a ≡ sumF (λ c → B a c ⊗ crd (pred s) W c)
  g-coords W h a = P.trans (cf-≈ (g-shift-pred s (expand (pred s) W h)) k (kOf< {s} a) i j)
    (P.trans (cf-≈ (dist (λ c → crd (pred s) W c) (monoC (pred s))) k (kOf< {s} a) i j)
    (P.trans (cf-sum (λ c → κ (crd (pred s) W c) T.* (g T.* monoC (pred s) c)) k i j)
      (SF.sum-cong {D (pred s)} {λ c → cf (κ (crd (pred s) W c) T.* (g T.* monoC (pred s) c)) k i j} {λ c → B a c ⊗ crd (pred s) W c}
        λ c → P.trans (cf-κ (crd (pred s) W c) (g T.* monoC (pred s) c) k i j) (Fd.*-comm (crd (pred s) W c) (B a c)))))
    where
    k = kOf {s} a
    i = iOf {s} a
    j = jOf {s} a
    open import Algebra.Properties.Semiring.Sum T.semiring using (*-distribˡ-sum)
    import Algebra.Properties.CommutativeSemigroup T.*-commutativeSemigroup as CS
    dist : ∀ (w : Fin (D (pred s)) → F′) (Z : Fin (D (pred s)) → T.Carrier) →
           g T.* sumT (λ c → κ (w c) T.* Z c) T.≈ sumT (λ c → κ (w c) T.* (g T.* Z c))
    dist w Z = T.trans (*-distribˡ-sum g (λ c → κ (w c) T.* Z c)) (ST.sum-cong (λ c → CS.x∙yz≈y∙xz g (κ (w c)) (Z c)))

  -- The coordinates of an equation x = y + g·W in Q = T₀/(g).
  Q-coords : ∀ {x y} (e : x Q.≈ y) → ∀ a → crd s (proj₁ x) a ≡ crd s (proj₁ y) a ⊕ sumF (λ c → B a c ⊗ crd (pred s) (proj₁ (MQ.witness e)) c)
  Q-coords {x} {y} e a = P.trans (cf-≈ (MQ.equation e) (kOf {s} a) (kOf< {s} a) (iOf {s} a) (jOf {s} a))
    (P.trans (cf-+ (proj₁ y) (g T.* proj₁ (MQ.witness e)) (kOf {s} a) (iOf {s} a) (jOf {s} a))
      (P.cong (crd s (proj₁ y) a ⊕_) (g-coords (proj₁ (MQ.witness e)) (proj₂ (MQ.witness e)) a)))
