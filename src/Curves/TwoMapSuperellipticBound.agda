{-# OPTIONS --safe --without-K #-}
-- The number of affine points of y^m = f(x) over F_q, q = s²:
--
--     N_affine + 1 ≤ q + (2g+1)·s,     2g = (m−1)(d−1).
--
-- Hypotheses (nothing else is assumed): F = Fin q a field; m ≥ 1; f = X^d + f₀ monic of degree d > 0;
-- gcd(m, d) = 1; p prime with p = 0 in F; s = p^e; q = s²; s > (g+1)². f need not be squarefree; g is the genus
-- of the semigroup ⟨m,d⟩. No lower bound and no statement about zeta functions follows.
--
-- Results. `bound` (injective families of solutions) and `affine-bound` (the enumerated list of all solutions).
--
-- Proof. `Curves.TwoMapSuperelliptic` gives the ring F[x,y]/(y^m − f) and its pole order. Here the first
-- k + 1 − g monomials x^a y^j with am + jd ≤ k, ordered by weight (`Curves.SemigroupCount.enum`), form the pole
-- space bases, and a solution (x, y) gives the F-point v ↦ Σ_j v_j(x) y^j. `Curves.TwoMapBound.bound` does the rest.
--
-- Source: E. Bombieri, Séminaire Bourbaki 1972/73, Exp. 430,
-- https://www.numdam.org/item/SB_1972-1973__15__234_0/ ; Stichtenoth, GTM 254, Theorem 5.2.3.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _∸_; _<_; _≤_; _^_)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)

module Curves.TwoMapSuperellipticBound {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d) (cop : Coprime (suc m′) d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; 0#; 1#; Poly; module _∣_; _∣_)
open import Algebra.Polynomial.DegreeBound isField as DB using (below)
open import Curves.TwoMapSuperelliptic isField inverse nontrivial m′ d d>0 cop f₀ f₀-below
import Curves.SemigroupCount (suc m′) d (Data.Nat.Base.s≤s Data.Nat.Base.z≤n) d>0 cop as S
open S using (g; W) public
open import Data.Nat.Base using (zero; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (zero; suc; toℕ; fromℕ<; inject≤; cast; fromℕ; inject₁)
open import Data.Fin.Properties using (_≟_; toℕ<n; toℕ-fromℕ<; inject≤-injective; any?; suc-injective; toℕ-injective; toℕ-inject≤; toℕ-cast; toℕ-fromℕ; toℕ-inject₁)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Product.Properties using (,-injective)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length; lookup; filter; allFin; cartesianProduct)
import Data.List.Properties as LP
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.List.Relation.Unary.AllPairs as AP
import Data.List.Relation.Unary.AllPairs.Properties as APP
open import Data.List.Relation.Unary.Any using (here; index)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-lookup)
open import Data.List.Relation.Unary.Any.Properties using (lookup-index)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.Unique.Propositional.Properties as UP
open import Relation.Nullary using (¬_; yes; no; Dec)
open import Algebra.Polynomial.Degree isField _≟_ using (Degree; degree-at; leading; degree-cong)
open import Relation.Binary.PropositionalEquality as P using (refl)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Curves.WeightedBasisValuation using (Valuation)
import Curves.TwoMapBound as TwoMap

private
  m : ℕ
  m = suc m′
  F : CommutativeRing _ _
  F = record { isCommutativeRing = isField }
  module F = CommutativeRing F
  module PR = CommutativeRing polyRing
  module R = CommutativeRing R

open import Algebra.Properties.Ring F.ring using (-‿distribˡ-*)
open import Algebra.Properties.Monoid.Sum F.+-monoid using () renaming (sum to sumF)
open import Algebra.Properties.Monoid.Sum R.+-monoid using () renaming (sum to sumR)
open import Algebra.Properties.CommutativeMonoid.Sum F.+-commutativeMonoid using (∑-distrib-+)
open import Algebra.Properties.Semiring.Sum F.semiring using (*-distribˡ-sum; *-distribʳ-sum)
open import Algebra.Properties.Semiring.Exp F.semiring using () renaming (_^_ to _^ᶠ_)
open import Algebra.Properties.Semiring.Mult F.semiring using () renaming (_×_ to _×ᶠ_)
open import Algebra.Properties.Semiring.Mult R.semiring using () renaming (_×_ to _×ᴿ_)
open import Algebra.Properties.Semiring.Exp R.semiring using () renaming (_^_ to _^ᴿ_)
import Curves.FinSumHom F.+-monoid as SF

------------------------------------------------------------------------
-- The field inside the coordinate ring.

ι : Fin (suc N) → V
ι a = const a • 1v

private
  zeroc : const 𝟘 ≈ₚ []
  zeroc = coeffs λ { zero → refl ; (suc i) → refl }

  act-const : ∀ c v → act (c • 1v) v ≋ c • v
  act-const c v j = PR.trans (act-comm (c • 1v) v j)
    (PR.trans (Linear.scale (act-linear v) c 1v j) (*-congʳ c (act-one v j)))

ι-hom : IsRingHomomorphism F.rawRing R.rawRing ι
ι-hom = record
  { isSemiringHomomorphism = record
    { isNearSemiringHomomorphism = record
      { +-isMonoidHomomorphism = record
        { isMagmaHomomorphism = record
          { isRelHomomorphism = record { cong = λ { refl j → PR.refl } }
          ; homo = λ a b j → *-distribʳ (const a) (const b) (1v j) }
        ; ε-homo = λ j → zero-* (1v j) zeroc }
      ; *-homo = λ a b j → PR.sym (PR.trans (act-const (const a) (ι b) j)
          (PR.trans (PR.sym (*-assoc (const a) (const b) (1v j))) (*-congˡ (1v j) (PR.trans (*-comm (const a) (const b))
            (PR.trans (*-const (const b) a) (cons-cong refl PR.refl)))))) }
    ; 1#-homo = λ j → *-identityˡ (1v j) }
  ; -‿homo = λ a j → neg* (const a) (1v j) }
  where
  neg* : ∀ p q → (-ₚ p) *ₚ q ≈ₚ -ₚ (p *ₚ q)
  neg* p q = PR.trans (*-comm (-ₚ p) q) (PR.trans (*-neg q p) (neg-cong (*-comm q p)))

1≉0 : ¬ (1v ≋ 0v)
1≉0 h = nontrivial (at (h zero) 0)

------------------------------------------------------------------------
-- Monomials x^a y^j.

mono : ℕ → Fin m → V
mono a j = sh a (const 𝟙) • e j

private
  e-same : ∀ j → e j j ≡ const 𝟙
  e-same j with j ≟ j
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne refl)

  e-other : ∀ j c → c ≢ j → e j c ≡ []
  e-other j c ne with c ≟ j
  ... | yes q = ⊥-elim (ne q)
  ... | no _ = refl

Nm-mono : ∀ a j → Nm (mono a j) ≈ₚ sh (toℕ j * d + a * m) (const 𝟙)
Nm-mono a j = PR.trans (sumP-single (term (mono a j)) j others) here′
  where
  others : ∀ c → c ≢ j → term (mono a j) c ≈ₚ []
  others c ne = PR.trans (sh-cong (toℕ c * d) (σ-cong (PR.trans (*-congʳ (sh a (const 𝟙)) (PR.reflexive (e-other j c ne)))
    (*-zeroʳ (sh a (const 𝟙)))))) (sh-[] (toℕ c * d))
  here′ : term (mono a j) j ≈ₚ sh (toℕ j * d + a * m) (const 𝟙)
  here′ = PR.trans (sh-cong (toℕ j * d) (PR.trans (σ-cong (PR.trans (*-congʳ (sh a (const 𝟙)) (PR.reflexive (e-same j)))
      (*-identityʳ (sh a (const 𝟙)))))
    (PR.trans (σ-shd a (const 𝟙)) (sh-cong (a * m) (σ-const 𝟙)))))
    (PR.reflexive (sh-sh (toℕ j * d) (a * m) (const 𝟙)))

private
  δ : ℕ → ℕ → Fin (suc N)
  δ n t = coeff (sh n (const 𝟙)) t

  δ-same : ∀ n → δ n n ≡ 𝟙
  δ-same n = P.trans (P.cong (δ n) (P.sym (NP.+-identityʳ n))) (sh-coeff n (const 𝟙) 0)

  δ-other : ∀ n t → t ≢ n → δ n t ≡ 𝟘
  δ-other n t ne with δ n t ≟ 𝟘
  ... | yes z = z
  ... | no nz with sh-split n (const 𝟙) t nz
  ...   | zero , q , _ = ⊥-elim (ne (P.trans q (NP.+-identityʳ n)))
  ...   | suc k , _ , v = ⊥-elim (nz v)

------------------------------------------------------------------------
-- The elements of ⟨m,d⟩ below K.

open import Curves.SemigroupMembership m d (s≤s z≤n) cop using (In; in?)
open import Curves.SemigroupSum using (sumTo)

private
  lookup-injective : ∀ {a} {A : Set a} {xs : List A} → Unique xs → ∀ i j → lookup xs i ≡ lookup xs j → i ≡ j
  lookup-injective (h ∷ u) zero zero q = refl
  lookup-injective (h ∷ u) zero (suc j) q = ⊥-elim (All.lookup h (∈-lookup j) q)
  lookup-injective (h ∷ u) (suc i) zero q = ⊥-elim (All.lookup h (∈-lookup i) (P.sym q))
  lookup-injective (h ∷ u) (suc i) (suc j) q = P.cong suc (lookup-injective u i j q)

  enum-sound : ∀ K → All (λ n → n < K × In n) (S.enum K)
  enum-sound zero = []
  enum-sound (suc K) with in? K
  ... | yes h = AllP.++⁺ (All.map (λ { (lt , i) → NP.m≤n⇒m≤1+n lt , i }) (enum-sound K)) ((NP.n<1+n K , h) ∷ [])
  ... | no _ = AllP.++⁺ (All.map (λ { (lt , i) → NP.m≤n⇒m≤1+n lt , i }) (enum-sound K)) []

  enum-sorted : ∀ K → AllPairs _<_ (S.enum K)
  enum-sorted zero = []
  enum-sorted (suc K) with in? K
  ... | yes h = APP.++⁺ (enum-sorted K) ([] ∷ []) (All.map (λ { (lt , _) → lt ∷ [] }) (enum-sound K))
  ... | no _ = APP.++⁺ (enum-sorted K) [] (All.map (λ _ → []) (enum-sound K))

  enum-complete : ∀ K n → n < K → In n → n ∈ S.enum K
  enum-complete (suc K) n (s≤s le) h with in? K | NP.m≤n⇒m<n∨m≡n le
  ... | yes _ | inj₁ lt = ∈-++⁺ˡ (enum-complete K n lt h)
  ... | yes _ | inj₂ refl = ∈-++⁺ʳ (S.enum K) (here refl)
  ... | no _ | inj₁ lt = ∈-++⁺ˡ (enum-complete K n lt h)
  ... | no ¬h | inj₂ refl = ⊥-elim (¬h h)

  -- There are at least K − g elements below K, and exactly K − g once K ≥ 2g.
  gaps-mono : ∀ {a b} → a ≤ b → S.gaps a ≤ S.gaps b
  gaps-mono {a} {zero} z≤n = NP.≤-refl
  gaps-mono {a} {suc b} le with NP.m≤n⇒m<n∨m≡n le
  ... | inj₁ (s≤s lt) = NP.≤-trans (gaps-mono lt) (NP.m≤m+n (S.gaps b) (S.γ b))
  ... | inj₂ refl = NP.≤-refl

  gaps≤g : ∀ K → S.gaps K ≤ g
  gaps≤g K with W NP.≤? K
  ... | yes le = NP.≤-reflexive (S.gaps-stable K le)
  ... | no ¬le = gaps-mono (NP.<⇒≤ (NP.≰⇒> ¬le))

  length≡ : ∀ K → length (S.enum K) ≡ K ∸ S.gaps K
  length≡ K = P.trans (S.length-enum K) (P.trans (P.sym (NP.m+n∸n≡m (S.elems K) (S.gaps K)))
    (P.cong (_∸ S.gaps K) (S.elems+gaps K)))

  enough : ∀ k → suc k ∸ g ≤ length (S.enum (suc k))
  enough k = P.subst (suc k ∸ g ≤_) (P.sym (length≡ (suc k))) (NP.∸-monoʳ-≤ (suc k) (gaps≤g (suc k)))

  exact : ∀ k → g + g ≤ suc k → length (S.enum (suc k)) ≡ suc k ∸ g
  exact k le = P.trans (length≡ (suc k)) (P.cong (suc k ∸_) (S.gaps-stable (suc k) (P.subst (_≤ suc k) S.genus-twice le)))

  -- The weight of the i-th basis monomial of level k.
  weight : ∀ k → Fin (suc k ∸ g) → ℕ
  weight k i = lookup (S.enum (suc k)) (inject≤ i (enough k))

  weight-good : ∀ k i → weight k i < suc k × In (weight k i)
  weight-good k i = All.lookup (enum-sound (suc k)) (∈-lookup (inject≤ i (enough k)))

  weight-injective : ∀ k i j → weight k i ≡ weight k j → i ≡ j
  weight-injective k i j q = inject≤-injective (enough k) (enough k) i j
    (lookup-injective (AP.map NP.<⇒≢ (enum-sorted (suc k))) _ _ q)

  weight-onto : ∀ k → g + g ≤ suc k → ∀ n → n < suc k → In n → Σ (Fin (suc k ∸ g)) λ i → weight k i ≡ n
  weight-onto k le n lt h = cast (exact k le) (index here∈) , P.trans (P.cong (lookup (S.enum (suc k))) same) (P.sym (lookup-index here∈))
    where
    here∈ = enum-complete (suc k) n lt h
    same : inject≤ (cast (exact k le) (index here∈)) (enough k) ≡ index here∈
    same = toℕ-injective (P.trans (toℕ-inject≤ _ (enough k)) (toℕ-cast (exact k le) (index here∈)))

  exponent : ∀ {n} → In n → Σ ℕ λ a → Σ (Fin m) λ j → toℕ j * d + a * m ≡ n
  exponent (j , j<m , a , q) = a , fromℕ< j<m , P.trans (P.cong (λ t → t * d + a * m) (toℕ-fromℕ< j<m)) (P.trans (NP.+-comm (j * d) (a * m)) q)

------------------------------------------------------------------------
-- Pole spaces.

private
  monomial : ∀ {n} → In n → V
  monomial h = mono (proj₁ (exponent h)) (proj₁ (proj₂ (exponent h)))

  Nm-monomial : ∀ {n} (h : In n) → Nm (monomial h) ≈ₚ sh n (const 𝟙)
  Nm-monomial h = PR.trans (Nm-mono (proj₁ (exponent h)) (proj₁ (proj₂ (exponent h))))
    (PR.reflexive (P.cong (λ t → sh t (const 𝟙)) (proj₂ (proj₂ (exponent h)))))

  w : ∀ k → Fin (suc k ∸ g) → V
  w k i = monomial (proj₂ (weight-good k i))

  Nm-w : ∀ k i → Nm (w k i) ≈ₚ sh (weight k i) (const 𝟙)
  Nm-w k i = Nm-monomial (proj₂ (weight-good k i))

  Nm-degree-w : ∀ k i → Degree (Nm (w k i)) (weight k i)
  Nm-degree-w k i = degree-cong (PR.sym (Nm-w k i)) (degree-at (λ z → nontrivial (P.trans (P.sym (δ-same (weight k i))) z))
    (λ n lt → δ-other (weight k i) n (λ q → NP.<-irrefl (P.sym q) lt)))

  w-nonzero : ∀ k i → ¬ (w k i ≋ 0v)
  w-nonzero k i h = leading (Nm-degree-w k i) (at (PR.trans (Nm-cong h) (sumP-zero (term 0v) (λ j → sh-[] (toℕ j * d)))) (weight k i))

  ν-w : ∀ k i → ν (w k i) ≡ weight k i
  ν-w k i = ν-degree (w k i) (Nm-degree-w k i)

  w-order : ∀ k i → ν (w k i) ≤ k
  w-order k i = P.subst (_≤ k) (P.sym (ν-w k i)) (NP.≤-pred (proj₁ (weight-good k i)))

  w-distinct : ∀ k i j → ν (w k i) ≡ ν (w k j) → i ≡ j
  w-distinct k i j q = weight-injective k i j (P.trans (P.sym (ν-w k i)) (P.trans q (ν-w k j)))

  -- Coefficient t of the norm of Σ a_i w_i.
  coeff-combo : ∀ {n} (a : Fin n → Fin (suc N)) (v : Fin n → V) t →
    coeff (Nm (sumR (λ i → R._*_ (ι (a i)) (v i)))) t ≡ sumF (λ i → a i ⊗ coeff (Nm (v i)) t)
  coeff-combo {zero} a v t = at (sumP-zero (term 0v) (λ j → sh-[] (toℕ j * d))) t
  coeff-combo {suc n} a v t = P.trans (at (Nm-+ head tail) t) (P.trans (coeff-+ (Nm head) (Nm tail) t)
    (P.cong₂ _⊕_ first (coeff-combo (λ i → a (suc i)) (λ i → v (suc i)) t)))
    where
    head = R._*_ (ι (a zero)) (v zero)
    tail = sumR (λ i → R._*_ (ι (a (suc i))) (v (suc i)))
    scaled : Nm head ≈ₚ const (a zero) *ₚ Nm (v zero)
    scaled = PR.trans (Nm-cong (act-const (const (a zero)) (v zero)))
      (PR.trans (Nm-scale (const (a zero)) (v zero)) (*-congˡ (Nm (v zero)) (σ-const (a zero))))
    first : coeff (Nm head) t ≡ a zero ⊗ coeff (Nm (v zero)) t
    first = P.trans (at (PR.trans scaled (PR.trans (*-comm (const (a zero)) (Nm (v zero))) (*-const (Nm (v zero)) (a zero)))) t)
      (coeff-· (a zero) (Nm (v zero)) t)

  Nm-injective : ∀ u v → (∀ t → coeff (Nm u) t ≡ coeff (Nm v) t) → u ≋ v
  Nm-injective u v h j = coeffs λ a → P.trans (P.sym (Nm-at u j a)) (P.trans (h _) (Nm-at v j a))

  single : ∀ {n} (h : Fin n → Fin (suc N)) c → (∀ i → i ≢ c → h i ≡ 𝟘) → sumF h ≡ h c
  single {suc n} h zero z = P.trans (P.cong (h zero ⊕_) (SF.sum-zero {n} {λ i → h (suc i)} (λ i → z (suc i) (λ ())))) (F.+-identityʳ _)
  single {suc n} h (suc c) z = P.trans (P.cong₂ _⊕_ (z zero (λ ())) (single (λ i → h (suc i)) c (λ i ne → z (suc i) (λ q → ne (suc-injective q))))) (F.+-identityˡ _)

  -- A coefficient function with support in the weights is the sum of its values times the indicators.
  sum-weights : ∀ {n} (wt : Fin n → ℕ) (h : ℕ → Fin (suc N)) t → (∀ i j → wt i ≡ wt j → i ≡ j) →
    (h t ≢ 𝟘 → Σ (Fin n) λ i → wt i ≡ t) → sumF (λ i → h (wt i) ⊗ δ (wt i) t) ≡ h t
  sum-weights {n} wt h t inj onto = go (any? (λ i → wt i NP.≟ t))
    where
    term′ : Fin n → Fin (suc N)
    term′ i = h (wt i) ⊗ δ (wt i) t
    off : ∀ i → wt i ≢ t → term′ i ≡ 𝟘
    off i ne = P.trans (P.cong (h (wt i) ⊗_) (δ-other (wt i) t (λ r → ne (P.sym r)))) (F.zeroʳ (h (wt i)))
    go : Dec (Σ (Fin n) λ i → wt i ≡ t) → sumF term′ ≡ h t
    go (yes (c , q)) = P.trans (single term′ c (λ i ne → off i (λ r → ne (inj i c (P.trans r (P.sym q))))))
      (P.trans (P.cong (h (wt c) ⊗_) (P.trans (P.cong (δ (wt c)) (P.sym q)) (δ-same (wt c))))
      (P.trans (F.*-identityʳ (h (wt c))) (P.cong h q)))
    go (no none) = P.trans (SF.sum-zero {n} {term′} (λ i → off i (λ r → none (i , r)))) (P.sym absent)
      where
      absent : h t ≡ 𝟘
      absent with h t ≟ 𝟘
      ... | yes z = z
      ... | no nz = ⊥-elim (none (onto nz))

  -- The norm of an element of order ≤ k is supported on the elements of ⟨m,d⟩ up to k.
  support≤ : ∀ k f t → ν f ≤ k → coeff (Nm f) t ≢ 𝟘 → t < suc k × In t
  support≤ k f t le nz with Nm-support f t nz
  ... | j , e , q = s≤s t≤k , toℕ j , toℕ<n j , e , P.trans (NP.+-comm (e * m) (toℕ j * d)) (P.sym q)
    where
    t≤k : t ≤ k
    t≤k = P.subst (_≤ k) (P.sym q) (NP.≤-trans (ν-monomial f j e (λ z → nz (P.trans (P.cong (coeff (Nm f)) q) (P.trans (Nm-at f j e) z)))) le)

  span : ∀ k f → g + g ≤ suc k → ν f ≤ k →
    Σ (Fin (suc k ∸ g) → Fin (suc N)) λ a → f ≋ sumR (λ i → R._*_ (ι (a i)) (w k i))
  span k f 2g le = a , Nm-injective f _ (λ t → P.sym (P.trans (coeff-combo a (w k) t) (value t)))
    where
    a = λ i → coeff (Nm f) (weight k i)
    value : ∀ t → sumF (λ i → a i ⊗ coeff (Nm (w k i)) t) ≡ coeff (Nm f) t
    value t = P.trans (SF.sum-cong {suc k ∸ g} {λ i → a i ⊗ coeff (Nm (w k i)) t} {λ i → a i ⊗ δ (weight k i) t}
        (λ i → P.cong (a i ⊗_) (at (Nm-w k i) t)))
      (sum-weights (weight k) (coeff (Nm f)) t (weight-injective k)
        (λ nz → weight-onto k 2g t (proj₁ (support≤ k f t le nz)) (proj₂ (support≤ k f t le nz))))

  ν-const : ∀ c → c ≢ 𝟘 → ν (ι c) ≡ 0
  ν-const c c≢0 = ν-degree (ι c) (degree-cong (PR.sym norm) (degree-at c≢0 (λ { (suc n) _ → refl })))
    where
    one : Nm 1v ≈ₚ const 𝟙
    one = PR.trans (Nm-cong (λ j → PR.trans (PR.sym (e0-1 j)) (PR.sym (*-identityˡ (e zero j))))) (Nm-mono 0 zero)
      where
      e0-1 : ∀ j → e zero j ≈ₚ 1v j
      e0-1 zero = PR.refl
      e0-1 (suc j) = PR.refl
    norm : Nm (ι c) ≈ₚ const c
    norm = PR.trans (Nm-scale (const c) 1v) (PR.trans (*-congˡ (Nm 1v) (σ-const c))
      (PR.trans (*-congʳ (const c) one) (PR.trans (*-const (const c) 𝟙) (cons-cong (F.*-identityˡ c) PR.refl))))

module Points = TwoMap isField inverse nontrivial R ι ι-hom 1≉0 valuation ν-const

basis : Points.Basis g
basis = record
  { w = w ; w-nonzero = w-nonzero ; w-order = w-order ; w-distinct = w-distinct ; span = span }

------------------------------------------------------------------------
-- A solution of y^m = f(x) is an F-point of the coordinate ring.

OnCurve : Fin (suc N) × Fin (suc N) → Set
OnCurve (x , y) = y ^ᶠ m ≡ eval f x

module At (x y : Fin (suc N)) (on : OnCurve (x , y)) where
  private
    yp : Fin m → Fin (suc N)
    yp j = y ^ᶠ toℕ j

  ev : V → Fin (suc N)
  ev v = sumF (λ j → eval (v j) x ⊗ yp j)

  private
    ev-cong : ∀ {u v} → u ≋ v → ev u ≡ ev v
    ev-cong {u} {v} h = SF.sum-cong {m} {λ j → eval (u j) x ⊗ yp j} {λ j → eval (v j) x ⊗ yp j}
      (λ j → P.cong (_⊗ yp j) (eval-cong x (h j)))

    ev-+ : ∀ u v → ev (u ⊞ v) ≡ ev u ⊕ ev v
    ev-+ u v = P.trans (SF.sum-cong {m} {λ j → eval ((u ⊞ v) j) x ⊗ yp j} {λ j → (eval (u j) x ⊗ yp j) ⊕ (eval (v j) x ⊗ yp j)}
        (λ j → P.trans (P.cong (_⊗ yp j) (eval-+ (u j) (v j) x)) (F.distribʳ (yp j) (eval (u j) x) (eval (v j) x))))
      (∑-distrib-+ (λ j → eval (u j) x ⊗ yp j) (λ j → eval (v j) x ⊗ yp j))

    ev-scale : ∀ c v → ev (c • v) ≡ eval c x ⊗ ev v
    ev-scale c v = P.trans (SF.sum-cong {m} {λ j → eval ((c • v) j) x ⊗ yp j} {λ j → eval c x ⊗ (eval (v j) x ⊗ yp j)}
        (λ j → P.trans (P.cong (_⊗ yp j) (eval-* c (v j) x)) (F.*-assoc (eval c x) (eval (v j) x) (yp j))))
      (P.sym (*-distribˡ-sum (eval c x) (λ j → eval (v j) x ⊗ yp j)))

    ev-0 : ev 0v ≡ 𝟘
    ev-0 = SF.sum-zero {m} {λ j → eval (0v j) x ⊗ yp j} (λ j → F.zeroˡ (yp j))

    -- Multiplication by y in the ring is multiplication by y at the point, because y^m = f(x).
    ev-mu : ∀ v → ev (mu v) ≡ y ⊗ ev v
    ev-mu v = P.trans (P.cong₂ _⊕_ head tail) (P.sym (P.trans (P.cong (y ⊗_) (sum-last (λ j → eval (v j) x ⊗ yp j)))
      (P.trans (F.distribˡ y _ _) (P.cong (_⊕ (y ⊗ rest)) refl))))
      where
      open import Algebra.Properties.Monoid.Sum F.+-monoid using (sum-init-last)
      L = fromℕ m′
      rest = sumF (λ j → eval (v (inject₁ j)) x ⊗ yp (inject₁ j))
      sum-last : ∀ (h : Fin m → Fin (suc N)) → sumF h ≡ h L ⊕ sumF (λ j → h (inject₁ j))
      sum-last h = P.trans (sum-init-last h) (F.+-comm _ (h L))
      shuffle : ∀ a b → y ⊗ (a ⊗ b) ≡ a ⊗ (y ⊗ b)
      shuffle a b = P.trans (P.sym (F.*-assoc y a b)) (P.trans (P.cong (_⊗ b) (F.*-comm y a)) (F.*-assoc a y b))
      head : eval (f *ₚ v L) x ⊗ yp zero ≡ y ⊗ (eval (v L) x ⊗ yp L)
      head = P.trans (F.*-identityʳ _) (P.trans (eval-* f (v L) x) (P.trans (P.cong (_⊗ eval (v L) x) (P.sym on))
        (P.trans (F.*-comm _ _) (P.sym (P.trans (shuffle (eval (v L) x) (yp L))
          (P.cong (λ n → eval (v L) x ⊗ (y ⊗ (y ^ᶠ n))) (toℕ-fromℕ m′)))))))
      tail : sumF (λ j → eval (v (inject₁ j)) x ⊗ yp (suc j)) ≡ y ⊗ rest
      tail = P.trans (SF.sum-cong {m′} {λ j → eval (v (inject₁ j)) x ⊗ yp (suc j)} {λ j → y ⊗ (eval (v (inject₁ j)) x ⊗ yp (inject₁ j))}
          (λ j → P.trans (P.cong (λ n → eval (v (inject₁ j)) x ⊗ (y ⊗ (y ^ᶠ n))) (P.sym (toℕ-inject₁ j)))
                 (P.sym (shuffle (eval (v (inject₁ j)) x) (yp (inject₁ j))))))
        (P.sym (*-distribˡ-sum y (λ j → eval (v (inject₁ j)) x ⊗ yp (inject₁ j))))

    ev-mu^ : ∀ n v → ev (mu^ n v) ≡ (y ^ᶠ n) ⊗ ev v
    ev-mu^ zero v = P.sym (F.*-identityˡ _)
    ev-mu^ (suc n) v = P.trans (ev-mu (mu^ n v)) (P.trans (P.cong (y ⊗_) (ev-mu^ n v)) (P.sym (F.*-assoc _ _ _)))

    ev-Σ : ∀ {n} (h : Fin n → V) → ev (Σv h) ≡ sumF (λ i → ev (h i))
    ev-Σ {zero} h = ev-0
    ev-Σ {suc n} h = P.trans (ev-+ (h zero) (Σv (λ i → h (suc i)))) (P.cong (ev (h zero) ⊕_) (ev-Σ (λ i → h (suc i))))

    ev-act : ∀ a b → ev (act a b) ≡ ev a ⊗ ev b
    ev-act a b = P.trans (ev-Σ (λ j → a j • mu^ (toℕ j) b)) (P.trans
      (SF.sum-cong {m} {λ j → ev (a j • mu^ (toℕ j) b)} {λ j → (eval (a j) x ⊗ yp j) ⊗ ev b}
        (λ j → P.trans (ev-scale (a j) (mu^ (toℕ j) b)) (P.trans (P.cong (eval (a j) x ⊗_) (ev-mu^ (toℕ j) b)) (P.sym (F.*-assoc _ _ _)))))
      (P.sym (*-distribʳ-sum (ev b) (λ j → eval (a j) x ⊗ yp j))))

    ev-1 : ev 1v ≡ 𝟙
    ev-1 = P.trans (P.cong₂ _⊕_ (P.trans (F.*-identityʳ _) (eval-const 𝟙 x))
        (SF.sum-zero {m′} {λ j → eval (1v (suc j)) x ⊗ yp (suc j)} (λ j → F.zeroˡ _))) (F.+-identityʳ _)

    ev-ι : ∀ c → ev (ι c) ≡ c
    ev-ι c = P.trans (ev-scale (const c) 1v) (P.trans (P.cong₂ _⊗_ (eval-const c x) ev-1) (F.*-identityʳ c))

    ev-neg : ∀ v → ev (R.-_ v) ≡ ⊖ (ev v)
    ev-neg v = P.trans (SF.sum-cong {m} {λ j → eval (-ₚ (v j)) x ⊗ yp j} {λ j → ⊖ (eval (v j) x ⊗ yp j)}
        (λ j → P.trans (P.cong (_⊗ yp j) (eval-neg (v j) x)) (P.sym (-‿distribˡ-* _ _))))
      (negate (λ j → eval (v j) x ⊗ yp j))
      where
      open import Algebra.Properties.Ring F.ring using (-‿+-comm; -0#≈0#)
      negate : ∀ {n} (h : Fin n → Fin (suc N)) → sumF (λ i → ⊖ (h i)) ≡ ⊖ (sumF h)
      negate {zero} h = P.sym -0#≈0#
      negate {suc n} h = P.trans (P.cong ((⊖ (h zero)) ⊕_) (negate (λ i → h (suc i)))) (-‿+-comm _ _)

  point : Points.Point
  point = record
    { ev = ev
    ; hom = record
      { isSemiringHomomorphism = record
        { isNearSemiringHomomorphism = record
          { +-isMonoidHomomorphism = record
            { isMagmaHomomorphism = record
              { isRelHomomorphism = record { cong = ev-cong }
              ; homo = ev-+ }
            ; ε-homo = ev-0 }
          ; *-homo = ev-act }
        ; 1#-homo = ev-1 }
      ; -‿homo = ev-neg }
    ; ev-ι = ev-ι
    }

  -- The functions x and y.
  ev-x : ev (mono 1 zero) ≡ x
  ev-x = P.trans (P.cong₂ _⊕_ (P.trans (F.*-identityʳ _) value) zeros) (F.+-identityʳ x)
    where
    value : eval (sh 1 (const 𝟙) *ₚ e zero zero) x ≡ x
    value = P.trans (eval-cong x (*-identityʳ (sh 1 (const 𝟙))))
      (P.trans (F.+-identityˡ _) (P.trans (P.cong (x ⊗_) (eval-const 𝟙 x)) (F.*-identityʳ x)))
    zeros : sumF (λ j → eval (mono 1 zero (suc j)) x ⊗ yp (suc j)) ≡ 𝟘
    zeros = SF.sum-zero {m′} {λ j → eval (mono 1 zero (suc j)) x ⊗ yp (suc j)}
      (λ j → P.trans (P.cong (_⊗ yp (suc j)) (eval-cong x (*-zeroʳ (sh 1 (const 𝟙))))) (F.zeroˡ _))

  ev-y : ev (mu 1v) ≡ y
  ev-y = P.trans (ev-mu 1v) (P.trans (P.cong (y ⊗_) ev-1) (F.*-identityʳ y))

------------------------------------------------------------------------
-- The bound.

module _ (s p exponent-of-p : ℕ) (prime : Prime p) (char : p ×ᶠ 𝟙 ≡ 𝟘)
  (power : s ≡ p ^ exponent-of-p) (square : suc N ≡ s * s) (large : suc g * suc g < s) where

  private
    open IsRingHomomorphism ι-hom using (+-homo; 0#-homo; ⟦⟧-cong)

    ι-times : ∀ n → n ×ᴿ R.1# R.≈ ι (n ×ᶠ 𝟙)
    ι-times zero = R.sym 0#-homo
    ι-times (suc n) = R.trans (R.+-cong (R.sym (IsRingHomomorphism.1#-homo ι-hom)) (ι-times n)) (R.sym (+-homo 𝟙 (n ×ᶠ 𝟙)))

    char-R : p ×ᴿ R.1# R.≈ R.0#
    char-R = R.trans (ι-times p) (R.trans (⟦⟧-cong char) 0#-homo)

  bound : ∀ {n} (pt : Fin n → Fin (suc N) × Fin (suc N)) → (∀ i j → pt i ≡ pt j → i ≡ j) →
    (on : ∀ i → OnCurve (pt i)) → suc n ≤ s * s + suc (g + g) * s
  bound {n} pt injective on = Points.bound large square frobenius basis points separated
    where
    frobenius = P.subst (λ t → ∀ a b → (a R.+ b) ^ᴿ t R.≈ a ^ᴿ t R.+ b ^ᴿ t) (P.sym power)
      (Points.frobenius-power prime char-R exponent-of-p)
    module A (i : Fin n) = At (proj₁ (pt i)) (proj₂ (pt i)) (on i)
    points = A.point
    separated : Points.Separated points
    separated i j i≢j with proj₁ (pt i) ≟ proj₁ (pt j) | proj₂ (pt i) ≟ proj₂ (pt j)
    ... | no x≢ | _ = mono 1 zero , λ h → x≢ (P.trans (P.sym (A.ev-x i)) (P.trans h (A.ev-x j)))
    ... | yes _ | no y≢ = mu 1v , λ h → y≢ (P.trans (P.sym (A.ev-y i)) (P.trans h (A.ev-y j)))
    ... | yes xq | yes yq = ⊥-elim (i≢j (injective i j (P.cong₂ _,_ xq yq)))

  -- All affine points.
  onCurve? : (z : Fin (suc N) × Fin (suc N)) → Dec (OnCurve z)
  onCurve? (x , y) = (y ^ᶠ m) ≟ eval f x

  affine : List (Fin (suc N) × Fin (suc N))
  affine = filter onCurve? (cartesianProduct (allFin (suc N)) (allFin (suc N)))

  affine-bound : suc (length affine) ≤ s * s + suc (g + g) * s
  affine-bound = bound (lookup affine) (lookup-injective unique) (λ i → All.lookup (AllP.all-filter onCurve? (cartesianProduct (allFin (suc N)) (allFin (suc N)))) (∈-lookup i))
    where
    unique : Unique affine
    unique = UP.filter⁺ onCurve? (UP.cartesianProduct⁺ (UP.allFin⁺ (suc N)) (UP.allFin⁺ (suc N)))
