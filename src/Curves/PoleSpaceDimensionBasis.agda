{-# OPTIONS --safe --without-K #-}
-- Coordinates on the weighted pole space Vₜ of y^m = f(x), for any m > 0 and d > 0.
--
-- Row j of Vₜ consists of the polynomials v_j with m·deg v_j + j·d ≤ t; it has `row t j` coefficients, the i with
-- j·d + i·m ≤ t, which form an initial segment of ℕ (`row-iff`).  Concatenating the rows gives
--     emb : F^(dim t) → V,     dim t = Σ_{j<m} row t j = Σ_{n≤t} count n     (`dim-eq`, `PoleSpaceDimensionCount`),
-- and emb is an isomorphism onto Vₜ:
--   `emb-In`    emb c ∈ Vₜ;
--   `emb-inj`   emb c = 0 implies c = 0;
--   `emb-onto`  every v ∈ Vₜ is emb c for some c.
-- So dim t is the F-dimension of Vₜ, and linear algebra on Vₜ reduces to F^(dim t).
-- Reference: weighted monomial bases of C_{ab} curves, R. Matsumoto, "The C_ab curve" (1998), §2.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Polynomial.Base using (Poly)
open import Algebra.Polynomial.DegreeBound using (Below)
open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Curves.PoleSpaceDimensionBasis {N : ℕ}
  {_⊕_ _⊗_ : Fin (suc N) → Fin (suc N) → Fin (suc N)} {⊖_ : Fin (suc N) → Fin (suc N)} {𝟘 𝟙 : Fin (suc N)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (m′ d : ℕ) (d>0 : 0 < d)
  (f₀ : Poly isField) (f₀-below : Below isField f₀ d)
  where

open import Curves.SuperellipticRing isField inverse nontrivial m′ d d>0 f₀ f₀-below
open import Curves.PoleSpaceDimensionWeight isField inverse nontrivial m′ d d>0 f₀ f₀-below using (In; wterm; σ-below)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; 0#; 1#; Poly; module _∣_; _∣_)
open import Algebra.Polynomial.DegreeBound isField as DB using (vanish; below; below-cong; below-zero)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (zero; _+_; _*_; _∸_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NP
import Data.Fin.Base as Fin
open import Data.Fin.Base using (toℕ; fromℕ<; _↑ˡ_; _↑ʳ_; splitAt)
open import Data.Fin.Properties using (_≟_; toℕ<n; toℕ-fromℕ<; fromℕ<-toℕ; join-splitAt; splitAt-↑ˡ; splitAt-↑ʳ)
open import Data.Sum.Base using (inj₁; inj₂; [_,_]′)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.List.Base using ([]; _∷_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
import Relation.Binary.PropositionalEquality as P

private
  m : ℕ
  m = suc m′
  module PR = CommutativeRing polyRing
  F′ = Fin (suc N)

open import Curves.PoleSpaceDimensionCount m d (s≤s z≤n) using (Σ<; ind; count; dim-count; Σ<-split)

------------------------------------------------------------------------
-- Initial segments.

private
  module Prefix {Q : ℕ → Set} (Q? : ∀ i → Dec (Q i)) (down : ∀ {i i′} → i ≤ i′ → Q i′ → Q i) where
    S : ℕ → ℕ
    S = Σ< (λ i → ind (Q? i))

    S≤ : ∀ B → S B ≤ B
    S≤ zero = z≤n
    S≤ (suc B) with Q? B
    ... | yes _ = P.subst (_≤ suc B) (NP.+-comm 1 (S B)) (s≤s (S≤ B))
    ... | no _ = P.subst (_≤ suc B) (P.sym (NP.+-identityʳ (S B))) (NP.m≤n⇒m≤1+n (S≤ B))

    all : ∀ B → Q B → S B ≡ B
    all zero _ = P.refl
    all (suc B) q with Q? B
    ... | yes _ = P.trans (P.cong (_+ 1) (all B (down (NP.n≤1+n B) q))) (NP.+-comm B 1)
    ... | no nq = ⊥-elim (nq (down (NP.n≤1+n B) q))

    to : ∀ B i → i < S B → Q i
    to (suc B) i lt with Q? B
    ... | yes q = down (NP.≤-pred (P.subst (i <_) (P.trans (P.cong (_+ 1) (all B q)) (NP.+-comm B 1)) lt)) q
    ... | no _ = to B i (P.subst (i <_) (NP.+-identityʳ (S B)) lt)

    from : ∀ B i → i < B → Q i → i < S B
    from (suc B) i lt q with Q? B | NP.m≤n⇒m<n∨m≡n (NP.≤-pred lt)
    ... | yes qB | inj₁ i<B = NP.<-≤-trans (from B i i<B q) (NP.m≤m+n (S B) 1)
    ... | no _ | inj₁ i<B = P.subst (i <_) (P.sym (NP.+-identityʳ (S B))) (from B i i<B q)
    ... | yes qB | inj₂ P.refl = P.subst (i <_) (P.trans (P.sym (NP.+-comm i 1)) (P.cong (_+ 1) (P.sym (all i qB)))) NP.≤-refl
    ... | no nq | inj₂ P.refl = ⊥-elim (nq q)

------------------------------------------------------------------------
-- Rows.

Adm : ℕ → ℕ → ℕ → Set
Adm t j i = j * d + i * m ≤ t

row : ℕ → ℕ → ℕ
row t j = Σ< (λ i → ind (j * d + i * m NP.≤? t)) (suc t)

private
  adm-down : ∀ {t j i i′} → i ≤ i′ → Adm t j i′ → Adm t j i
  adm-down {t} {j} le a = NP.≤-trans (NP.+-monoʳ-≤ (j * d) (NP.*-monoˡ-≤ m le)) a

  module Pr (t j : ℕ) = Prefix {Adm t j} (λ i → j * d + i * m NP.≤? t) (λ {i} {i′} → adm-down {t} {j} {i} {i′})

  i≤t : ∀ {t j i} → Adm t j i → i < suc t
  i≤t {t} {j} {i} a = s≤s (NP.≤-trans (NP.m≤m*n i m) (NP.≤-trans (NP.m≤n+m (i * m) (j * d)) a))

row-iff : ∀ t j i → (i < row t j → Adm t j i) × (Adm t j i → i < row t j)
row-iff t j i = Pr.to t j (suc t) i , λ a → Pr.from t j (suc t) i (i≤t {t} {j} a) a

------------------------------------------------------------------------
-- Polynomials from finite coefficient vectors.

poly : ∀ {r} → (Fin r → F′) → P
poly {zero} c = []
poly {suc r} c = c Fin.zero ∷ poly (λ i → c (Fin.suc i))

private
  poly-at : ∀ {r} (c : Fin r → F′) i (lt : i < r) → coeff (poly c) i ≡ c (fromℕ< lt)
  poly-at {suc r} c zero lt = P.refl
  poly-at {suc r} c (suc i) (s≤s lt) = poly-at (λ k → c (Fin.suc k)) i lt

  poly-off : ∀ {r} (c : Fin r → F′) i → r ≤ i → coeff (poly c) i ≡ 𝟘
  poly-off {zero} c i _ = P.refl
  poly-off {suc r} c (suc i) (s≤s le) = poly-off (λ k → c (Fin.suc k)) i le

  poly-cong : ∀ {r} {c c′ : Fin r → F′} → (∀ i → c i ≡ c′ i) → poly c ≡ poly c′
  poly-cong {zero} e = P.refl
  poly-cong {suc r} e = P.cong₂ _∷_ (e Fin.zero) (poly-cong (λ i → e (Fin.suc i)))

  poly-below : ∀ {r} (c : Fin r → F′) → Below isField (poly c) r
  poly-below c = below λ i le → poly-off c i le

------------------------------------------------------------------------
-- Blocks of a vector indexed by Fin (r 0 + r 1 + ⋯ + r (k − 1)).

tot : (ℕ → ℕ) → ℕ → ℕ
tot r zero = 0
tot r (suc k) = r 0 + tot (λ j → r (suc j)) k

tot-Σ< : ∀ r k → tot r k ≡ Σ< r k
tot-Σ< r zero = P.refl
tot-Σ< r (suc k) = P.trans (P.cong (r 0 +_) (tot-Σ< (λ j → r (suc j)) k)) (P.sym (Σ<-split r 1 k))

block : ∀ r k → (Fin (tot r k) → F′) → ∀ j → j < k → Fin (r j) → F′
block r (suc k) c zero _ i = c (i ↑ˡ tot (λ j → r (suc j)) k)
block r (suc k) c (suc j) (s≤s lt) i = block (λ j → r (suc j)) k (λ a → c (r 0 ↑ʳ a)) j lt i

block-irr : ∀ r k c j (l₁ l₂ : j < k) i → block r k c j l₁ i ≡ block r k c j l₂ i
block-irr r k c j l₁ l₂ i = P.cong (λ l → block r k c j l i) (NP.<-irrelevant l₁ l₂)

block-cong : ∀ r k j lt i {c c′ : Fin (tot r k) → F′} → (∀ a → c a ≡ c′ a) → block r k c j lt i ≡ block r k c′ j lt i
block-cong r (suc k) zero _ i e = e _
block-cong r (suc k) (suc j) (s≤s lt) i e = block-cong (λ j → r (suc j)) k j lt i (λ a → e (r 0 ↑ʳ a))

-- Every index lies in a block.
cover : ∀ r k (c : Fin (tot r k) → F′) a →
        Σ ℕ λ j → Σ (j < k) λ lt → Σ (Fin (r j)) λ i → block r k c j lt i ≡ c a
cover r (suc k) c a = go (splitAt (r 0) a) (join-splitAt (r 0) (tot (λ j → r (suc j)) k) a)
  where
  go : ∀ s → Fin.join (r 0) (tot (λ j → r (suc j)) k) s ≡ a →
       Σ ℕ λ j → Σ (j < suc k) λ lt → Σ (Fin (r j)) λ i → block r (suc k) c j lt i ≡ c a
  go (inj₁ i) e = 0 , s≤s z≤n , i , P.cong c e
  go (inj₂ b) e with cover (λ j → r (suc j)) k (λ x → c (r 0 ↑ʳ x)) b
  ... | j , lt , i , q = suc j , s≤s lt , i , P.trans q (P.cong c e)

-- The vector with prescribed blocks.
glue : ∀ r k → (∀ j → j < k → Fin (r j) → F′) → Fin (tot r k) → F′
glue r (suc k) g a = [ g 0 (s≤s z≤n) , glue (λ j → r (suc j)) k (λ j lt → g (suc j) (s≤s lt)) ]′ (splitAt (r 0) a)

block-glue : ∀ r k g j lt i → block r k (glue r k g) j lt i ≡ g j lt i
block-glue r (suc k) g zero (s≤s z≤n) i =
  P.cong [ g 0 (s≤s z≤n) , glue (λ j → r (suc j)) k (λ j lt → g (suc j) (s≤s lt)) ]′ (splitAt-↑ˡ (r 0) i (tot (λ j → r (suc j)) k))
block-glue r (suc k) g (suc j) (s≤s lt) i =
  P.trans (block-cong (λ j → r (suc j)) k j lt i
            (λ a → P.cong [ g 0 (s≤s z≤n) , glue (λ j → r (suc j)) k (λ j lt → g (suc j) (s≤s lt)) ]′
                     (splitAt-↑ʳ (r 0) (tot (λ j → r (suc j)) k) a)))
          (block-glue (λ j → r (suc j)) k (λ j lt → g (suc j) (s≤s lt)) j lt i)

------------------------------------------------------------------------
-- The coordinate map.

dim : ℕ → ℕ
dim t = tot (row t) m

dim-eq : ∀ t → dim t ≡ Σ< count (suc t)
dim-eq t = P.trans (tot-Σ< (row t) m) (dim-count (suc t) t NP.≤-refl)

emb : ∀ t → (Fin (dim t) → F′) → V
emb t c j = poly (block (row t) m c (toℕ j) (toℕ<n j))

private
  row-In : ∀ t j r (p : P) → (∀ i → i < r → Adm t j i) → Below isField p r → Below isField (sh (j * d) (σ p)) (suc t)
  row-In t j zero p _ B = below-cong (PR.sym (PR.trans (sh-cong (j * d) (σ-cong (below-zero B))) (sh-[] (j * d))))
                                     (below λ i _ → P.refl)
  row-In t j (suc r) p adm B = DB.below-mono (P.subst (_≤ suc t) (P.sym (NP.+-suc (j * d) (r * m))) (s≤s (adm r NP.≤-refl)))
                                 (sh-below (j * d) (σ-below p r B))

  poly-of : ∀ r p → Below isField p r → p ≈ₚ poly {r} (λ i → coeff p (toℕ i))
  poly-of r p B = coeffs λ n → go n (n NP.<? r)
    where
    go : ∀ n → Dec (n < r) → coeff p n ≡ coeff (poly {r} (λ i → coeff p (toℕ i))) n
    go n (yes lt) = P.sym (P.trans (poly-at _ n lt) (P.cong (coeff p) (toℕ-fromℕ< lt)))
    go n (no ¬lt) = P.trans (vanish B n (NP.≮⇒≥ ¬lt)) (P.sym (poly-off _ n (NP.≮⇒≥ ¬lt)))

emb-In : ∀ t c → In t (emb t c)
emb-In t c j = row-In t (toℕ j) (row t (toℕ j)) _ (λ i lt → proj₁ (row-iff t (toℕ j) i) lt) (poly-below _)
  where open Data.Product.Base using (proj₁)

emb-inj : ∀ t c → emb t c ≋ 0v → ∀ a → c a ≡ 𝟘
emb-inj t c z a with cover (row t) m c a
... | j , lt , i , q = P.trans (P.sym q) (P.trans (P.sym (P.cong (block (row t) m c j lt) (fromℕ<-toℕ i (toℕ<n i))))
        (P.trans (P.sym (poly-at _ (toℕ i) (toℕ<n i))) (at-j (Fin.fromℕ< lt) j lt i (toℕ-fromℕ< lt))))
  where
  at-j : ∀ jf j (lt : j < m) (i : Fin (row t j)) → toℕ jf ≡ j → coeff (poly (block (row t) m c j lt)) (toℕ i) ≡ 𝟘
  at-j jf _ lt i P.refl = P.trans (P.cong (λ l → coeff (poly (block (row t) m c (toℕ jf) l)) (toℕ i)) (NP.<-irrelevant lt (toℕ<n jf)))
                           (at (z jf) (toℕ i))

emb-onto : ∀ t v → In t v → Σ (Fin (dim t) → F′) λ c → v ≋ emb t c
emb-onto t v I = glue (row t) m g , λ j → PR.trans (poly-of (row t (toℕ j)) (v j) (row-below j))
    (PR.reflexive (poly-cong (pt j)))
  where
  g : ∀ j → j < m → Fin (row t j) → F′
  g j lt i = coeff (v (fromℕ< lt)) (toℕ i)
  pt : ∀ j i → coeff (v j) (toℕ i) ≡ block (row t) m (glue (row t) m g) (toℕ j) (toℕ<n j) i
  pt j i = P.sym (P.trans (block-glue (row t) m g (toℕ j) (toℕ<n j) i)
                          (P.cong (λ jf → coeff (v jf) (toℕ i)) (fromℕ<-toℕ j (toℕ<n j))))
  row-below : ∀ j → Below isField (v j) (row t (toℕ j))
  row-below j = below λ i le → go i le (coeff (v j) i ≟ 𝟘)
    where
    go : ∀ i → row t (toℕ j) ≤ i → Dec (coeff (v j) i ≡ 𝟘) → coeff (v j) i ≡ 𝟘
    go i le (yes z) = z
    go i le (no nz) = ⊥-elim (NP.<-irrefl P.refl (NP.<-≤-trans (proj₂ (row-iff t (toℕ j) i) adm) le))
      where
      open Data.Product.Base using (proj₂)
      w = toℕ j * d + i * m
      nz′ : coeff (wterm v j) w ≢ 𝟘
      nz′ e = nz (P.trans (P.sym (σ-at (v j) i)) (P.trans (P.sym (sh-coeff (toℕ j * d) (σ (v j)) (i * m))) e))
      adm : Adm t (toℕ j) i
      adm with w NP.<? suc t
      ... | yes lt = NP.≤-pred lt
      ... | no ¬lt = ⊥-elim (nz′ (vanish (I j) w (NP.≮⇒≥ ¬lt)))

------------------------------------------------------------------------
-- Linearity of the coordinate map, coefficientwise.

pos : ∀ r k j → j < k → Fin (r j) → Fin (tot r k)
pos r (suc k) zero _ i = i ↑ˡ tot (λ j → r (suc j)) k
pos r (suc k) (suc j) (s≤s lt) i = r 0 ↑ʳ pos (λ j → r (suc j)) k j lt i

block-pos : ∀ r k c j lt i → block r k c j lt i ≡ c (pos r k j lt i)
block-pos r (suc k) c zero _ i = P.refl
block-pos r (suc k) c (suc j) (s≤s lt) i = block-pos (λ j → r (suc j)) k (λ a → c (r 0 ↑ʳ a)) j lt i

Fld : CommutativeRing _ _
Fld = record { isCommutativeRing = isField }

private
  module Fd = CommutativeRing Fld
open import Algebra.Properties.Monoid.Sum Fd.+-monoid using () renaming (sum to sumF)
import Curves.FinSumHom Fd.+-monoid as SF

emb-combo : ∀ t {K} (z : Fin K → F′) (c : Fin K → Fin (dim t) → F′) j n →
  coeff (emb t (λ a → sumF (λ k → z k ⊗ c k a)) j) n ≡ sumF (λ k → z k ⊗ coeff (emb t (c k) j) n)
emb-combo t z c j n with n NP.<? row t (toℕ j)
... | yes lt = P.trans (poly-at _ n lt) (P.trans (block-pos (row t) m _ (toℕ j) (toℕ<n j) (fromℕ< lt))
      (SF.sum-cong (λ k → P.cong (z k ⊗_) (P.sym (P.trans (poly-at _ n lt) (block-pos (row t) m (c k) (toℕ j) (toℕ<n j) (fromℕ< lt)))))))
... | no ¬lt = P.trans (poly-off _ n (NP.≮⇒≥ ¬lt))
      (P.sym (SF.sum-zero (λ k → P.trans (P.cong (z k ⊗_) (poly-off _ n (NP.≮⇒≥ ¬lt))) (Fd.zeroʳ (z k)))))

emb-cong : ∀ t {c c′ : Fin (dim t) → F′} → (∀ a → c a ≡ c′ a) → emb t c ≋ emb t c′
emb-cong t {c} {c′} e j = PR.reflexive (poly-cong (λ i → P.trans (block-pos (row t) m c (toℕ j) (toℕ<n j) i)
  (P.trans (e _) (P.sym (block-pos (row t) m c′ (toℕ j) (toℕ<n j) i)))))
