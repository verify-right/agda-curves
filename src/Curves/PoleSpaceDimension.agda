{-# OPTIONS --safe --without-K #-}
-- Growth of the pole spaces Vₜ = span{xⁱyʲ : j < m, m·i + d·j ≤ t} of y^m = f(x), deg f = d, with no coprimality.
--
-- Finite sums and `count` come from `Curves.PoleSpaceDimensionCount`, which also proves dim Vₜ = Σ_{n≤t} count n.
-- Write Δ = gcd(m, d), m = Δ·q, d = Δ·d′ with q and d′ coprime (`Data.Nat.Coprimality.coprime-/gcd`).
-- The monomials of weight exactly n are the xⁱyʲ with j < m, j·d ≤ n and m ∣ n − j·d (then i = (n − j·d)/m), so
-- dim Vₜ − dim Vₜ₋₁ = `count n`.
--
-- Results.
--   `count-≤Δ`     count n ≤ Δ.  Two solutions j < j′ in the same block [a·q, a·q + q) would give m ∣ (j′ − j)·d,
--                  hence q ∣ j′ − j, impossible for 0 < j′ − j < q; there are Δ blocks.
--   `block`        the per-block form: at most one j ∈ [a·q, a·q + q) hits n.
--   `count-zero`   if Δ ∤ n then count n = 0, since Δ divides m and j·d.
--   `growth`       if Δ ∣ K then Σ_{0<k≤t} count (K + k) ≤ t, that is dim V_{K+t} − dim V_K ≤ t.  Each window of Δ
--                  consecutive weights after a multiple of Δ contains one multiple of Δ.
-- For K ≥ (m − 1)·d the first bound is an equality on multiples of Δ, which gives the exact dimension formula;
-- only the inequalities are needed for the zero count of a nonzero h ∈ Vₜ.
--
-- Reference: the semigroup ⟨m, d⟩ and the Riemann–Roch count for Weierstrass points, H. Stichtenoth, Algebraic
-- Function Fields and Codes, 2nd ed., Springer GTM 254 (2009), Proposition 6.3.2 and §6.4 (superelliptic curves).
open import Data.Nat.Base using (ℕ; _<_; _*_)
open import Data.Nat.Coprimality using (Coprime)
open import Relation.Binary.PropositionalEquality using (_≡_)

module Curves.PoleSpaceDimension (m d Δ q d′ : ℕ) (m>0 : 0 < m) (Δ>0 : 0 < Δ) (m≡ : m ≡ Δ * q) (d≡ : d ≡ Δ * d′)
                                 (cop : Coprime q d′) where

open import Data.Nat.Base as ℕ using (zero; suc; _+_; _∸_; _≤_; s≤s; z≤n; NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility
open import Data.Nat.Coprimality using (coprime-divisor)
open import Data.Product.Base using (_×_; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (_×?_)
open import Relation.Binary.PropositionalEquality using (refl; cong; cong₂; sym; trans; subst; module ≡-Reasoning)

open import Curves.PoleSpaceDimensionCount m d m>0 public using (Σ<; ind; Hit; hit?; count)
open import Curves.PoleSpaceDimensionCount m d m>0 using (Σ<-cong; Σ<-zero; Σ<-split; at-most-one)

private
  instance
    Δ-nz : NonZero Δ
    Δ-nz = ℕ.>-nonZero Δ>0

  -- n ∸ x = (n ∸ (x + y)) + y when x + y ≤ n.
  ∸-split : ∀ n x y → x + y ≤ n → n ∸ x ≡ (n ∸ (x + y)) + y
  ∸-split n x y le = begin
      n ∸ x                     ≡⟨ sym (NP.m∸n+n≡m y≤) ⟩
      (n ∸ x) ∸ y + y           ≡⟨ cong (_+ y) (NP.∸-+-assoc n x y) ⟩
      (n ∸ (x + y)) + y         ∎
    where
    open ≡-Reasoning
    y≤ : y ≤ n ∸ x
    y≤ = subst (_≤ n ∸ x) (NP.m+n∸m≡n x y) (NP.∸-monoˡ-≤ x le)

  -- Two hits j < j′ = j + e force q ∣ e.
  gap : ∀ n j e → Hit n j → Hit n (j + e) → q ∣ e
  gap n j e (_ , mj) (le′ , mj′) = coprime-divisor cop (*-cancelˡ-∣ Δ Δq∣)
    where
    split : n ∸ j * d ≡ (n ∸ (j * d + e * d)) + e * d
    split = ∸-split n (j * d) (e * d) (subst (_≤ n) (NP.*-distribʳ-+ d j e) le′)
    m∣ed : m ∣ e * d
    m∣ed = ∣m+n∣m⇒∣n (subst (m ∣_) split mj)
                      (subst (λ w → m ∣ n ∸ w) (NP.*-distribʳ-+ d j e) mj′)
    Δq∣ : Δ * q ∣ Δ * (d′ * e)
    Δq∣ = subst₂ _∣_ m≡ (trans (cong (e *_) d≡) (trans (sym (NP.*-assoc e Δ d′))
            (trans (cong (_* d′) (NP.*-comm e Δ)) (trans (NP.*-assoc Δ e d′) (cong (Δ *_) (NP.*-comm e d′))))))
            m∣ed
      where open import Relation.Binary.PropositionalEquality using (subst₂)

-- At most one exponent in each block [a·q, a·q + q) hits n.
block : ∀ n a → Σ< (λ b → ind (hit? n (a * q + b))) q ≤ 1
block n a = at-most-one (λ b → hit? n (a * q + b)) q u
  where
  u : ∀ b b′ → b < b′ → b′ < q → Hit n (a * q + b) → Hit n (a * q + b′) → ⊥
  u b b′ lt lt′ h h′ = NP.<-irrefl refl (NP.<-≤-trans e<q (∣⇒≤ {{ℕ.>-nonZero e>0}} q∣e))
    where
    e = b′ ∸ b
    e>0 : 0 < e
    e>0 = NP.m<n⇒0<n∸m lt
    e<q : e < q
    e<q = NP.≤-<-trans (NP.m∸n≤m b′ b) lt′
    j≡ : a * q + b′ ≡ (a * q + b) + e
    j≡ = trans (cong (a * q +_) (sym (NP.m+[n∸m]≡n (NP.<⇒≤ lt)))) (sym (NP.+-assoc (a * q) b e))
    q∣e : q ∣ e
    q∣e = gap n (a * q + b) e h (subst (Hit n) j≡ h′)

private
  blocks : ∀ n a → Σ< (λ j → ind (hit? n j)) (a * q) ≤ a
  blocks n zero = z≤n
  blocks n (suc a) = subst (_≤ suc a) (sym (trans (cong (Σ< h) (NP.+-comm q (a * q))) (Σ<-split h (a * q) q)))
      (subst (_≤ suc a) refl (NP.≤-trans (NP.+-mono-≤ (blocks n a) (block n a)) (NP.≤-reflexive (NP.+-comm a 1))))
    where h = λ j → ind (hit? n j)

count-≤Δ : ∀ n → count n ≤ Δ
count-≤Δ n = subst (λ w → Σ< (λ j → ind (hit? n j)) w ≤ Δ) (sym m≡) (blocks n Δ)

hit⇒Δ∣ : ∀ n j → Hit n j → Δ ∣ n
hit⇒Δ∣ n j (le , mj) = ∣m∸n∣n⇒∣m Δ le (∣-trans (subst (Δ ∣_) (sym m≡) (m∣m*n q)) mj)
                         (∣n⇒∣m*n j (subst (Δ ∣_) (sym d≡) (m∣m*n d′)))

count-zero : ∀ n → ¬ Δ ∣ n → count n ≡ 0
count-zero n nd = Σ<-zero m z
  where
  z : ∀ j → j < m → ind (hit? n j) ≡ 0
  z j _ with hit? n j
  ... | yes h = ⊥-elim (nd (hit⇒Δ∣ n j h))
  ... | no _ = refl

------------------------------------------------------------------------
-- Growth over a window that starts at a multiple of Δ.

module Window (f : ℕ → ℕ) (bound : ∀ n → f n ≤ Δ) (zero-off : ∀ n → ¬ Δ ∣ n → f n ≡ 0) where

  private
    off : ∀ K k → Δ ∣ K → suc k < Δ → ¬ Δ ∣ K + suc k
    off K k dK lt dKk = NP.<-irrefl refl (NP.<-≤-trans lt (∣⇒≤ (∣m+n∣m⇒∣n dKk dK)))

    small : ∀ K t → Δ ∣ K → t < Δ → ∀ k → k < t → f (K + suc k) ≡ 0
    small K t dK lt k k<t = zero-off _ (off K k dK (NP.≤-<-trans k<t lt))

    go : ∀ fuel K t → t ≤ fuel → Δ ∣ K → Σ< (λ k → f (K + suc k)) t ≤ t
    go fuel K t t≤ dK with t NP.<? Δ
    ... | yes lt = NP.≤-trans (NP.≤-reflexive (Σ<-zero t (small K t dK lt))) z≤n
    go zero K t t≤ dK | no ¬lt = ⊥-elim (¬lt (subst (_< Δ) (sym (NP.n≤0⇒n≡0 t≤)) Δ>0))
    go (suc fuel) K t t≤ dK | no ¬lt = subst (_≤ t) (sym split) (subst (Σ< g Δ + Σ< (λ k → g (Δ + k)) t′ ≤_) t≡ (NP.+-mono-≤ first rest))
      where
      Δ≤t = NP.≮⇒≥ ¬lt
      t′ = t ∸ Δ
      t≡ : Δ + t′ ≡ t
      t≡ = NP.m+[n∸m]≡n Δ≤t
      g = λ k → f (K + suc k)
      split : Σ< g t ≡ Σ< g Δ + Σ< (λ k → g (Δ + k)) t′
      split = trans (cong (Σ< g) (sym t≡)) (Σ<-split g Δ t′)
      r = ℕ.pred Δ
      r<Δ : r < Δ
      r<Δ = subst (r <_) (NP.suc-pred Δ) NP.≤-refl
      first : Σ< g Δ ≤ Δ
      first = subst (λ w → Σ< g w ≤ Δ) (NP.suc-pred Δ)
        (NP.≤-trans (NP.≤-reflexive (cong (_+ g r) (Σ<-zero r (small K r dK r<Δ)))) (bound (K + suc r)))
      shift : ∀ k → k < t′ → g (Δ + k) ≡ f ((K + Δ) + suc k)
      shift k _ = cong f (trans (cong (K +_) (sym (NP.+-suc Δ k))) (sym (NP.+-assoc K Δ (suc k))))
      rest : Σ< (λ k → g (Δ + k)) t′ ≤ t′
      rest = subst (_≤ t′) (sym (Σ<-cong t′ shift))
               (go fuel (K + Δ) t′ (NP.≤-pred (NP.≤-trans (NP.∸-monoʳ-< Δ>0 Δ≤t) t≤)) (∣m∣n⇒∣m+n dK ∣-refl))

  window : ∀ K t → Δ ∣ K → Σ< (λ k → f (K + suc k)) t ≤ t
  window K t = go t K t NP.≤-refl

-- dim V_{K+t} − dim V_K ≤ t when Δ ∣ K.
growth : ∀ K t → Δ ∣ K → Σ< (λ k → count (K + suc k)) t ≤ t
growth = Window.window count count-≤Δ count-zero
