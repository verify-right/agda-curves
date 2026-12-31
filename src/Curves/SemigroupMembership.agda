{-# OPTIONS --safe --without-K #-}
-- The numerical semigroup S = ⟨m, d⟩ = { i·m + j·d } for coprime m, d ≥ 1.
--
-- Facts proved here (all constructive, by elementary arithmetic):
--
--  * `rep-unique`  Normal form.  If j, j′ < m and i·m + j·d = i′·m + j′·d then j = j′ and i = i′.
--                  Equivalently j ↦ j·d mod m is injective on {0,…,m−1}, so the remainders j·d mod m
--                  permute {0,…,m−1} (`cover` is the surjectivity half).
--  * `cover`       Every n is either i·m + j·d with j < m, or n + (t+1)·m = j·d with j < m.
--  * `gap-bound`   A gap n ∉ S satisfies n + m + d ≤ m·d (so the largest gap is m·d − m − d).
--  * `not-both`    n and n′ with n + n′ + m + d = m·d are not both in S.
--  * `symmetry`    If n ∉ S and n + n′ + m + d = m·d then n′ ∈ S: S is symmetric about F = m·d − m − d.
--
-- Reference: J. L. Ramírez Alfonsín, "The Diophantine Frobenius Problem", Oxford Lecture Series in
-- Mathematics 30 (2005), §2.1 (Sylvester's theorem: largest gap m·d − m − d, g = (m−1)(d−1)/2).
open import Data.Nat.Base using (ℕ; _<_)
open import Data.Nat.Coprimality using (Coprime)

module Curves.SemigroupMembership (m d : ℕ) (m>0 : 0 < m) (cop : Coprime m d) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _<_; _≤_; s≤s; z≤n; NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_; con)
open import Data.Nat.Divisibility using (_∣_; _∣?_; divides; ∣m+n∣m⇒∣n; ∣-trans; n∣m*n; m∣m*n; ∣⇒≤)
open import Data.Nat.DivMod using (_%_; _/_; m%n<n; m≡m%n+[m/n]*n; [m+kn]%n≡m%n; %-distribˡ-*; m%n%n≡m%n)
open import Data.Nat.Coprimality using (coprime-Bézout; coprime-divisor)
import Data.Nat.Coprimality as Cop
open import Data.Nat.GCD using (module Bézout)
open import Data.Product.Base using (Σ; _×_; _,_; ∃; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; cong; cong₂; sym; trans; subst)

private
  instance
    m≢0 : NonZero m
    m≢0 = ℕ.>-nonZero m>0

-- The coefficient of m in a representation n = i·m + j·d with the given j.
Rep : ℕ → ℕ → Set
Rep n j = Σ ℕ λ i → i * m + j * d ≡ n

rep? : ∀ n j → Dec (Rep n j)
rep? n j with j * d NP.≤? n
... | no jd≰n = no λ { (i , e) → jd≰n (subst (j * d ≤_) e (NP.m≤n+m (j * d) (i * m))) }
... | yes jd≤n with m ∣? (n ∸ j * d)
...   | yes (divides q eq) = yes (q , trans (cong (_+ j * d) (sym eq)) (NP.m∸n+n≡m jd≤n))
...   | no ¬dv = no λ { (i , e) → ¬dv (divides i (trans (cong (_∸ j * d) (sym e)) (NP.m+n∸n≡m (i * m) (j * d)))) }

------------------------------------------------------------------------
-- Normal form: j ↦ j·d mod m is injective.

private
  inj≤ : ∀ {i i′ j j′} → j ≤ j′ → j′ < m → i * m + j * d ≡ i′ * m + j′ * d → j ≡ j′
  inj≤ {i} {i′} {j} {j′} j≤j′ j′<m h = go (j′ ∸ j) refl
    where
    go : ∀ e → j′ ∸ j ≡ e → j ≡ j′
    go zero eq = NP.≤-antisym j≤j′ (NP.m∸n≡0⇒m≤n eq)
    go (suc e) eq = ⊥-elim (NP.<⇒≱ j′<m (NP.≤-trans (∣⇒≤ m∣suc) (NP.≤-trans (NP.≤-reflexive (sym eq)) (NP.m∸n≤m j′ j))))
      where
      m∣e : m ∣ suc e * d
      m∣e = ∣m+n∣m⇒∣n (subst (m ∣_) h′ (n∣m*n i)) (n∣m*n i′)
        where
        h′ : i * m ≡ i′ * m + suc e * d
        h′ = NP.+-cancelʳ-≡ (j * d) _ _ (trans h (trans (cong (λ z → i′ * m + z * d) (sym (j+e≡j′))) (arr i′ m j (suc e) d)))
          where
          j+e≡j′ : j + suc e ≡ j′
          j+e≡j′ = trans (cong (j +_) (sym eq)) (NP.m+[n∸m]≡n j≤j′)
          arr : ∀ a b c e d → a * b + (c + e) * d ≡ (a * b + e * d) + c * d
          arr = solve 5 (λ a b c e d → a :* b :+ (c :+ e) :* d := (a :* b :+ e :* d) :+ c :* d) refl
      m∣suc : m ∣ suc e
      m∣suc = coprime-divisor cop (subst (m ∣_) (NP.*-comm (suc e) d) m∣e)

rep-unique : ∀ {i i′ j j′} → j < m → j′ < m → i * m + j * d ≡ i′ * m + j′ * d → j ≡ j′ × i ≡ i′
rep-unique {i} {i′} {j} {j′} j<m j′<m h with NP.≤-total j j′
... | inj₁ j≤j′ = finish (inj≤ {i} {i′} {j} {j′} j≤j′ j′<m h) h
  where
  finish : j ≡ j′ → i * m + j * d ≡ i′ * m + j′ * d → j ≡ j′ × i ≡ i′
  finish refl h = refl , NP.*-cancelʳ-≡ i i′ m (NP.+-cancelʳ-≡ _ _ _ h)
... | inj₂ j′≤j = finish (inj≤ {i′} {i} {j′} {j} j′≤j j<m (sym h)) h
  where
  finish : j′ ≡ j → i * m + j * d ≡ i′ * m + j′ * d → j ≡ j′ × i ≡ i′
  finish refl h = refl , NP.*-cancelʳ-≡ i i′ m (NP.+-cancelʳ-≡ _ _ _ h)

------------------------------------------------------------------------
-- Surjectivity of j ↦ j·d mod m (a modular inverse of d).

private
  inv-lemma : ∀ n x y e .{{_ : NonZero n}} → 1 + x * e ≡ y * n → Σ ℕ λ u → (u * e) % n ≡ 1 % n
  inv-lemma (suc n′) x y e eq = n′ * x , trans (sym r1) (trans (cong (_% suc n′) h) r2)
    where
    a = (n′ * x) * e
    h : a + suc n′ ≡ 1 + (n′ * y) * suc n′
    h = trans (solve 3 (λ n′ x e → (n′ :* x) :* e :+ (con 1 :+ n′) := n′ :* (con 1 :+ x :* e) :+ con 1) refl n′ x e)
          (trans (cong (λ z → n′ * z + 1) eq)
                 (solve 3 (λ n′ y z → n′ :* (y :* (con 1 :+ n′)) :+ con 1 := con 1 :+ (n′ :* y) :* (con 1 :+ n′)) refl n′ y n′))
    r1 : (a + suc n′) % suc n′ ≡ a % suc n′
    r1 = trans (cong (λ z → (a + z) % suc n′) (sym (NP.*-identityˡ (suc n′)))) ([m+kn]%n≡m%n a 1 (suc n′))
    r2 : (1 + (n′ * y) * suc n′) % suc n′ ≡ 1 % suc n′
    r2 = [m+kn]%n≡m%n 1 (n′ * y) (suc n′)

  inverse : Σ ℕ λ u → (u * d) % m ≡ 1 % m
  inverse with coprime-Bézout (Cop.sym cop)
  ... | Bézout.+- x y eq = x , trans (cong (_% m) (sym eq)) ([m+kn]%n≡m%n 1 y m)
  ... | Bézout.-+ x y eq = inv-lemma m x y d eq

private
  split : ∀ n J r a b → n ≡ r + a * m → J ≡ r + b * m →
          (Σ ℕ λ i → i * m + J ≡ n) ⊎ (Σ ℕ λ t → n + suc t * m ≡ J)
  split n J r a b eqn eqJ with b NP.≤? a
  ... | yes b≤a = inj₁ (a ∸ b , trans (cong ((a ∸ b) * m +_) eqJ)
        (trans (solve 4 (λ c b r m → c :* m :+ (r :+ b :* m) := r :+ (c :+ b) :* m) refl (a ∸ b) b r m)
          (trans (cong (λ z → r + z * m) (NP.m∸n+n≡m b≤a)) (sym eqn))))
  ... | no b≰a = inj₂ (b ∸ suc a , trans (cong (_+ suc (b ∸ suc a) * m) eqn)
        (trans (solve 4 (λ a t r m → (r :+ a :* m) :+ (con 1 :+ t) :* m := r :+ (con 1 :+ a :+ t) :* m) refl a (b ∸ suc a) r m)
          (trans (cong (λ z → r + z * m) (NP.m+[n∸m]≡n (NP.≰⇒> b≰a))) (sym eqJ))))

-- Every residue class mod m contains some j·d with j < m.
cover : ∀ n → Σ ℕ λ j → j < m × (Rep n j ⊎ Σ ℕ λ t → n + suc t * m ≡ j * d)
cover n with inverse
... | u , ud≡1 = j , m%n<n (u * n) m , decide
  where
  j = (u * n) % m
  open import Relation.Binary.PropositionalEquality using (module ≡-Reasoning)
  A : (j * d) % m ≡ ((u * n) * d) % m
  A = trans (%-distribˡ-* j d m)
        (trans (cong (λ z → (z * (d % m)) % m) (m%n%n≡m%n (u * n) m)) (sym (%-distribˡ-* (u * n) d m)))
  B : ((u * n) * d) % m ≡ n % m
  B = trans (cong (_% m) (solve 3 (λ u n d → (u :* n) :* d := n :* (u :* d)) refl u n d))
        (trans (%-distribˡ-* n (u * d) m)
          (trans (cong (λ z → ((n % m) * z) % m) ud≡1)
            (trans (sym (%-distribˡ-* n 1 m)) (cong (_% m) (NP.*-identityʳ n)))))
  jd≡n : (j * d) % m ≡ n % m
  jd≡n = trans A B
  eqn : n ≡ n % m + (n / m) * m
  eqn = m≡m%n+[m/n]*n n m
  eqj : j * d ≡ n % m + ((j * d) / m) * m
  eqj = trans (m≡m%n+[m/n]*n (j * d) m) (cong (_+ ((j * d) / m) * m) jd≡n)
  decide : Rep n j ⊎ Σ ℕ λ t → n + suc t * m ≡ j * d
  decide = split n (j * d) (n % m) (n / m) ((j * d) / m) eqn eqj

------------------------------------------------------------------------
-- Membership, gaps and symmetry.

-- n ∈ S, with the normal form j < m.
In : ℕ → Set
In n = Σ ℕ λ j → j < m × Rep n j

-- n ∈ S, with arbitrary non-negative coefficients.
In′ : ℕ → Set
In′ n = Σ ℕ λ i → Σ ℕ λ j → i * m + j * d ≡ n

in? : ∀ n → Dec (In n)
in? n = search′ n
  where
  open import Curves.SemigroupSum using (search)
  search′ : ∀ n → Dec (In n)
  search′ n = search (Rep n) (rep? n) m

-- Two elements n, n′ of S cannot sum to m·d − m − d.
not-both : ∀ {n n′} → n + n′ + m + d ≡ m * d → In′ n → In′ n′ → ⊥
not-both {n} {n′} h (i , j , en) (i′ , j′ , en′) = NP.<-irrefl refl (subst (m * d <_) eq lt)
  where
  q = suc (i + i′)
  s = suc (j + j′)
  eq : q * m + s * d ≡ m * d
  eq = trans (sym (solve 6 (λ i i′ j j′ m d → (i :* m :+ j :* d) :+ (i′ :* m :+ j′ :* d) :+ m :+ d :=
                   (con 1 :+ (i :+ i′)) :* m :+ (con 1 :+ (j :+ j′)) :* d) refl i i′ j j′ m d))
         (trans (cong₂ (λ a b → a + b + m + d) en en′) h)
  m∣sd : m ∣ s * d
  m∣sd = ∣m+n∣m⇒∣n (subst (m ∣_) (sym eq) (m∣m*n d)) (n∣m*n q)
  m≤s : m ≤ s
  m≤s = ∣⇒≤ (coprime-divisor cop (subst (m ∣_) (NP.*-comm s d) m∣sd))
  q*m>0 : 0 < q * m
  q*m>0 = NP.<-≤-trans m>0 (NP.m≤m+n m ((i + i′) * m))
  lt : m * d < q * m + s * d
  lt = subst (_< q * m + s * d) (NP.+-identityˡ (m * d)) (NP.+-mono-<-≤ q*m>0 (NP.*-monoˡ-≤ d m≤s))

-- A gap n satisfies n + m + d ≤ m·d.
gap-bound : ∀ n → ¬ In n → n + m + d ≤ m * d
gap-bound n ¬in with cover n
... | j , j<m , inj₁ r = ⊥-elim (¬in (j , j<m , r))
... | j , j<m , inj₂ (t , e) = NP.≤-trans
      (NP.+-monoˡ-≤ d (NP.+-monoʳ-≤ n (NP.m≤m+n m (t * m))))
      (NP.≤-trans (NP.≤-reflexive (cong (_+ d) e))
        (NP.≤-trans (NP.≤-reflexive (NP.+-comm (j * d) d)) (NP.*-monoˡ-≤ d j<m)))

-- Symmetry: if n is a gap and n + n′ + m + d = m·d, then n′ ∈ S.
symmetry : ∀ {n n′} → n + n′ + m + d ≡ m * d → ¬ In n → In n′
symmetry {n} {n′} h ¬in with cover n
... | j , j<m , inj₁ r = ⊥-elim (¬in (j , j<m , r))
... | j , j<m , inj₂ (t , e) = j′ , j′<m , t , trans (NP.+-comm (t * m) (j′ * d)) (sym n′≡)
  where
  j′ = m ∸ suc j
  j′<m : j′ < m
  j′<m = NP.∸-monoʳ-< (s≤s z≤n) j<m
  sj : suc j + j′ ≡ m
  sj = NP.m+[n∸m]≡n j<m
  md : m * d ≡ d + j * d + j′ * d
  md = trans (cong (_* d) (sym sj)) (solve 3 (λ j j′ d → (con 1 :+ j :+ j′) :* d := d :+ j :* d :+ j′ :* d) refl j j′ d)
  -- (j·d + d) + n′ = (j·d + d) + (j′·d + t·m)
  key : (j * d + d) + n′ ≡ (j * d + d) + (j′ * d + t * m)
  key = trans (cong (λ z → (z + d) + n′) (sym e))
        (trans (solve 5 (λ n m T d n′ → ((n :+ (m :+ T)) :+ d) :+ n′ := ((n :+ n′ :+ m :+ d) :+ T)) refl n m (t * m) d n′)
          (trans (cong (_+ t * m) h)
            (trans (cong (_+ t * m) md)
              (solve 4 (λ d J J′ T → (d :+ J :+ J′) :+ T := (J :+ d) :+ (J′ :+ T)) refl d (j * d) (j′ * d) (t * m)))))
  n′≡ : n′ ≡ j′ * d + t * m
  n′≡ = NP.+-cancelˡ-≡ (j * d + d) _ _ key
