{-# OPTIONS --safe --without-K #-}
-- Weil-type bound for the curve y^m = f(x) over F = Fin q, q = mE + 1, m ≥ 1: for f of degree d with
-- gcd(m, d) = 1, the number of affine points
--     n = m · N 1 + #roots f,      N 1 = #{x | f x ≠ 0, (f x)^E = 1},
-- satisfies |n − q| ≤ m (C r + d) for some r with r² ≤ q, where C = `constant m d` depends only on m and d
-- (`bound`). Hence |n − q| = O(√q) for fixed m and d.
--
-- Proof. `Curves.StepanovBoundMany.stepanov` with the parameters of `Curves.StepanovScaleMany` gives
-- m N c ≤ q + C r for every c. The classes c with c^m = 1 cover F up to the roots of f
-- (`Curves.StepanovCoverMany.cover`); there are at most m of them (`Curves.RootsOfUnity.μ-bound`) and
-- c = 1 is one of them, so the classes other than 1 contribute at most (m − 1)(q + C r)/m.
--
-- Source: W. M. Schmidt, Equations over Finite Fields: An Elementary Approach, LNM 536, Ch. I §3 and Ch. II.
-- The case m = 2 is `Curves.StepanovError`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Curves.StepanovErrorMany {m E : ℕ}
  {_⊕_ _⊗_ : Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E))}
  {⊖_ : Fin (suc (m Data.Nat.Base.* E)) → Fin (suc (m Data.Nat.Base.* E))} {𝟘 𝟙 : Fin (suc (m Data.Nat.Base.* E))}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_)
import Curves.StepanovAuxiliaryMany {m} {E} isField inverse nontrivial as SA
import Curves.PolynomialDegree Ring SA.dom as D1
import Curves.StepanovBoundMany {m} {E} isField inverse nontrivial as SB
import Curves.StepanovCoverMany {m} {E} isField inverse nontrivial as SC
import Curves.RootsOfUnity isField inverse nontrivial as RU
open import Curves.StepanovScaleMany
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Ring) using (_^_)
open import Data.Nat.Base using (_*_; _≤_; _<_; _∸_; zero; s≤s; z≤n)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; *-distribˡ-+; +-mono-≤; +-monoʳ-≤; *-monoʳ-≤)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Properties using (_≟_)
import Data.List.Membership.Propositional.Properties as ∈P
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Base using (List; []; _∷_; length; allFin; filter)
open import Data.List.Properties using (length-tabulate; length-filter)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong; refl)
private
  q = SB.q
  module F = CommutativeRing Ring

-- Count by vertical fibres: m points over each x with f x ≠ 0 and (f x)^E = 1, one over each root.
affine : Poly → ℕ
affine f = m * SB.N f 𝟙 + length (SC.rootsOf f)

Error : ℕ → ℕ → ℕ → Set
Error m d n = ∃ λ r → 1 ≤ r × r * r ≤ q × n ≤ q + m * (constant m d * r + d) × q ≤ n + m * (constant m d * r + d)

private
  sumG : (Fin q → ℕ) → List (Fin q) → ℕ
  sumG g [] = 0
  sumG g (c ∷ cs) = g c + sumG g cs

  sumG-total : ∀ {g B} cs → (∀ c → m * g c ≤ B) → m * sumG g cs ≤ length cs * B
  sumG-total [] h = ≤-reflexive (Data.Nat.Properties.*-zeroʳ m)
  sumG-total {g} {B} (c ∷ cs) h = ≤-trans (≤-reflexive (*-distribˡ-+ m (g c) (sumG g cs)))
    (≤-trans (+-mono-≤ (h c) (sumG-total cs h)) (≤-reflexive refl))

  sumG-member : ∀ {g B c₁ cs} → (∀ c → m * g c ≤ B) → c₁ ∈ cs →
    m * sumG g cs + B ≤ m * g c₁ + length cs * B
  sumG-member {g} {B} {c₁} {c ∷ cs} h (here refl) = ≤-trans
    (≤-trans (+-mono-≤ (≤-reflexive (*-distribˡ-+ m (g c₁) (sumG g cs))) (≤-reflexive refl)) (≤-reflexive (assocA m (g c₁) (sumG g cs) B)))
    (≤-trans (+-monoʳ-≤ (m * g c₁) (+-mono-≤ (sumG-total cs h) (≤-reflexive refl) )) (≤-reflexive (assocB m (g c₁) (length cs) B)))
    where
    assocA : ∀ m a s B → m * a + m * s + B ≡ m * a + (m * s + B)
    assocA = solve-∀
    assocB : ∀ m a l B → m * a + (l * B + B) ≡ m * a + (suc l) * B
    assocB = solve-∀
  sumG-member {g} {B} {c₁} {c ∷ cs} h (there mem) = ≤-trans
    (≤-reflexive (assocC m (g c) (sumG g cs) B))
    (≤-trans (+-mono-≤ (h c) (sumG-member h mem)) (≤-reflexive (assocD B m (g c₁) (length cs))))
    where
    assocC : ∀ m a s B → m * (a + s) + B ≡ m * a + (m * s + B)
    assocC = solve-∀
    assocD : ∀ B m a l → B + (m * a + l * B) ≡ m * a + (suc l) * B
    assocD = solve-∀

  one-pow : ∀ n → 𝟙 ^ n ≡ 𝟙
  one-pow zero = refl
  one-pow (suc n) = trans (cong (𝟙 ⊗_) (one-pow n)) (F.*-identityˡ 𝟙)

  sumF≡sumG : ∀ f cs xs → SC.sumF f cs xs ≡ sumG (λ c → length (filter (SB.counted? f c) xs)) cs
  sumF≡sumG f [] xs = refl
  sumF≡sumG f (c ∷ cs) xs = cong (length (filter (SB.counted? f c) xs) +_) (sumF≡sumG f cs xs)

  N≤q : ∀ f c → SB.N f c ≤ q
  N≤q f c = ≤-trans (length-filter (SB.counted? f c) (allFin q)) (≤-reflexive (length-tabulate (λ x → x)))

-- The count bound under any independence hypothesis `SA.Indep` (e.g. gcd(m, d) = 1, or a good place).
bound-indep : ∀ f {d} → D1.Degree f d → SA.Indep f d → 1 ≤ m → Error m d (affine f)
bound-indep f {d} Df ind 1≤m = finish (scale m E d 1≤m)
  where
  finish : (∃ λ t → E < K m (suc t) + d × (1 ≤ t → K m t + d ≤ E)) → Error m d (affine f)
  finish (t , hi , fits) = radius t , positive t , radius² m t E d 1≤m fits ,
    combine′
    where
    h = constant m d * radius t

    positive : ∀ t → 1 ≤ radius t
    positive zero = s≤s z≤n
    positive (suc _) = s≤s z≤n

    count : ∀ c → m * SB.N f c ≤ q + h
    count c = estimate m t E d (SB.N f c) 1≤m hi fits (N≤q f c)
      λ p → apply (conditions m t d E 1≤m p (fits p))
      where
      apply : 1 ≤ L t d × 1 ≤ K m t × m * t ≤ E ×
        m * t * (m * t * d + K m t + L t d) < m * (L t d * K m t) ×
        m * (K m t ∸ 1) + m * d < q →
        m * t * SB.N f c ≤ (L t d ∸ 1) * q + ((m ∸ 1) * E) * d + K m t
      apply (l , k , mt , dim , sep) = SB.stepanov f Df ind 1≤m c {L t d} {K m t} {m * t} mt dim sep

    unit-mem : 𝟙 ∈ RU.μ m
    unit-mem = ∈P.∈-filter⁺ (λ c → c ^ m ≟ 𝟙) (∈P.∈-allFin 𝟙) (one-pow m)

    sums : m * SC.sumF f (RU.μ m) (allFin q) + (q + h) ≤ m * SB.N f 𝟙 + m * (q + h)
    sums = ≤-trans (≤-trans (+-mono-≤ (≤-reflexive (cong (m *_) (sumF≡sumG f (RU.μ m) (allFin q)))) (≤-reflexive refl))
      (sumG-member {c₁ = 𝟙} count unit-mem))
      (+-monoʳ-≤ (m * SB.N f 𝟙) (*-monoˡ-≤′ (RU.μ-bound m 1≤m)))
      where
      *-monoˡ-≤′ : length (RU.μ m) ≤ m → length (RU.μ m) * (q + h) ≤ m * (q + h)
      *-monoˡ-≤′ le = Data.Nat.Properties.*-monoˡ-≤ (q + h) le

    combine′ = combine m q d h (SB.N f 𝟙) (SC.sumF f (RU.μ m) (allFin q)) (length (SC.rootsOf f)) 1≤m
      (SC.cover f Df) (SC.roots≤d f Df) (count 𝟙) sums

bound : ∀ f {d} → D1.Degree f d → Coprime m d → 1 ≤ m → Error m d (affine f)
bound f {d} Df cop = bound-indep f Df (SA.indep-coprime f Df cop)
