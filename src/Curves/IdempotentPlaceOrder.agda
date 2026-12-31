{-# OPTIONS --safe --without-K #-}
-- The order of vanishing at a place cut out by an idempotent modulo a prime element.
--
-- Setting. R is a commutative ring and π ∈ R is a non-zero-divisor (`cancel`). Write D j v for v ∈ πʲR.
-- e ∈ R is an idempotent modulo π (e² − e ∈ πR) whose component e·R/πR is a domain:
--     `prime`   e·ab ∈ πR ⇒ e·a ∈ πR or e·b ∈ πR.
-- Every non-zero g divides some πᶜ·u with e·u ∉ πR (`bound`; for y^m = f(x) this is g·g* = N(g), the norm).
--
-- Construction. Newton's iteration for idempotents, E₀ = e, E_{k+1} = E_k − (E_k² − E_k)(2E_k − 1), gives
--     E_k² − E_k ∈ π^{k+1}R      (`idem-E`; the defect d becomes d²(4d − 3)),
--     E_k − E_j ∈ π^{j+1}R, j ≤ k (`coh`).
-- `At k N g` says that E_N·g ∈ πᵏR and E_N·g ∉ π^{k+1}R, with k ≤ N. It does not depend on N (`raise`).
-- Results.
--   `At-unique`, `At-cong`, `At-nonzero`;
--   `At-*`      orders add: E·ab ≡ (Ea)(Eb) modulo π^{N+1}, and the unit parts multiply by `prime` (`unit`);
--   `At-+`      ord a < ord b ⇒ ord (a + b) = ord a;
--   `At-exists` every g ≠ 0 has an order, at most c from `bound`.
--   `zeroOrder` ν is a `Curves.FractionZeroOrder.ZeroOrder` of R;
--   `coprime-idempotent` hk ∈ πR and ah + bk ≡ 1 (mod π) give the idempotent e = bk modulo π.
-- So ν is the π-adic order of the e-component of the π-adic completion, computed without the completion.
--
-- Reference: idempotent lifting modulo a nilpotent ideal, N. Jacobson, Basic Algebra II, 2nd ed., 1989,
-- Section 4.6 (Proposition 4.11 and the formula e ↦ 3e² − 2e³); for places of a function field,
-- J. Neukirch, Algebraic Number Theory, GTM 322, Ch. II, Proposition 8.2.
open import Algebra.Bundles using (CommutativeRing)
module Curves.IdempotentPlaceOrder {c ℓ} (R : CommutativeRing c ℓ) (π : CommutativeRing.Carrier R)
  (cancel : ∀ {a b} → CommutativeRing._≈_ R (CommutativeRing._*_ R π a) (CommutativeRing._*_ R π b) →
                       CommutativeRing._≈_ R a b)
  where

open CommutativeRing R
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Function.Base using (_$_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Nullary using (¬_; Dec; yes; no)
import Relation.Binary.PropositionalEquality as P
open import Polynomial.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; _:-_; con)
open import Curves.FractionZeroOrder using (ZeroOrder)

------------------------------------------------------------------
-- Powers of π and the ideals πʲR.

π^ : ℕ → Carrier
π^ zero = 1#
π^ (suc n) = π * π^ n

-- A record, so that j is determined by the type D j v (π^ is not injective).
record D (j : ℕ) (v : Carrier) : Set (c ⊔ ℓ) where
  constructor dv
  field
    wit : Carrier
    eq : v ≈ π^ j * wit

π^-+ : ∀ a b → π^ (a ℕ.+ b) ≈ π^ a * π^ b
π^-+ zero b = sym (*-identityˡ _)
π^-+ (suc a) b = trans (*-congˡ (π^-+ a b)) (sym (*-assoc _ _ _))

D-cong : ∀ {j x y} → x ≈ y → D j x → D j y
D-cong e (dv w h) = dv w $ trans (sym e) h

D-zero : ∀ {j} → D j 0#
D-zero = dv 0# $ sym (zeroʳ _)

D-0 : ∀ {x} → D 0 x
D-0 {x} = dv x $ sym (*-identityˡ x)

D-+ : ∀ {j x y} → D j x → D j y → D j (x + y)
D-+ {j} (dv a ea) (dv b eb) = dv (a + b) $ trans (+-cong ea eb) (sym (distribˡ (π^ j) a b))

D-neg : ∀ {j x} → D j x → D j (- x)
D-neg {j} (dv a ea) = dv (- a) $ trans (-‿cong ea) (solve 2 (λ p a → :- (p :* a) := p :* (:- a)) refl (π^ j) a)

D-− : ∀ {j x y} → D j x → D j y → D j (x - y)
D-− dx dy = D-+ dx (D-neg dy)

-- x ∈ πʲR when x − y and y are.
D-from : ∀ {j x y} → D j (x - y) → D j y → D j x
D-from {x = x} {y} d dy = D-cong (solve 2 (λ x y → (x :- y) :+ y := x) refl x y) (D-+ d dy)

D-*ˡ : ∀ {j x} a → D j x → D j (a * x)
D-*ˡ {j} a (dv w h) = dv (a * w) $ trans (*-congˡ h) (solve 3 (λ a p w → a :* (p :* w) := p :* (a :* w)) refl a (π^ j) w)

D-*ʳ : ∀ {j x} a → D j x → D j (x * a)
D-*ʳ a d = D-cong (*-comm _ _) (D-*ˡ a d)

D-* : ∀ {i j x y} → D i x → D j y → D (i ℕ.+ j) (x * y)
D-* {i} {j} (dv a ea) (dv b eb) = dv (a * b) $ trans (*-cong ea eb)
  (trans (solve 4 (λ p a q b → (p :* a) :* (q :* b) := (p :* q) :* (a :* b)) refl (π^ i) a (π^ j) b)
    (*-congʳ (sym (π^-+ i j))))

D-≤ : ∀ {i j x} → i ≤ j → D j x → D i x
D-≤ {i} le d with NP.m≤n⇒∃[o]m+o≡n le
... | o , P.refl = let dv w h = d in dv (π^ o * w) $ trans h (trans (*-congʳ (π^-+ i o)) (*-assoc _ _ _))

D-pow : ∀ a → D a (π^ a)
D-pow a = dv 1# $ sym (*-identityʳ _)

cancel^ : ∀ a {x y} → π^ a * x ≈ π^ a * y → x ≈ y
cancel^ zero h = trans (sym (*-identityˡ _)) (trans h (*-identityˡ _))
cancel^ (suc a) {x} {y} h = cancel^ a (cancel (trans (sym (*-assoc π (π^ a) x)) (trans h (*-assoc π (π^ a) y))))

-- πᵃx ∈ π^{a+j}R ⇒ x ∈ πʲR.
D-unshift : ∀ a {j x} → D (a ℕ.+ j) (π^ a * x) → D j x
D-unshift a {j} (dv w h) = dv w $ cancel^ a (trans h (trans (*-congʳ (π^-+ a j)) (*-assoc _ _ _)))

-- πᵃx ∈ π^{a+1}R ⇒ x ∈ πR.
D-unshift₁ : ∀ a {x} → D (suc a) (π^ a * x) → D 1 x
D-unshift₁ a {x} d = D-unshift a (P.subst (λ t → D t (π^ a * x)) (NP.+-comm 1 a) d)

D-shift₁ : ∀ a {x} → D 1 x → D (suc a) (π^ a * x)
D-shift₁ a {x} d = P.subst (λ t → D t (π^ a * x)) (NP.+-comm a 1) (D-* (D-pow a) d)

------------------------------------------------------------------
-- A coprime factorization modulo π gives an idempotent modulo π: if hk ∈ πR and ah + bk ≡ 1 (mod π), then
-- e = bk satisfies e² − e = bk·(ah + bk − 1) − ab·hk ∈ πR. For y^m = f(x) and a factorization
-- Y^m − f ≡ H·K (mod p) with H, K coprime, take h = H(y), k = K(y).

coprime-idempotent : ∀ h k a b → D 1 (h * k) → D 1 (a * h + b * k - 1#) → D 1 ((b * k) * (b * k) - b * k)
coprime-idempotent h k a b dhk dt = D-cong
  (solve 4 (λ h k a b → (b :* k) :* (a :* h :+ b :* k :- con (+ 1)) :- (a :* b) :* (h :* k) :=
                         (b :* k) :* (b :* k) :- b :* k) refl h k a b)
  (D-− (D-*ˡ (b * k) dt) (D-*ˡ (a * b) dhk))

------------------------------------------------------------------
-- A decidable predicate on ℕ that holds at 0 and fails at c + 1 has a last true value k ≤ c.

search : ∀ {p} (Q : ℕ → Set p) → (∀ j → Dec (Q j)) → Q 0 → ∀ c → ¬ Q (suc c) →
         Σ ℕ λ k → k ≤ c × Q k × ¬ Q (suc k)
search Q dQ q0 zero n1 = 0 , z≤n , q0 , n1
search Q dQ q0 (suc c) n with dQ (suc c)
... | yes q = suc c , NP.≤-refl , q , n
... | no nq = let (k , le , qk , nk) = search Q dQ q0 c nq in k , NP.m≤n⇒m≤1+n le , qk , nk

------------------------------------------------------------------
-- Newton's iteration for idempotents.

module Lift (e : Carrier) (idem : D 1 (e * e - e)) where

  E : ℕ → Carrier
  E zero = e
  E (suc k) = E k - (E k * E k - E k) * (E k + E k - 1#)

  private
    defect : ∀ x → let d = x * x - x ; y = x - d * (x + x - 1#) in
             y * y - y ≈ d * (d * ((d + d + d + d) - (1# + (1# + 1#))))
    defect = solve 1 (λ x → let d = x :* x :- x ; y = x :- d :* (x :+ x :- con (+ 1)) in
      y :* y :- y := d :* (d :* ((d :+ d :+ d :+ d) :- (con (+ 3))))) refl

    jump : ∀ x → let d = x * x - x in (x - d * (x + x - 1#)) - x ≈ - (d * (x + x - 1#))
    jump = solve 1 (λ x → let d = x :* x :- x in (x :- d :* (x :+ x :- con (+ 1))) :- x :=
      :- (d :* (x :+ x :- con (+ 1)))) refl

  idem-E : ∀ k → D (suc k) (E k * E k - E k)
  idem-E zero = idem
  idem-E (suc k) = D-cong (sym (defect (E k)))
    (D-≤ (s≤s (NP.m≤n+m (suc k) k)) (D-* (idem-E k) (D-*ʳ _ (idem-E k))))

  step : ∀ k → D (suc k) (E (suc k) - E k)
  step k = D-cong (sym (jump (E k))) (D-neg (D-*ʳ _ (idem-E k)))

  private
    chain : ∀ x y z → x - z ≈ (x - y) + (y - z)
    chain = solve 3 (λ x y z → x :- z := (x :- y) :+ (y :- z)) refl

    coh′ : ∀ j o → D (suc j) (E (o ℕ.+ j) - E j)
    coh′ j zero = D-cong (sym (-‿inverseʳ (E j))) D-zero
    coh′ j (suc o) = D-cong (sym (chain _ (E (o ℕ.+ j)) _))
      (D-+ (D-≤ (s≤s (NP.m≤n+m j o)) (step (o ℕ.+ j))) (coh′ j o))

  coh : ∀ {j k} → j ≤ k → D (suc j) (E k - E j)
  coh {j} le with NP.m≤n⇒∃[o]m+o≡n le
  ... | o , eq = P.subst (λ t → D (suc j) (E t - E j)) (P.trans (NP.+-comm o j) eq) (coh′ j o)

------------------------------------------------------------------
-- The order at the place of e.

module Place (e : Carrier) (idem : D 1 (e * e - e))
  (prime : ∀ a b → D 1 (e * (a * b)) → D 1 (e * a) ⊎ D 1 (e * b))
  (dec-D : ∀ j v → Dec (D j v))
  (dec0 : ∀ a → Dec (a ≈ 0#))
  (bound : ∀ g → ¬ g ≈ 0# → Σ ℕ λ c → Σ Carrier λ g* → Σ Carrier λ u → (g * g* ≈ π^ c * u) × ¬ D 1 (e * u))
  where

  open Lift e idem public

  At : ℕ → ℕ → Carrier → Set (c ⊔ ℓ)
  At k N g = k ≤ N × D k (E N * g) × ¬ D (suc k) (E N * g)

  private
    -- E_M·g and E_N·g agree modulo π^{N+1}.
    diff : ∀ {N M} g → N ≤ M → D (suc N) (E M * g - E N * g)
    diff {N} {M} g le = D-cong (solve 3 (λ a b g → (a :- b) :* g := a :* g :- b :* g) refl (E M) (E N) g)
      (D-*ʳ g (coh le))

    move : ∀ {N M j} g → N ≤ M → j ≤ suc N → D j (E N * g) → D j (E M * g)
    move g le lj d = D-from (D-≤ lj (diff g le)) d

    back : ∀ {N M j} g → N ≤ M → j ≤ suc N → D j (E M * g) → D j (E N * g)
    back {N} {M} g le lj d = D-from (D-cong (solve 2 (λ a b → :- (a :- b) := b :- a) refl (E M * g) (E N * g)) (D-neg (D-≤ lj (diff g le)))) d

    -- Every E_N ≡ e modulo π.
    to-e : ∀ N x → D 1 (E N * x) → D 1 (e * x)
    to-e N x d = back {0} {N} x z≤n (s≤s z≤n) d

  raise : ∀ {k N M g} → N ≤ M → At k N g → At k M g
  raise {g = g} le (kN , d , nd) =
    NP.≤-trans kN le , move g le (NP.m≤n⇒m≤1+n kN) d , λ d′ → nd (back g le (s≤s kN) d′)

  At-cong : ∀ {k N g g′} → g ≈ g′ → At k N g → At k N g′
  At-cong e (kN , d , nd) = kN , D-cong (*-congˡ e) d , λ d′ → nd (D-cong (*-congˡ (sym e)) d′)

  At-unique : ∀ {k k′ N N′ g} → At k N g → At k′ N′ g → k P.≡ k′
  At-unique {k} {k′} {N} {N′} a a′ with NP.<-cmp k k′
  ... | tri≈ _ eq _ = eq
  ... | tri< lt _ _ =
    let (_ , _ , nd) = raise (NP.m≤m+n N N′) a ; (_ , d′ , _) = raise (NP.m≤n+m N′ N) a′
    in ⊥-elim (nd (D-≤ lt d′))
  ... | tri> _ _ gt =
    let (_ , d , _) = raise (NP.m≤m+n N N′) a ; (_ , _ , nd′) = raise (NP.m≤n+m N′ N) a′
    in ⊥-elim (nd′ (D-≤ gt d))

  At-nonzero : ∀ {k N g} → At k N g → ¬ g ≈ 0#
  At-nonzero (_ , _ , nd) z = nd (D-cong (sym (trans (*-congˡ z) (zeroʳ _))) D-zero)

  -- The unit part: E_N·g = πᵏ·a₁ with e·a₁ ∉ πR.
  unit : ∀ {k N g} → At k N g → Σ Carrier λ a₁ → (E N * g ≈ π^ k * a₁) × ¬ D 1 (e * a₁)
  unit {k} {N} {g} (kN , dv a₁ h , nd) = a₁ , h , λ z → nd (D-cong (sym h) (D-shift₁ k (a₁-in z)))
    where
      -- π^k·(E a₁ − a₁) ≈ (E² − E)·g ∈ π^{N+1}R.
      twice : π^ k * (E N * a₁ - a₁) ≈ (E N * E N - E N) * g
      twice = begin
        π^ k * (E N * a₁ - a₁)        ≈⟨ solve 3 (λ p x a → p :* (x :* a :- a) := x :* (p :* a) :- p :* a) refl (π^ k) (E N) a₁ ⟩
        E N * (π^ k * a₁) - π^ k * a₁ ≈⟨ +-cong (*-congˡ (sym h)) (-‿cong (sym h)) ⟩
        E N * (E N * g) - E N * g     ≈⟨ solve 2 (λ x g → x :* (x :* g) :- x :* g := (x :* x :- x) :* g) refl (E N) g ⟩
        (E N * E N - E N) * g ∎
        where open import Relation.Binary.Reasoning.Setoid setoid
      a₁-in : D 1 (e * a₁) → D 1 a₁
      a₁-in z =
        let Ea₁ : D 1 (E N * a₁)
            Ea₁ = D-from (D-cong (solve 3 (λ x e a → (x :- e) :* a := x :* a :- e :* a) refl (E N) e a₁)
                                 (D-*ʳ a₁ (coh {0} {N} z≤n))) z
            gap : D 1 (E N * a₁ - a₁)
            gap = D-unshift₁ k (D-≤ (s≤s kN) (D-cong (sym twice) (D-*ʳ g (idem-E N))))
        in D-cong (solve 2 (λ x a → x :- (x :- a) := a) refl (E N * a₁) a₁) (D-− Ea₁ gap)

  At-* : ∀ {α β N N′ a b} → At α N a → At β N′ b → At (α ℕ.+ β) (α ℕ.+ β ℕ.+ (N ℕ.+ N′)) (a * b)
  At-* {α} {β} {N} {N′} {a} {b} A B =
    NP.m≤m+n _ _ , D-from (D-≤ (NP.≤-trans (NP.m≤m+n (α ℕ.+ β) (N ℕ.+ N′)) (NP.n≤1+n _)) err) prod-in ,
    λ d → let z = D-unshift₁ (α ℕ.+ β) (D-cong eq (D-from (D-cong flip (D-neg (D-≤ (s≤s (NP.m≤m+n _ _)) err))) d))
          in [ na , nb ] (prime a₁ b₁ (D-*ˡ e z))
    where
      M = α ℕ.+ β ℕ.+ (N ℕ.+ N′)
      open import Data.Sum.Base using ([_,_])
      A′ = raise {M = M} (NP.≤-trans (NP.m≤m+n N N′) (NP.m≤n+m _ (α ℕ.+ β))) A
      B′ = raise {M = M} (NP.≤-trans (NP.m≤n+m N′ N) (NP.m≤n+m _ (α ℕ.+ β))) B
      U = unit A′
      W = unit B′
      a₁ = proj₁ U
      b₁ = proj₁ W
      na = proj₂ (proj₂ U)
      nb = proj₂ (proj₂ W)
      -- E·ab − (Ea)(Eb) = −(E² − E)·ab.
      err : D (suc M) (E M * (a * b) - (E M * a) * (E M * b))
      err = D-cong (solve 3 (λ x a b → :- ((x :* x :- x) :* (a :* b)) := x :* (a :* b) :- (x :* a) :* (x :* b)) refl (E M) a b)
                   (D-neg (D-*ʳ _ (idem-E M)))
      flip : - (E M * (a * b) - (E M * a) * (E M * b)) ≈ (E M * a) * (E M * b) - E M * (a * b)
      flip = solve 2 (λ x y → :- (x :- y) := y :- x) refl _ _
      eq : (E M * a) * (E M * b) ≈ π^ (α ℕ.+ β) * (a₁ * b₁)
      eq = trans (*-cong (proj₁ (proj₂ U)) (proj₁ (proj₂ W)))
        (trans (solve 4 (λ p a q b → (p :* a) :* (q :* b) := (p :* q) :* (a :* b)) refl (π^ α) a₁ (π^ β) b₁)
               (*-congʳ (sym (π^-+ α β))))
      prod-in : D (α ℕ.+ β) ((E M * a) * (E M * b))
      prod-in = D-cong (sym eq) (D-*ʳ _ (D-pow (α ℕ.+ β)))

  At-+ : ∀ {α β N N′ a b} → At α N a → At β N′ b → α < β → At α (N ℕ.+ N′) (a + b)
  At-+ {α} {β} {N} {N′} {a} {b} A B lt =
    kM , D-cong (sym (distribˡ _ a b)) (D-+ da (D-≤ (NP.<⇒≤ lt) db)) ,
    λ d → nda (D-cong (solve 3 (λ x a b → x :* (a :+ b) :- x :* b := x :* a) refl (E M) a b) (D-− d (D-≤ lt db)))
    where
      M = N ℕ.+ N′
      A′ = raise {M = M} (NP.m≤m+n N N′) A
      B′ = raise {M = M} (NP.m≤n+m N′ N) B
      kM = proj₁ A′
      da = proj₁ (proj₂ A′)
      nda = proj₂ (proj₂ A′)
      db = proj₁ (proj₂ B′)

  At-exists : ∀ g → ¬ g ≈ 0# → Σ ℕ λ k → Σ ℕ λ N → At k N g
  At-exists g nz =
    let (c , g* , u , h , nu) = bound g nz
        top : ¬ D (suc c) (E c * g)
        top d = nu (to-e c u (D-unshift₁ c (D-cong
          (trans (*-assoc _ _ _) (trans (*-congˡ h) (solve 3 (λ x p u → x :* (p :* u) := p :* (x :* u)) refl (E c) (π^ c) u)))
          (D-*ʳ g* d))))
        (k , le , dk , nk) = search (λ j → D j (E c * g)) (λ j → dec-D j _) D-0 c top
    in k , c , le , dk , nk

  ------------------------------------------------------------------
  -- ν as a ZeroOrder.

  private
    ν′ : ∀ a → Dec (a ≈ 0#) → ℕ
    ν′ a (yes _) = 0
    ν′ a (no nz) = proj₁ (At-exists a nz)

    ν′-spec : ∀ a (d : Dec (a ≈ 0#)) → ¬ a ≈ 0# → Σ ℕ λ N → At (ν′ a d) N a
    ν′-spec a (yes z) nz = ⊥-elim (nz z)
    ν′-spec a (no nz) _ = proj₂ (At-exists a nz)

  ν : Carrier → ℕ
  ν a = ν′ a (dec0 a)

  ν-spec : ∀ a → ¬ a ≈ 0# → Σ ℕ λ N → At (ν a) N a
  ν-spec a = ν′-spec a (dec0 a)

  ν-unique : ∀ {k N a} → At k N a → ν a P.≡ k
  ν-unique A = At-unique (proj₂ (ν-spec _ (At-nonzero A))) A

  private
    ν′-cong : ∀ {a b} → a ≈ b → (da : Dec (a ≈ 0#)) (db : Dec (b ≈ 0#)) → ν′ a da P.≡ ν′ b db
    ν′-cong e (yes _) (yes _) = P.refl
    ν′-cong e (yes za) (no nb) = ⊥-elim (nb (trans (sym e) za))
    ν′-cong e (no na) (yes zb) = ⊥-elim (na (trans e zb))
    ν′-cong e (no na) (no nb) = P.sym (At-unique (proj₂ (ν′-spec _ (no nb) nb)) (At-cong e (proj₂ (ν′-spec _ (no na) na))))

  ν-cong : ∀ {a b} → a ≈ b → ν a P.≡ ν b
  ν-cong e = ν′-cong e (dec0 _) (dec0 _)

  ν-* : ∀ {a b} → ¬ a ≈ 0# → ¬ b ≈ 0# → ν (a * b) P.≡ ν a ℕ.+ ν b
  ν-* na nb = ν-unique (At-* (proj₂ (ν-spec _ na)) (proj₂ (ν-spec _ nb)))

  *-nonzero : ∀ {a b} → ¬ a ≈ 0# → ¬ b ≈ 0# → ¬ a * b ≈ 0#
  *-nonzero na nb = At-nonzero (At-* (proj₂ (ν-spec _ na)) (proj₂ (ν-spec _ nb)))

  +-strict : ∀ {a b} → ¬ a ≈ 0# → ¬ b ≈ 0# → ν a < ν b → ¬ a + b ≈ 0# × ν (a + b) P.≡ ν a
  +-strict na nb lt = let S = At-+ (proj₂ (ν-spec _ na)) (proj₂ (ν-spec _ nb)) lt in At-nonzero S , ν-unique S

  zeroOrder : ZeroOrder R
  zeroOrder = record { ν = ν ; ν-cong = ν-cong ; *-nonzero = *-nonzero ; ν-* = ν-* ; +-strict = +-strict }
