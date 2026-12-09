{-# OPTIONS --safe --without-K #-}
-- Gaussian elimination as a constructive dichotomy over a field F with
-- decidable equality: a finite family of vectors in F^d either spans F^d,
-- with explicit coefficients for every target, or has a nonzero
-- annihilating row (`eliminate`). Induction on d pivots on the first
-- coordinate. If no vector has a nonzero first coordinate, the first
-- coordinate row annihilates the family. Otherwise, with u = v/v₀, the
-- projection P(x) = tail(x − x₀u) reduces the dimension; spanning lifts
-- by restoring the multiple of v, and a row ψ for P(v) lifts to
-- φ = (−ψ·tail u, ψ), so that φ·x = ψ·P(x).
--
-- `rows d` lists the nonzero rows normalized at their first nonzero
-- coordinate: (1, t) for every t ∈ F^(d−1), then (0, g) for g ∈ rows (d−1).
-- Every nonzero row is a nonzero multiple of a listed row (`normalize`),
-- and length (rows d)·q + 1 = length (rows d) + q^d (`rows-count`), i.e.
-- |rows d| = (q^d − 1)/(q − 1). Each listed row g has a preimage for every
-- a (`preimage`), so x ↦ g·x is onto F.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Finite using (Finite)
open import Relation.Nullary.Negation using (¬_)
module SmallWood.Elimination {ℓf} (F : CommutativeRing 0ℓ ℓf)
  (FF : Finite (CommutativeRing.setoid F))
  (inv : CommutativeRing.Carrier F → CommutativeRing.Carrier F)
  (inverse : ∀ x → ¬ CommutativeRing._≈_ F x (CommutativeRing.0# F) →
    CommutativeRing._≈_ F (CommutativeRing._*_ F x (inv x)) (CommutativeRing.1# F))
  (1≉0 : ¬ CommutativeRing._≈_ F (CommutativeRing.1# F) (CommutativeRing.0# F))
  where

open import Data.Nat.Base as N using (ℕ; _^_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc)
import Data.Fin.Properties as FinP
open import Data.Bool.Base using (if_then_else_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; map; length)
import Data.List.Properties as ListP
open import Data.List.Relation.Unary.Any as Any using (Any; here; there)
import Data.List.Relation.Unary.Any.Properties as AnyP
import Data.Vec.Base as Vec
import Data.Vec.Properties as VecP
import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
open import Relation.Nullary.Decidable using (yes; no; does; ¬?)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Probability.Finite using (vectors; vectors-size)
import Algebra.Properties.Ring
import Algebra.Properties.CommutativeSemigroup
import Algebra.Properties.CommutativeMonoid.Sum as CMSum
import Algebra.Properties.Semiring.Sum as SSum

open CommutativeRing F hiding (zero)
open import Relation.Binary.Reasoning.Setoid setoid
private
  module FF = Finite FF
  module R = Algebra.Properties.Ring ring
  module Mul = Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup
  module Σ+ = CMSum +-commutativeMonoid
  module Σ* = SSum semiring
  sum = Σ+.sum

------------------------------------------------------------------------
-- Vectors, rows and combinations.

Vector : ℕ → Set
Vector d = Fin d → Carrier

_≋_ : ∀ {d} → Vector d → Vector d → Set ℓf
x ≋ y = ∀ i → x i ≈ y i

cons : ∀ {d} → Carrier → Vector d → Vector (N.suc d)
cons a x zero = a
cons a x (suc i) = x i

tail : ∀ {d} → Vector (N.suc d) → Vector d
tail x i = x (suc i)

dot : ∀ {d} → Vector d → Vector d → Carrier
dot h x = sum (λ i → h i * x i)

combination : ∀ {a d} → (Fin a → Carrier) → (Fin a → Vector d) → Vector d
combination c v i = sum (λ s → c s * v s i)

-- Every target has explicit coefficients.
Spans : ∀ {a d} → (Fin a → Vector d) → Set ℓf
Spans {a} v = ∀ x → Σ (Fin a → Carrier) (λ c → x ≋ combination c v)

Nonzero : ∀ {d} → Vector d → Set ℓf
Nonzero {d} h = Σ (Fin d) (λ i → ¬ h i ≈ 0#)

Annihilates : ∀ {a d} → Vector d → (Fin a → Vector d) → Set ℓf
Annihilates h v = ∀ s → dot h (v s) ≈ 0#

data Dichotomy {a d} (v : Fin a → Vector d) : Set ℓf where
  spans : Spans v → Dichotomy v
  annihilator : ∀ h → Nonzero h → Annihilates h v → Dichotomy v

------------------------------------------------------------------------
-- Small algebra.

private
  -- Σ (f − g) ≈ Σ f − Σ g.
  sum-neg : ∀ {n} (f : Fin n → Carrier) → sum (λ i → - f i) ≈ - sum f
  sum-neg {N.zero} f = sym R.-0#≈0#
  sum-neg {N.suc n} f = trans (+-cong refl (sum-neg (λ i → f (suc i)))) (R.-‿+-comm (f zero) (sum (λ i → f (suc i))))

  sum-sub : ∀ {n} (f g : Fin n → Carrier) → sum (λ i → f i - g i) ≈ sum f - sum g
  sum-sub f g = trans (Σ+.∑-distrib-+ f (λ i → - g i)) (+-cong refl (sum-neg g))

  sum-zero : ∀ {n} (f : Fin n → Carrier) → (∀ i → f i ≈ 0#) → sum f ≈ 0#
  sum-zero {N.zero} f z = refl
  sum-zero {N.suc n} f z = trans (+-cong (z zero) (sum-zero (λ i → f (suc i)) (λ i → z (suc i)))) (+-identityˡ 0#)

  -- Only position t contributes.
  sum-single : ∀ {n} (t : Fin n) (f : Fin n → Carrier) → (∀ s → ¬ s ≡ t → f s ≈ 0#) → sum f ≈ f t
  sum-single zero f z = trans (+-cong refl (sum-zero (λ i → f (suc i)) (λ i → z (suc i) (λ ())))) (+-identityʳ (f zero))
  sum-single (suc t) f z = trans (+-cong (z zero (λ ())) (sum-single t (λ i → f (suc i)) (λ s ne → z (suc s) (λ e → ne (FinP.suc-injective e)))))
    (+-identityˡ _)

  -- a − p ≈ q implies a ≈ q + p.
  move : ∀ {a p q} → a - p ≈ q → a ≈ q + p
  move {a} {p} {q} e = begin
    a                 ≈⟨ sym (+-identityʳ a) ⟩
    a + 0#            ≈⟨ +-cong refl (sym (-‿inverseˡ p)) ⟩
    a + (- p + p)     ≈⟨ sym (+-assoc a (- p) p) ⟩
    (a - p) + p       ≈⟨ +-cong e refl ⟩
    q + p ∎

  x-x : ∀ a b → b + (a - b) ≈ a
  x-x a b = begin
    b + (a - b)       ≈⟨ +-comm b (a - b) ⟩
    (a - b) + b       ≈⟨ +-assoc a (- b) b ⟩
    a + (- b + b)     ≈⟨ +-cong refl (-‿inverseˡ b) ⟩
    a + 0#            ≈⟨ +-identityʳ a ⟩
    a ∎

  inverse′ : ∀ x → ¬ x ≈ 0# → inv x * x ≈ 1#
  inverse′ x nz = trans (*-comm (inv x) x) (inverse x nz)

dot-cong : ∀ {d} {h h′ x x′ : Vector d} → h ≋ h′ → x ≋ x′ → dot h x ≈ dot h′ x′
dot-cong eh ex = Σ+.sum-cong-≋ (λ i → *-cong (eh i) (ex i))

------------------------------------------------------------------------
-- One elimination step.

module Step {a d} (v : Fin a → Vector (N.suc d)) (t : Fin a) (pivot : ¬ v t zero ≈ 0#) where
  w = inv (v t zero)

  u : Vector (N.suc d)
  u k = v t k * w

  project : Vector (N.suc d) → Vector d
  project x i = x (suc i) - x zero * u (suc i)

  -- Annihilators lift: φ·x = ψ·P(x).
  lift-row : Vector d → Vector (N.suc d)
  lift-row ψ = cons (- dot ψ (tail u)) ψ

  lift-dot : ∀ ψ x → dot (lift-row ψ) x ≈ dot ψ (project x)
  lift-dot ψ x = begin
    - S * x zero + T                                      ≈⟨ +-comm _ T ⟩
    T + - S * x zero                                      ≈⟨ +-cong refl (trans (sym (R.-‿distribˡ-* S (x zero))) (-‿cong (*-comm S (x zero)))) ⟩
    T - x zero * S                                        ≈⟨ +-cong refl (-‿cong (Σ*.*-distribˡ-sum (x zero) (λ i → ψ i * u (suc i)))) ⟩
    T - sum (λ i → x zero * (ψ i * u (suc i)))            ≈⟨ sym (sum-sub (λ i → ψ i * x (suc i)) (λ i → x zero * (ψ i * u (suc i)))) ⟩
    sum (λ i → ψ i * x (suc i) - x zero * (ψ i * u (suc i)))
      ≈⟨ Σ+.sum-cong-≋ (λ i → +-cong refl (-‿cong (Mul.x∙yz≈y∙xz (x zero) (ψ i) (u (suc i))))) ⟩
    sum (λ i → ψ i * x (suc i) - ψ i * (x zero * u (suc i)))
      ≈⟨ Σ+.sum-cong-≋ (λ i → trans (+-cong refl (R.-‿distribʳ-* (ψ i) _)) (sym (distribˡ (ψ i) _ _))) ⟩
    dot ψ (project x) ∎
    where
    S = dot ψ (tail u)
    T = sum (λ i → ψ i * x (suc i))

  -- Spanning lifts: add the missing multiple of v_t.
  module Lift (cert : Spans (λ s → project (v s))) (x : Vector (N.suc d)) where
    c = proj₁ (cert (project x))
    c-eq = proj₂ (cert (project x))
    S₀ = sum (λ s → c s * v s zero)
    κ = (x zero - S₀) * w

    pick : Fin a → Carrier
    pick s = if does (s FinP.≟ t) then κ else 0#

    c′ : Fin a → Carrier
    c′ s = c s + pick s

    pick-sum : ∀ k → sum (λ s → pick s * v s k) ≈ κ * v t k
    pick-sum k = trans (sum-single t (λ s → pick s * v s k) zero-off) at-t
      where
      zero-off : ∀ s → ¬ s ≡ t → pick s * v s k ≈ 0#
      zero-off s ne with s FinP.≟ t
      ... | yes e = ⊥-elim (ne e)
      ... | no _ = zeroˡ (v s k)
      at-t : pick t * v t k ≈ κ * v t k
      at-t with t FinP.≟ t
      ... | yes _ = refl
      ... | no ne = ⊥-elim (ne P.refl)

    split : ∀ k → combination c′ v k ≈ combination c v k + κ * v t k
    split k = trans (Σ+.sum-cong-≋ (λ s → distribʳ (v s k) (c s) (pick s)))
      (trans (Σ+.∑-distrib-+ (λ s → c s * v s k) (λ s → pick s * v s k)) (+-cong refl (pick-sum k)))

    -- κ·v_t = (x₀ − S₀)·u.
    κu : ∀ k → κ * v t k ≈ (x zero - S₀) * u k
    κu k = trans (*-assoc _ w (v t k)) (*-cong refl (*-comm w (v t k)))

    at-zero : x zero ≈ combination c′ v zero
    at-zero = sym (begin
      combination c′ v zero                 ≈⟨ split zero ⟩
      S₀ + κ * v t zero                     ≈⟨ +-cong refl (trans (*-assoc _ w (v t zero)) (trans (*-cong refl (inverse′ (v t zero) pivot)) (*-identityʳ _))) ⟩
      S₀ + (x zero - S₀)                    ≈⟨ x-x (x zero) S₀ ⟩
      x zero ∎)

    -- c·(b − e·u) = c·b − (c·e)·u.
    expand-term : ∀ s i → c s * project (v s) i ≈ c s * v s (suc i) - (c s * v s zero) * u (suc i)
    expand-term s i = trans (distribˡ (c s) _ _) (+-cong refl (trans (sym (R.-‿distribʳ-* (c s) _)) (-‿cong (sym (*-assoc (c s) (v s zero) (u (suc i)))))))

    at-suc : ∀ i → x (suc i) ≈ combination c′ v (suc i)
    at-suc i = begin
      x (suc i)                                         ≈⟨ move (c-eq i) ⟩
      combination c (λ s → project (v s)) i + x zero * u (suc i)
        ≈⟨ +-cong (trans (Σ+.sum-cong-≋ (λ s → expand-term s i))
                     (trans (sum-sub (λ s → c s * v s (suc i)) (λ s → (c s * v s zero) * u (suc i)))
                       (+-cong refl (-‿cong (sym (Σ*.*-distribʳ-sum (u (suc i)) (λ s → c s * v s zero))))))) refl ⟩
      (C - S₀ * u (suc i)) + x zero * u (suc i)         ≈⟨ +-assoc C _ _ ⟩
      C + (- (S₀ * u (suc i)) + x zero * u (suc i))     ≈⟨ +-cong refl (trans (+-comm _ _) (trans (+-cong refl (R.-‿distribˡ-* S₀ (u (suc i)))) (sym (distribʳ (u (suc i)) (x zero) (- S₀))))) ⟩
      C + (x zero - S₀) * u (suc i)                     ≈⟨ +-cong refl (sym (κu (suc i))) ⟩
      C + κ * v t (suc i)                               ≈⟨ sym (split (suc i)) ⟩
      combination c′ v (suc i) ∎
      where C = combination c v (suc i)

    lifted : x ≋ combination c′ v
    lifted zero = at-zero
    lifted (suc i) = at-suc i

------------------------------------------------------------------------
-- The dichotomy.

private
  first-row : ∀ {d} → Vector (N.suc d)
  first-row = cons 1# (λ _ → 0#)

  first-dot : ∀ {d} (x : Vector (N.suc d)) → dot first-row x ≈ x zero
  first-dot x = trans (+-cong (*-identityˡ (x zero)) (sum-zero _ (λ i → zeroˡ (x (suc i))))) (+-identityʳ (x zero))

eliminate : ∀ {a d} (v : Fin a → Vector d) → Dichotomy v
eliminate {d = N.zero} v = spans (λ x → (λ _ → 0#) , λ ())
eliminate {a} {N.suc d} v with FinP.any? (λ s → ¬? (v s zero FF.≟ 0#))
... | no none = annihilator first-row (zero , 1≉0) (λ s → trans (first-dot (v s)) (zero-at s))
  where
  zero-at : ∀ s → v s zero ≈ 0#
  zero-at s with v s zero FF.≟ 0#
  ... | yes z = z
  ... | no nz = ⊥-elim (none (s , nz))
... | yes (t , pivot) with eliminate (λ s → Step.project v t pivot (v s))
...   | spans cert = spans (λ x → Step.Lift.c′ v t pivot cert x , Step.Lift.lifted v t pivot cert x)
...   | annihilator ψ (i , nz) ann = annihilator (Step.lift-row v t pivot ψ) (suc i , nz)
        (λ s → trans (Step.lift-dot v t pivot ψ (v s)) (ann s))

------------------------------------------------------------------------
-- Normalized rows.

private
  tails : ∀ d → List (Vector d)
  tails d = map Vec.lookup (FF′.elements)
    where module FF′ = Finite (vectors FF d)

  tails-complete : ∀ {d} (x : Vector d) → Any (x ≋_) (tails d)
  tails-complete {d} x = AnyP.map⁺ (Any.map to (Finite.listed (vectors FF d) (Vec.tabulate x)))
    where
    to : ∀ {v} → PW.Pointwise _≈_ (Vec.tabulate x) v → x ≋ Vec.lookup v
    to {v} e i = P.subst (_≈ Vec.lookup v i) (VecP.lookup∘tabulate x i) (PW.lookup e i)

rows : ∀ d → List (Vector d)
rows N.zero = []
rows (N.suc d) = map (cons 1#) (tails d) ++ map (cons 0#) (rows d)

Listed : ∀ {d} → Vector d → Set ℓf
Listed {d} g = Any (g ≋_) (rows d)

private
  cons-cong : ∀ {d} {a b} {x y : Vector d} → a ≈ b → x ≋ y → cons a x ≋ cons b y
  cons-cong e ex zero = e
  cons-cong e ex (suc i) = ex i

-- Every nonzero row is a nonzero multiple of a listed row.
normalize : ∀ {d} (h : Vector d) → Nonzero h →
  Σ (Vector d) (λ g → Listed g × Σ Carrier (λ c → ∀ x → dot g x ≈ c * dot h x))
normalize {N.suc d} h (i , nz) with h zero FF.≟ 0#
... | no h₀ = g , AnyP.++⁺ˡ (AnyP.map⁺ (Any.map (cons-cong refl) (tails-complete (λ j → w * h (suc j))))) , w , eq
  where
  w = inv (h zero)
  g = cons 1# (λ j → w * h (suc j))
  eq : ∀ x → dot g x ≈ w * dot h x
  eq x = sym (begin
    w * (h zero * x zero + sum (λ j → h (suc j) * x (suc j)))      ≈⟨ distribˡ w _ _ ⟩
    w * (h zero * x zero) + w * sum (λ j → h (suc j) * x (suc j))  ≈⟨ +-cong (trans (sym (*-assoc w (h zero) (x zero))) (*-cong (inverse′ (h zero) h₀) refl))
                                                                      (trans (Σ*.*-distribˡ-sum w (λ j → h (suc j) * x (suc j))) (Σ+.sum-cong-≋ (λ j → sym (*-assoc w (h (suc j)) (x (suc j)))))) ⟩
    dot g x ∎)
... | yes h₀ = cons 0# g′ , AnyP.++⁺ʳ (map (cons 1#) (tails d)) (AnyP.map⁺ (Any.map (cons-cong refl) listed)) , c , eq
  where
  shift : ∀ i → ¬ h i ≈ 0# → Nonzero (tail h)
  shift zero n = ⊥-elim (n h₀)
  shift (suc j) n = j , n
  nz′ = shift i nz
  rec = normalize (tail h) nz′
  g′ = proj₁ rec
  listed = proj₁ (proj₂ rec)
  c = proj₁ (proj₂ (proj₂ rec))
  eq′ = proj₂ (proj₂ (proj₂ rec))
  eq : ∀ x → dot (cons 0# g′) x ≈ c * dot h x
  eq x = begin
    0# * x zero + dot g′ (tail x)                ≈⟨ trans (+-cong (zeroˡ (x zero)) refl) (+-identityˡ _) ⟩
    dot g′ (tail x)                              ≈⟨ eq′ (tail x) ⟩
    c * dot (tail h) (tail x)                    ≈⟨ *-cong refl (sym (trans (+-cong (trans (*-cong h₀ refl) (zeroˡ (x zero))) refl) (+-identityˡ _))) ⟩
    c * dot h x ∎

-- Annihilation passes to the normalized row.
normalize-annihilates : ∀ {a d} (h : Vector d) (nz : Nonzero h) (v : Fin a → Vector d) → Annihilates h v →
  Annihilates (proj₁ (normalize h nz)) v
normalize-annihilates h nz v ann s = trans (proj₂ (proj₂ (proj₂ (normalize h nz))) (v s))
  (trans (*-cong refl (ann s)) (zeroʳ _))

-- Every listed row is onto F.
preimage : ∀ {d} (g : Vector d) → Listed g → ∀ b → Σ (Vector d) (λ x → dot g x ≈ b)
preimage {N.suc d} g l b with AnyP.++⁻ (map (cons 1#) (tails d)) l
... | inj₁ l₁ = cons b (λ _ → 0#) ,
  trans (+-cong (trans (*-cong g₀ refl) (*-identityˡ b)) (sum-zero (λ j → g (suc j) * 0#) (λ j → zeroʳ (g (suc j))))) (+-identityʳ b)
  where
  g₀ : g zero ≈ 1#
  g₀ = proj₂ (Any.satisfied (AnyP.map⁻ l₁)) zero
... | inj₂ l₂ = cons 0# (proj₁ rec) ,
  trans (+-cong (zeroʳ (g zero)) (proj₂ rec)) (+-identityˡ b)
  where
  rec = preimage (tail g) (Any.map (λ e i → e (suc i)) (AnyP.map⁻ l₂)) b

------------------------------------------------------------------------
-- Counting rows: |rows d|·q + 1 = |rows d| + q^d.

rows-step : ∀ d → length (rows (N.suc d)) ≡ FF.size ^ d N.+ length (rows d)
rows-step d = P.trans (ListP.length-++ (map (cons 1#) (tails d)))
  (P.cong₂ N._+_ (P.trans (ListP.length-map (cons 1#) (tails d))
                   (P.trans (ListP.length-map Vec.lookup (Finite.elements (vectors FF d))) (vectors-size FF d)))
                 (ListP.length-map (cons 0#) (rows d)))

rows-count : ∀ d → length (rows d) N.* FF.size N.+ 1 ≡ length (rows d) N.+ FF.size ^ d
rows-count N.zero = P.refl
rows-count (N.suc d) =
  P.trans (P.cong (λ n → n N.* q N.+ 1) (rows-step d))
  (P.trans (arrange (q ^ d) L q)
  (P.trans (P.cong (q ^ d N.* q N.+_) (rows-count d))
  (P.trans (arrange′ (q ^ d) L q)
           (P.cong (N._+ q ^ N.suc d) (P.sym (rows-step d))))))
  where
  q = FF.size
  L = length (rows d)
  open import Data.Nat.Solver using (module +-*-Solver)
  open +-*-Solver
  arrange : ∀ a b c → (a N.+ b) N.* c N.+ 1 ≡ a N.* c N.+ (b N.* c N.+ 1)
  arrange = solve 3 (λ a b c → (a :+ b) :* c :+ con 1 := a :* c :+ (b :* c :+ con 1)) P.refl
  arrange′ : ∀ a b c → a N.* c N.+ (b N.+ a) ≡ (a N.+ b) N.+ c N.* a
  arrange′ = solve 3 (λ a b c → a :* c :+ (b :+ a) := (a :+ b) :+ c :* a) P.refl
