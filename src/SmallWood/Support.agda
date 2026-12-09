{-# OPTIONS --safe --without-K #-}
-- The support of a 0/1 vector v of length n as a vector of indices whose
-- length is the weight of v (`support`).
--   * `support-true`: every listed index i has v i = true;
--   * `support-complete`: every i with v i = true is listed;
--   * `support-injective`: no index is listed twice.
-- So a weight-b vector names a b-subset of Fin n together with an
-- enumeration of it; there are C(n, b) of them
-- (`Probability.FixedWeight.fixed-weight-count`).
-- Subsets are built with `prefix k u` (the first k true positions of u,
-- weight k when k ≤ weight u) and `insert x u` (weight + 1 when x ∉ u);
-- `fix` moves an index vector along a length equation.
module SmallWood.Support where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; zero; suc)
import Data.Fin.Properties as FinP
open import Data.Vec.Base using (Vec; []; _∷_; lookup; map)
import Data.Vec.Properties as VecP
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Probability.FixedWeight using (Vector; weight; tail)

support : ∀ {n} (v : Vector n) → Vec (Fin n) (weight v)
support {zero} v = []
support {suc n} v with v zero
... | true = zero ∷ map suc (support (tail v))
... | false = map suc (support (tail v))

support-true : ∀ {n} (v : Vector n) i → v (lookup (support v) i) ≡ true
support-true {suc n} v i with v zero in eq
support-true {suc n} v zero | true = eq
support-true {suc n} v (suc i) | true =
  P.trans (P.cong v (VecP.lookup-map i suc (support (tail v)))) (support-true (tail v) i)
... | false = P.trans (P.cong v (VecP.lookup-map i suc (support (tail v)))) (support-true (tail v) i)

support-complete : ∀ {n} (v : Vector n) j → v j ≡ true → Σ (Fin (weight v)) (λ i → lookup (support v) i ≡ j)
support-complete {suc n} v j vj with v zero in eq
support-complete {suc n} v zero vj | true = zero , P.refl
support-complete {suc n} v (suc j) vj | true with support-complete (tail v) j vj
... | i , e = suc i , P.trans (VecP.lookup-map i suc (support (tail v))) (P.cong suc e)
support-complete {suc n} v zero vj | false with () ← P.trans (P.sym eq) vj
support-complete {suc n} v (suc j) vj | false with support-complete (tail v) j vj
... | i , e = i , P.trans (VecP.lookup-map i suc (support (tail v))) (P.cong suc e)

support-injective : ∀ {n} (v : Vector n) i i′ → lookup (support v) i ≡ lookup (support v) i′ → i ≡ i′
support-injective {suc n} v i i′ e with v zero
support-injective {suc n} v zero zero e | true = P.refl
support-injective {suc n} v zero (suc i′) e | true with () ← P.trans e (VecP.lookup-map i′ suc (support (tail v)))
support-injective {suc n} v (suc i) zero e | true with () ← P.trans (P.sym (VecP.lookup-map i suc (support (tail v)))) e
support-injective {suc n} v (suc i) (suc i′) e | true = P.cong suc (inner i i′ e)
  where
  inner : ∀ i i′ → lookup (map suc (support (tail v))) i ≡ lookup (map suc (support (tail v))) i′ → i ≡ i′
  inner i i′ e = support-injective (tail v) i i′ (FinP.suc-injective
    (P.trans (P.sym (VecP.lookup-map i suc (support (tail v)))) (P.trans e (VecP.lookup-map i′ suc (support (tail v))))))
... | false = support-injective (tail v) i i′ (FinP.suc-injective
    (P.trans (P.sym (VecP.lookup-map i suc (support (tail v)))) (P.trans e (VecP.lookup-map i′ suc (support (tail v))))))

------------------------------------------------------------------------
-- Building subsets.

open import Data.Bool.Base using (_∨_; if_then_else_)
open import Data.Nat.Base using (_≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Relation.Nullary.Decidable using (does)
open import Probability.FixedWeight using (cons)

weight-cong : ∀ {n} {u v : Vector n} → (∀ i → u i ≡ v i) → weight u ≡ weight v
weight-cong {zero} e = P.refl
weight-cong {suc n} e = P.cong₂ (λ b w → (if b then 1 else 0) Data.Nat.Base.+ w) (e zero) (weight-cong (λ i → e (suc i)))

-- The first k true positions of u.
prefix : ∀ {n} → ℕ → Vector n → Vector n
prefix {zero} k u = u
prefix {suc n} zero u = cons false (prefix 0 (tail u))
prefix {suc n} (suc k) u = if u zero then cons true (prefix k (tail u)) else cons false (prefix (suc k) (tail u))

prefix-⊆ : ∀ {n} k (u : Vector n) j → prefix k u j ≡ true → u j ≡ true
prefix-⊆ {suc n} zero u (suc j) e = prefix-⊆ zero (tail u) j e
prefix-⊆ {suc n} (suc k) u j e with u zero in eq
prefix-⊆ {suc n} (suc k) u zero e | true = eq
prefix-⊆ {suc n} (suc k) u (suc j) e | true = prefix-⊆ k (tail u) j e
prefix-⊆ {suc n} (suc k) u (suc j) e | false = prefix-⊆ (suc k) (tail u) j e

weight-prefix : ∀ {n} k (u : Vector n) → k ≤ weight u → weight (prefix k u) ≡ k
weight-prefix {zero} zero u le = P.refl
weight-prefix {suc n} zero u le = weight-prefix zero (tail u) z≤n
weight-prefix {suc n} (suc k) u le with u zero
... | true = P.cong suc (weight-prefix k (tail u) (NP.≤-pred le))
... | false = weight-prefix (suc k) (tail u) le

-- u with position x set.
insert : ∀ {n} → Fin n → Vector n → Vector n
insert x u j = does (j FinP.≟ x) ∨ u j

weight-insert : ∀ {n} x (u : Vector n) → u x ≡ false → weight (insert x u) ≡ suc (weight u)
weight-insert {suc n} zero u ux rewrite ux = P.cong suc (weight-cong {u = λ i → false ∨ u (suc i)} {v = tail u} (λ i → P.refl))
weight-insert {suc n} (suc x) u ux with u zero
... | true = P.cong suc (weight-insert x (tail u) ux)
... | false = weight-insert x (tail u) ux

insert-at : ∀ {n} x (u : Vector n) → insert x u x ≡ true
insert-at x u rewrite Relation.Nullary.Decidable.dec-true (x FinP.≟ x) P.refl = P.refl

insert-keeps : ∀ {n} x (u : Vector n) j → u j ≡ true → insert x u j ≡ true
insert-keeps x u j e rewrite e = Data.Bool.Properties.∨-zeroʳ _
  where import Data.Bool.Properties

------------------------------------------------------------------------
-- Transporting index vectors along a length equation.

fix : ∀ {A : Set} {m n} → m ≡ n → Vec A m → Vec A n
fix P.refl xs = xs

fix-to : ∀ {A : Set} {m n} (e : m ≡ n) (xs : Vec A m) i → Σ (Fin n) (λ i′ → lookup (fix e xs) i′ ≡ lookup xs i)
fix-to P.refl xs i = i , P.refl

fix-from : ∀ {A : Set} {m n} (e : m ≡ n) (xs : Vec A m) i′ → Σ (Fin m) (λ i → lookup xs i ≡ lookup (fix e xs) i′)
fix-from P.refl xs i′ = i′ , P.refl

fix-injective : ∀ {A : Set} {m n} (e : m ≡ n) (xs : Vec A m) →
  (∀ i i′ → lookup xs i ≡ lookup xs i′ → i ≡ i′) → ∀ i i′ → lookup (fix e xs) i ≡ lookup (fix e xs) i′ → i ≡ i′
fix-injective P.refl xs inj = inj
