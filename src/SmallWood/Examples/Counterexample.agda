{-# OPTIONS --safe --without-K #-}
-- The unrestricted rounding (2m − 1)/(|K| − m) ≤ 2m/|K| fails for the
-- local linearization check of SmallWood+ (ePrint 2026/2880, §3.2).
--
-- K = F₅, m = 2, nodes {1, 2}, p₁ = X² + 3X + 2, p₂ = X, p₃ = q = 0.
-- The degree bounds hold by typing (p₁ : Poly 2, p₂ p₃ q : Poly 1), and the
-- extra value p₁(3) is 0. Both multiplication constraints fail:
-- D(1) = 1, D(2) = 4 for D = p₁p₂ − p₃ − Z·q = X³ + 3X² + 2X = X(X − 3)(X − 4).
-- All three allowed challenges 0, 3, 4 pass with v = p₁(r), so the local
-- false-acceptance probability is 3/3 = 1 > 4/5 = 2m/|K|. Here 2m² = 8 > 5,
-- so this is consistent with `SmallWood.Rounding.rounding-iff` and with
-- the exact bound min(1, 3/3) of `SmallWood.Linearization`. It does not
-- refute any theorem whose hypotheses include 2m² ≤ |K|.
module SmallWood.Examples.Counterexample where

open import Data.Nat.Base using (ℕ; _*_; _≤_; _%_)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (m%n<n; m<n⇒m%n≡m)
open import Data.Nat.Primality using (prime?)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
import Data.Fin.Properties as FP
open import Data.Bool.Base using (_∧_)
open import Data.Empty using (⊥)
open import Data.Product.Base using (_×_; _,_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here)
import Data.List.Relation.Unary.AllPairs as AllPairs
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Algebra.Bundles using (CommutativeRing)
import Modular.Ring 3 as Z
import Prime.Field 3 (from-yes (prime? 5)) as Field
open import Probability.Finite using (Finite; fin; transport; elements; size)
open import Probability.FixedWeight using (count)

K : CommutativeRing _ _
K = Z.commutativeRing
open CommutativeRing K using (_≈_; _-_)

-- ℤ/5 is finite: the residues 0, …, 4 represent every class once.
residues : Finite (CommutativeRing.setoid K)
residues = transport (fin Z.p) (λ x y → Z.normalize x NP.≟ Z.normalize y) toℕ class (λ {x} {y} → to {x} {y}) (λ {x} {y} → from {x} {y})
  where
  class : ℕ → Fin Z.p
  class y = fromℕ< (m%n<n y Z.p)

  small : ∀ (x : Fin Z.p) → toℕ x % Z.p ≡ toℕ x
  small x = m<n⇒m%n≡m (FP.toℕ<n x)

  to : ∀ {x y} → y % Z.p ≡ toℕ x % Z.p → class y ≡ x
  to {x} {y} e = FP.toℕ-injective (trans (FP.toℕ-fromℕ< (m%n<n y Z.p)) (trans e (small x)))

  from : ∀ {x y} → class y ≡ x → y % Z.p ≡ toℕ x % Z.p
  from {x} {y} refl = sym (trans (small (class y)) (FP.toℕ-fromℕ< (m%n<n y Z.p)))

open import Polynomial.Dense K using (Poly; con; _▹_; eval; zeroP)
import Polynomial.Roots K as Roots
import SmallWood.Linearization K residues Field.no-zero-divisors as Linearization

nodes : List ℕ
nodes = 1 ∷ 2 ∷ []

distinct : Roots.Distinct nodes
distinct = ((λ ()) ∷ []) AllPairs.∷ ([] AllPairs.∷ AllPairs.[])

p₁ : Poly 2
p₁ = 2 ▹ 3 ▹ con 1

p₂ p₃ q : Poly 1
p₂ = 0 ▹ con 1
p₃ = zeroP 1
q = zeroP 1

open Linearization.Constraints {1} nodes refl distinct p₁ p₂ p₃

-- The extra interpolation value p₁(3) = 0.
extra-value : eval p₁ 3 ≈ 0
extra-value = refl

-- Both original multiplication constraints fail.
violated : All (λ x → Holds x → ⊥) nodes
violated = (λ ()) ∷ (λ ()) ∷ []

discrepancy-at-nodes : (eval (discrepancy q) 1 ≈ 1) × (eval (discrepancy q) 2 ≈ 4)
discrepancy-at-nodes = refl , refl

-- D(y) = y(y − 3)(y − 4) at every residue.
factored : All (λ y → eval (discrepancy q) y ≈ y * (y - 3) * (y - 4)) (elements residues)
factored = refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ []

-- Every allowed challenge passes with v = p₁(r).
passes-0 : Accepts q 0 (eval p₁ 0)
passes-0 = refl , refl

passes-3 : Accepts q 3 (eval p₁ 3)
passes-3 = refl , refl

passes-4 : Accepts q 4 (eval p₁ 4)
passes-4 = refl , refl

-- Exact counts: 3 allowed challenges, all 3 pass.
counts : (count allowed (elements residues) ≡ 3) × (count (λ r → allowed r ∧ passes q r) (elements residues) ≡ 3)
counts = refl , refl

-- The probability 3/3 = 1 exceeds 2m/|K| = 4/5: 3·5 ≰ 4·3.
rounded-fails : count (λ r → allowed r ∧ passes q r) (elements residues) * size residues ≤ 4 * count allowed (elements residues) → ⊥
rounded-fails = NP.<⇒≱ (from-yes (12 NP.<? 15))

-- The restriction 2m² ≤ |K| of Theorem 2 fails: 8 > 5.
restriction-fails : 2 * 2 * 2 ≤ size residues → ⊥
restriction-fails = NP.<⇒≱ (from-yes (5 NP.<? 8))

-- The exact bound min(1, (2m − 1)/(|K| − m)) = 1 holds (`allowed-false-accepts`).
exact-bound : count (λ r → allowed r ∧ passes q r) (elements residues) ≤ count allowed (elements residues)
exact-bound = Data.Product.Base.proj₁ (allowed-false-accepts (here (λ ())) q)
  where import Data.Product.Base
