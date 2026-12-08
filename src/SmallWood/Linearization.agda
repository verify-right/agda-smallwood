{-# OPTIONS --safe --without-K #-}
-- Local soundness of multiplication-constraint linearization in
-- SmallWood+ (Feneuil, Provin, Rivain, ePrint 2026/2880, §3.2, pp. 21–23).
--
-- K is a finite commutative ring without zero divisors (a finite field in
-- the paper). There are m = k + 1 distinct nodes x₁, …, x_m; p₁ has degree
-- ≤ m (one extra mask value), p₂, p₃ and the quotient q have degree ≤ m − 1.
-- The algebra is `Polynomial.QuotientCheck` with a = m, b = e = n = m − 1:
--   * `constraints-iff`: p₁(xⱼ)p₂(xⱼ) = p₃(xⱼ) for all j iff
--     p₁p₂ − p₃ = Z·q for some q of degree ≤ m − 1;
--   * `complete`: the honest prover passes at every challenge.
-- This module counts challenges. Some claimed value v passes at r iff
-- D(r) = 0 for D = p₁p₂ − p₃ − Z·q (`accepts-root`, `root-accepts`), so we
-- count `passes q r = [D(r) = 0]`. If a constraint fails and q is fixed
-- before r is drawn:
--   * `false-accepts`: at most 2m − 1 challenges in K pass;
--   * `allowed-false-accepts`: among the |K| − m challenges outside the
--     nodes (`allowed-count`), at most min(|K| − m, 2m − 1) pass.
-- With r uniform on K ∖ {x₁, …, x_m}, the false-acceptance probability is
-- therefore at most min(1, (2m − 1)/(|K| − m)). The statements are counts,
-- with no division. `rounded`: if 2m² ≤ |K|, it is at most 2m/|K|
-- (`SmallWood.Rounding`).
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Sum.Base using (_⊎_)
open import Probability.Finite using (Finite)
module SmallWood.Linearization {ℓ} (K : CommutativeRing 0ℓ ℓ) (FK : Finite (CommutativeRing.setoid K))
  (no-zero-divisors : let open CommutativeRing K in ∀ u w → u * w ≈ 0# → u ≈ 0# ⊎ w ≈ 0#) where

open CommutativeRing K using (Carrier; _≈_; 0#)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _∸_; _≤_)
open import SmallWood.Rounding using (rounding-iff; small-m)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; not; _∧_)
open import Data.Empty using (⊥)
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Data.List.Base using (List; length)
open import Data.List.Relation.Unary.Any using (Any)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; sym; trans; subst)
open import Polynomial.Dense K using (Poly; eval)
import Polynomial.QuotientCheck K as QuotientCheck
open import Probability.FixedWeight using (count; count-cong)
open import Probability.DistinctCount using (count-bound; count-∧; module Members)
open Finite FK using (elements; _≟_; size)
open Members FK using (member; count-non-members)
import Polynomial.Roots K as Roots

module Constraints {k} (xs : List Carrier) (nodes : length xs ≡ suc k) (distinct : Roots.Distinct xs)
  (p₁ : Poly (suc k)) (p₂ p₃ : Poly k) where

  private
    deg₁₂ : suc k + k ≤ length xs + k
    deg₁₂ = NP.≤-reflexive (cong (_+ k) (sym nodes))

    deg₃ : k ≤ length xs + k
    deg₃ = NP.m≤n+m k (length xs)

    module Q = QuotientCheck.Constraints xs p₁ p₂ p₃ deg₁₂ deg₃
  open Q public using (Holds; Quotient; Accepts; discrepancy; complete; accepts-root; root-accepts)
  open Q.IntegralDomain no-zero-divisors public using (constraints-iff)
  open Q.IntegralDomain no-zero-divisors using (accepting-bound)

  -- Some value passes at r: D(r) = 0.
  passes : Poly k → Carrier → Bool
  passes q r = does (eval (discrepancy q) r ≟ 0#)

  -- Challenges outside the nodes.
  allowed : Carrier → Bool
  allowed r = not (member xs r)

  -- |K ∖ nodes| + m = |K|.
  allowed-count : count allowed elements + length xs ≡ size
  allowed-count = count-non-members xs distinct

  -- 2m − 1 = m + (m − 1).
  false-accepts : Any (λ x → Holds x → ⊥) xs → ∀ q → count (passes q) elements ≤ length xs + k
  false-accepts bad q = count-bound FK (λ r → eval (discrepancy q) r ≟ 0#)
    (λ rs dist roots → accepting-bound bad q rs dist
      (Data.List.Relation.Unary.All.map (λ {r} root → eval p₁ r , root-accepts q r root) roots))
    where import Data.List.Relation.Unary.All

  -- min(|K| − m, 2m − 1) bounds the passing allowed challenges.
  allowed-false-accepts : Any (λ x → Holds x → ⊥) xs → ∀ q →
    (count (λ r → allowed r ∧ passes q r) elements ≤ count allowed elements) ×
    (count (λ r → allowed r ∧ passes q r) elements ≤ length xs + k)
  allowed-false-accepts bad q =
    NP.≤-trans (NP.≤-reflexive (count-cong (λ r → Data.Bool.Properties.∧-comm (allowed r) (passes q r)) elements))
      (count-∧ (passes q) allowed elements) ,
    NP.≤-trans (count-∧ allowed (passes q) elements) (false-accepts bad q)
    where import Data.Bool.Properties

  -- Under 2m² ≤ |K|, the rounded bound 2m/|K| holds (Theorem 2's
  -- restriction m ≤ √(|K|/2)): #passing·|K| ≤ 2m·#allowed.
  rounded : Any (λ x → Holds x → ⊥) xs → ∀ q → 2 * suc k * suc k ≤ size →
    count (λ r → allowed r ∧ passes q r) elements * size ≤ 2 * suc k * count allowed elements
  rounded bad q small = NP.≤-trans (NP.*-monoˡ-≤ size passing)
    (subst (λ a → (suc k + k) * size ≤ 2 * suc k * a) remaining
      (proj₂ (rounding-iff k size (NP.<⇒≤ (small-m k size small))) small))
    where
    passing : count (λ r → allowed r ∧ passes q r) elements ≤ suc k + k
    passing = subst (λ m → count (λ r → allowed r ∧ passes q r) elements ≤ m + k) nodes (proj₂ (allowed-false-accepts bad q))

    remaining : size ∸ suc k ≡ count allowed elements
    remaining = trans (cong (_∸ suc k) (sym (trans (cong (count allowed elements +_) (sym nodes)) allowed-count)))
      (NP.m+n∸n≡m (count allowed elements) (suc k))
