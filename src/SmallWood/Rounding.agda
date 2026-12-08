{-# OPTIONS --safe --without-K #-}
-- When does the exact linearization error round to 2m/N?
--
-- SmallWood+ (ePrint 2026/2880) bounds the linearization error by
-- (2m − 1)/(N − m), N = |K|, and Theorem 2 (§4.1, proof in Appendix D.3)
-- rounds it to 2m/N under m ≤ √(N/2). For 1 ≤ m < N, both denominators
-- are positive and
--   (2m − 1)/(N − m) ≤ 2m/N   iff   2m² ≤ N          (`rounding-iff`).
-- The statement is cross-multiplied, with m = k + 1 so that
-- 2m − 1 = m + k needs no truncated subtraction. Only m ≤ N is needed for
-- the equivalence; m < N makes N − m a positive denominator.
-- Proof: (2m − 1)·N + N = 2m·N = 2m·m + 2m·(N − m); cancel 2m·(N − m) + N.
module SmallWood.Rounding where

open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _∸_; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_; con)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Binary.PropositionalEquality using (module ≡-Reasoning)

private
  -- (2m − 1)·N + N = 2m·m + 2m·(N − m), m = k + 1.
  split : ∀ k N → suc k ≤ N → (suc k + k) * N + N ≡ 2 * suc k * suc k + 2 * suc k * (N ∸ suc k)
  split k N m≤N = begin
    (suc k + k) * N + N        ≡⟨ solve 2 (λ k N → (con 1 :+ k :+ k) :* N :+ N := con 2 :* (con 1 :+ k) :* N) refl k N ⟩
    2 * suc k * N              ≡⟨ cong (2 * suc k *_) (sym (NP.m+[n∸m]≡n m≤N)) ⟩
    2 * suc k * (suc k + (N ∸ suc k)) ≡⟨ NP.*-distribˡ-+ (2 * suc k) (suc k) (N ∸ suc k) ⟩
    2 * suc k * suc k + 2 * suc k * (N ∸ suc k) ∎
    where open ≡-Reasoning

-- (2m − 1)·N ≤ 2m·(N − m)  iff  2m² ≤ N, for 1 ≤ m = k + 1 ≤ N.
rounding-iff : ∀ k N → suc k ≤ N →
  ((suc k + k) * N ≤ 2 * suc k * (N ∸ suc k) → 2 * suc k * suc k ≤ N) ×
  (2 * suc k * suc k ≤ N → (suc k + k) * N ≤ 2 * suc k * (N ∸ suc k))
rounding-iff k N m≤N = to , from
  where
  R = 2 * suc k * (N ∸ suc k)

  to : (suc k + k) * N ≤ R → 2 * suc k * suc k ≤ N
  to le = NP.+-cancelʳ-≤ R _ _ (subst (_≤ N + R) (split k N m≤N)
    (NP.≤-trans (NP.+-monoˡ-≤ N le) (NP.≤-reflexive (NP.+-comm R N))))

  from : 2 * suc k * suc k ≤ N → (suc k + k) * N ≤ R
  from le = NP.+-cancelʳ-≤ N _ _ (subst (_≤ R + N) (sym (split k N m≤N))
    (NP.≤-trans (NP.+-monoˡ-≤ R le) (NP.≤-reflexive (NP.+-comm N R))))

-- 2m² ≤ N forces m < N for m ≥ 1, so N − m is a positive denominator.
small-m : ∀ k N → 2 * suc k * suc k ≤ N → suc k < N
small-m k N le = NP.<-≤-trans (NP.m<n+m (suc k) (s≤s z≤n))
  (NP.≤-trans (NP.≤-reflexive (solve 1 (λ k → (con 1 :+ k) :+ (con 1 :+ k) := con 2 :* (con 1 :+ k)) refl k))
    (NP.≤-trans (NP.m≤m*n (2 * suc k) (suc k)) le))
