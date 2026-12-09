{-# OPTIONS --safe --without-K #-}
-- Natural-number inequalities that turn the star-hiding count into the
-- form of SmallWood+ Lemma 2 (ePrint 2026/2880), cross-multiplied.
--
-- With q ≥ 2, M = (q^d − 1)/(q − 1) (as M·q + 1 = M + q^d) and d = d′ + 1:
--   * `family-bound`: M ≤ 2·q^(d−1);
--   * `ratio-power`: (q^d − 1)^a·q^a ≤ (q^(d+1))^a, i.e. (q^d − 1)/N ≤ 1/q;
--   * `normalize`: #bad ≤ ℓ·N^(ℓ−1) + M·(q^d − 1)^a·N^b implies
--       #bad·N·q^a ≤ ℓ·N^ℓ·q^a + 2·q^(d−1)·N^(ℓ+1),
--     i.e. Pr[bad] ≤ ℓ/N + 2·q^(d−1−a) = ℓ/N + 2·q^(−(k−η+1)) for
--     k = a + 1 masks and η = d + 1.
module SmallWood.StarArithmetic where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open +-*-Solver

family-bound : ∀ M r p → M * suc (suc r) + 1 ≡ M + suc (suc r) * p → M ≤ 2 * p
family-bound M r p e = *-cancelʳ-≤ M (2 * p) (suc r) (+-cancelʳ-≤ 1 _ _ (begin
  M * suc r + 1                 ≡⟨ +-cancelˡ-≡ M _ _ (P.trans (P.sym (lhs M r)) e) ⟩
  suc (suc r) * p               ≤⟨ m≤m+n _ (r * p) ⟩
  suc (suc r) * p + r * p       ≡⟨ rhs r p ⟩
  2 * p * suc r                 ≤⟨ m≤m+n _ 1 ⟩
  2 * p * suc r + 1 ∎))
  where
  open ≤-Reasoning
  lhs : ∀ M r → M * suc (suc r) + 1 ≡ M + (M * suc r + 1)
  lhs = solve 2 (λ M r → M :* (con 2 :+ r) :+ con 1 := M :+ (M :* (con 1 :+ r) :+ con 1)) P.refl
  rhs : ∀ r p → suc (suc r) * p + r * p ≡ 2 * p * suc r
  rhs = solve 2 (λ r p → (con 2 :+ r) :* p :+ r :* p := con 2 :* p :* (con 1 :+ r)) P.refl

ratio-power : ∀ q d a → (q ^ d ∸ 1) ^ a * q ^ a ≤ (q * q ^ d) ^ a
ratio-power q d a = begin
  (q ^ d ∸ 1) ^ a * q ^ a       ≡⟨ P.sym (^-distribʳ-* a (q ^ d ∸ 1) q) ⟩
  ((q ^ d ∸ 1) * q) ^ a         ≤⟨ ^-monoˡ-≤ a (≤-trans (*-monoˡ-≤ q (m∸n≤m (q ^ d) 1)) (≤-reflexive (*-comm (q ^ d) q))) ⟩
  (q * q ^ d) ^ a ∎
  where open ≤-Reasoning

-- ℓ·N^(ℓ−1)·N ≤ ℓ·N^ℓ.
private
  shift : ∀ ℓ N → ℓ * N ^ (ℓ ∸ 1) * N ≤ ℓ * N ^ ℓ
  shift zero N = z≤n
  shift (suc ℓ) N = ≤-reflexive (P.trans (*-assoc (suc ℓ) (N ^ ℓ) N) (P.cong (suc ℓ *_) (*-comm (N ^ ℓ) N)))

normalize : ∀ (bad M c N q p a b : ℕ) → M ≤ 2 * p → c ^ a * q ^ a ≤ N ^ a →
  bad ≤ (a + b) * N ^ ((a + b) ∸ 1) + M * (c ^ a * N ^ b) →
  bad * N * q ^ a ≤ (a + b) * N ^ (a + b) * q ^ a + 2 * p * N ^ suc (a + b)
normalize bad M c N q p a b M≤ ratio le = begin
  bad * N * q ^ a
    ≤⟨ *-monoˡ-≤ (q ^ a) (*-monoˡ-≤ N le) ⟩
  (L * N ^ (ℓ ∸ 1) + M * (c ^ a * N ^ b)) * N * q ^ a
    ≡⟨ split L (N ^ (ℓ ∸ 1)) M (c ^ a) (N ^ b) N (q ^ a) ⟩
  L * N ^ (ℓ ∸ 1) * N * q ^ a + M * (c ^ a * q ^ a) * (N ^ b * N)
    ≤⟨ +-mono-≤ (*-monoˡ-≤ (q ^ a) (shift ℓ N)) (*-monoˡ-≤ (N ^ b * N) (*-mono-≤ M≤ ratio)) ⟩
  L * N ^ ℓ * q ^ a + 2 * p * N ^ a * (N ^ b * N)
    ≡⟨ P.cong (L * N ^ ℓ * q ^ a +_) (P.trans (*-assoc (2 * p) (N ^ a) _)
         (P.cong (2 * p *_) (P.trans (P.sym (*-assoc (N ^ a) (N ^ b) N))
           (P.trans (P.cong (_* N) (P.sym (^-distribˡ-+-* N a b))) (*-comm (N ^ ℓ) N))))) ⟩
  L * N ^ ℓ * q ^ a + 2 * p * N ^ suc ℓ ∎
  where
  open ≤-Reasoning
  ℓ = a + b
  L = a + b
  split : ∀ l x m c′ y n s → (l * x + m * (c′ * y)) * n * s ≡ l * x * n * s + m * (c′ * s) * (y * n)
  split = solve 7 (λ l x m c′ y n s → (l :* x :+ m :* (c′ :* y)) :* n :* s := l :* x :* n :* s :+ m :* (c′ :* s) :* (y :* n)) P.refl
