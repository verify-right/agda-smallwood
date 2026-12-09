{-# OPTIONS --safe --without-K #-}
-- Several independent challenge rows in the degree test.
--
-- The prover commits to tables p₁, …, p_n and masks m₁, …, m_η on d + 2
-- nodes T; the verifier draws η independent uniform rows γ_r ∈ F^n. Row r
-- passes only if top(m_r) + Σ_c γ_rc·top(p_c) = 0
-- (`SmallWood.DegreeTest.Top.fits-top-lincomb`). If some top(p_j) ≠ 0,
-- each row passes for exactly q^(n−1) choices (`row-count`, from
-- `SmallWood.Batching.Merge.affine-cancel-count`), so
--   #{passing Γ}·q^η = (q^n)^η     (`rows-count`),
-- i.e. probability q^(−η). Source: Feneuil–Rivain, ePrint 2025/1085,
-- Theorem 1.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Finite using (Finite)
open import Relation.Nullary.Negation using (¬_)
module SmallWood.DegreeRows {ℓf} (F : CommutativeRing 0ℓ ℓf) (FF : Finite (CommutativeRing.setoid F))
  (inv : CommutativeRing.Carrier F → CommutativeRing.Carrier F)
  (inverse : ∀ x → ¬ CommutativeRing._≈_ F x (CommutativeRing.0# F) → CommutativeRing._≈_ F (CommutativeRing._*_ F x (inv x)) (CommutativeRing.1# F))
  where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Vec.Base using (lookup)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Probability.Finite using (vectors; sum-product; product)
import SmallWood.Batching

private
  module F = CommutativeRing F
  module FF = Finite FF
  module B = SmallWood.Batching F FF

module Rows {n η} (e : Fin n → F.Carrier) (offset : Fin η → F.Carrier) (j : Fin n) (nz : ¬ e j F.≈ F.0#) where
  private
    module M = B.Merge e j (inv (e j)) (inverse (e j) nz)
    q = FF.size

  -- Row r passes: offset_r + Σ_c γ_c·e_c = 0.
  passes : Fin η → (Fin n → F.Carrier) → ℕ
  passes r γ = M.zero-test (offset r F.+ M.L γ)

  row-count : ∀ r → Finite.sum M.finite (passes r) * q ≡ q ^ n
  row-count r = M.affine-cancel-count (offset r)

  private
    scale : ∀ {k} (h : Fin k → ℕ) → product M.finite h * q ^ k ≡ product M.finite (λ r → h r * q)
    scale {zero} h = P.refl
    scale {suc k} h = P.trans (arrange (h Fin.zero) (product M.finite (λ r → h (Fin.suc r))) q (q ^ k))
      (P.cong (h Fin.zero * q *_) (scale (λ r → h (Fin.suc r))))
      where
      open import Data.Nat.Solver using (module +-*-Solver)
      open +-*-Solver
      arrange : ∀ a b c x → a * b * (c * x) ≡ a * c * (b * x)
      arrange = solve 4 (λ a b c x → a :* b :* (c :* x) := a :* c :* (b :* x)) P.refl

    constant : ∀ k c → product M.finite {k} (λ _ → c) ≡ c ^ k
    constant zero c = P.refl
    constant (suc k) c = P.cong (c *_) (constant k c)

  -- #{Γ : every row passes}·q^η = (q^n)^η.
  rows-count : Finite.sum (vectors M.finite η) (λ Γ → product M.finite (λ r → passes r (lookup Γ r))) * q ^ η ≡ (q ^ n) ^ η
  rows-count = P.trans (P.cong (_* q ^ η) (sum-product M.finite η passes))
    (P.trans (scale (λ r → Finite.sum M.finite (passes r)))
      (P.trans (P.cong (product M.finite) (P.refl {x = λ r → Finite.sum M.finite (passes r) * q})) (P.trans (product-cong row-count) (constant η (q ^ n)))))
    where
    product-cong : ∀ {k} {g h : Fin k → ℕ} → (∀ r → g r ≡ h r) → product M.finite g ≡ product M.finite h
    product-cong {zero} e′ = P.refl
    product-cong {suc k} e′ = P.cong₂ _*_ (e′ Fin.zero) (product-cong (λ r → e′ (Fin.suc r)))
