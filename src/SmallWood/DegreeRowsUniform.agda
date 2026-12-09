{-# OPTIONS --safe --without-K #-}
-- All η challenge rows of the degree test pass with probability exactly
-- |K|^(−η) when some committed top coefficient is nonzero
-- (Feneuil–Rivain, ePrint 2025/1085, Theorem 1; ePrint 2026/2880,
-- Appendix D.1, one (d + 2)-subset).
--
-- Rows Γ ∈ (K^k)^η are drawn uniformly from the list of all of them. Row r
-- passes when offset_r + Σ_c Γ_rc·e_c = 0 (`pass`). If e_j ≠ 0, then
--   #{Γ : every row passes}·|K|^η = |K|^(kη)     (`count-pass`,
-- from `DegreeRows.Rows.rows-count`), so
--   Pr_Γ[every row passes] ≤ 1/|K|^η              (`pass-bound`).
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Finite using (Finite)
open import Relation.Nullary.Negation using (¬_)
module SmallWood.DegreeRowsUniform {ℓ} (K : CommutativeRing 0ℓ ℓ) (FK : Finite (CommutativeRing.setoid K))
  (inv : CommutativeRing.Carrier K → CommutativeRing.Carrier K)
  (inverse : ∀ x → ¬ CommutativeRing._≈_ K x (CommutativeRing.0# K) → CommutativeRing._≈_ K (CommutativeRing._*_ K x (inv x)) (CommutativeRing.1# K))
  where

open import Data.Nat.Base as N using (ℕ; zero; suc; _^_)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Data.Vec.Base using (Vec; lookup)
open import Data.List.Base as List using (List; _∷_; length)
open import Data.Rational.Base as ℚ using (_≤_)
import Data.Rational.Properties as QP
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Probability.Rational using (uniform; weights; Pr; ofℕ)
open import Probability.Finite using (vectors; vectors-size; product)
import Probability.FixedWeight as FW
open import SmallWood.Transition using (inv-scale; uniform-list-bound) renaming (inv to inv′)
open import SmallWood.MaskSpace K FK using (module Masks)
import SmallWood.Hiding K K FK FK (λ a → a) (λ e → e) (λ _ _ → CommutativeRing.refl K) (λ _ _ → CommutativeRing.refl K) as Hiding
import SmallWood.DegreeRows K FK inv inverse as DR

open CommutativeRing K using (Carrier; _≈_; _+_; 0#)
private
  module FK = Finite FK
  q = FK.size

-- All rows pass.
all-rows : ∀ {η} → (Fin η → Bool) → Bool
all-rows {zero} b = true
all-rows {suc η} b = b F.zero ∧ all-rows (λ r → b (F.suc r))

-- All challenge matrices, rows as functions.
rows : ∀ k η → List (Vec (Fin k → Carrier) η)
rows k η = Finite.elements (vectors (Masks.finite k) η)

module _ {k η : ℕ} (e : Fin k → Carrier) (offset : Fin η → Carrier) where
  open Hiding.Linear e using (L)

  -- Row r passes: offset_r + Σ_c Γ_rc·e_c = 0.
  pass : Vec (Fin k → Carrier) η → Bool
  pass Γ = all-rows (λ r → does ((offset r + L (lookup Γ r)) FK.≟ 0#))

  private
    product-indicator : ∀ {m} (b : Fin m → Bool) →
      product (Masks.finite k) (λ r → if b r then 1 else 0) ≡ (if all-rows b then 1 else 0)
    product-indicator {zero} b = P.refl
    product-indicator {suc m} b with b F.zero
    ... | true = P.trans (NP.+-identityʳ _) (product-indicator (λ r → b (F.suc r)))
    ... | false = P.refl

  count-pass : ∀ j (nz : ¬ e j ≈ 0#) → FW.count pass (rows k η) N.* q ^ η ≡ (q ^ k) ^ η
  count-pass j nz = P.trans (P.cong (N._* q ^ η) (P.trans (FW.count-total pass (rows k η))
      (Finite.sum-cong (vectors (Masks.finite k) η) (λ Γ → P.sym (product-indicator (λ r → does ((offset r + L (lookup Γ r)) FK.≟ 0#)))))))
    (DR.Rows.rows-count e offset j nz)

  pass-bound : ∀ c cs → c ∷ cs ≡ rows k η → ∀ j (nz : ¬ e j ≈ 0#) qη → q ^ η ≡ suc qη →
    Pr (weights (uniform (length cs))) (λ i → pass (List.lookup (c ∷ cs) i)) ≤ inv′ qη
  pass-bound c cs all j nz qη pos = QP.≤-trans
    (uniform-list-bound pass c cs {FW.count pass (rows k η)} (NP.≤-reflexive (P.cong (FW.count pass) all)))
    (QP.≤-reflexive (inv-scale (length cs) qη (FW.count pass (rows k η)) total))
    where
    total : suc (length cs) ≡ suc qη N.* FW.count pass (rows k η)
    total = begin
      suc (length cs)                ≡⟨ P.cong length all ⟩
      length (rows k η)              ≡⟨ vectors-size (Masks.finite k) η ⟩
      Finite.size (Masks.finite k) ^ η ≡⟨ P.cong (_^ η) (Masks.size k) ⟩
      (q ^ k) ^ η                    ≡⟨ P.sym (count-pass j nz) ⟩
      FW.count pass (rows k η) N.* q ^ η   ≡⟨ P.trans (NP.*-comm _ (q ^ η)) (P.cong (N._* FW.count pass (rows k η)) pos) ⟩
      suc qη N.* FW.count pass (rows k η) ∎
      where open P.≡-Reasoning
