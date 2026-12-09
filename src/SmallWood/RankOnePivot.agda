{-# OPTIONS --safe --without-K #-}
-- Soundness of the rank-one pivot reduction (ePrint 2026/2880, Fig. 7:
-- evaluation claims on w become rank-one MPCS claims).
--
-- `RankOne.pivot` gives, for A of rank ≤ 1 and any pivot (r₀, j₀),
--   A[r₀][j₀]·⟨A, W⟩ = ⟨A[·][j₀] ⊗ A[r₀][·], W⟩.
-- This yields completeness for every pivot. Soundness needs more:
--   * `pivot-sound`: if A[r₀][j₀] is invertible, the rank-one claim with
--     value A[r₀][j₀]·y implies ⟨A, W⟩ = y; with `pivot` this is an
--     equivalence (`pivot-iff`).
--   * `zero-sound`: if A = 0, then ⟨A, W⟩ = 0 for every W, so the claim
--     ⟨A, W⟩ = y holds iff y = 0 and needs no commitment query.
--   * `find-pivot`: over a field with decidable equality, either A = 0 or
--     some entry is nonzero, hence invertible.
-- `reduce` packages the case split: a claim ⟨A, W⟩ = y is equivalent to
-- `Reduced.Claim` (either y = 0, or the rank-one claim at an invertible
-- pivot), for every W (`Reduced.iff`).
-- Assumptions: K a field (`inverse`) with decidable equality; A of rank ≤ 1.
open import Level using (0ℓ)
import Level
open import Algebra.Bundles using (CommutativeRing)
open import Data.Product.Base using (Σ)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Negation using (¬_)
module SmallWood.RankOnePivot {ℓ} (K : CommutativeRing 0ℓ ℓ) (_≟_ : Decidable (CommutativeRing._≈_ K))
  (inverse : let open CommutativeRing K in ∀ x → ¬ x ≈ 0# → Σ Carrier (λ u → x * u ≈ 1#)) where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FinP
open import Data.Vec.Base using (Vec; lookup)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Nullary.Decidable using (yes; no)

open CommutativeRing K
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋)
open import Algebra.Properties.Monoid.Sum +-monoid using (sum-replicate-zero)
open import SmallWood.RankOne K using (Matrix; entry; inner; rank-one; column; RankLeOne; pivot)

private
  -- u·(p·a) = a when p·u = 1.
  cancel : ∀ {p u} → p * u ≈ 1# → ∀ a → u * (p * a) ≈ a
  cancel {p} {u} pu a = begin
    u * (p * a)   ≈⟨ sym (*-assoc u p a) ⟩
    (u * p) * a   ≈⟨ *-cong (trans (*-comm u p) pu) refl ⟩
    1# * a        ≈⟨ *-identityˡ a ⟩
    a ∎

  sum-zero : ∀ {m} (f : Fin m → Carrier) → (∀ i → f i ≈ 0#) → sum f ≈ 0#
  sum-zero {m} f z = trans (sum-cong-≋ {m} z) (sum-replicate-zero m)

module _ {n s} (A : Matrix n s) where

  -- An invertible pivot makes the rank-one claim sound.
  pivot-sound : RankLeOne A → ∀ r₀ j₀ {u} → entry A r₀ j₀ * u ≈ 1# → ∀ W y →
    rank-one (column A j₀) (lookup A r₀) W ≈ entry A r₀ j₀ * y → inner A W ≈ y
  pivot-sound rk r₀ j₀ {u} pu W y h = begin
    inner A W                                  ≈⟨ sym (cancel pu (inner A W)) ⟩
    u * (entry A r₀ j₀ * inner A W)            ≈⟨ *-cong refl (trans (pivot A rk r₀ j₀ W) h) ⟩
    u * (entry A r₀ j₀ * y)                    ≈⟨ cancel pu y ⟩
    y ∎

  pivot-iff : RankLeOne A → ∀ r₀ j₀ {u} → entry A r₀ j₀ * u ≈ 1# → ∀ W y →
    (inner A W ≈ y) ⇔ (rank-one (column A j₀) (lookup A r₀) W ≈ entry A r₀ j₀ * y)
  pivot-iff rk r₀ j₀ pu W y = mk⇔
    (λ h → trans (sym (pivot A rk r₀ j₀ W)) (*-cong refl h))
    (pivot-sound rk r₀ j₀ pu W y)

  -- A = 0 makes every claim a claim on y alone.
  zero-sound : (∀ r j → entry A r j ≈ 0#) → ∀ W → inner A W ≈ 0#
  zero-sound z W = sum-zero _ (λ r → sum-zero _ (λ j → trans (*-cong (z r j) refl) (zeroˡ _)))

  -- Either A = 0 or A has a nonzero entry.
  find-pivot : (∀ r j → entry A r j ≈ 0#) ⊎ Σ (Fin n × Fin s) (λ rj → ¬ entry A (proj₁ rj) (proj₂ rj) ≈ 0#)
  find-pivot with FinP.all? (λ r → FinP.all? (λ j → entry A r j ≟ 0#))
  ... | yes z = inj₁ z
  ... | no ¬z with FinP.¬∀⇒∃¬ n _ (λ r → FinP.all? (λ j → entry A r j ≟ 0#)) ¬z
  ...   | r , ¬row with FinP.¬∀⇒∃¬ s _ (λ j → entry A r j ≟ 0#) ¬row
  ...     | j , ne = inj₂ ((r , j) , ne)

  -- The reduced claim and its equivalence with ⟨A, W⟩ = y.
  record Reduced : Set (Level.suc ℓ) where
    field
      Claim : Matrix n s → Carrier → Set ℓ
      iff : ∀ W y → (inner A W ≈ y) ⇔ Claim W y

  reduce : RankLeOne A → Reduced
  reduce rk with find-pivot
  ... | inj₁ z = record
    { Claim = λ _ y → 0# ≈ y
    ; iff = λ W y → mk⇔ (λ h → trans (sym (zero-sound z W)) h) (λ h → trans (zero-sound z W) h) }
  ... | inj₂ ((r₀ , j₀) , ne) = record
    { Claim = λ W y → rank-one (column A j₀) (lookup A r₀) W ≈ entry A r₀ j₀ * y
    ; iff = λ W y → pivot-iff rk r₀ j₀ (proj₂ (inverse (entry A r₀ j₀) ne)) W y }
