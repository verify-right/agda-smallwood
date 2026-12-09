{-# OPTIONS --safe --without-K #-}
-- Random linear batching of evaluation claims (ePrint 2026/2880, §3.2,
-- "Merging Multilinear Evaluation Constraints", p. 21).
--
-- n claims with errors e ∈ K^n are merged with uniform coefficients
-- γ ∈ K^n into Σᵢ γᵢeᵢ. If some eⱼ has an inverse u (eⱼ ≠ 0 in a field),
-- the functional γ ↦ Σᵢ γᵢeᵢ is a surjective group homomorphism K^n → K:
-- γ = y·u at j and 0 elsewhere is a preimage of y (`section`). By
-- `SmallWood.Hiding` with F = K and ι = id:
--   * `cancel-count`: #{γ : Σᵢ γᵢeᵢ = 0}·|K| = |K|^n, so a false claim
--     survives the merge with probability exactly 1/|K|;
--   * `uniform`: Σᵢ γᵢeᵢ is uniform on K;
--   * `affine-cancel-count`: the same count for c + Σᵢ γᵢeᵢ, any offset c.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Finite using (Finite)
import Probability.FixedWeight
import Probability.Finite
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary.Decidable using (does)
import Data.Nat.Properties as NP
module SmallWood.Batching {ℓk} (K : CommutativeRing 0ℓ ℓk) (FK : Finite (CommutativeRing.setoid K)) where

open import Data.Nat.Base using (ℕ; zero; suc; _^_)
import Data.Nat.Base as N
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
import Algebra.Properties.CommutativeMonoid.Sum as CommutativeMonoidSum
import SmallWood.Hiding K K FK FK (λ a → a) (λ e → e) (λ _ _ → CommutativeRing.refl K) (λ _ _ → CommutativeRing.refl K) as Hiding

private
  module K = CommutativeRing K
  module ΣK = CommutativeMonoidSum K.+-commutativeMonoid
  module FK = Finite FK

  -- A sum whose terms vanish away from j equals its j-th term.
  single : ∀ {n} (f : Fin n → K.Carrier) j → (∀ i → ¬ i ≡ j → f i K.≈ K.0#) → ΣK.sum f K.≈ f j
  single {suc n} f Fin.zero away = K.trans (K.+-cong K.refl (zeros (λ i → away (Fin.suc i) (λ ()))))
    (K.+-identityʳ _)
    where
    zeros : ∀ {m} {g : Fin m → K.Carrier} → (∀ i → g i K.≈ K.0#) → ΣK.sum g K.≈ K.0#
    zeros {zero} h = K.refl
    zeros {suc m} h = K.trans (K.+-cong (h Fin.zero) (zeros (λ i → h (Fin.suc i)))) (K.+-identityʳ K.0#)
  single {suc n} f (Fin.suc j) away = K.trans (K.+-cong (away Fin.zero (λ ())) (single (λ i → f (Fin.suc i)) j
    (λ i i≢j → away (Fin.suc i) (λ e → i≢j (Data.Fin.Properties.suc-injective e)))))
    (K.+-identityˡ _)
    where import Data.Fin.Properties

module Merge {n} (e : Fin n → K.Carrier) (j : Fin n) (u : K.Carrier) (inverse : e j K.* u K.≈ K.1#) where
  open Hiding.Linear e public
  open Hiding using (Basis) public

  -- The unit vector u·δⱼ maps to 1.
  pick : Fin n → K.Carrier
  pick i with i ≟ j
  ... | yes _ = u
  ... | no _ = K.0#

  basis : Basis 1
  basis = record
    { e = λ _ → K.1#
    ; coord = λ y _ → y
    ; expand = λ y → K.sym (K.trans (K.+-identityʳ _) (K.*-identityʳ y)) }

  spans : Spans basis
  spans = record
    { A = λ _ → pick
    ; span = λ _ → K.sym (K.trans (single (λ i → pick i K.* e i) j away)
        (K.trans (K.*-cong (at-j) K.refl) (K.trans (K.*-comm u (e j)) inverse))) }
    where
    at-j : pick j K.≈ u
    at-j with j ≟ j
    ... | yes _ = K.refl
    ... | no j≢j with () ← j≢j P.refl

    away : ∀ i → ¬ i ≡ j → pick i K.* e i K.≈ K.0#
    away i i≢j with i ≟ j
    ... | yes i≡j with () ← i≢j i≡j
    ... | no _ = K.zeroˡ (e i)

  open Surjective basis spans public using (onto; affine-uniform; kernel-size; module Fibres)

  -- [y = 0] as 0/1.
  zero-test : K.Carrier → N.ℕ
  zero-test y = if does (y FK.≟ K.0#) then 1 else 0

  zero-test-respects : FK.Respects zero-test
  zero-test-respects {y} {y′} e = P.cong (λ b → if b then 1 else 0)
    (Probability.Finite.same-does (λ z → K.trans (K.sym e) z) (λ z → K.trans e z) (y FK.≟ K.0#) (y′ FK.≟ K.0#))

  -- #{γ : Σᵢ γᵢeᵢ = 0}·|K| = |K|^n.
  cancel-count : Fibres.fibre K.0# N.* FK.size ≡ FK.size ^ n
  cancel-count = P.trans kernel-size size

  -- Σᵢ γᵢeᵢ is uniform on K.
  uniform : ∀ g → FK.Respects g → Finite.sum finite (λ γ → g (L γ)) ≡ Fibres.fibre K.0# N.* FK.sum g
  uniform g resp = P.trans (Finite.sum-cong finite (λ γ → resp (K.sym (K.+-identityˡ (L γ)))))
    (affine-uniform K.0# g resp)

  -- Affine form: for any offset c, #{γ : c + Σᵢ γᵢeᵢ = 0}·|K| = |K|^n, so
  -- a fixed nonzero discrepancy survives with probability exactly 1/|K|
  -- even when the batched sum carries an arbitrary offset.
  affine-cancel-count : ∀ c → Finite.sum finite (λ γ → zero-test (c K.+ L γ)) N.* FK.size ≡ FK.size ^ n
  affine-cancel-count c = P.trans (P.cong (N._* FK.size) (P.trans (affine-uniform c zero-test zero-test-respects)
      (P.trans (P.cong (Fibres.fibre K.0# N.*_) zero-total) (NP.*-identityʳ (Fibres.fibre K.0#)))))
    cancel-count
    where
    zero-total : FK.sum zero-test ≡ 1
    zero-total = P.trans (P.sym (Probability.FixedWeight.count-total (λ y → does (y FK.≟ K.0#)) FK.elements))
      (P.trans (Probability.FixedWeight.count-cong (λ y → FK.does-sym y K.0#) FK.elements) (FK.once K.0#))
