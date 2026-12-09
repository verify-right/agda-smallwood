{-# OPTIONS --safe --without-K #-}
-- Running Compiler 1 over F₅ with a toy SC-IP.
--
-- Relation: w = (a, b) with a + b = x. The SC-IP sends m = (a, b); its
-- residual checks are w̃ = m coordinatewise (evaluation checks) and
-- m₀ + m₁ = x. There are no multiplication constraints, so
-- `linear-only` is the linearization. `complete` is Compiler 1's
-- completeness for this SC-IP and any correct commitment scheme;
-- `accepts-revealing` and `accepts-blind` run the protocol on x = 3,
-- w = (1, 2) with zero masks and check the verdict by computation.
module SmallWood.Examples.Compiler1 where

open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as NP
open import Data.Unit.Base using (⊤; tt)
open import Data.Bool.Base using (true)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.Vec.Relation.Unary.All as VAll
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import SmallWood.Examples.F5 using (K; residues)
open import Probability.Finite using (Finite)
open import SmallWood.Interaction
open import SmallWood.Commitment

-- The toy SC-IP over any commutative ring (proofs are generic; the
-- concrete ring is only used to run it).
module Toy {ℓ} (R : CommutativeRing 0ℓ ℓ) where
  open CommutativeRing R
  open import SmallWood.CBIP R {Carrier} (λ x → x) 2 0 using (Shape; SCIP)

  Sums : Carrier → Vec Carrier 2 → Set ℓ
  Sums x (a ∷ b ∷ []) = a + b ≈ x

  shape : Shape
  shape = (2 , ⊤) ∷ []

  private
    open import Relation.Binary.Reasoning.Setoid setoid
    claim : ∀ x a b → a + b ≈ x → (0# * a + (0# * b + 0#)) + x ≈ (1# * a + (1# * b + 0#)) + 0#
    claim x a b s = begin
      (0# * a + (0# * b + 0#)) + x   ≈⟨ +-cong (trans (+-cong (zeroˡ a) (trans (+-identityʳ _) (zeroˡ b))) (+-identityˡ 0#)) refl ⟩
      0# + x                         ≈⟨ +-identityˡ x ⟩
      x                              ≈⟨ sym s ⟩
      a + b                          ≈⟨ sym (+-cong (*-identityˡ a) (trans (+-identityʳ _) (*-identityˡ b))) ⟩
      1# * a + (1# * b + 0#)         ≈⟨ sym (+-identityʳ _) ⟩
      (1# * a + (1# * b + 0#)) + 0# ∎

  toy : SCIP Carrier Sums shape 0
  toy = record
    { prover = λ x w → w , λ _ → tt
    ; checks = λ x _ → record
        { evals = (1# ∷ 0# ∷ [] , 0# , 1# ∷ 0# ∷ [] , 0#)
                ∷ (0# ∷ 1# ∷ [] , 0# , 0# ∷ 1# ∷ [] , 0#)
                ∷ (0# ∷ 0# ∷ [] , x , 1# ∷ 1# ∷ [] , 0#) ∷ []
        ; mults = Data.Vec.Base.[] }
    ; complete = λ { x (a ∷ b ∷ []) sum (.(a ∷ b ∷ []) , tt , tt) (P.refl , P.refl) →
        (refl ∷ refl ∷ claim x a b sum ∷ []) , VAll.[] } }

open Toy K
open CommutativeRing K
open import SmallWood.SVCS K {Carrier} (λ x → x)
open import SmallWood.CBIP K {Carrier} (λ x → x) 2 0
open import SmallWood.Compiler1 K (Finite._≟_ residues) {Carrier} (λ x → x) 2 0

Z = Witness 2 2
Query = Form 2 2 × Carrier

revealing-lcs : Scheme Z ⊤ Query Carrier
revealing-lcs = revealing NP._≟_ (λ z q → apply 2 2 (proj₁ q) z)

blind-lcs : Scheme Z ⊤ Query Carrier
blind-lcs = blind (λ z q → apply 2 2 (proj₁ q) z)

complete : ∀ {Rand} (sc : Scheme Z Rand Query Carrier) → (meaning : ∀ z q → Scheme.answer sc z q ≡ apply 2 2 (proj₁ q) z) →
  Complete (λ x zρ → Sums x (proj₁ (proj₁ zρ))) (λ b _ → b ≡ true) (compiler1 toy sc meaning linear-only linear-only-complete)
complete sc meaning = compiler1-complete toy sc meaning linear-only linear-only-complete

private
  verdict : (sc : Scheme Z ⊤ Query Carrier) → (∀ z q → Scheme.answer sc z q ≡ apply 2 2 (proj₁ q) z) → _
  verdict sc meaning =
    let r = compiler1 toy sc meaning linear-only linear-only-complete
        z = (1 ∷ 2 ∷ []) , (0 ∷ 0 ∷ [])
    in Reduction.verify r 3 (proj₁ (run (Reduction.spec r 3) (Reduction.prover r 3 (z , tt)) (λ _ → λ _ → tt , λ _ → λ _ → λ _ → tt)))

accepts-revealing : verdict revealing-lcs (λ _ _ → P.refl) ≡ true
accepts-revealing = P.refl

accepts-blind : verdict blind-lcs (λ _ _ → P.refl) ≡ true
accepts-blind = P.refl
