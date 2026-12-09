{-# OPTIONS --safe --without-K #-}
-- Compiler 1 with a genuine multiplication constraint, over F₅.
--
-- Relation: w = (a, b) with a·b = x. The SC-IP sends m = (a, b); its
-- residual checks are w̃ = m coordinatewise and the multiplication check
-- m₀·m₁ = x. The trace is t = (μ₀, μ₁, t₁, t₂): μ masks the messages,
-- t₁ masks the quotient value q′ and t₂ is p₁'s extra value. The
-- linearization (`SmallWood.LinearizationStage`) uses the node x₁ = 1
-- and the extra node x₀ = 2; 1 − 2 = 4 is invertible with inverse 4.
-- `complete` is Compiler 1's completeness for every correct commitment
-- scheme; `accepts-revealing` and `accepts-blind` run the protocol on
-- x = 1, w = (2, 3), masks (1, 4, 2, 3) and challenge r = 3 and check the
-- verdict by computation.
module SmallWood.Examples.Linearization where

import Data.Nat.Properties as NP
open import Data.Unit.Base using (⊤; tt)
open import Data.Bool.Base using (true)
open import Data.Fin.Base as F using (Fin)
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
import Polynomial.Newton

module Product {ℓ} (R : CommutativeRing 0ℓ ℓ) where
  open CommutativeRing R
  open import SmallWood.CBIP R {Carrier} (λ x → x) 2 2 using (Shape; SCIP)
  open import Relation.Binary.Reasoning.Setoid setoid

  Product : Carrier → Vec Carrier 2 → Set ℓ
  Product x (a ∷ b ∷ []) = a * b ≈ x

  shape : Shape
  shape = (2 , ⊤) ∷ []

  private
    first : ∀ a b → (1# * a + (0# * b + 0#)) + 0# ≈ a
    first a b = trans (+-identityʳ _) (trans (+-cong (*-identityˡ a) (trans (+-identityʳ _) (zeroˡ b))) (+-identityʳ a))

    second : ∀ a b → (0# * a + (1# * b + 0#)) + 0# ≈ b
    second a b = trans (+-identityʳ _) (trans (+-cong (zeroˡ a) (trans (+-identityʳ _) (*-identityˡ b))) (+-identityˡ b))

    constant : ∀ a b x → (0# * a + (0# * b + 0#)) + x ≈ x
    constant a b x = trans (+-cong (trans (+-cong (zeroˡ a) (trans (+-identityʳ _) (zeroˡ b))) (+-identityˡ 0#)) refl) (+-identityˡ x)

    -- w̃ᵢ = mᵢ, written as ⟨eᵢ, w⟩ + 0 = ⟨eᵢ, m⟩ + 0.
    same₀ : ∀ a b → (1# * a + (0# * b + 0#)) + 0# ≈ (1# * a + (0# * b + 0#)) + 0#
    same₀ a b = refl

    claim : ∀ x a b → a * b ≈ x →
      ((1# * a + (0# * b + 0#)) + 0#) * ((0# * a + (1# * b + 0#)) + 0#) ≈ (0# * a + (0# * b + 0#)) + x
    claim x a b h = trans (*-cong (first a b) (second a b)) (trans h (sym (constant a b x)))

  product : SCIP Carrier Product shape 1
  product = record
    { prover = λ x w → w , λ _ → tt
    ; checks = λ x _ → record
        { evals = (1# ∷ 0# ∷ [] , 0# , 1# ∷ 0# ∷ [] , 0#)
                ∷ (0# ∷ 1# ∷ [] , 0# , 0# ∷ 1# ∷ [] , 0#) ∷ []
        ; mults = ((1# ∷ 0# ∷ [] , 0#) , (0# ∷ 1# ∷ [] , 0#) , (0# ∷ 0# ∷ [] , x)) Data.Vec.Base.∷ Data.Vec.Base.[] }
    ; complete = λ { x (a ∷ b ∷ []) h (.(a ∷ b ∷ []) , tt , tt) (P.refl , P.refl) →
        (refl ∷ refl ∷ []) , (claim x a b h VAll.∷ VAll.[]) } }

open Product K
open CommutativeRing K
open import SmallWood.SVCS K {Carrier} (λ x → x)
open import SmallWood.Compiler1 K (Finite._≟_ residues) {Carrier} (λ x → x) 2 2

Z = Witness 2 4
Query = Form 2 4 × Carrier

-- Nodes x₀ = 2, x₁ = 1: (1 − 2)·4 = 16 ≡ 1.
nodes : Polynomial.Newton.Units K (2 ∷ 1 ∷ [])
nodes = (λ { F.zero → 4 , P.refl }) , (λ ()) , _

open import SmallWood.LinearizationStage K {Carrier} (λ x → x) 2 4 0 2 (1 ∷ []) nodes
  renaming (complete to linearize-complete)

-- t₁ masks q′; t₂ is p₁'s extra value.
masks : Fin 1 → Form 2 4
masks _ = form (0 ∷ 0 ∷ []) (0 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0

extra : Form 2 4
extra = form (0 ∷ 0 ∷ []) (0 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0

compiled : ∀ {Rand} (sc : Scheme Z Rand Query Carrier) → (∀ z q → Scheme.answer sc z q ≡ apply 2 4 (proj₁ q) z) → Reduction _ _ _ _
compiled sc meaning = compiler1 product sc meaning (linearize masks extra) (linearize-complete masks extra)

complete : ∀ {Rand} (sc : Scheme Z Rand Query Carrier) → (meaning : ∀ z q → Scheme.answer sc z q ≡ apply 2 4 (proj₁ q) z) →
  Complete (λ x zρ → Product x (proj₁ (proj₁ zρ))) (λ b _ → b ≡ true) (compiled sc meaning)
complete sc meaning = compiler1-complete product sc meaning (linearize masks extra) (linearize-complete masks extra)

revealing-lcs : Scheme Z ⊤ Query Carrier
revealing-lcs = revealing NP._≟_ (λ z q → apply 2 4 (proj₁ q) z)

blind-lcs : Scheme Z ⊤ Query Carrier
blind-lcs = blind (λ z q → apply 2 4 (proj₁ q) z)

private
  verdict : (sc : Scheme Z ⊤ Query Carrier) → (∀ z q → Scheme.answer sc z q ≡ apply 2 4 (proj₁ q) z) → _
  verdict sc meaning =
    let r = compiled sc meaning
        z = (2 ∷ 3 ∷ []) , (1 ∷ 4 ∷ 2 ∷ 3 ∷ [])
    in Reduction.verify r 1 (proj₁ (run (Reduction.spec r 1) (Reduction.prover r 1 (z , tt)) (λ _ → λ _ → tt , λ _ → 3 , λ _ → λ _ → λ _ → λ _ → λ _ → tt)))

accepts-revealing : verdict revealing-lcs (λ _ _ → P.refl) ≡ true
accepts-revealing = P.refl

accepts-blind : verdict blind-lcs (λ _ _ → P.refl) ≡ true
accepts-blind = P.refl
