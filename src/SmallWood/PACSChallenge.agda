{-# OPTIONS --safe --without-K #-}
-- Polynomial challenges in the PACS PIOP are flat linear challenges
-- (Feneuil–Rivain, ePrint 2025/1085, Fig. 6, step 5, and Theorem 7).
--
-- The verifier's Γ′_{i,j}(X) is a polynomial of degree ≤ s − 1, given by
-- its s coefficients. For a constraint polynomial with values F_ω on the s
-- distinct nodes Ω, the batched sum is
--   ⟨Γ, F⟩_Ω = Σ_{ω∈Ω} Γ(ω)·F_ω = Σ_k Γ_k·v_k,   v_k = Σ_ω ω^k·F_ω
-- (`pairing-linear`). So the batch test is c + ⟨Γ, v⟩ = 0 for the flat
-- coefficient vector Γ, and `SmallWood.DegreeRows` applies once v ≠ 0.
-- If F_{ω*} ≠ 0 for some node then some v_k ≠ 0 (`violation-visible`):
-- Γ = the Lagrange polynomial of ω* gives ⟨Γ, F⟩_Ω = F_{ω*}.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Finite using (Finite)
open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using (Vec)
import Polynomial.Newton
import Algebra.Bundles
module SmallWood.PACSChallenge {ℓf} (F : CommutativeRing 0ℓ ℓf) (FF : Finite (CommutativeRing.setoid F))
  {s : ℕ} (Ω : Vec (CommutativeRing.Carrier F) s) (units : Polynomial.Newton.Units F Ω)
  where

open import Data.Nat.Base using (zero; suc)
open import Data.Fin.Base using (Fin; punchIn)
import Data.Fin.Base as Fin
import Data.Fin.Properties as FinP
open import Data.Vec.Base using ([]; _∷_; lookup; tabulate)
import Data.Vec.Properties as VecP
open import Data.Bool.Base using (if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (∃; _,_)
open import Relation.Nullary.Decidable using (does; yes; no; ¬?)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Polynomial.Newton F using (interpolate; at-nodes)
open import Polynomial.Vector (CommutativeRing.semiring F) using (eval)
import Algebra.Properties.CommutativeMonoid.Sum as CMSum
import Algebra.Properties.Semiring.Sum as SSum
open import Algebra.Definitions.RawSemiring (Algebra.Bundles.Semiring.rawSemiring (CommutativeRing.semiring F)) using (_^_)

open CommutativeRing F
open import Relation.Binary.Reasoning.Setoid setoid
private
  module FF = Finite FF
  module Σ = CMSum +-commutativeMonoid
  module ΣS = SSum semiring
  sum = Σ.sum

-- ⟨Γ, F⟩_Ω = Σ_{ω∈Ω} Γ(ω)·F_ω.
pairing : Vec Carrier s → (Fin s → Carrier) → Carrier
pairing Γ Fv = sum (λ i → eval Γ (lookup Ω i) * Fv i)

-- v_k = Σ_ω ω^k·F_ω.
moments : (Fin s → Carrier) → Fin s → Carrier
moments Fv k = sum (λ i → lookup Ω i ^ Fin.toℕ k * Fv i)

private
  -- eval Γ x = Σ_k Γ_k·x^k.
  monomials : ∀ {n} (Γ : Vec Carrier n) x → eval Γ x ≈ sum (λ k → lookup Γ k * x ^ Fin.toℕ k)
  monomials [] x = refl
  monomials (a ∷ Γ) x = begin
    a + x * eval Γ x                                     ≈⟨ +-cong (sym (*-identityʳ a)) (*-cong refl (monomials Γ x)) ⟩
    a * 1# + x * sum (λ k → lookup Γ k * x ^ Fin.toℕ k) ≈⟨ +-cong refl (ΣS.*-distribˡ-sum x (λ k → lookup Γ k * x ^ Fin.toℕ k)) ⟩
    a * 1# + sum (λ k → x * (lookup Γ k * x ^ Fin.toℕ k)) ≈⟨ +-cong refl (Σ.sum-cong-≋ (λ k → x∙yz≈y∙xz x (lookup Γ k) _)) ⟩
    a * 1# + sum (λ k → lookup Γ k * (x * x ^ Fin.toℕ k)) ∎
    where open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (x∙yz≈y∙xz)

-- ⟨Γ, F⟩_Ω = Σ_k Γ_k·v_k.
pairing-linear : ∀ Γ Fv → pairing Γ Fv ≈ sum (λ k → lookup Γ k * moments Fv k)
pairing-linear Γ Fv = begin
  sum (λ i → eval Γ (ω i) * Fv i)                                  ≈⟨ Σ.sum-cong-≋ (λ i → *-cong (monomials Γ (ω i)) refl) ⟩
  sum (λ i → sum (λ k → lookup Γ k * ω i ^ Fin.toℕ k) * Fv i)       ≈⟨ Σ.sum-cong-≋ (λ i → ΣS.*-distribʳ-sum (Fv i) (λ k → lookup Γ k * ω i ^ Fin.toℕ k)) ⟩
  sum (λ i → sum (λ k → lookup Γ k * ω i ^ Fin.toℕ k * Fv i))       ≈⟨ Σ.∑-comm (λ i k → lookup Γ k * ω i ^ Fin.toℕ k * Fv i) ⟩
  sum (λ k → sum (λ i → lookup Γ k * ω i ^ Fin.toℕ k * Fv i))       ≈⟨ Σ.sum-cong-≋ (λ k → trans (Σ.sum-cong-≋ (λ i → *-assoc (lookup Γ k) (ω i ^ Fin.toℕ k) (Fv i))) (sym (ΣS.*-distribˡ-sum (lookup Γ k) (λ i → ω i ^ Fin.toℕ k * Fv i)))) ⟩
  sum (λ k → lookup Γ k * moments Fv k) ∎
  where ω = lookup Ω

-- The Lagrange polynomial of node i* pairs to F_{i*}.
lagrange : Fin s → Vec Carrier s
lagrange i* = interpolate Ω units (λ i → if does (i FinP.≟ i*) then 1# else 0#)

private
  -- Σ_i [i = i*]·G_i = G_{i*}.
  select : ∀ {n} (i* : Fin n) (G : Fin n → Carrier) → sum (λ i → (if does (i FinP.≟ i*) then 1# else 0#) * G i) ≈ G i*
  select {suc n} i* G = trans (Σ.sum-remove {i = i*} (λ i → (if does (i FinP.≟ i*) then 1# else 0#) * G i)) (trans (+-cong here rest) (+-identityʳ _))
    where
    here : (if does (i* FinP.≟ i*) then 1# else 0#) * G i* ≈ G i*
    here with i* FinP.≟ i*
    ... | yes _ = *-identityˡ _
    ... | no ne = ⊥-elim (ne P.refl)
    away : ∀ j → (if does (punchIn i* j FinP.≟ i*) then 1# else 0#) * G (punchIn i* j) ≈ 0#
    away j with punchIn i* j FinP.≟ i*
    ... | yes e = ⊥-elim (FinP.punchInᵢ≢i i* j e)
    ... | no _ = zeroˡ _
    rest : sum (λ j → (if does (punchIn i* j FinP.≟ i*) then 1# else 0#) * G (punchIn i* j)) ≈ 0#
    rest = trans (Σ.sum-cong-≋ away) (Σ.sum-replicate-zero n)

pairing-lagrange : ∀ i* Fv → pairing (lagrange i*) Fv ≈ Fv i*
pairing-lagrange i* Fv = trans (Σ.sum-cong-≋ (λ i → *-cong (at-nodes Ω units (λ i → if does (i FinP.≟ i*) then 1# else 0#) i) refl)) (select i* Fv)

-- A violated constraint gives a nonzero moment vector.
violation-visible : ∀ Fv i* → ¬ Fv i* ≈ 0# → ∃ (λ k → ¬ moments Fv k ≈ 0#)
violation-visible Fv i* nz with FinP.any? (λ k → ¬? (moments Fv k FF.≟ 0#))
... | yes found = found
... | no none = ⊥-elim (nz (begin
    Fv i*                                                  ≈⟨ sym (pairing-lagrange i* Fv) ⟩
    pairing (lagrange i*) Fv                               ≈⟨ pairing-linear (lagrange i*) Fv ⟩
    sum (λ k → lookup (lagrange i*) k * moments Fv k)      ≈⟨ Σ.sum-cong-≋ (λ k → trans (*-cong refl (zero-at k)) (zeroʳ (lookup (lagrange i*) k))) ⟩
    sum {s} (λ _ → 0#)                                       ≈⟨ Σ.sum-replicate-zero s ⟩
    0# ∎))
  where
  zero-at : ∀ k → moments Fv k ≈ 0#
  zero-at k with moments Fv k FF.≟ 0#
  ... | yes z = z
  ... | no n = ⊥-elim (none (k , n))
