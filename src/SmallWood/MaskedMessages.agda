{-# OPTIONS --safe --without-K #-}
-- The SmallWood+ LCS and MPCS masked messages as instances of
-- `SmallWood.MaskingSimulation`.
--
-- Masks are polynomials of degree ≤ d (coefficient vectors, group
-- `SmallWood.MaskSpace.Masks (suc d)`). The prover sends Q = B + M, where
-- B is the honest batched polynomial.
--
--   * LCS (ePrint 2026/2880, Appendix D.5, Theorem 4; ePrint 2025/1085,
--     Theorem 8): λ(M) = Σ_{ω∈Ω} M(ω). Masks are uniform on ker λ. If λ(B)
--     is public, Q is uniform on λ⁻¹(λ(B)) (`lcs-simulation`).
--   * MPCS (ePrint 2026/2880, Appendix D.5, Theorem 5): M is uniform on
--     all polynomials and the view contains δ = λ(M) and the openings
--     M(E). With ev(M) = (λ(M), M(e₁), …, M(e_t)), the real view
--     (ev M, B + M) has the law of (ev Q − ev B, Q) for uniform Q
--     (`mpcs-simulation`).
-- Both are direct instances: only additivity of evaluation is new here.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Finite using (Finite)
open import Data.Sum.Base using (_⊎_)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as N
open import Data.Fin.Base using (Fin)
module SmallWood.MaskedMessages {ℓf} (F : CommutativeRing 0ℓ ℓf)
  (FF : Finite (CommutativeRing.setoid F))
  (no-zero-divisors : ∀ a b → CommutativeRing._≈_ F (CommutativeRing._*_ F a b) (CommutativeRing.0# F) →
    CommutativeRing._≈_ F a (CommutativeRing.0# F) ⊎ CommutativeRing._≈_ F b (CommutativeRing.0# F))
  {d s t : ℕ} (Ω : Fin s → CommutativeRing.Carrier F) (E : Fin t → CommutativeRing.Carrier F)
  where

open import Data.Nat.Base using (suc)
import Data.Fin.Base as Fin
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Polynomial.Dense F using (eval)
import Algebra.Properties.CommutativeMonoid.Sum
import SmallWood.MaskSpace
import SmallWood.MaskingSimulation
open import SmallWood.PaddedInterpolation F FF no-zero-divisors using (Mask; poly; eval-add; eval-cong)

open CommutativeRing F
private
  module FF = Finite FF
  module Σ = Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid
  module Masks = SmallWood.MaskSpace.Masks F FF (suc d)
  module Views = SmallWood.MaskSpace.Masks F FF (suc t)
  module S = SmallWood.MaskingSimulation Masks.abelianGroup Masks.finite
  module Masks-FV = Finite Masks.finite

-- λ(M) = Σ_{ω∈Ω} M(ω).
support-sum : Mask d → Carrier
support-sum M = Σ.sum (λ i → eval (poly M) (Ω i))

private
  support-cong : ∀ {M M′} → M Masks.G.≈ M′ → support-sum M ≈ support-sum M′
  support-cong e = Σ.sum-cong-≋ (λ i → eval-cong e (Ω i))

  support-hom : ∀ M M′ → support-sum (λ j → M j + M′ j) ≈ support-sum M + support-sum M′
  support-hom M M′ = trans (Σ.sum-cong-≋ (λ i → eval-add M M′ (Ω i))) (Σ.∑-distrib-+ (λ i → eval (poly M) (Ω i)) (λ i → eval (poly M′) (Ω i)))

module LCS = S.Linear +-abelianGroup FF support-sum support-cong support-hom

-- Σ_{M ∈ ker λ} g(B + M) = Σ_{Q : λ(Q) = λ(B)} g(Q).
lcs-simulation : ∀ B (g : Mask d → ℕ) → Masks-FV.Respects g →
  Masks-FV.sum (λ M → LCS.is (support-sum M) 0# N.* g (λ j → B j + M j)) ≡ Masks-FV.sum (λ Q → LCS.is (support-sum Q) (support-sum B) N.* g Q)
lcs-simulation = LCS.fibre-simulation

-- ev(M) = (λ(M), M(e₁), …, M(e_t)).
evaluations : Mask d → Fin (suc t) → Carrier
evaluations M Fin.zero = support-sum M
evaluations M (Fin.suc j) = eval (poly M) (E j)

private
  ev-cong : ∀ {M M′} → M Masks.G.≈ M′ → evaluations M Views.G.≈ evaluations M′
  ev-cong e Fin.zero = support-cong e
  ev-cong e (Fin.suc j) = eval-cong e (E j)

  ev-hom : ∀ M M′ → evaluations (λ j → M j + M′ j) Views.G.≈ (λ k → evaluations M k + evaluations M′ k)
  ev-hom M M′ Fin.zero = support-hom M M′
  ev-hom M M′ (Fin.suc j) = eval-add M M′ (E j)

module MPCS = S.Linear Views.abelianGroup Views.finite evaluations ev-cong ev-hom

-- Σ_M test(ev M, B + M) = Σ_Q test(ev Q − ev B, Q).
mpcs-simulation : ∀ B (test : (Fin (suc t) → Carrier) → Mask d → ℕ) →
  (∀ {w w′ q q′} → w Views.G.≈ w′ → q Masks.G.≈ q′ → test w q ≡ test w′ q′) →
  Masks-FV.sum (λ M → test (evaluations M) (λ j → B j + M j)) ≡ Masks-FV.sum (λ Q → test (λ k → evaluations Q k - evaluations B k) Q)
mpcs-simulation = MPCS.reconstruction
