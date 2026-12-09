{-# OPTIONS --safe --without-K #-}
-- Compiler 1 soundness with the proved stage bounds plugged in
-- (ePrint 2026/2880, Theorem 2).
--
-- `Compiler1Soundness.compiler1-sound` takes SC-IP soundness and
-- linearization soundness as parameters. This module discharges them:
--   * `linearized-sound`: any SC-IP with m = k + 1 multiplication checks,
--     linearized by the §3.2 stage (`LinearizationStage.linearize`) with
--     r uniform outside the nodes; ε_lin = (2m − 1)/(|K| − m) by
--     `LinearizationSoundness.sound`. SC-IP soundness stays a parameter.
--   * `sumcheck-sound`: the sum-check SC-IP (m = 0, so linearization is
--     `linear-only` and ε_lin = 0) with r uniform on K; ε_ip = n/|K| by
--     `SumcheckSoundness.sound`.
-- Remaining parameters in both: the extractor `ext` and prove-stage
-- soundness ε_P (see `SmallWood.LCSSoundness`).
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Sum.Base using (_⊎_)
open import Probability.Finite using (Finite)
open import Relation.Nullary.Negation using (¬_)
module SmallWood.Compiler1Concrete {ℓ} (K : CommutativeRing 0ℓ ℓ) (FK : Finite (CommutativeRing.setoid K))
  (no-zero-divisors : let open CommutativeRing K in ∀ u w → u * w ≈ 0# → u ≈ 0# ⊎ w ≈ 0#)
  (nontrivial : ¬ CommutativeRing._≈_ K (CommutativeRing.1# K) (CommutativeRing.0# K)) where

import Data.Nat.Base as N
open import Data.Nat.Base using (ℕ; suc)
open import Function.Base using (id)
open import Data.Bool.Base using (not; _∧_)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; _∷_; toList)
open import Probability.DistinctCount using (module Members)
open import Data.List.Base as List using (List)
open import Data.List.Relation.Unary.All as LAll using (All)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Decidable using (Dec; yes; no; does)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; _≤_)
import Data.Rational.Properties as QP
open import Probability.Rational using (indicator; ofℕ; ofℕ-nonneg)
import Polynomial.Newton
import SmallWood.LinearizationSoundness
import SmallWood.Compiler1 as Compiler1
open import SmallWood.Interaction
open import SmallWood.Commitment using (CommitProve)
open import SmallWood.Probability using (Law; expect)
open import SmallWood.Transition using (listSampler; keep)

open CommutativeRing K using (Carrier; 1#; 0#)
open Finite FK using (_≟_; elements)
open Members FK using (member)

------------------------------------------------------------------------
-- An SC-IP with m = k + 1 multiplication checks, linearized by §3.2.

module Linearized {A : Set} (ι : A → Carrier) (ω ρ : ℕ) where
  open import SmallWood.SVCS K ι
  open import SmallWood.CBIP K ι ω ρ
  open import SmallWood.CBIPSoundness K ι ω ρ using (Samplers; publicCoin)
  import SmallWood.Compiler1Soundness K _≟_ ι ω ρ as C1

  module _ {X : Set} {R : X → Vec A ω → Set ℓ} {sh : Shape} {k : ℕ} (ip : SCIP X R sh (suc k)) (ss : Samplers sh)
    (x₀ : Carrier) (xs : Vec Carrier (suc k)) (units : Polynomial.Newton.Units K (x₀ ∷ xs))
    (masks : Fin (suc k) → Form ω (total sh N.+ ρ)) (extra : Form ω (total sh N.+ ρ))
    (c : Carrier) (cs : List Carrier)
    (outside : c List.∷ cs ≡ keep (λ r → not (member (toList xs) r)) elements) where
    private
      τ = total sh N.+ ρ
    open import SmallWood.LinearizationStage K ι ω τ k x₀ xs units using (linearize; complete)
    private
      module LSnd = SmallWood.LinearizationSoundness K FK no-zero-divisors nontrivial ι ω τ k x₀ xs units

    llaw : ∀ i → Law (Stage.spec (linearize masks extra) i)
    llaw i = λ q′ → listSampler c cs , λ r v → tt

    -- (2m − 1)/(|K| − m).
    ε-lin : ℚ
    ε-lin = LSnd.ε-of cs

    lin-sound : ∀ i z → ¬ Satisfies ω τ i z → ∀ {B} (P : Strategy (Stage.spec (linearize masks extra) i) B) →
      expect (Stage.spec (linearize masks extra) i) P (llaw i)
        (λ t _ → indicator (does (C1.linear? ip ss (Stage.verify (linearize masks extra) i t) z))) ≤ ε-lin
    lin-sound i z ¬sat P = LSnd.sound masks extra i z c cs outside ¬sat P

    module _ {Rand : Set} {r} (cp : CommitProve (Witness ω τ) Rand (Instance ω τ 0) r)
      (rel : ∀ {i z} → LinearHolds ω τ {0} i z → CommitProve.Rel cp i z)
      (plaw : ∀ y → Law (Reduction.spec (CommitProve.prove cp) y))
      (ext : CommitProve.Com cp → Witness ω τ) (R? : ∀ x w → Dec (R x w))
      (holds? : ∀ x w t → Dec (Holds (SCIP.checks ip x (coins sh t)) w (messages sh t)))
      (ε-ip ε-P : ℚ) (0≤ε-ip : 0ℚ ≤ ε-ip) (0≤ε-P : 0ℚ ≤ ε-P)
      (ip-sound : ∀ x w → ¬ R x w → ∀ {B} (P : Strategy (rounds sh) B) →
        expect (rounds sh) P (publicCoin sh ss) (λ t _ → indicator (does (holds? x w t))) ≤ ε-ip)
      (prove-sound : ∀ i com → ¬ LinearHolds ω τ i (ext com) → ∀ {B} (P : Strategy (Reduction.spec (CommitProve.prove cp) (i , com)) B) →
        expect (Reduction.spec (CommitProve.prove cp) (i , com)) P (plaw (i , com))
          (λ t _ → indicator (Reduction.verify (CommitProve.prove cp) (i , com) t)) ≤ ε-P) where

      private
        C₁ = Compiler1.compiler1-cp K _≟_ ι ω ρ ip (linearize masks extra) (complete masks extra) cp rel

      -- Pr[accept ∧ (x, w_ext) ∉ R] ≤ ε_ip + ((2m − 1)/(|K| − m) + ε_P).
      linearized-sound : ∀ x {B} (P : Strategy (Reduction.spec C₁ x) B) →
        expect (Reduction.spec C₁ x) P (C1.law ip ss (linearize masks extra) (complete masks extra) cp rel llaw plaw x)
          (λ v _ → indicator (Reduction.verify C₁ x v ∧ not (does (R? x (proj₁ (ext (proj₁ v)))))))
          ≤ ε-ip ℚ.+ (ε-lin ℚ.+ ε-P)
      linearized-sound = C1.compiler1-sound ip ss (linearize masks extra) (complete masks extra) cp rel llaw plaw ext R? holds?
        ε-ip ε-lin ε-P 0≤ε-ip (LSnd.0≤ε-of cs) 0≤ε-P ip-sound lin-sound prove-sound

------------------------------------------------------------------------
-- Sum-check: m = 0, linearization is the identity (`linear-only`).

module SumcheckCompiler (ρ n : ℕ) (c : Carrier) (cs : List Carrier) (all : c List.∷ cs ≡ elements) where
  open import SmallWood.Sumcheck K ρ
  open Protocol n
  open import SmallWood.SVCS K {Carrier} id
  open import SmallWood.CBIP K {Carrier} id (size n) ρ
  import SmallWood.Compiler1 K _≟_ {Carrier} id (size n) ρ as C
  import SmallWood.Compiler1Soundness K _≟_ {Carrier} id (size n) ρ as C1
  import SmallWood.SumcheckSoundness K FK no-zero-divisors ρ n as SS
  import SmallWood.SumcheckCBIP K FK no-zero-divisors ρ n as SC
  import SmallWood.CBIPSoundness K {Carrier} id (size n) ρ as CS
  import Data.Vec.Relation.Unary.All as VAll

  private
    τ = total (shape n) N.+ ρ

    nil : ∀ {p} {P : Form (size n) τ × Form (size n) τ × Form (size n) τ → Set p} (v : Vec _ 0) → VAll.All P v
    nil Data.Vec.Base.[] = VAll.[]

  -- The identity linearization is sound with ε_lin = 0.
  lin-sound : ∀ i z → ¬ Satisfies (size n) τ i z → ∀ {B} (P : Strategy (Stage.spec (C.linear-only {τ}) i) B) →
    expect (Stage.spec (C.linear-only {τ}) i) P tt
      (λ t _ → indicator (does (C1.linear? sumcheck (SC.samplers c cs all n) (Stage.verify (C.linear-only {τ}) i t) z))) ≤ 0ℚ
  lin-sound i z ¬sat P with C1.linear? sumcheck (SC.samplers c cs all n) i z
  ... | yes l = ⊥-elim (¬sat (l , nil (Instance.mult i)))
  ... | no _ = QP.≤-refl

  -- n/|K|.
  ε-ip : ℚ
  ε-ip = ofℕ n ℚ.* SS.ε c cs all

  0≤ε-ip : 0ℚ ≤ ε-ip
  0≤ε-ip = QP.nonNegative⁻¹ _ {{QP.nonNeg*nonNeg⇒nonNeg (ofℕ n) {{ℚ.nonNegative (ofℕ-nonneg n)}} (SS.ε c cs all) {{ℚ.nonNegative (SS.0≤ε c cs all)}}}}

  -- Sum-check soundness under the public-coin law: ε_ip = n/|K|.
  ip-sound : ∀ x w → ¬ Sum x w → ∀ {B} (P : Strategy (rounds (shape n)) B) →
    expect (rounds (shape n)) P (CS.publicCoin (shape n) (SC.samplers c cs all n)) (λ t _ → indicator (does (SS.holds? x w t))) ≤ ε-ip
  ip-sound x w ¬s P = P.subst (λ l → expect (rounds (shape n)) P l (λ t _ → indicator (does (SS.holds? x w t))) ≤ ε-ip)
    (SC.law-public c cs all n) (SS.sound c cs all x w ¬s P)

  module _ {Rand : Set} {r} (cp : CommitProve (Witness (size n) τ) Rand (Instance (size n) τ 0) r)
    (rel : ∀ {i z} → LinearHolds (size n) τ {0} i z → CommitProve.Rel cp i z)
    (plaw : ∀ y → Law (Reduction.spec (CommitProve.prove cp) y))
    (ext : CommitProve.Com cp → Witness (size n) τ)
    (ε-P : ℚ) (0≤ε-P : 0ℚ ≤ ε-P)
    (prove-sound : ∀ i com → ¬ LinearHolds (size n) τ i (ext com) → ∀ {B} (P : Strategy (Reduction.spec (CommitProve.prove cp) (i , com)) B) →
      expect (Reduction.spec (CommitProve.prove cp) (i , com)) P (plaw (i , com))
        (λ t _ → indicator (Reduction.verify (CommitProve.prove cp) (i , com) t)) ≤ ε-P) where

    private
      C₁ = C.compiler1-cp sumcheck (C.linear-only {τ}) (C.linear-only-complete {τ}) cp rel

    -- Pr[accept ∧ Σ w_ext ≠ x] ≤ n/|K| + (0 + ε_P).
    sumcheck-sound : ∀ x {B} (P : Strategy (Reduction.spec C₁ x) B) →
      expect (Reduction.spec C₁ x) P (C1.law sumcheck (SC.samplers c cs all n) (C.linear-only {τ}) (C.linear-only-complete {τ}) cp rel (λ _ → tt) plaw x)
        (λ v _ → indicator (Reduction.verify C₁ x v ∧ not (does (vsum (proj₁ (ext (proj₁ v))) ≟ x))))
        ≤ ofℕ n ℚ.* SS.ε c cs all ℚ.+ (0ℚ ℚ.+ ε-P)
    sumcheck-sound = C1.compiler1-sound sumcheck (SC.samplers c cs all n) (C.linear-only {τ}) (C.linear-only-complete {τ}) cp rel (λ _ → tt) plaw ext
      (λ x w → vsum w ≟ x) SS.holds? ε-ip 0ℚ ε-P 0≤ε-ip QP.≤-refl 0≤ε-P ip-sound lin-sound prove-sound
