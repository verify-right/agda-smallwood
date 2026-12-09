{-# OPTIONS --safe --without-K #-}
-- Conditional knowledge soundness of Compiler 1 (ePrint 2026/2880, Fig. 6,
-- Theorem 2), for the executable protocol `Compiler1.compiler1-cp`:
--   commit ▹ (carry CBIP ▹ (carry linearize ▹ prove)).
--
-- Interface assumptions (explicit parameters):
--   * `ext`: an extractor mapping the commitment to committed data
--     z = (w, t). In the paper this is the DECS extractor of Theorem 1,
--     whose failure probability (hash events, ε_H) is not modelled here;
--   * `prove-sound`: if z = ext(com) violates the linear constraints i,
--     every prover makes the prove stage accept with probability ≤ ε_P
--     (LCS soundness relative to the extracted data);
--   * `ip-sound`: the SC-IP is sound: for (x, w) ∉ R, the residual checks
--     hold with probability ≤ ε_ip against every prover (proved for
--     sum-check: `SumcheckSoundness.sound`, ε_ip = n/|K|);
--   * `lin-sound`: the linearization stage is sound relative to z
--     (proved for the §3.2 stage: `LinearizationSoundness.sound`,
--     ε_lin = (2m − 1)/(|K| − m)).
-- Proved here: the CBIP stage inherits ε_ip (`CBIPSoundness.cbip-sound`),
-- and the stage bounds compose along ▹ (`Statistical.sound-▹`).
-- `compiler1-sound`: for every x and every prover,
--   Pr[accept ∧ (x, w_ext) ∉ R] ≤ ε_ip + (ε_lin + ε_P),
-- where w_ext is the witness part of ext(com).
-- Relative to Theorem 2: the commitment is one prover message (the
-- interactive DECS `SmallWood.DECS.CommitSpec` is not yet wired into the
-- compiler), and the extractor is assumed rather than derived from a
-- random-oracle model.
open import Level using (0ℓ)
import Level
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.Definitions using (Decidable)
module SmallWood.Compiler1Soundness {ℓ} (K : CommutativeRing 0ℓ ℓ) (_≟_ : Decidable (CommutativeRing._≈_ K))
  {A : Set} (ι : A → CommutativeRing.Carrier K) (ω ρ : ℕ) where

import Data.Nat.Base as N
open import Data.Bool.Base using (Bool; true; false; not; _∧_)
import Data.Bool.Properties as BP
open import Data.Unit.Base using (⊤; tt)
open import Data.Vec.Base using (Vec; _++_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Relation.Unary.All as LAll using (All)
import Data.Vec.Relation.Unary.All as VAll
open import Relation.Nullary.Negation using (¬_)
open import Relation.Nullary.Decidable using (Dec; yes; no; does; _×-dec_; dec-false)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; _≤_)
import Data.Rational.Properties as QP
open import Probability.Rational using (indicator)
open import SmallWood.Interaction
open import SmallWood.Commitment
open import SmallWood.Probability using (Law; expect)
open import SmallWood.Statistical using (expect-mono; expect-const; law-▹; sound-▹)
open import SmallWood.SVCS K ι
open import SmallWood.CBIP K ι ω ρ
open import SmallWood.CBIPSoundness K ι ω ρ using (Samplers; publicCoin; cbip-sound)
open import SmallWood.Compiler1 K _≟_ ι ω ρ using (compiler1-cp)

open CommutativeRing K using (Carrier)

module _ {X : Set} {R : X → Vec A ω → Set ℓ} {sh : Shape} {m : ℕ} (ip : SCIP X R sh m) (ss : Samplers sh) where
  private
    τ = total sh N.+ ρ
    Z = Witness ω τ

  -- Decisions of the relations at the extracted data.
  satisfies? : ∀ {k} (i : Instance ω τ k) z → Dec (Satisfies ω τ i z)
  satisfies? i z = LAll.all? (λ fv → _ ≟ _) _ ×-dec VAll.all? (λ fs → _ ≟ _) _

  linear? : ∀ {k} (i : Instance ω τ k) z → Dec (LinearHolds ω τ i z)
  linear? i z = LAll.all? (λ fv → _ ≟ _) _

  module _ {m′ : ℕ} (linearize : Stage (Instance ω τ m) Z (Instance ω τ m′))
    (linearize-complete : StageComplete (Satisfies ω τ) (LinearHolds ω τ {m′}) linearize)
    {Rand : Set} {r} (cp : CommitProve Z Rand (Instance ω τ m′) r)
    (rel : ∀ {i z} → LinearHolds ω τ {m′} i z → CommitProve.Rel cp i z)
    -- Laws of the linearization and prove stages.
    (llaw : ∀ i → Law (Stage.spec linearize i))
    (plaw : ∀ y → Law (Reduction.spec (CommitProve.prove cp) y)) where

    private
      module CP = CommitProve cp
      C₁ = compiler1-cp ip linearize linearize-complete cp rel
      lin-stage = carry {C = CP.Com} {S = CP.State} linearize ▹ CP.prove
      inner = carry {C = CP.Com} {S = CP.State} (cbip ip) ▹ lin-stage

      inner-law : ∀ y → Law (Reduction.spec inner y)
      inner-law = law-▹ (carry (cbip ip)) lin-stage (λ _ → publicCoin sh ss) (law-▹ (carry linearize) CP.prove (λ y → llaw (proj₁ y)) plaw)

    -- The law of the whole protocol.
    law : ∀ x → Law (Reduction.spec C₁ x)
    law = law-▹ (commit-stage CP.commit) inner (λ _ _ → tt) inner-law

    -- Interface assumptions.
    module _ (ext : CommitProve.Com cp → Z)
      (R? : ∀ x w → Dec (R x w))
      (holds? : ∀ x w t → Dec (Holds (SCIP.checks ip x (coins sh t)) w (messages sh t)))
      (ε-ip ε-lin ε-P : ℚ) (0≤ε-ip : 0ℚ ≤ ε-ip) (0≤ε-lin : 0ℚ ≤ ε-lin) (0≤ε-P : 0ℚ ≤ ε-P)
      (ip-sound : ∀ x w → ¬ R x w → ∀ {B} (P : Strategy (rounds sh) B) →
        expect (rounds sh) P (publicCoin sh ss) (λ t _ → indicator (does (holds? x w t))) ≤ ε-ip)
      (lin-sound : ∀ i z → ¬ Satisfies ω τ i z → ∀ {B} (P : Strategy (Stage.spec linearize i) B) →
        expect (Stage.spec linearize i) P (llaw i) (λ t _ → indicator (does (linear? (Stage.verify linearize i t) z))) ≤ ε-lin)
      (prove-sound : ∀ i com → ¬ LinearHolds ω τ i (ext com) → ∀ {B} (P : Strategy (Reduction.spec (CommitProve.prove cp) (i , com)) B) →
        expect (Reduction.spec (CommitProve.prove cp) (i , com)) P (plaw (i , com))
          (λ t _ → indicator (Reduction.verify (CommitProve.prove cp) (i , com) t)) ≤ ε-P) where

      private
        0≤ : 0ℚ ≤ ε-lin ℚ.+ ε-P
        0≤ = QP.≤-trans (QP.≤-reflexive (P.sym (QP.+-identityʳ 0ℚ))) (QP.+-mono-≤ 0≤ε-lin 0≤ε-P)

        false→¬ : ∀ {p} {Q : Set p} (d : Dec Q) → does d ≡ false → ¬ Q
        false→¬ (no ¬q) _ = ¬q

        -- After a commitment whose extracted witness is outside R, the
        -- verifier accepts with probability ≤ ε_ip + (ε_lin + ε_P).
        inner-sound : ∀ x com → ¬ R x (proj₁ (ext com)) → ∀ {B} (P : Strategy (Reduction.spec inner (x , com)) B) →
          expect (Reduction.spec inner (x , com)) P (inner-law (x , com)) (λ v _ → indicator (Reduction.verify inner (x , com) v))
            ≤ ε-ip ℚ.+ (ε-lin ℚ.+ ε-P)
        inner-sound x com ¬r =
          sound-▹ (carry (cbip ip)) lin-stage (λ _ → publicCoin sh ss) (law-▹ (carry linearize) CP.prove (λ y → llaw (proj₁ y)) plaw)
            (λ y → does (satisfies? (proj₁ y) (ext (proj₂ y)))) (λ b → b) ε-ip (ε-lin ℚ.+ ε-P) 0≤ (x , com)
            cbip-step
            (λ y g → sound-▹ (carry linearize) CP.prove (λ y → llaw (proj₁ y)) plaw
               (λ y′ → does (linear? (proj₁ y′) (ext (proj₂ y′)))) (λ b → b) ε-lin ε-P 0≤ε-P y
               (λ P → lin-sound (proj₁ y) (ext (proj₂ y)) (false→¬ (satisfies? (proj₁ y) (ext (proj₂ y))) g) P)
               (λ y′ g′ → prove-sound (proj₁ y′) (proj₂ y′) (false→¬ (linear? (proj₁ y′) (ext (proj₂ y′))) g′)))
          where
          w = proj₁ (ext com)
          t = proj₂ (ext com)
          μ = take (total sh) t
          r′ = drop (total sh) t
          cbip-step : ∀ {B} (P : Strategy (rounds sh) B) →
            expect (rounds sh) P (publicCoin sh ss) (λ t̄ _ → indicator (does (satisfies? (instance′ {sh = sh} (SCIP.checks ip x (coins sh t̄)) (messages sh t̄)) (ext com))))
              ≤ ε-ip
          cbip-step P = P.subst (λ tt′ → expect (rounds sh) P (publicCoin sh ss)
                (λ t̄ _ → indicator (does (satisfies? (instance′ {sh = sh} (SCIP.checks ip x (coins sh t̄)) (messages sh t̄)) (w , tt′)))) ≤ ε-ip)
              (take-drop (total sh) t)
              (cbip-sound ip ss x w (holds? x w) μ r′ (λ t̄ → satisfies? _ (w , μ ++ r′)) (λ P → ip-sound x w ¬r P) P)

      -- Pr[accept ∧ (x, w_ext) ∉ R] ≤ ε_ip + (ε_lin + ε_P), for every prover.
      compiler1-sound : ∀ x {B} (P : Strategy (Reduction.spec C₁ x) B) →
        expect (Reduction.spec C₁ x) P (law x)
          (λ v _ → indicator (Reduction.verify C₁ x v ∧ not (does (R? x (proj₁ (ext (proj₁ v)))))))
          ≤ ε-ip ℚ.+ (ε-lin ℚ.+ ε-P)
      compiler1-sound x (com , P) with R? x (proj₁ (ext com))
      ... | yes _ = QP.≤-trans (QP.≤-reflexive (P.trans
            (Statistical.expect-cong (Reduction.spec inner (x , com)) P (inner-law (x , com)) (λ v _ → P.cong indicator (BP.∧-zeroʳ (Reduction.verify inner (x , com) v))))
            (expect-const (Reduction.spec inner (x , com)) P (inner-law (x , com)) 0ℚ)))
            (QP.≤-trans (QP.≤-reflexive (P.sym (QP.+-identityʳ 0ℚ))) (QP.+-mono-≤ 0≤ε-ip 0≤))
        where import SmallWood.Statistical as Statistical
      ... | no ¬r = P.subst (_≤ ε-ip ℚ.+ (ε-lin ℚ.+ ε-P))
            (Statistical.expect-cong (Reduction.spec inner (x , com)) P (inner-law (x , com)) (λ v _ → P.cong indicator (P.sym (BP.∧-identityʳ (Reduction.verify inner (x , com) v)))))
            (inner-sound x com ¬r P)
        where import SmallWood.Statistical as Statistical
