{-# OPTIONS --safe --without-K #-}
-- Conditional knowledge soundness of Compiler 1 (ePrint 2026/2880, Fig. 6,
-- Theorem 2), for protocols of the shape
--   commit ▹ (carry CBIP ▹ (carry linearize ▹ prove)).
--
-- Interface assumptions (explicit parameters):
--   * `ext`: an extractor mapping the commitment to committed data
--     z = (w, t), trusted where `ok` holds (the DECS extractor of
--     Theorem 1; see `SmallWood.LCSDECSExtraction`);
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
-- and the stage bounds compose along ▹ and ⊕ (`Statistical.sound-▹`,
-- `Statistical.sound-⊕`).
--   * `General.sound`: for any commit stage whose output commitment is
--     extractable (`ok`) except with probability ε_C,
--       Pr[accept ∧ (x, w_ext) ∉ R] ≤ ε_C + (ε_ip + (ε_lin + ε_P)).
--   * `compiler1-sound`: the one-message commitment of
--     `Compiler1.compiler1-cp` (ε_C = 0, always extractable):
--       Pr[accept ∧ (x, w_ext) ∉ R] ≤ ε_ip + (ε_lin + ε_P).
-- The interactive DECS commitment is the instance in
-- `SmallWood.Compiler1DECS`.
open import Level using (0ℓ)
import Level
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.Definitions using (Decidable)
module SmallWood.Compiler1Soundness {ℓ} (K : CommutativeRing 0ℓ ℓ) (_≟_ : Decidable (CommutativeRing._≈_ K))
  {A : Set} (ι : A → CommutativeRing.Carrier K) (ω ρ : ℕ) where

import Data.Nat.Base as N
open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_)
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
open import SmallWood.Statistical using (expect-mono; expect-const; law-▹; sound-▹; sound-⊕)
import SmallWood.Statistical as Statistical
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

  ------------------------------------------------------------------------
  -- Soundness after an arbitrary commit stage.
  --
  -- The commit stage `cr` outputs (x, com). `ext com` is the extracted
  -- witness; it is trusted only when `ok com` holds (the commitment is
  -- extractable). Stage hypotheses for the CBIP, linearization and prove
  -- stages are as in the module header; prove-stage soundness is needed
  -- only for extractable commitments.

  module General {m′ : ℕ} (linearize : Stage (Instance ω τ m) Z (Instance ω τ m′))
    {Com State : Set} (prove : Reduction (Instance ω τ m′ × Com) (Z × State) Bool ⊤)
    (llaw : ∀ i → Law (Stage.spec linearize i))
    (plaw : ∀ y → Law (Reduction.spec prove y)) where

    lin-stage : Reduction (Instance ω τ m × Com) (Z × State) Bool ⊤
    lin-stage = carry {C = Com} {S = State} linearize ▹ prove

    inner : Reduction (X × Com) (Z × State) Bool ⊤
    inner = carry {C = Com} {S = State} (cbip ip) ▹ lin-stage

    inner-law : ∀ y → Law (Reduction.spec inner y)
    inner-law = law-▹ (carry (cbip ip)) lin-stage (λ _ → publicCoin sh ss) (law-▹ (carry linearize) prove (λ y → llaw (proj₁ y)) plaw)

    module _ (ext : Com → Z) (ok : Com → Bool)
      (R? : ∀ x w → Dec (R x w))
      (holds? : ∀ x w t → Dec (Holds (SCIP.checks ip x (coins sh t)) w (messages sh t)))
      (ε-ip ε-lin ε-P : ℚ) (0≤ε-ip : 0ℚ ≤ ε-ip) (0≤ε-lin : 0ℚ ≤ ε-lin) (0≤ε-P : 0ℚ ≤ ε-P)
      (ip-sound : ∀ x w → ¬ R x w → ∀ {B} (P : Strategy (rounds sh) B) →
        expect (rounds sh) P (publicCoin sh ss) (λ t _ → indicator (does (holds? x w t))) ≤ ε-ip)
      (lin-sound : ∀ i z → ¬ Satisfies ω τ i z → ∀ {B} (P : Strategy (Stage.spec linearize i) B) →
        expect (Stage.spec linearize i) P (llaw i) (λ t _ → indicator (does (linear? (Stage.verify linearize i t) z))) ≤ ε-lin)
      (prove-sound : ∀ i com → ok com ≡ true → ¬ LinearHolds ω τ i (ext com) → ∀ {B} (P : Strategy (Reduction.spec prove (i , com)) B) →
        expect (Reduction.spec prove (i , com)) P (plaw (i , com)) (λ t _ → indicator (Reduction.verify prove (i , com) t)) ≤ ε-P) where

      private
        0≤ : 0ℚ ≤ ε-lin ℚ.+ ε-P
        0≤ = QP.≤-trans (QP.≤-reflexive (P.sym (QP.+-identityʳ 0ℚ))) (QP.+-mono-≤ 0≤ε-lin 0≤ε-P)

        0≤₂ : 0ℚ ≤ ε-ip ℚ.+ (ε-lin ℚ.+ ε-P)
        0≤₂ = QP.≤-trans (QP.≤-reflexive (P.sym (QP.+-identityʳ 0ℚ))) (QP.+-mono-≤ 0≤ε-ip 0≤)

        false→¬ : ∀ {p} {Q : Set p} (d : Dec Q) → does d ≡ false → ¬ Q
        false→¬ (no ¬q) _ = ¬q

        ∨-false : ∀ {a b} → (a ∨ b) ≡ false → a ≡ false × b ≡ false
        ∨-false {false} {false} _ = P.refl , P.refl

        not-false : ∀ {b} → not b ≡ false → b ≡ true
        not-false {true} _ = P.refl

        -- At an extractable commitment, the event "f ∨ ¬ok" is f.
        drop-ok : ∀ s {B} (P : Strategy s B) l (f : Transcript s → Bool) c → ok c ≡ true →
          expect s P l (λ t _ → indicator (f t ∨ not (ok c))) ≡ expect s P l (λ t _ → indicator (f t))
        drop-ok s P l f c e rewrite e = Statistical.expect-cong s P l (λ t _ → P.cong indicator (BP.∨-identityʳ (f t)))

      -- After an extractable commitment whose extracted witness is outside
      -- R, the verifier accepts with probability ≤ ε_ip + (ε_lin + ε_P).
      inner-sound : ∀ x com → ok com ≡ true → ¬ R x (proj₁ (ext com)) → ∀ {B} (P : Strategy (Reduction.spec inner (x , com)) B) →
        expect (Reduction.spec inner (x , com)) P (inner-law (x , com)) (λ v _ → indicator (Reduction.verify inner (x , com) v))
          ≤ ε-ip ℚ.+ (ε-lin ℚ.+ ε-P)
      inner-sound x com okc ¬r =
        sound-▹ (carry (cbip ip)) lin-stage (λ _ → publicCoin sh ss) (law-▹ (carry linearize) prove (λ y → llaw (proj₁ y)) plaw)
          (λ y → does (satisfies? (proj₁ y) (ext (proj₂ y))) ∨ not (ok (proj₂ y))) (λ b → b) ε-ip (ε-lin ℚ.+ ε-P) 0≤ (x , com)
          (λ P → QP.≤-trans (QP.≤-reflexive (drop-ok (rounds sh) P (publicCoin sh ss)
                   (λ t̄ → does (satisfies? (instance′ {sh = sh} (SCIP.checks ip x (coins sh t̄)) (messages sh t̄)) (ext com))) com okc)) (cbip-step P))
          (λ y g → sound-▹ (carry linearize) prove (λ y → llaw (proj₁ y)) plaw
             (λ y′ → does (linear? (proj₁ y′) (ext (proj₂ y′))) ∨ not (ok (proj₂ y′))) (λ b → b) ε-lin ε-P 0≤ε-P y
             (λ P → QP.≤-trans (QP.≤-reflexive (drop-ok (Stage.spec linearize (proj₁ y)) P (llaw (proj₁ y))
                      (λ t → does (linear? (Stage.verify linearize (proj₁ y) t) (ext (proj₂ y)))) (proj₂ y) (not-false (proj₂ (∨-false g)))))
                    (lin-sound (proj₁ y) (ext (proj₂ y)) (false→¬ (satisfies? (proj₁ y) (ext (proj₂ y))) (proj₁ (∨-false g))) P))
             (λ y′ g′ → prove-sound (proj₁ y′) (proj₂ y′) (not-false (proj₂ (∨-false g′))) (false→¬ (linear? (proj₁ y′) (ext (proj₂ y′))) (proj₁ (∨-false g′)))))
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

      -- The whole protocol: a commit stage `cr` with output (x, com), whose
      -- commitment is not extractable with probability ≤ ε_C.
      module _ {Rand : Set} (cr : Reduction X (Z × Rand) (X × Com) (Z × State))
        (cr-x : ∀ x t → proj₁ (Reduction.verify cr x t) ≡ x)
        (claw : ∀ x → Law (Reduction.spec cr x)) (ε-C : ℚ)
        (commit-sound : ∀ x {B} (P : Strategy (Reduction.spec cr x) B) →
          expect (Reduction.spec cr x) P (claw x) (λ t _ → indicator (not (ok (proj₂ (Reduction.verify cr x t))))) ≤ ε-C) where

        private
          module CR = Reduction cr
          module IN = Reduction inner
          C₁ = cr ▹ inner
          f : ∀ x → Transcript (CR.spec x) → Spec
          f x t = IN.spec (CR.verify x t)

        law : ∀ x → Law (Reduction.spec C₁ x)
        law = law-▹ cr inner claw inner-law

        -- The commitment of a full transcript.
        com-of : ∀ x → Transcript (Reduction.spec C₁ x) → Com
        com-of x v = proj₂ (CR.verify x (proj₁ (split (CR.spec x) (f x) v)))

        -- Pr[accept ∧ (x, w_ext) ∉ R] ≤ ε_C + (ε_ip + (ε_lin + ε_P)).
        sound : ∀ x {B} (P : Strategy (Reduction.spec C₁ x) B) →
          expect (Reduction.spec C₁ x) P (law x)
            (λ v _ → indicator (Reduction.verify C₁ x v ∧ not (does (R? x (proj₁ (ext (com-of x v)))))))
            ≤ ε-C ℚ.+ (ε-ip ℚ.+ (ε-lin ℚ.+ ε-P))
        sound x = sound-⊕ (CR.spec x) (f x) (claw x) (λ t → inner-law (CR.verify x t)) (λ t → not (ok (proj₂ (CR.verify x t))))
          (λ v → Reduction.verify C₁ x v ∧ not (does (R? x (proj₁ (ext (com-of x v)))))) ε-C _ 0≤₂ (commit-sound x) step
          where
          step : ∀ t → not (ok (proj₂ (CR.verify x t))) ≡ false → ∀ {B} (Q : Strategy (f x t) B) →
            expect (f x t) Q (inner-law (CR.verify x t))
              (λ u _ → indicator (Reduction.verify C₁ x (join (CR.spec x) (f x) t u) ∧ not (does (R? x (proj₁ (ext (com-of x (join (CR.spec x) (f x) t u))))))))
              ≤ ε-ip ℚ.+ (ε-lin ℚ.+ ε-P)
          step t g Q = P.subst (_≤ ε-ip ℚ.+ (ε-lin ℚ.+ ε-P))
            (Statistical.expect-cong (f x t) Q (inner-law (CR.verify x t)) (λ u _ → P.cong indicator (P.sym
              (P.cong (λ p → IN.verify (CR.verify x (proj₁ p)) (proj₂ p) ∧ not (does (R? x (proj₁ (ext (proj₂ (CR.verify x (proj₁ p)))))))) (Statistical.split-join (CR.spec x) (f x) t u)))))
            (by-R (R? x (proj₁ (ext c))))
            where
            c = proj₂ (CR.verify x t)
            by-R : (d : Dec (R x (proj₁ (ext c)))) →
              expect (f x t) Q (inner-law (CR.verify x t)) (λ u _ → indicator (IN.verify (CR.verify x t) u ∧ not (does d))) ≤ ε-ip ℚ.+ (ε-lin ℚ.+ ε-P)
            by-R (yes _) = QP.≤-trans (QP.≤-reflexive (P.trans
              (Statistical.expect-cong (f x t) Q (inner-law (CR.verify x t)) (λ u _ → P.cong indicator (BP.∧-zeroʳ (IN.verify (CR.verify x t) u))))
              (expect-const (f x t) Q (inner-law (CR.verify x t)) 0ℚ))) 0≤₂
            by-R (no ¬r) = P.subst (_≤ ε-ip ℚ.+ (ε-lin ℚ.+ ε-P))
              (Statistical.expect-cong (f x t) Q (inner-law (CR.verify x t)) (λ u _ → P.cong indicator (P.sym (BP.∧-identityʳ (IN.verify (CR.verify x t) u)))))
              (inner-sound (proj₁ (CR.verify x t)) c (not-false g) (P.subst (λ x′ → ¬ R x′ (proj₁ (ext c))) (P.sym (cr-x x t)) ¬r) Q)

  ------------------------------------------------------------------------
  -- Compiler 1 with a one-message commitment (`Compiler1.compiler1-cp`).

  module _ {m′ : ℕ} (linearize : Stage (Instance ω τ m) Z (Instance ω τ m′))
    (linearize-complete : StageComplete (Satisfies ω τ) (LinearHolds ω τ {m′}) linearize)
    {Rand : Set} {r} (cp : CommitProve Z Rand (Instance ω τ m′) r)
    (rel : ∀ {i z} → LinearHolds ω τ {m′} i z → CommitProve.Rel cp i z)
    -- Laws of the linearization and prove stages.
    (llaw : ∀ i → Law (Stage.spec linearize i))
    (plaw : ∀ y → Law (Reduction.spec (CommitProve.prove cp) y)) where

    private
      module CP = CommitProve cp
      module G = General linearize CP.prove llaw plaw
      C₁ = compiler1-cp ip linearize linearize-complete cp rel

    -- The law of the whole protocol.
    law : ∀ x → Law (Reduction.spec C₁ x)
    law = law-▹ (commit-stage CP.commit) G.inner (λ _ _ → tt) G.inner-law

    -- Interface assumptions.
    module _ (ext : CP.Com → Z)
      (R? : ∀ x w → Dec (R x w))
      (holds? : ∀ x w t → Dec (Holds (SCIP.checks ip x (coins sh t)) w (messages sh t)))
      (ε-ip ε-lin ε-P : ℚ) (0≤ε-ip : 0ℚ ≤ ε-ip) (0≤ε-lin : 0ℚ ≤ ε-lin) (0≤ε-P : 0ℚ ≤ ε-P)
      (ip-sound : ∀ x w → ¬ R x w → ∀ {B} (P : Strategy (rounds sh) B) →
        expect (rounds sh) P (publicCoin sh ss) (λ t _ → indicator (does (holds? x w t))) ≤ ε-ip)
      (lin-sound : ∀ i z → ¬ Satisfies ω τ i z → ∀ {B} (P : Strategy (Stage.spec linearize i) B) →
        expect (Stage.spec linearize i) P (llaw i) (λ t _ → indicator (does (linear? (Stage.verify linearize i t) z))) ≤ ε-lin)
      (prove-sound : ∀ i com → ¬ LinearHolds ω τ i (ext com) → ∀ {B} (P : Strategy (Reduction.spec CP.prove (i , com)) B) →
        expect (Reduction.spec CP.prove (i , com)) P (plaw (i , com))
          (λ t _ → indicator (Reduction.verify CP.prove (i , com) t)) ≤ ε-P) where

      -- Pr[accept ∧ (x, w_ext) ∉ R] ≤ ε_ip + (ε_lin + ε_P), for every prover.
      compiler1-sound : ∀ x {B} (P : Strategy (Reduction.spec C₁ x) B) →
        expect (Reduction.spec C₁ x) P (law x)
          (λ v _ → indicator (Reduction.verify C₁ x v ∧ not (does (R? x (proj₁ (ext (proj₁ v)))))))
          ≤ ε-ip ℚ.+ (ε-lin ℚ.+ ε-P)
      compiler1-sound x P = QP.≤-trans
        (G.sound ext (λ _ → true) R? holds? ε-ip ε-lin ε-P 0≤ε-ip 0≤ε-lin 0≤ε-P ip-sound lin-sound (λ i com _ → prove-sound i com)
          (commit-stage CP.commit) (λ _ _ → P.refl) (λ _ _ → tt) 0ℚ (λ _ _ → QP.≤-refl) x P)
        (QP.≤-reflexive (QP.+-identityˡ _))
