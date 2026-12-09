{-# OPTIONS --safe --without-K #-}
-- Compiler 1 with SmallWood-LCS over the interactive DECS commitment
-- (ePrint 2026/2880, Fig. 6 with Figs. 4 and 8; Theorem 2), and its
-- soundness.
--
-- Protocol (`Compiler.compiler1-decs`):
--   1. DECS commit (`DECS.CommitSpec`): P sends the Merkle root of the
--      LCS data (P, M) laid out from z = (w, t); V samples Γ; P sends
--      R = M_DECS + Γ·(P, M). The commitment is this transcript.
--   2. the SC-IP in the CBIP paradigm;  3. linearization;
--   4. LCS prove with the DECS for the sampled Γ (`prove-decs`).
--
-- `Compiler.Soundness.Theorem.compiler1-decs-sound`: for every x and every
-- prover,
--   Pr[accept ∧ (x, w_ext) ∉ R]
--     ≤ (ε_deg + ε_H) + (ε_ip + (ε_lin + (1/|K| + C(dQ, h)/C(N, h)))),
-- where w_ext is the witness part of the layout inverse of the extracted
-- LCS data. Proof: `Compiler1Soundness.General.sound` with
--   * commit stage: `DECSExtraction.Extractor.extractable`;
--   * prove stage: `LCSSoundness.Sound.lcs-sound`, with binding from
--     `DECSExtraction.Extractor.ok-binding`, and `Compiler1LCS.holds⁻`
--     with `Layout.chunks-flatten` to move between z and the LCS matrix.
-- Assumptions: K a finite field; distinct evaluation points 𝔼; witness
-- values in K (ι = id); the DECS `Extractor` (ε_deg: degree soundness,
-- not derived here; ε_H: hash failures, cryptographic); SC-IP soundness
-- ε_ip and linearization soundness ε_lin (proved for sum-check and §3.2
-- linearization; see `SmallWood.Compiler1Concrete`).
open import Level using (0ℓ)
import Level
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Sum.Base using (_⊎_)
open import Data.Product.Base using (Σ; _×_)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; _++_)
open import Data.List.Base using (List)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Probability.Finite using (Finite)
open import Relation.Nullary.Negation using (¬_)
import Polynomial.Newton
import Polynomial.Roots
import SmallWood.Merkle
import SmallWood.Transition
import SmallWood.MultipointRBR
import Probability.Rational
module SmallWood.Compiler1DECS {ℓ} (K : CommutativeRing 0ℓ ℓ) (FK : Finite (CommutativeRing.setoid K))
  (no-zero-divisors : let open CommutativeRing K in ∀ u w → u * w ≈ 0# → u ≈ 0# ⊎ w ≈ 0#)
  (inverse : let open CommutativeRing K in ∀ x → ¬ x ≈ 0# → Σ Carrier (λ u → x * u ≈ 1#))
  (ω ρ : ℕ)
  -- LCS dimensions and interpolation sets.
  (n s₀ s′ : ℕ) (Ω : Vec (CommutativeRing.Carrier K) (suc s₀)) (Ω′ : Vec (CommutativeRing.Carrier K) s′)
  (units : Polynomial.Newton.Units K (Ω ++ Ω′)) (units-Ω : Polynomial.Newton.Units K Ω)
  -- DECS parameters: η masks, a Merkle tree of height hM over 𝔼.
  (η hM : ℕ) (𝔼 : Vec (CommutativeRing.Carrier K) (SmallWood.Merkle.leaves hM))
  {Digest Seed : Set} (_≟ᴰ_ : DecidableEquality Digest) (node : Digest → Digest → Digest)
  (leaf : (Vec (CommutativeRing.Carrier K) n × CommutativeRing.Carrier K) → Vec (CommutativeRing.Carrier K) η →
          Fin (SmallWood.Merkle.leaves hM) → Seed → Digest) where

import Data.Nat.Base as N
open import Function.Base using (id)
open import Data.Bool.Base using (Bool; true; false; not; _∧_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Vec.Base using (lookup; map; zipWith)
import Data.Vec.Properties as VecP
import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
import Data.List.Base as List
open import Relation.Nullary.Decidable using (Dec; does)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; _≤_)
import Data.Rational.Properties as QP
open import Probability.Rational using (indicator)
import Probability.FixedWeight as FW
open import SmallWood.Interaction
open import SmallWood.Probability using (Sampler; Law; expect)

open CommutativeRing K
open Finite FK using (_≟_)

open import SmallWood.SVCS K {Carrier} id
open import SmallWood.CBIP K {Carrier} id ω ρ
open import SmallWood.CBIPSoundness K {Carrier} id ω ρ using (Samplers; publicCoin)
import SmallWood.Compiler1Soundness K _≟_ {Carrier} id ω ρ as C1
import SmallWood.LCS K _≟_ n s₀ s′ Ω Ω′ units units-Ω as L
import SmallWood.LCSDECS K _≟_ n s₀ s′ Ω Ω′ units units-Ω η hM 𝔼 _≟ᴰ_ node leaf as LD
import SmallWood.DECS K _≟_ L.dQ η (suc n) hM 𝔼 _≟ᴰ_ node {L.DecsData} {L.Evaluations} leaf as DE
import SmallWood.DECSExtraction K _≟_ L.dQ η (suc n) hM 𝔼 _≟ᴰ_ node {Data = L.DecsData} leaf as DX
import SmallWood.LCSSoundness K FK no-zero-divisors inverse n s₀ s′ Ω Ω′ units units-Ω (lookup 𝔼) as LS
open import SmallWood.Compiler1LCS K _≟_ {Carrier} id ω ρ n s₀ s′ Ω Ω′ units units-Ω using (layout; statement; holds⁻)
open import SmallWood.Layout K {Carrier} id using (chunks; flatten; chunks-flatten)
open import Polynomial.Dense K using (Poly; eval)

private
  N = SmallWood.Merkle.leaves hM
  CS = DE.CommitSpec LD.polys LD.answer LD.vals LD.vals-answer
  Challenge = DE.Challenge LD.polys LD.answer LD.vals LD.vals-answer
  RandD = DE.Rand LD.polys LD.answer LD.vals LD.vals-answer
  module PR (Γ : Challenge) = L.Protocol (lookup 𝔼) (LD.decs-lcs Γ) (LD.meaning Γ)
  Γ-of = DE.challenge-of LD.polys LD.answer LD.vals LD.vals-answer
  com-of = DE.commitment LD.polys LD.answer LD.vals LD.vals-answer

module Compiler {X : Set} {R : X → Vec Carrier ω → Set ℓ} {sh : Shape} {m : ℕ} (ip : SCIP X R sh m) (ss : Samplers sh)
  (fits : ω N.+ (total sh N.+ ρ) ≡ n N.* L.s)
  {m′ : ℕ} (linearize : Stage (Instance ω (total sh N.+ ρ) m) (Witness ω (total sh N.+ ρ)) (Instance ω (total sh N.+ ρ) m′)) where

  private
    τ = total sh N.+ ρ
    Z = Witness ω τ

  -- The commitment is the DECS commit transcript (root, Γ, R).
  Com : Set
  Com = Transcript CS

  State : Set
  State = Vec (Poly L.dP) n × Poly L.dQ × (L.DecsData × RandD)

  Rand : Set
  Rand = L.Matrix s′ × Poly L.dQ × RandD

  -- Stage 1: the 3-pass DECS commitment of the LCS data of z.
  commit-decs : Reduction X (Z × Rand) (X × Com) (Z × State)
  commit-decs = record
    { spec = λ _ → CS
    ; prover = λ x zr → let z = proj₁ zr ; Rm = proj₁ (proj₂ zr) ; M′ = proj₁ (proj₂ (proj₂ zr)) ; ρD = proj₂ (proj₂ (proj₂ zr))
                            Ps = zipWith L.row (layout τ fits z) Rm ; M = L.project M′
                        in map-output CS (λ ds → z , Ps , M , ds) (DE.commit-prover LD.polys LD.answer LD.vals LD.vals-answer (Ps , M) ρD)
    ; verify = λ x t → x , t }

  -- Stage 4: LCS prove for the sampled Γ, on the laid-out witness.
  prove-decs : Reduction (Instance ω τ m′ × Com) (Z × State) Bool ⊤
  prove-decs = record
    { spec = λ it → PR.spec (Γ-of (proj₂ it)) (statement τ fits (proj₁ it) , com-of (proj₂ it))
    ; prover = λ it zs → PR.prover (Γ-of (proj₂ it)) (statement τ fits (proj₁ it) , com-of (proj₂ it))
                           (layout τ fits (proj₁ zs) , proj₂ zs)
    ; verify = λ it t → PR.verify (Γ-of (proj₂ it)) (statement τ fits (proj₁ it) , com-of (proj₂ it)) t }

  compiler1-decs : Reduction X (Z × Rand) Bool ⊤
  compiler1-decs = commit-decs ▹ (carry (cbip ip) ▹ (carry linearize ▹ prove-decs))

  ------------------------------------------------------------------------
  -- Soundness.

  -- The layout inverse: the witness whose layout is a given LCS matrix.
  unlayout : L.Matrix L.s → Z
  unlayout W = take ω v , drop ω v
    where v = P.subst (Vec Carrier) (P.sym fits) (flatten W)

  layout-unlayout : ∀ W → layout τ fits (unlayout W) ≡ W
  layout-unlayout W = P.trans (P.cong (λ u → chunks n L.s (P.subst (Vec Carrier) fits u))
      (P.trans (P.cong (_++ drop ω v) (VecP.map-id (take ω v))) (take-drop ω v)))
    (P.trans (P.cong (chunks n L.s) (P.subst-subst-sym fits)) (chunks-flatten n L.s W))
    where v = P.subst (Vec Carrier) (P.sym fits) (flatten W)

  module Soundness (σ : Sampler Challenge) {ε-deg ε-H : ℚ} (Ext : DX.Extractor LD.polys LD.answer LD.vals LD.vals-answer σ ε-deg ε-H)
    (distinct : Polynomial.Roots.Distinct K (List.tabulate (lookup 𝔼))) (h : ℕ)
    (e : List (Fin N)) (es : List (List (Fin N)))
    (E-listing : e List.∷ es ≡ List.map LS.support (SmallWood.Transition.keep (SmallWood.MultipointRBR.size-h K FK no-zero-divisors h) (FW.vectors N)))
    (llaw : ∀ i → Law (Stage.spec linearize i)) where

    private
      module X = DX.Extractor Ext
      module LSΓ (Γ : Challenge) = LS.Opening distinct h (LD.decs-lcs Γ) (LD.meaning Γ) e es E-listing

    -- The extracted witness.
    ext : Com → Z
    ext t = unlayout (LS.witness (X.ext (proj₁ t)))

    plaw : ∀ y → Law (Reduction.spec prove-decs y)
    plaw (i , t) = LSΓ.law (Γ-of t) (statement τ fits i , com-of t)

    -- 1/|K| + C(dQ, h)/C(N, h).
    ε-P : ℚ
    ε-P = LS.ε-batch ℚ.+ (SmallWood.Transition.inv (List.length es) ℚ.* Probability.Rational.ofℕ (FW.choose L.dQ h))

    private
      0≤+ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a ℚ.+ b
      0≤+ p q = QP.≤-trans (QP.≤-reflexive (P.sym (QP.+-identityʳ 0ℚ))) (QP.+-mono-≤ p q)

    0≤ε-P : 0ℚ ≤ ε-P
    0≤ε-P = 0≤+ LS.0≤ε-batch (LSΓ.0≤ε-open (Data.Vec.Base.replicate η (Data.Vec.Base.replicate (suc n) 0#)))
      where import Data.Vec.Base

    -- Prove-stage soundness at extractable commitments.
    prove-sound : ∀ i t → X.ok t ≡ true → ¬ LinearHolds ω τ i (ext t) → ∀ {B} (P : Strategy (Reduction.spec prove-decs (i , t)) B) →
      expect (Reduction.spec prove-decs (i , t)) P (plaw (i , t)) (λ u _ → indicator (Reduction.verify prove-decs (i , t) u)) ≤ ε-P
    prove-sound i t okt ¬lin P = LSΓ.Sound.lcs-sound (Γ-of t) (com-of t) d binding (statement τ fits i) ¬rel P
      where
      d = X.ext (proj₁ t)
      W = LS.witness d
      ¬rel : ¬ L.Rel (statement τ fits i) W
      ¬rel r = ¬lin (holds⁻ τ fits {i = i} (P.subst (L.Rel (statement τ fits i)) (P.sym (layout-unlayout W)) r))
      uncons-pw : ∀ {k} {u y : Carrier} {v ws : Vec Carrier k} → PW.Pointwise _≈_ (u Data.Vec.Base.∷ v) (y Data.Vec.Base.∷ ws) →
        (∀ r → lookup v r ≈ lookup ws r) × u ≈ y
      uncons-pw (hd PW.∷ tl) = PW.lookup tl , hd
        where import Data.Vec.Base
      binding = λ j a π chk → let pw = uncons-pw (X.ok-binding t okt j a π chk) in
        (λ r → trans (proj₁ pw r) (reflexive (VecP.lookup-map r (λ p → eval p (lookup 𝔼 j)) (proj₁ d)))) , proj₂ pw

    module Theorem (R? : ∀ x w → Dec (R x w))
      (holds? : ∀ x w t → Dec (Holds (SCIP.checks ip x (coins sh t)) w (messages sh t)))
      (ε-ip ε-lin : ℚ) (0≤ε-ip : 0ℚ ≤ ε-ip) (0≤ε-lin : 0ℚ ≤ ε-lin)
      (ip-sound : ∀ x w → ¬ R x w → ∀ {B} (P : Strategy (rounds sh) B) →
        expect (rounds sh) P (publicCoin sh ss) (λ t _ → indicator (does (holds? x w t))) ≤ ε-ip)
      (lin-sound : ∀ i z → ¬ Satisfies ω τ i z → ∀ {B} (P : Strategy (Stage.spec linearize i) B) →
        expect (Stage.spec linearize i) P (llaw i) (λ t _ → indicator (does (C1.linear? ip ss (Stage.verify linearize i t) z))) ≤ ε-lin) where

      private
        module G = C1.General ip ss linearize prove-decs llaw plaw

      -- The law of the protocol: Γ from σ, then the stage laws.
      law : ∀ x → Law (Reduction.spec compiler1-decs x)
      law = G.law ext X.ok R? holds? ε-ip ε-lin ε-P 0≤ε-ip 0≤ε-lin 0≤ε-P ip-sound lin-sound prove-sound
        commit-decs (λ _ _ → P.refl) (λ _ → DX.claw LD.polys LD.answer LD.vals LD.vals-answer σ) (ε-deg ℚ.+ ε-H) (λ x P → X.extractable P)

      -- Pr[accept ∧ (x, w_ext) ∉ R] ≤ (ε_deg + ε_H) + (ε_ip + (ε_lin + ε_P)).
      compiler1-decs-sound : ∀ x {B} (P : Strategy (Reduction.spec compiler1-decs x) B) →
        expect (Reduction.spec compiler1-decs x) P (law x)
          (λ v _ → indicator (Reduction.verify compiler1-decs x v ∧ not (does (R? x (proj₁ (ext (proj₁ (split CS (λ t → Reduction.spec (G.inner) (x , t)) v))))))))
          ≤ (ε-deg ℚ.+ ε-H) ℚ.+ (ε-ip ℚ.+ (ε-lin ℚ.+ ε-P))
      compiler1-decs-sound = G.sound ext X.ok R? holds? ε-ip ε-lin ε-P 0≤ε-ip 0≤ε-lin 0≤ε-P ip-sound lin-sound prove-sound
        commit-decs (λ _ _ → P.refl) (λ _ → DX.claw LD.polys LD.answer LD.vals LD.vals-answer σ) (ε-deg ℚ.+ ε-H) (λ x P → X.extractable P)
