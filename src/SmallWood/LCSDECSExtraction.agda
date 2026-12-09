{-# OPTIONS --safe --without-K #-}
-- Extraction for the LCS commitment over the DECS (`SmallWood.LCSDECS`),
-- as used by Compiler 1 (ePrint 2026/2880, Theorem 2 with Theorem 1 and
-- Remark 7).
--
-- `Extraction σ ε-C` is what the compiler needs from the commit stage
-- (Γ from σ): LCS data `ext t` (rows of degree ≤ dP, mask of degree ≤ dQ)
-- and an event `ok` with Pr[not ok] ≤ ε-C, such that at ok transcripts
-- every LCS opening accepted against the commitment carries the
-- evaluations of `ext t` (`binding`, the hypothesis of
-- `LCSSoundness.Opening.Sound`).
--
-- `from-degree`: for Γ uniform, the DECS degree extraction
-- (`DECSDegree`) and the hash assumption (`DECSDegree.HashTable`) give
-- such an extraction with
--   ε-C = C(N, dP + 2)/|K|^η + ε_H.
-- The extracted mask is `LCSDECS.join M₁ M₂`; accepted openings satisfy
-- M(e) = M₁(e) + e^{s₀}·M₂(e) (`LCSDECS.recombines`).
-- Assumptions: K a finite field; the points 𝔼 pairwise apart; the
-- `HashTable` assumption (ε_H).
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _^_)
open import Data.Vec.Base using (Vec; _++_)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; _∷_)
open import Data.Product.Base using (Σ; _×_)
open import Data.Sum.Base using (_⊎_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary.Negation using (¬_)
open import Probability.Finite using (Finite)
import Polynomial.Newton
import SmallWood.Merkle
import SmallWood.MaskSpace
import Probability.Finite
import Data.Vec.Base
import SmallWood.DECSDegree
module SmallWood.LCSDECSExtraction {ℓ} (K : CommutativeRing 0ℓ ℓ) (FK : Finite (CommutativeRing.setoid K))
  (n s₀ s′ : ℕ) (Ω : Vec (CommutativeRing.Carrier K) (suc s₀)) (Ω′ : Vec (CommutativeRing.Carrier K) s′)
  (units : Polynomial.Newton.Units K (Ω ++ Ω′)) (units-Ω : Polynomial.Newton.Units K Ω)
  (η h : ℕ) (𝔼 : Vec (CommutativeRing.Carrier K) (SmallWood.Merkle.leaves h))
  {Digest Seed : Set} (_≟ᴰ_ : DecidableEquality Digest) (node : Digest → Digest → Digest)
  (leaf : (Vec (CommutativeRing.Carrier K) n × (CommutativeRing.Carrier K × CommutativeRing.Carrier K)) →
          Vec (CommutativeRing.Carrier K) η → Fin (SmallWood.Merkle.leaves h) → Seed → Digest) where

import Level
open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_)
import Data.Bool.Properties as BP
open import Data.Vec.Base using ([]; _∷_; lookup; map; head; tail)
import Data.Vec.Properties as VecP
open import Data.Vec.Relation.Binary.Pointwise.Inductive as PW using (Pointwise)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Rational.Base as ℚ using (ℚ; _≤_)
import Data.Rational.Properties as QP
open import Relation.Nullary.Decidable using (yes; no; does)
open import Relation.Binary.PropositionalEquality as P using ()
open import Probability.Rational using (indicator; ofℕ)
open import Probability.FixedWeight using (choose)
open import SmallWood.Interaction using (Transcript; Strategy)
open import SmallWood.Probability using (Sampler; Law; expect)
open import SmallWood.Statistical using (expect-cong; union-bound)
open import SmallWood.Commitment using (Scheme)
open import SmallWood.Transition using () renaming (inv to inv′)

open CommutativeRing K
private
  module FK = Finite FK
  N = SmallWood.Merkle.leaves h

import SmallWood.LCS K FK._≟_ n s₀ s′ Ω Ω′ units units-Ω as L
import SmallWood.LCSDECS K FK._≟_ n s₀ s′ Ω Ω′ units units-Ω η h 𝔼 _≟ᴰ_ node leaf as LD
open import Polynomial.Dense K using (Poly; eval)

private
  CS = LD.CommitSpec LD.polys LD.answer LD.vals LD.vals-answer
  Challenge = LD.Challenge LD.polys LD.answer LD.vals LD.vals-answer
  Γ-of = LD.challenge-of LD.polys LD.answer LD.vals LD.vals-answer
  com-of = LD.commitment LD.polys LD.answer LD.vals LD.vals-answer

-- The commit law: Γ from σ.
claw : Sampler Challenge → Law CS
claw σ = λ rt → σ , λ Γ R → tt

-- What Compiler 1 needs from the commitment.
record Extraction (σ : Sampler Challenge) (ε-C : ℚ) : Set (Level.suc 0ℓ Level.⊔ ℓ) where
  field
    ext : Transcript CS → L.DecsData
    ok : Transcript CS → Bool
    extractable : ∀ {B} (P : Strategy CS B) → expect CS P (claw σ) (λ t _ → indicator (not (ok t))) ≤ ε-C
    binding : ∀ t → ok t ≡ true → ∀ j a π → Scheme.check (LD.decs-lcs (Γ-of t)) (com-of t) j a π ≡ true →
      (∀ r → lookup (proj₁ a) r ≈ eval (lookup (proj₁ (ext t)) r) (lookup 𝔼 j)) × (proj₂ a ≈ eval (proj₂ (ext t)) (lookup 𝔼 j))

------------------------------------------------------------------------
-- Extraction from the DECS degree test and the hash assumption.

module FromDegree
  (no-zero-divisors : ∀ u w → u * w ≈ 0# → u ≈ 0# ⊎ w ≈ 0#)
  (inverse : ∀ x → ¬ x ≈ 0# → Σ Carrier (λ u → x * u ≈ 1#))
  (apart : ∀ i j → ¬ i ≡ j → Σ Carrier (λ u → (lookup 𝔼 i - lookup 𝔼 j) * u ≈ 1#))
  (c₀ : Vec (Fin (suc (suc n)) → Carrier) η) (cs : List (Vec (Fin (suc (suc n)) → Carrier) η))
  (all : c₀ ∷ cs ≡ Finite.elements (Probability.Finite.vectors (SmallWood.MaskSpace.Masks.finite K FK (suc (suc n))) η))
  (qη : ℕ) (pos : Finite.size FK ^ η ≡ suc qη) where

  module DD = SmallWood.DECSDegree K FK no-zero-divisors inverse L.dP η (suc (suc n)) h 𝔼 apart _≟ᴰ_ node leaf
    LD.polys LD.answer LD.vals LD.vals-answer c₀ cs all qη pos

  -- C(N, dP + 2)/|K|^η.
  ε-deg : ℚ
  ε-deg = ofℕ (choose N (suc (suc L.dP))) ℚ.* inv′ qη

  module _ {ε-H : ℚ} (H : DD.HashTable ε-H) where
    private
      module X = DD.Extraction H
      module H = DD.HashTable H

      -- The extracted (M₁, M₂, P) as LCS data (P, M₁ + X^{s₀}·M₂).
      assemble : Vec (Poly L.dP) (suc (suc n)) → L.DecsData
      assemble w = tail (tail w) , LD.join (head w) (head (tail w))

      unpack : ∀ (w : Vec (Poly L.dP) (suc (suc n))) {m₁ m₂ : Carrier} {v : Vec Carrier n} x →
        Pointwise _≈_ (m₁ ∷ m₂ ∷ v) (map (λ p → eval p x) w) →
        m₁ ≈ eval (head w) x × m₂ ≈ eval (head (tail w)) x × (∀ r → lookup v r ≈ eval (lookup (tail (tail w)) r) x)
      unpack (q₀ ∷ q₁ ∷ qs) x (e₀ PW.∷ e₁ PW.∷ es) = e₀ , e₁ , λ r → trans (PW.lookup es r) (reflexive (VecP.lookup-map r (λ p → eval p x) qs))

      split : ∀ a b → not (a ∨ b) ≡ true → a ≡ false × b ≡ false
      split false false _ = P.refl , P.refl

      does-true : ∀ {p} {A : Set p} (a? : Relation.Nullary.Decidable.Dec A) → does a? ≡ true → A
      does-true (yes a) _ = a

      ∧-split : ∀ a b → a ∧ b ≡ true → a ≡ true × b ≡ true
      ∧-split true true _ = P.refl , P.refl

    extraction : Extraction DD.σ (ε-deg ℚ.+ ε-H)
    extraction = record
      { ext = λ t → assemble (X.ext-polys t)
      ; ok = λ t → not (X.degree-bad t ∨ H.hash-bad t)
      ; extractable = λ P → QP.≤-trans
          (QP.≤-reflexive (expect-cong CS P (claw DD.σ) (λ t _ → P.cong indicator (BP.not-involutive (X.degree-bad t ∨ H.hash-bad t)))))
          (QP.≤-trans (union-bound CS P (claw DD.σ) X.degree-bad H.hash-bad) (QP.+-mono-≤ (X.degree-sound P) (H.hash-sound P)))
      ; binding = bind }
      where
      bind : ∀ t → not (X.degree-bad t ∨ H.hash-bad t) ≡ true → ∀ j a π → Scheme.check (LD.decs-lcs (Γ-of t)) (com-of t) j a π ≡ true →
        (∀ r → lookup (proj₁ a) r ≈ eval (lookup (proj₁ (assemble (X.ext-polys t))) r) (lookup 𝔼 j)) ×
        (proj₂ a ≈ eval (proj₂ (assemble (X.ext-polys t))) (lookup 𝔼 j))
      bind t okt j (v , m) ((m₁ , m₂) , π) chk with ∧-split _ _ chk | split (X.degree-bad t) (H.hash-bad t) okt
      ... | rec , acc | db , hb with unpack (X.ext-polys t) (lookup 𝔼 j) (X.poly-binding t hb db j (v , (m₁ , m₂)) π acc)
      ...   | e₁ , e₂ , ev = ev , (begin
        m                                                  ≈⟨ does-true (m FK.≟ (m₁ + LD.pow e s₀ * m₂)) rec ⟩
        m₁ + LD.pow e s₀ * m₂                              ≈⟨ +-cong e₁ (*-cong refl e₂) ⟩
        eval q₀ e + LD.pow e s₀ * eval q₁ e                ≈⟨ sym (LD.join-eval q₀ q₁ e) ⟩
        eval (LD.join q₀ q₁) e ∎)
        where
        open import Relation.Binary.Reasoning.Setoid setoid
        e = lookup 𝔼 j
        q₀ = head (X.ext-polys t)
        q₁ = head (tail (X.ext-polys t))
