{-# OPTIONS --safe --without-K #-}
-- Masking prover messages in the CBIP paradigm (ePrint 2026/2880, §3.1,
-- Fig. 5; Appendix D.2, Lemma 3).
--
-- A transcript is a list of rounds (prover message m ∈ G, verifier
-- challenge c). Masks tₖ ∈ G are indexed by round number; masking sends
-- round k to (m·tₖ, c) and unmasking to (m·tₖ⁻¹, c).
--   * `unmask-mask`, `mask-unmask`: the two maps are inverse, up to the
--     group's equality on messages;
--   * `mask-++`: masking commutes with concatenation, so it maps prefixes
--     to prefixes;
--   * `challenges-mask`: verifier challenges are unchanged;
--   * `checks-iff`: a verifier predicate that respects message equality
--     holds on π exactly when it holds on unmask(mask(π)), i.e. checks on
--     masked transcripts with masks removed are the original checks.
-- Transport of round-by-round soundness along this bijection (Lemma 3)
-- also needs the challenge distributions and state function; it is not
-- formalized here.
open import Algebra.Bundles using (Group)
module SmallWood.Transcript {g ℓ} (G : Group g ℓ) (C : Set g) where

open import Data.Nat.Base using (ℕ; suc; _+_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; _++_; length; map)
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; cong; cong₂)
open import Level using (_⊔_)
import Algebra.Properties.Group as GroupProperties

private
  module G = Group G
  module GP = GroupProperties G

Round : Set g
Round = G.Carrier × C

Transcript : Set g
Transcript = List Round

-- Equal challenges and equivalent messages, round by round.
SameRound : Round → Round → Set (g ⊔ ℓ)
SameRound (m , c) (m′ , c′) = (m G.≈ m′) × (c ≡ c′)

_≋_ : Transcript → Transcript → Set (g ⊔ ℓ)
_≋_ = Pointwise SameRound

mask : (ℕ → G.Carrier) → ℕ → Transcript → Transcript
mask t k [] = []
mask t k ((m , c) ∷ π) = (m G.∙ t k , c) ∷ mask t (suc k) π

unmask : (ℕ → G.Carrier) → ℕ → Transcript → Transcript
unmask t k [] = []
unmask t k ((m , c) ∷ π) = (m G.∙ t k G.⁻¹ , c) ∷ unmask t (suc k) π

unmask-mask : ∀ t k π → unmask t k (mask t k π) ≋ π
unmask-mask t k [] = []
unmask-mask t k ((m , c) ∷ π) =
  (G.trans (G.assoc m (t k) (t k G.⁻¹)) (G.trans (G.∙-cong G.refl (G.inverseʳ (t k))) (G.identityʳ m)) , refl)
  ∷ unmask-mask t (suc k) π

mask-unmask : ∀ t k π → mask t k (unmask t k π) ≋ π
mask-unmask t k [] = []
mask-unmask t k ((m , c) ∷ π) =
  (G.trans (G.assoc m (t k G.⁻¹) (t k)) (G.trans (G.∙-cong G.refl (G.inverseˡ (t k))) (G.identityʳ m)) , refl)
  ∷ mask-unmask t (suc k) π

-- Masking a concatenation masks each part at its own round numbers.
mask-++ : ∀ t k π ρ → mask t k (π ++ ρ) ≡ mask t k π ++ mask t (k + length π) ρ
mask-++ t k [] ρ = cong (λ i → mask t i ρ) (P.sym (NP.+-identityʳ k))
mask-++ t k ((m , c) ∷ π) ρ = cong ((m G.∙ t k , c) ∷_)
  (P.trans (mask-++ t (suc k) π ρ) (cong (λ i → mask t (suc k) π ++ mask t i ρ) (P.sym (NP.+-suc k (length π)))))

challenges-mask : ∀ t k π → map proj₂ (mask t k π) ≡ map proj₂ π
challenges-mask t k [] = refl
challenges-mask t k ((m , c) ∷ π) = cong (c ∷_) (challenges-mask t (suc k) π)

-- Checks that respect ≋ are unchanged by masking followed by unmasking.
checks-iff : ∀ {p} (Checks : Transcript → Set p) → (∀ {π π′} → π ≋ π′ → Checks π → Checks π′) →
  ∀ t k π → (Checks (unmask t k (mask t k π)) → Checks π) × (Checks π → Checks (unmask t k (mask t k π)))
checks-iff Checks resp t k π = resp (unmask-mask t k π) , resp (symmetric (unmask-mask t k π))
  where
  symmetric : ∀ {π π′} → π ≋ π′ → π′ ≋ π
  symmetric [] = []
  symmetric ((e , c) ∷ es) = (G.sym e , P.sym c) ∷ symmetric es
