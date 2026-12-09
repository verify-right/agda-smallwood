{-# OPTIONS --safe --without-K #-}
-- Counting semantics of interactions.
--
-- An honest verifier samples each challenge uniformly from a finite list
-- (`Enum`; the list may depend on the earlier transcript). For a strategy
-- p and a weight g on (transcript, output), `weigh s p e g` is the sum of
-- g over all challenge sequences; dividing by the number of sequences
-- (`mass`, the weight of g = 1) gives the expectation of g. Natural-number
-- weights keep the semantics division-free, as in `Probability.Simulation`.
--
--   * `weigh-⊕`: running `compose s f p q` weighs as the first part
--     followed by the second (the Kleisli/bind law of the semantics).
--   * `weigh-mono`, `weigh-cong`: monotonicity and congruence in g.
--   * `accept-all`: a complete reduction accepts on every challenge
--     sequence, i.e. Pr[accept] = 1 for every challenge distribution.
-- Probabilistic statements about composed protocols (simulation,
-- round-by-round soundness) reduce to the parts through `weigh-⊕`.
module SmallWood.Semantics where

open import Level using (Level)
open import Data.Nat.Base using (ℕ; _≤_)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false)
open import Data.Unit.Base using (⊤; tt)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Probability.FixedWeight using (total; total-cong)
open import Probability.Finite using (total-mono)
open import SmallWood.Interaction

-- The challenge lists of an honest verifier.
Enum : Spec → Set
Enum done = ⊤
Enum (send M k) = (m : M) → Enum (k m)
Enum (challenge C k) = List C × ((c : C) → Enum (k c))

enum-⊕ : ∀ s f → Enum s → ((t : Transcript s) → Enum (f t)) → Enum (s ⊕ f)
enum-⊕ done f e e′ = e′ tt
enum-⊕ (send M k) f e e′ = λ m → enum-⊕ (k m) (λ t → f (m , t)) (e m) (λ t → e′ (m , t))
enum-⊕ (challenge C k) f (cs , e) e′ = cs , λ c → enum-⊕ (k c) (λ t → f (c , t)) (e c) (λ t → e′ (c , t))

weigh : ∀ s {A} → Strategy s A → Enum s → (Transcript s → A → ℕ) → ℕ
weigh done a _ g = g tt a
weigh (send M k) (m , p) e g = weigh (k m) p (e m) (λ t → g (m , t))
weigh (challenge C k) p (cs , e) g = total (λ c → weigh (k c) (p c) (e c) (λ t → g (c , t))) cs

-- The number of challenge sequences met by p.
mass : ∀ s {A} → Strategy s A → Enum s → ℕ
mass s p e = weigh s p e (λ _ _ → 1)

weigh-cong : ∀ s {A} (p : Strategy s A) e {g h : Transcript s → A → ℕ} → (∀ t a → g t a ≡ h t a) → weigh s p e g ≡ weigh s p e h
weigh-cong done a e eq = eq tt a
weigh-cong (send M k) (m , p) e eq = weigh-cong (k m) p (e m) (λ t → eq (m , t))
weigh-cong (challenge C k) p (cs , e) eq = total-cong (λ c → weigh-cong (k c) (p c) (e c) (λ t → eq (c , t))) cs

weigh-mono : ∀ s {A} (p : Strategy s A) e {g h : Transcript s → A → ℕ} → (∀ t a → g t a ≤ h t a) → weigh s p e g ≤ weigh s p e h
weigh-mono done a e le = le tt a
weigh-mono (send M k) (m , p) e le = weigh-mono (k m) p (e m) (λ t → le (m , t))
weigh-mono (challenge C k) p (cs , e) le = total-mono (λ c → weigh-mono (k c) (p c) (e c) (λ t → le (c , t))) cs

-- Only runs of p carry weight.
weigh-Run : ∀ s {A} (p : Strategy s A) e {g h : Transcript s → A → ℕ} → (∀ t a → Run s p t a → g t a ≡ h t a) → weigh s p e g ≡ weigh s p e h
weigh-Run done a e eq = eq tt a P.refl
weigh-Run (send M k) (m , p) e eq = weigh-Run (k m) p (e m) (λ t a r → eq (m , t) a (P.refl , r))
weigh-Run (challenge C k) p (cs , e) eq = total-cong (λ c → weigh-Run (k c) (p c) (e c) (λ t a r → eq (c , t) a r)) cs

-- The bind law.
weigh-⊕ : ∀ s f {A B} (p : Strategy s A) (q : (t : Transcript s) → A → Strategy (f t) B) e e′ (g : Transcript (s ⊕ f) → B → ℕ) →
  weigh (s ⊕ f) (compose s f p q) (enum-⊕ s f e e′) g ≡
  weigh s p e (λ t a → weigh (f t) (q t a) (e′ t) (λ u b → g (join s f t u) b))
weigh-⊕ done f a q e e′ g = P.refl
weigh-⊕ (send M k) f (m , p) q e e′ g = weigh-⊕ (k m) (λ t → f (m , t)) p (λ t → q (m , t)) (e m) (λ t → e′ (m , t)) (λ t → g (m , t))
weigh-⊕ (challenge C k) f p q (cs , e) e′ g =
  total-cong (λ c → weigh-⊕ (k c) (λ t → f (c , t)) (p c) (λ t → q (c , t)) (e c) (λ t → e′ (c , t)) (λ t → g (c , t))) cs

------------------------------------------------------------------------
-- Completeness as probability one.

[_] : Bool → ℕ
[ true ] = 1
[ false ] = 0

-- If every run of the honest prover is accepted, the accepting sequences
-- are all sequences.
accept-all : ∀ {a} {X₁ W₁ W₂ : Set} {R₁ : X₁ → W₁ → Set a}
  (r : Reduction X₁ W₁ Bool W₂) → Complete R₁ (λ v _ → v ≡ true) r →
  ∀ x w → R₁ x w → ∀ e →
  weigh (Reduction.spec r x) (Reduction.prover r x w) e (λ t _ → [ Reduction.verify r x t ]) ≡ mass (Reduction.spec r x) (Reduction.prover r x w) e
accept-all r c x w rel e = weigh-Run (Reduction.spec r x) (Reduction.prover r x w) e
  (λ t a run → P.cong [_] (c x w rel t a run))
