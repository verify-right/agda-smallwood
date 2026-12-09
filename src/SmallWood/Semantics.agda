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
open import Probability.Finite using (total-mono; total-swap; total-scaleʳ)
import Data.Nat.Base as N
open import Data.List.Base using (length)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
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

------------------------------------------------------------------------
-- Linearity.

weigh-total : ∀ s {A R} (p : Strategy s A) e (rs : List R) (g : R → Transcript s → A → ℕ) →
  weigh s p e (λ t a → total (λ r → g r t a) rs) ≡ total (λ r → weigh s p e (g r)) rs
weigh-total done a e rs g = P.refl
weigh-total (send M k) (m , p) e rs g = weigh-total (k m) p (e m) rs (λ r t → g r (m , t))
weigh-total (challenge C k) p (cs , e) rs g = P.trans
  (total-cong (λ c → weigh-total (k c) (p c) (e c) rs (λ r t → g r (c , t))) cs)
  (total-swap (λ c r → weigh (k c) (p c) (e c) (λ t → g r (c , t))) cs rs)

weigh-scale : ∀ s {A} (p : Strategy s A) e c (g : Transcript s → A → ℕ) →
  weigh s p e (λ t a → g t a N.* c) ≡ weigh s p e g N.* c
weigh-scale done a e c g = P.refl
weigh-scale (send M k) (m , p) e c g = weigh-scale (k m) p (e m) c (λ t → g (m , t))
weigh-scale (challenge C k) p (cs , e) c g = P.trans
  (total-cong (λ x → weigh-scale (k x) (p x) (e x) c (λ t → g (x , t))) cs)
  (total-scaleʳ c (λ x → weigh (k x) (p x) (e x) (λ t → g (x , t))) cs)

------------------------------------------------------------------------
-- Perfect honest-verifier simulation and its composition.
--
-- A prover with fresh randomness ρ ∈ rs is perfectly simulated by
-- sim : Y → Transcript s, y ∈ ys, when for every weight g on transcripts
--   Σ_ρ Σ_challenges g(t) · |ys| = Σ_y g(sim y) · |rs| · M,
-- with M the number of challenge sequences (the view laws are equal).

Simulates : ∀ s {A R Y : Set} → (R → Strategy s A) → List R → Enum s → (Y → Transcript s) → List Y → ℕ → Set
Simulates s p rs e sim ys M = ∀ (g : Transcript s → ℕ) →
  total (λ ρ → weigh s (p ρ) e (λ t _ → g t)) rs N.* length ys ≡ total (λ y → g (sim y)) ys N.* (length rs N.* M)

-- Composition along `_⊕_`: if the first stage is simulated, and for every
-- public transcript t and every prover state a the second stage (with its
-- own fresh randomness) is simulated from t alone, then the composition
-- is simulated by running the simulators in sequence.
simulate-⊕ : ∀ s f {A B R₁′ R₂′ Y₁′ Y₂′ : Set}
  (p : R₁′ → Strategy s A) (q : (t : Transcript s) → A → R₂′ → Strategy (f t) B)
  (rs₁ : List R₁′) (rs₂ : List R₂′) e e′
  (sim₁ : Y₁′ → Transcript s) (sim₂ : (t : Transcript s) → Y₂′ → Transcript (f t)) (ys₁ : List Y₁′) (ys₂ : List Y₂′) M₁ M₂ →
  Simulates s p rs₁ e sim₁ ys₁ M₁ →
  (∀ t a → Simulates (f t) (q t a) rs₂ (e′ t) (sim₂ t) ys₂ M₂) →
  ∀ (g : Transcript (s ⊕ f) → ℕ) →
  total (λ ρ₁ → total (λ ρ₂ → weigh (s ⊕ f) (compose s f (p ρ₁) (λ t a → q t a ρ₂)) (enum-⊕ s f e e′) (λ v _ → g v)) rs₂) rs₁
    N.* (length ys₁ N.* length ys₂)
  ≡ total (λ y₁ → total (λ y₂ → g (join s f (sim₁ y₁) (sim₂ (sim₁ y₁) y₂))) ys₂) ys₁
    N.* ((length rs₁ N.* length rs₂) N.* (M₁ N.* M₂))
simulate-⊕ s f {A} {B} {R₁′} {R₂′} p q rs₁ rs₂ e e′ sim₁ sim₂ ys₁ ys₂ M₁ M₂ h₁ h₂ g = begin
  total (λ ρ₁ → total (λ ρ₂ → weigh (s ⊕ f) (compose s f (p ρ₁) (λ t a → q t a ρ₂)) (enum-⊕ s f e e′) (λ v _ → g v)) rs₂) rs₁ N.* (Y₁ N.* Y₂)
    ≡⟨ P.cong (N._* (Y₁ N.* Y₂)) (total-cong (λ ρ₁ → P.trans
         (total-cong (λ ρ₂ → weigh-⊕ s f (p ρ₁) (λ t a → q t a ρ₂) e e′ (λ v _ → g v)) rs₂)
         (P.sym (weigh-total s (p ρ₁) e rs₂ (λ ρ₂ t a → second t a ρ₂)))) rs₁) ⟩
  total (λ ρ₁ → weigh s (p ρ₁) e (λ t a → total (second t a) rs₂)) rs₁ N.* (Y₁ N.* Y₂)
    ≡⟨ shuffle (total (λ ρ₁ → weigh s (p ρ₁) e (λ t a → total (second t a) rs₂)) rs₁) Y₁ Y₂ ⟩
  (total (λ ρ₁ → weigh s (p ρ₁) e (λ t a → total (second t a) rs₂)) rs₁ N.* Y₂) N.* Y₁
    ≡⟨ P.cong (N._* Y₁) (P.trans (P.sym (total-scaleʳ Y₂ _ rs₁)) (total-cong (λ ρ₁ → P.sym (weigh-scale s (p ρ₁) e Y₂ _)) rs₁)) ⟩
  total (λ ρ₁ → weigh s (p ρ₁) e (λ t a → total (second t a) rs₂ N.* Y₂)) rs₁ N.* Y₁
    ≡⟨ P.cong (N._* Y₁) (total-cong (λ ρ₁ → weigh-cong s (p ρ₁) e (λ t a → h₂ t a (λ u → g (join s f t u)))) rs₁) ⟩
  total (λ ρ₁ → weigh s (p ρ₁) e (λ t _ → G t N.* (R₂ N.* M₂))) rs₁ N.* Y₁
    ≡⟨ P.cong (N._* Y₁) (P.trans (total-cong (λ ρ₁ → weigh-scale s (p ρ₁) e (R₂ N.* M₂) (λ t _ → G t)) rs₁)
                                  (total-scaleʳ (R₂ N.* M₂) (λ ρ₁ → weigh s (p ρ₁) e (λ t _ → G t)) rs₁)) ⟩
  (total (λ ρ₁ → weigh s (p ρ₁) e (λ t _ → G t)) rs₁ N.* (R₂ N.* M₂)) N.* Y₁
    ≡⟨ swap₂ (total (λ ρ₁ → weigh s (p ρ₁) e (λ t _ → G t)) rs₁) (R₂ N.* M₂) Y₁ ⟩
  (total (λ ρ₁ → weigh s (p ρ₁) e (λ t _ → G t)) rs₁ N.* Y₁) N.* (R₂ N.* M₂)
    ≡⟨ P.cong (N._* (R₂ N.* M₂)) (h₁ G) ⟩
  (total (λ y₁ → G (sim₁ y₁)) ys₁ N.* (R₁ N.* M₁)) N.* (R₂ N.* M₂)
    ≡⟨ regroup (total (λ y₁ → G (sim₁ y₁)) ys₁) R₁ M₁ R₂ M₂ ⟩
  total (λ y₁ → G (sim₁ y₁)) ys₁ N.* ((R₁ N.* R₂) N.* (M₁ N.* M₂)) ∎
  where
  open P.≡-Reasoning
  Y₁ = length ys₁
  Y₂ = length ys₂
  R₁ = length rs₁
  R₂ = length rs₂
  second : (t : Transcript s) → A → R₂′ → ℕ
  second t a ρ₂ = weigh (f t) (q t a ρ₂) (e′ t) (λ u _ → g (join s f t u))
  G : Transcript s → ℕ
  G t = total (λ y₂ → g (join s f t (sim₂ t y₂))) ys₂
  shuffle : ∀ x a b → x N.* (a N.* b) ≡ (x N.* b) N.* a
  shuffle = solve-∀
  swap₂ : ∀ x a b → (x N.* a) N.* b ≡ (x N.* b) N.* a
  swap₂ = solve-∀
  regroup : ∀ x r₁ m₁ r₂ m₂ → (x N.* (r₁ N.* m₁)) N.* (r₂ N.* m₂) ≡ x N.* ((r₁ N.* r₂) N.* (m₁ N.* m₂))
  regroup = solve-∀
