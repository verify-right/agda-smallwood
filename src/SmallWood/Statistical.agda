{-# OPTIONS --safe --without-K #-}
-- Statistical honest-verifier simulation and its sequential composition.
--
-- Views are tested by [0, 1]-valued functions g on transcripts. A prover
-- with randomness ρ ~ σ (a `Sampler`) is ε-simulated by sim, y ~ τ, when
-- for every such g
--   |E_ρ E_challenges g(t) − E_y g(sim y)| ≤ ε          (`Simulates`).
-- `simulate-⊕`: if the first stage is ε₁-simulated and, for every public
-- transcript t and every prover state a, the second stage (with fresh
-- randomness) is ε₂-simulated by a simulator that sees only t, then the
-- composition is (ε₁ + ε₂)-simulated by running the simulators in
-- sequence. The second stage's error is controlled conditionally on the
-- shared state: the hypothesis quantifies over every state a reachable by
-- the first stage, and the simulator may depend on the public t only.
-- The proof is the hybrid argument: the bind law `expect-⊕`, exchange of
-- the stage-2 randomness with the stage-1 challenges (`expect-E`), and
-- averaging of a pointwise ε₂-bound under normalized laws (`expect-shift`).
-- Reference: Goldreich, Foundations of Cryptography I, §4.3 (hybrid
-- argument for sequential composition of zero knowledge).
module SmallWood.Statistical where

open import Data.Nat.Base as N using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _≤_)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Probability.Rational using (Distribution; weights; nonneg; normalized; E; E-cong; E-+; E-scale; E-mono; E-nonneg; E-upper; sum)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid QP.+-*-commutativeRing) using (∑-comm; sum-cong-≋)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring QP.+-*-commutativeRing) using (*-distribˡ-sum)
open import SmallWood.Interaction
open import SmallWood.Probability using (Sampler; Law; expect; law-⊕; expect-⊕)

-- x and y differ by at most ε.
Close : ℚ → ℚ → ℚ → Set
Close ε x y = (x ≤ y ℚ.+ ε) × (y ≤ x ℚ.+ ε)

Close-trans : ∀ {a b x y z} → Close a x y → Close b y z → Close (a ℚ.+ b) x z
Close-trans {a} {b} {x} {y} {z} (xy , yx) (yz , zy) =
  QP.≤-trans xy (QP.≤-trans (QP.+-monoˡ-≤ a yz) (QP.≤-reflexive (re z b a))) ,
  QP.≤-trans zy (QP.≤-trans (QP.+-monoˡ-≤ b yx) (QP.≤-reflexive (QP.+-assoc x a b)))
  where
  re : ∀ z b a → z ℚ.+ b ℚ.+ a ≡ z ℚ.+ (a ℚ.+ b)
  re = solve-∀

Bounded : ∀ {X : Set} → (X → ℚ) → Set
Bounded g = ∀ x → (0ℚ ≤ g x) × (g x ≤ 1ℚ)

------------------------------------------------------------------------
-- Expectations under one distribution.

-- E_{c ~ σ} f(c).
average : ∀ {C : Set} → Sampler C → (C → ℚ) → ℚ
average (n , d , pick) f = E (weights d) (λ i → f (pick i))

private

  -- E[f + ε] = E[f] + ε.
  E-shift : ∀ {n} (d : Distribution n) f ε → E (weights d) (λ i → f i ℚ.+ ε) ≡ E (weights d) f ℚ.+ ε
  E-shift d f ε = P.trans (E-+ (weights d) f (λ _ → ε)) (P.cong (E (weights d) f ℚ.+_)
    (P.trans (E-cong {w = weights d} (λ _ → P.refl) (λ _ → P.sym (QP.*-identityʳ ε)))
      (P.trans (E-scale (weights d) ε (λ _ → 1ℚ)) (P.trans (P.cong (ε ℚ.*_) (normalized d)) (QP.*-identityʳ ε)))))

  E-≤-shift : ∀ {n} (d : Distribution n) {f h} ε → (∀ i → f i ≤ h i ℚ.+ ε) → E (weights d) f ≤ E (weights d) h ℚ.+ ε
  E-≤-shift d {h = h} ε le = QP.≤-trans (E-mono (nonneg d) le) (QP.≤-reflexive (E-shift d h ε))

  E-close : ∀ {n} (d : Distribution n) {f h} ε → (∀ i → Close ε (f i) (h i)) → Close ε (E (weights d) f) (E (weights d) h)
  E-close d ε c = E-≤-shift d ε (λ i → proj₁ (c i)) , E-≤-shift d ε (λ i → proj₂ (c i))

  E-bounded : ∀ {n} (d : Distribution n) {f} → (∀ i → (0ℚ ≤ f i) × (f i ≤ 1ℚ)) → (0ℚ ≤ E (weights d) f) × (E (weights d) f ≤ 1ℚ)
  E-bounded d b = E-nonneg (nonneg d) (λ i → proj₁ (b i)) , E-upper 1ℚ (nonneg d) (normalized d) (λ i → proj₂ (b i))

  -- Σᵢ vᵢ Σⱼ wⱼ Xᵢⱼ = Σⱼ wⱼ Σᵢ vᵢ Xᵢⱼ.
  E-swap : ∀ {n m} (v : Fin n → ℚ) (w : Fin m → ℚ) (X : Fin n → Fin m → ℚ) →
    E v (λ i → E w (X i)) ≡ E w (λ j → E v (λ i → X i j))
  E-swap {n} {m} v w X = P.trans (sum-cong-≋ {n} (λ i → *-distribˡ-sum {m} (v i) _))
    (P.trans (sum-cong-≋ {n} (λ i → sum-cong-≋ {m} (λ j → re (v i) (w j) (X i j))))
    (P.trans (∑-comm {n} {m} _) (sum-cong-≋ {m} (λ j → P.sym (*-distribˡ-sum {n} (w j) _)))))
    where
    re : ∀ a b x → a ℚ.* (b ℚ.* x) ≡ b ℚ.* (a ℚ.* x)
    re = solve-∀

------------------------------------------------------------------------
-- Expectations over interactions.

expect-E : ∀ s {A} (p : Strategy s A) l {m} (w : Fin m → ℚ) (h : Fin m → Transcript s → A → ℚ) →
  expect s p l (λ t a → E w (λ j → h j t a)) ≡ E w (λ j → expect s p l (h j))
expect-E done a l w h = P.refl
expect-E (send M k) (m , p) l w h = expect-E (k m) p (l m) w (λ j t → h j (m , t))
expect-E (challenge C k) p ((n , d , pick) , l) {m} w h = P.trans
  (E-cong {w = weights d} (λ _ → P.refl) (λ i → expect-E (k (pick i)) (p (pick i)) (l (pick i)) w (λ j t → h j (pick i , t))))
  (E-swap (weights d) w (λ i j → expect (k (pick i)) (p (pick i)) (l (pick i)) (λ t → h j (pick i , t))))

expect-shift : ∀ s {A} (p : Strategy s A) l {f h : Transcript s → A → ℚ} ε → (∀ t a → Close ε (f t a) (h t a)) →
  Close ε (expect s p l f) (expect s p l h)
expect-shift done a l ε c = c tt a
expect-shift (send M k) (m , p) l ε c = expect-shift (k m) p (l m) ε (λ t → c (m , t))
expect-shift (challenge C k) p ((n , d , pick) , l) ε c =
  E-close d ε (λ i → expect-shift (k (pick i)) (p (pick i)) (l (pick i)) ε (λ t → c (pick i , t)))

expect-bounded : ∀ s {A} (p : Strategy s A) l {f : Transcript s → A → ℚ} → (∀ t a → (0ℚ ≤ f t a) × (f t a ≤ 1ℚ)) →
  (0ℚ ≤ expect s p l f) × (expect s p l f ≤ 1ℚ)
expect-bounded done a l b = b tt a
expect-bounded (send M k) (m , p) l b = expect-bounded (k m) p (l m) (λ t → b (m , t))
expect-bounded (challenge C k) p ((n , d , pick) , l) b =
  E-bounded d (λ i → expect-bounded (k (pick i)) (p (pick i)) (l (pick i)) (λ t → b (pick i , t)))

------------------------------------------------------------------------
-- Simulation.

Real : ∀ s {A R : Set} → (R → Strategy s A) → Sampler R → Law s → (Transcript s → ℚ) → ℚ
Real s p (n , d , pick) l g = E (weights d) (λ i → expect s (p (pick i)) l (λ t _ → g t))

Sim : ∀ {T Y : Set} → (Y → T) → Sampler Y → (T → ℚ) → ℚ
Sim sim (n , d , pick) g = E (weights d) (λ i → g (sim (pick i)))

Simulates : ∀ s {A R Y : Set} → (R → Strategy s A) → Sampler R → Law s → (Y → Transcript s) → Sampler Y → ℚ → Set
Simulates s p σ l sim τ ε = ∀ g → Bounded g → Close ε (Real s p σ l g) (Sim sim τ g)

simulate-⊕ : ∀ s f {A B R₁ R₂ Y₁ Y₂ : Set}
  (p : R₁ → Strategy s A) (q : (t : Transcript s) → A → R₂ → Strategy (f t) B)
  (σ₁ : Sampler R₁) (σ₂ : Sampler R₂) l l′
  (sim₁ : Y₁ → Transcript s) (sim₂ : (t : Transcript s) → Y₂ → Transcript (f t)) (τ₁ : Sampler Y₁) (τ₂ : Sampler Y₂) ε₁ ε₂ →
  Simulates s p σ₁ l sim₁ τ₁ ε₁ →
  (∀ t a → Simulates (f t) (q t a) σ₂ (l′ t) (sim₂ t) τ₂ ε₂) →
  ∀ (g : Transcript (s ⊕ f) → ℚ) → Bounded g →
  Close (ε₂ ℚ.+ ε₁)
    (average σ₁ (λ ρ₁ → average σ₂ (λ ρ₂ →
       expect (s ⊕ f) (compose s f (p ρ₁) (λ t a → q t a ρ₂)) (law-⊕ s f l l′) (λ v _ → g v))))
    (Sim sim₁ τ₁ (λ t → Sim (sim₂ t) τ₂ (λ u → g (join s f t u))))
simulate-⊕ s f p q (n₁ , d₁ , π₁) (n₂ , d₂ , π₂) l l′ sim₁ sim₂ τ₁ (m₂ , e₂ , κ₂) ε₁ ε₂ h₁ h₂ g gb =
  P.subst (λ x → Close (ε₂ ℚ.+ ε₁) x _) (P.sym step₁) (Close-trans step₂ step₃)
  where
  H : Transcript s → _ → ℚ
  H t a = E (weights d₂) (λ j → expect (f t) (q t a (π₂ j)) (l′ t) (λ u _ → g (join s f t u)))
  S : Transcript s → ℚ
  S t = Sim (sim₂ t) (m₂ , e₂ , κ₂) (λ u → g (join s f t u))
  step₁ : average (n₁ , d₁ , π₁) (λ ρ₁ → average (n₂ , d₂ , π₂) (λ ρ₂ →
            expect (s ⊕ f) (compose s f (p ρ₁) (λ t a → q t a ρ₂)) (law-⊕ s f l l′) (λ v _ → g v)))
        ≡ E (weights d₁) (λ i → expect s (p (π₁ i)) l H)
  step₁ = E-cong {w = weights d₁} (λ _ → P.refl) (λ i → P.trans
    (E-cong {w = weights d₂} (λ _ → P.refl) (λ j → expect-⊕ s f (p (π₁ i)) (λ t a → q t a (π₂ j)) l l′ (λ v _ → g v)))
    (P.sym (expect-E s (p (π₁ i)) l (weights d₂) (λ j t a → expect (f t) (q t a (π₂ j)) (l′ t) (λ u _ → g (join s f t u))))))
  step₂ : Close ε₂ (E (weights d₁) (λ i → expect s (p (π₁ i)) l H)) (E (weights d₁) (λ i → expect s (p (π₁ i)) l (λ t _ → S t)))
  step₂ = E-close d₁ ε₂ (λ i → expect-shift s (p (π₁ i)) l ε₂ (λ t a → h₂ t a (λ u → g (join s f t u)) (λ u → gb (join s f t u))))
  step₃ : Close ε₁ (Real s p (n₁ , d₁ , π₁) l S) (Sim sim₁ τ₁ S)
  step₃ = h₁ S (λ t → E-bounded e₂ (λ i → gb (join s f t (sim₂ t (κ₂ i)))))
