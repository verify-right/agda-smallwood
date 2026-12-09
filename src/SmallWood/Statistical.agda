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
-- sequence. `simulate-by-⊕` allows the second error δ(t) to depend on the
-- public first-stage transcript; the total error is
-- ε₁ + E_real[δ(t)], the expectation over the real first stage. The second stage's error is controlled conditionally on the
-- shared state: the hypothesis quantifies over every state a reachable by
-- the first stage, and the simulator may depend on the public t only.
-- The proof is the hybrid argument: the bind law `expect-⊕`, exchange of
-- the stage-2 randomness with the stage-1 challenges (`expect-E`), and
-- averaging of pointwise bounds under normalized laws (`expect-close-by`).
-- Reference: Goldreich, Foundations of Cryptography I, §4.3 (hybrid
-- argument for sequential composition of zero knowledge).
module SmallWood.Statistical where

open import Data.Nat.Base as N using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Unit.Base using (⊤; tt)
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
open import Data.Bool.Base using (Bool; true; false)
import Data.Bool.Base
import Probability.Rational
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

-- E[f + ε] = E[f] + ε.
E-shift : ∀ {n} (d : Distribution n) f ε → E (weights d) (λ i → f i ℚ.+ ε) ≡ E (weights d) f ℚ.+ ε
E-shift d f ε = P.trans (E-+ (weights d) f (λ _ → ε)) (P.cong (E (weights d) f ℚ.+_)
  (P.trans (E-cong {w = weights d} (λ _ → P.refl) (λ _ → P.sym (QP.*-identityʳ ε)))
    (P.trans (E-scale (weights d) ε (λ _ → 1ℚ)) (P.trans (P.cong (ε ℚ.*_) (normalized d)) (QP.*-identityʳ ε)))))

private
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

expect-mono : ∀ s {A} (p : Strategy s A) l {f h : Transcript s → A → ℚ} → (∀ t a → f t a ≤ h t a) → expect s p l f ≤ expect s p l h
expect-mono done a l le = le tt a
expect-mono (send M k) (m , p) l le = expect-mono (k m) p (l m) (λ t → le (m , t))
expect-mono (challenge C k) p ((n , d , pick) , l) le = E-mono (nonneg d) (λ i → expect-mono (k (pick i)) (p (pick i)) (l (pick i)) (λ t → le (pick i , t)))

-- Linearity: E[f + h] = E[f] + E[h].
expect-+ : ∀ s {A} (p : Strategy s A) l (f h : Transcript s → A → ℚ) →
  expect s p l (λ t a → f t a ℚ.+ h t a) ≡ expect s p l f ℚ.+ expect s p l h
expect-+ done a l f h = P.refl
expect-+ (send M k) (m , p) l f h = expect-+ (k m) p (l m) (λ t → f (m , t)) (λ t → h (m , t))
expect-+ (challenge C k) p ((n , d , pick) , l) f h = P.trans
  (E-cong {w = weights d} (λ _ → P.refl) (λ i → expect-+ (k (pick i)) (p (pick i)) (l (pick i)) (λ t → f (pick i , t)) (λ t → h (pick i , t))))
  (E-+ (weights d) _ _)

-- E[c] = c.
E-const : ∀ {n} (d : Distribution n) c → E (weights d) (λ _ → c) ≡ c
E-const d c = P.trans (E-cong {w = weights d} (λ _ → P.refl) (λ _ → P.sym (QP.*-identityʳ c)))
  (P.trans (E-scale (weights d) c (λ _ → 1ℚ)) (P.trans (P.cong (c ℚ.*_) (normalized d)) (QP.*-identityʳ c)))

-- A constant has expectation itself (normalization).
expect-const : ∀ s {A} (p : Strategy s A) l c → expect s p l (λ _ _ → c) ≡ c
expect-const done a l c = P.refl
expect-const (send M k) (m , p) l c = expect-const (k m) p (l m) c
expect-const (challenge C k) p ((n , d , pick) , l) c = P.trans
  (E-cong {w = weights d} (λ _ → P.refl) (λ i → expect-const (k (pick i)) (p (pick i)) (l (pick i)) c)) (E-const d c)

-- Union bound: Pr[a ∨ b] ≤ Pr[a] + Pr[b].
union-bound : ∀ s {A} (p : Strategy s A) l (a b : Transcript s → Bool) →
  expect s p l (λ t _ → Probability.Rational.indicator (a t Data.Bool.Base.∨ b t))
    ≤ expect s p l (λ t _ → Probability.Rational.indicator (a t)) ℚ.+ expect s p l (λ t _ → Probability.Rational.indicator (b t))
union-bound s p l a b = QP.≤-trans (expect-mono s p l (λ t _ → leaf (a t) (b t))) (QP.≤-reflexive (expect-+ s p l _ _))
  where
  open Probability.Rational using (indicator)
  leaf : ∀ x y → indicator (x Data.Bool.Base.∨ y) ≤ indicator x ℚ.+ indicator y
  leaf true true = QP.≤-trans (QP.≤-reflexive (P.sym (QP.+-identityʳ 1ℚ))) (QP.+-monoʳ-≤ 1ℚ (QP.nonNegative⁻¹ 1ℚ))
  leaf true false = QP.≤-reflexive (P.sym (QP.+-identityʳ 1ℚ))
  leaf false y = QP.≤-reflexive (P.sym (QP.+-identityˡ (indicator y)))

-- Pointwise errors δ average to the error E[δ].
E-close-by : ∀ {n} (d : Distribution n) {δ f h} → (∀ i → Close (δ i) (f i) (h i)) → Close (E (weights d) δ) (E (weights d) f) (E (weights d) h)
E-close-by d {δ} {f} {h} c =
  QP.≤-trans (E-mono (nonneg d) (λ i → proj₁ (c i))) (QP.≤-reflexive (E-+ (weights d) h δ)) ,
  QP.≤-trans (E-mono (nonneg d) (λ i → proj₂ (c i))) (QP.≤-reflexive (E-+ (weights d) f δ))

expect-close-by : ∀ s {A} (p : Strategy s A) l {δ f h : Transcript s → A → ℚ} → (∀ t a → Close (δ t a) (f t a) (h t a)) →
  Close (expect s p l δ) (expect s p l f) (expect s p l h)
expect-close-by s p l {δ} {f} {h} c =
  QP.≤-trans (expect-mono s p l (λ t a → proj₁ (c t a))) (QP.≤-reflexive (expect-+ s p l h δ)) ,
  QP.≤-trans (expect-mono s p l (λ t a → proj₂ (c t a))) (QP.≤-reflexive (expect-+ s p l f δ))

expect-cong : ∀ s {A} (p : Strategy s A) l {f h : Transcript s → A → ℚ} → (∀ t a → f t a ≡ h t a) → expect s p l f ≡ expect s p l h
expect-cong done a l eq = eq tt a
expect-cong (send M k) (m , p) l eq = expect-cong (k m) p (l m) (λ t → eq (m , t))
expect-cong (challenge C k) p ((n , d , pick) , l) eq =
  E-cong {w = weights d} (λ _ → P.refl) (λ i → expect-cong (k (pick i)) (p (pick i)) (l (pick i)) (λ t → eq (pick i , t)))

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

simulate-by-⊕ : ∀ s f {A B R₁ R₂ Y₁ Y₂ : Set}
  (p : R₁ → Strategy s A) (q : (t : Transcript s) → A → R₂ → Strategy (f t) B)
  (σ₁ : Sampler R₁) (σ₂ : Sampler R₂) l l′
  (sim₁ : Y₁ → Transcript s) (sim₂ : (t : Transcript s) → Y₂ → Transcript (f t)) (τ₁ : Sampler Y₁) (τ₂ : Sampler Y₂) ε₁ (δ : Transcript s → ℚ) →
  Simulates s p σ₁ l sim₁ τ₁ ε₁ →
  (∀ t a → Simulates (f t) (q t a) σ₂ (l′ t) (sim₂ t) τ₂ (δ t)) →
  ∀ (g : Transcript (s ⊕ f) → ℚ) → Bounded g →
  Close (Real s p σ₁ l δ ℚ.+ ε₁)
    (average σ₁ (λ ρ₁ → average σ₂ (λ ρ₂ →
       expect (s ⊕ f) (compose s f (p ρ₁) (λ t a → q t a ρ₂)) (law-⊕ s f l l′) (λ v _ → g v))))
    (Sim sim₁ τ₁ (λ t → Sim (sim₂ t) τ₂ (λ u → g (join s f t u))))
simulate-by-⊕ s f p q (n₁ , d₁ , π₁) (n₂ , d₂ , π₂) l l′ sim₁ sim₂ τ₁ (m₂ , e₂ , κ₂) ε₁ δ h₁ h₂ g gb =
  P.subst (λ x → Close (Real s p (n₁ , d₁ , π₁) l δ ℚ.+ ε₁) x _) (P.sym step₁) (Close-trans step₂ step₃)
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
  step₂ : Close (Real s p (n₁ , d₁ , π₁) l δ) (E (weights d₁) (λ i → expect s (p (π₁ i)) l H)) (E (weights d₁) (λ i → expect s (p (π₁ i)) l (λ t _ → S t)))
  step₂ = E-close-by d₁ (λ i → expect-close-by s (p (π₁ i)) l (λ t a → h₂ t a (λ u → g (join s f t u)) (λ u → gb (join s f t u))))
  step₃ : Close ε₁ (Real s p (n₁ , d₁ , π₁) l S) (Sim sim₁ τ₁ S)
  step₃ = h₁ S (λ t → E-bounded e₂ (λ i → gb (join s f t (sim₂ t (κ₂ i)))))

-- Uniform second-stage error: E[ε₂] = ε₂.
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
simulate-⊕ s f p q σ₁@(n₁ , d₁ , π₁) σ₂ l l′ sim₁ sim₂ τ₁ τ₂ ε₁ ε₂ h₁ h₂ g gb =
  P.subst (λ e → Close (e ℚ.+ ε₁) _ _) real-const (simulate-by-⊕ s f p q σ₁ σ₂ l l′ sim₁ sim₂ τ₁ τ₂ ε₁ (λ _ → ε₂) h₁ h₂ g gb)
  where
  real-const : Real s p σ₁ l (λ _ → ε₂) ≡ ε₂
  real-const = P.trans (E-cong {w = weights d₁} (λ _ → P.refl) (λ i → expect-const s (p (π₁ i)) l ε₂)) (E-const d₁ ε₂)

------------------------------------------------------------------------
-- Sequential soundness composition.
--
-- Stage 1 (tree s) reaches a "good" transcript (good₁ t = true) with
-- probability at most ε₁ against every prover. From every non-good stage-1
-- transcript t, stage 2 (tree f t) makes the event acc happen with
-- probability at most ε₂ against every prover. Then against every prover
-- of the composition, acc happens with probability at most ε₂ + ε₁
-- (`sound-⊕`). A malicious prover of s ⊕ f is arbitrary: its stage-2
-- behaviour may depend on the whole stage-1 transcript (`prefix` keeps
-- its stage-1 part).

prefix : ∀ s f {B} → Strategy (s ⊕ f) B → Strategy s ⊤
prefix done f P = tt
prefix (send M k) f (m , P) = m , prefix (k m) (λ t → f (m , t)) P
prefix (challenge C k) f P = λ c → prefix (k c) (λ t → f (c , t)) (P c)

private
  ind-bounds : ∀ b → (0ℚ ≤ Probability.Rational.indicator b) × (Probability.Rational.indicator b ≤ 1ℚ)
  ind-bounds true = QP.nonNegative⁻¹ 1ℚ , QP.≤-refl
  ind-bounds false = QP.≤-refl , QP.nonNegative⁻¹ 1ℚ

module Sequential where
  open Probability.Rational using (indicator)

  sound-⊕-by : ∀ s (f : Transcript s → Spec) l (l′ : (t : Transcript s) → Law (f t)) (good : Transcript s → Bool)
    (acc : Transcript (s ⊕ f) → Bool) ε₂ → 0ℚ ≤ ε₂ →
    (∀ t → good t ≡ false → ∀ {B} (Q : Strategy (f t) B) → expect (f t) Q (l′ t) (λ u _ → indicator (acc (join s f t u))) ≤ ε₂) →
    ∀ {B} (P : Strategy (s ⊕ f) B) →
    expect (s ⊕ f) P (law-⊕ s f l l′) (λ v _ → indicator (acc v)) ≤ expect s (prefix s f P) l (λ t _ → indicator (good t)) ℚ.+ ε₂
  sound-⊕-by done f l l′ good acc ε₂ 0≤ε₂ h₂ P with good tt in g
  ... | false = QP.≤-trans (h₂ tt g P) (QP.≤-reflexive (P.sym (QP.+-identityˡ ε₂)))
  ... | true = QP.≤-trans (proj₂ (expect-bounded (f tt) P (l′ tt) (λ v _ → ind-bounds (acc v))))
                 (QP.≤-trans (QP.≤-reflexive (P.sym (QP.+-identityʳ 1ℚ))) (QP.+-monoʳ-≤ 1ℚ 0≤ε₂))
  sound-⊕-by (send M k) f l l′ good acc ε₂ 0≤ε₂ h₂ (m , P) =
    sound-⊕-by (k m) (λ t → f (m , t)) (l m) (λ t → l′ (m , t)) (λ t → good (m , t)) (λ v → acc (m , v)) ε₂ 0≤ε₂ (λ t → h₂ (m , t)) P
  sound-⊕-by (challenge C k) f ((n , d , pick) , l) l′ good acc ε₂ 0≤ε₂ h₂ P =
    QP.≤-trans (E-mono (nonneg d) (λ i → sound-⊕-by (k (pick i)) (λ t → f (pick i , t)) (l (pick i)) (λ t → l′ (pick i , t))
                  (λ t → good (pick i , t)) (λ v → acc (pick i , v)) ε₂ 0≤ε₂ (λ t → h₂ (pick i , t)) (P (pick i))))
      (QP.≤-reflexive (E-shift d _ ε₂))

  sound-⊕ : ∀ s (f : Transcript s → Spec) l (l′ : (t : Transcript s) → Law (f t)) (good : Transcript s → Bool)
    (acc : Transcript (s ⊕ f) → Bool) ε₁ ε₂ → 0ℚ ≤ ε₂ →
    (∀ {B} (P : Strategy s B) → expect s P l (λ t _ → indicator (good t)) ≤ ε₁) →
    (∀ t → good t ≡ false → ∀ {B} (Q : Strategy (f t) B) → expect (f t) Q (l′ t) (λ u _ → indicator (acc (join s f t u))) ≤ ε₂) →
    ∀ {B} (P : Strategy (s ⊕ f) B) → expect (s ⊕ f) P (law-⊕ s f l l′) (λ v _ → indicator (acc v)) ≤ ε₁ ℚ.+ ε₂
  sound-⊕ s f l l′ good acc ε₁ ε₂ 0≤ε₂ h₁ h₂ P =
    QP.≤-trans (sound-⊕-by s f l l′ good acc ε₂ 0≤ε₂ h₂ P) (QP.+-monoˡ-≤ ε₂ (h₁ (prefix s f P)))

open Sequential public

------------------------------------------------------------------------
-- Soundness of reduction composition.

split-join : ∀ s f (t : Transcript s) (u : Transcript (f t)) → split s f (join s f t u) ≡ (t , u)
split-join done f tt u = P.refl
split-join (send M k) f (m , t) u rewrite split-join (k m) (λ v → f (m , v)) t u = P.refl
split-join (challenge C k) f (c , t) u rewrite split-join (k c) (λ v → f (c , v)) t u = P.refl

module _ {X₁ W₁ X₂ W₂ X₃ W₃ : Set} (r₁ : Reduction X₁ W₁ X₂ W₂) (r₂ : Reduction X₂ W₂ X₃ W₃) where
  private
    module R₁ = Reduction r₁
    module R₂ = Reduction r₂
  open Probability.Rational using (indicator)

  -- The composed law: stage laws chained along the first verdict.
  law-▹ : (∀ x → Law (R₁.spec x)) → (∀ y → Law (R₂.spec y)) → ∀ x → Law (Reduction.spec (r₁ ▹ r₂) x)
  law-▹ l₁ l₂ x = law-⊕ (R₁.spec x) (λ t → R₂.spec (R₁.verify x t)) (l₁ x) (λ t → l₂ (R₁.verify x t))

  -- If r₁ outputs a good statement with probability ≤ ε₁, and from every
  -- non-good statement r₂ outputs an accepted statement with probability
  -- ≤ ε₂, then r₁ ▹ r₂ outputs an accepted statement with probability
  -- ≤ ε₁ + ε₂, for every prover.
  sound-▹ : ∀ l₁ l₂ (good : X₂ → Bool) (acc : X₃ → Bool) ε₁ ε₂ → 0ℚ ≤ ε₂ → ∀ x →
    (∀ {B} (P : Strategy (R₁.spec x) B) → expect (R₁.spec x) P (l₁ x) (λ t _ → indicator (good (R₁.verify x t))) ≤ ε₁) →
    (∀ y → good y ≡ false → ∀ {B} (Q : Strategy (R₂.spec y) B) → expect (R₂.spec y) Q (l₂ y) (λ u _ → indicator (acc (R₂.verify y u))) ≤ ε₂) →
    ∀ {B} (P : Strategy (Reduction.spec (r₁ ▹ r₂) x) B) →
    expect (Reduction.spec (r₁ ▹ r₂) x) P (law-▹ l₁ l₂ x) (λ v _ → indicator (acc (Reduction.verify (r₁ ▹ r₂) x v))) ≤ ε₁ ℚ.+ ε₂
  sound-▹ l₁ l₂ good acc ε₁ ε₂ 0≤ε₂ x h₁ h₂ =
    sound-⊕ (R₁.spec x) (λ t → R₂.spec (R₁.verify x t)) (l₁ x) (λ t → l₂ (R₁.verify x t)) (λ t → good (R₁.verify x t))
      (λ v → acc (Reduction.verify (r₁ ▹ r₂) x v)) ε₁ ε₂ 0≤ε₂ h₁
      (λ t g Q → P.subst (_≤ ε₂) (E-join t) (h₂ (R₁.verify x t) g Q))
    where
    E-join : ∀ t {B} {Q : Strategy (R₂.spec (R₁.verify x t)) B} →
      expect (R₂.spec (R₁.verify x t)) Q (l₂ (R₁.verify x t)) (λ u _ → indicator (acc (R₂.verify (R₁.verify x t) u)))
      ≡ expect (R₂.spec (R₁.verify x t)) Q (l₂ (R₁.verify x t))
          (λ u _ → indicator (acc (Reduction.verify (r₁ ▹ r₂) x (join (R₁.spec x) (λ t → R₂.spec (R₁.verify x t)) t u))))
    E-join t {Q = Q} = expect-cong (R₂.spec (R₁.verify x t)) Q (l₂ (R₁.verify x t)) (λ u _ →
      P.cong (λ p → indicator (acc (R₂.verify (R₁.verify x (proj₁ p)) (proj₂ p)))) (P.sym (split-join (R₁.spec x) _ t u)))
