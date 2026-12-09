{-# OPTIONS --safe --without-K #-}
-- Round-by-round knowledge soundness of commit-and-prove systems
-- (ePrint 2026/2880, Definitions 8 and 9), without hash queries.
--
-- The interaction is: the commit protocol `sc`, then the prover's choice
-- of statement x (a prover message), then the prove protocol `sp θ x`
-- (`interaction`). A state function assigns commit states
-- {legit, trashed, cheating} to the nodes of `sc` and prove states
-- {alive, doomed} to the nodes of each `sp θ x`. The extractor maps a
-- complete commit transcript to a candidate witness or nothing.
-- `StateFunction` collects conditions 1–5 of Definition 8 and
-- `RBRKnowledge` conditions 1–3 of Definition 9.
--
-- `knowledge-bound`: for every malicious prover strategy, the probability
-- that the verifier accepts while the commit transcript is not legit or
-- the extracted value is not a witness for the chosen x is at most
-- (r_c + r_p)·ε, where r_c and r_p bound the numbers of challenges of the
-- two phases. The proof labels the whole interaction with "safe" =
-- not cheating (commit phase) and doomed ∨ (legit ∧ extracted witness
-- valid) (prove phase), and applies `RoundByRound.doomed-bound` once.
--
-- Specialization: hash queries, the state ⊥ and condition 6 of
-- Definition 8 / condition 4 of Definition 9 are absent (ε_H = 0); the
-- ROM part of Theorem 1 is not covered. The commit phase's verifier
-- messages are ordinary challenges (`Law`), so Fig. 4's Γ can be sampled
-- after the root.
module SmallWood.KnowledgeSoundness where

open import Data.Nat.Base as N using (ℕ; zero; suc)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _≤_)
import Data.Rational.Properties as QP
import Data.Bool.Properties as BP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Probability.Rational using (Distribution; weights; nonneg; E; E-cong; E-mono; Pr; indicator; ofℕ)
open import SmallWood.Interaction using (Spec; done; send; challenge; Transcript; Strategy; _⊕_)
open import SmallWood.Probability using (Law; expect; law-⊕)
open import SmallWood.RoundByRound using (Label; here; final; Rounds; Preserves; escape; doomed-bound)

data CState : Set where
  legit trashed cheating : CState

data PState : Set where
  alive doomed : PState

is-cheating : CState → Bool
is-cheating cheating = true
is-cheating _ = false

is-legit : CState → Bool
is-legit legit = true
is-legit _ = false

is-doomed : PState → Bool
is-doomed doomed = true
is-doomed alive = false

mapL : ∀ {S T : Set} s → (S → T) → Label S s → Label T s
mapL done h σ = h σ
mapL (send M k) h (a , σ) = h a , λ m → mapL (k m) h (σ m)
mapL (challenge C k) h (a , σ) = h a , λ c → mapL (k c) h (σ c)

here-map : ∀ {S T : Set} s (h : S → T) σ → here s (mapL s h σ) ≡ h (here s σ)
here-map done h σ = P.refl
here-map (send M k) h σ = P.refl
here-map (challenge C k) h σ = P.refl

final-map : ∀ {S T : Set} s (h : S → T) σ t → final s (mapL s h σ) t ≡ h (final s σ t)
final-map done h σ tt = P.refl
final-map (send M k) h (a , σ) (m , t) = final-map (k m) h (σ m) t
final-map (challenge C k) h (a , σ) (c , t) = final-map (k c) h (σ c) t

expect-mono : ∀ s {A} (p : Strategy s A) l {f h : Transcript s → A → ℚ} → (∀ t a → f t a ≤ h t a) → expect s p l f ≤ expect s p l h
expect-mono done a l le = le tt a
expect-mono (send M k) (m , p) l le = expect-mono (k m) p (l m) (λ t → le (m , t))
expect-mono (challenge C k) p ((n , d , pick) , l) le = E-mono (nonneg d) (λ i → expect-mono (k (pick i)) (p (pick i)) (l (pick i)) (λ t → le (pick i , t)))

private
  Pr-false : ∀ {n} (d : Distribution n) → Pr (weights d) (λ _ → false) ≡ 0ℚ
  Pr-false {n} d = P.trans (E-cong {w = weights d} (λ _ → P.refl) (λ _ → P.sym (QP.*-zeroˡ 0ℚ)))
    (P.trans (Probability.Rational.E-scale (weights d) 0ℚ (λ _ → 0ℚ)) (QP.*-zeroˡ (E (weights d) (λ _ → 0ℚ))))
    where import Probability.Rational

  Pr-cong : ∀ {n} (d : Distribution n) {a b : _ → Bool} → (∀ i → a i ≡ b i) → Pr (weights d) a ≡ Pr (weights d) b
  Pr-cong d eq = E-cong {w = weights d} (λ _ → P.refl) (λ i → P.cong indicator (eq i))

  not-not : ∀ b → not (not b) ≡ b
  not-not true = P.refl
  not-not false = P.refl

  not-∨ : ∀ a b → not (a ∨ b) ≡ not a ∧ not b
  not-∨ true b = P.refl
  not-∨ false b = P.refl

Rounds-⊕ : ∀ s (f : Transcript s → Spec) rc rp → Rounds s rc → (∀ t → Rounds (f t) rp) → Rounds (s ⊕ f) (rc N.+ rp)
Rounds-⊕ done f rc rp _ rf = weaken (f tt) rp rc (rf tt)
  where
  weaken : ∀ s r e → Rounds s r → Rounds s (e N.+ r)
  weaken done r e _ = tt
  weaken (send M k) r e rs = λ m → weaken (k m) r e (rs m)
  weaken (challenge C k) (suc r) e rs = P.subst (Rounds (challenge C k)) (P.sym (Data.Nat.Properties.+-suc e r)) (λ c → weaken (k c) r e (rs c))
    where import Data.Nat.Properties
Rounds-⊕ (send M k) f rc rp rs rf = λ m → Rounds-⊕ (k m) (λ t → f (m , t)) rc rp (rs m) (λ t → rf (m , t))
Rounds-⊕ (challenge C k) f (suc rc) rp rs rf = λ c → Rounds-⊕ (k c) (λ t → f (c , t)) rc rp (rs c) (λ t → rf (c , t))

module _ {X W : Set} (ε : ℚ) where

  -- Commit phase: Definition 8 condition 2 and Definition 9 condition 1.
  CommitTree : ∀ s → Label CState s → Law s → Set
  CommitTree s σ l = Preserves (λ c → not (is-cheating c)) ε s σ l

  -- Prove phase: Definition 8 condition 4 and Definition 9 condition 3,
  -- with g = [legit commitment and valid extracted witness].
  ProveTree : ∀ s → Label PState s → Law s → Bool → Set
  ProveTree done σ l g = ⊤
  ProveTree (send M k) (a , σ) l g =
    (is-doomed a ≡ true → ∀ m → is-doomed (here (k m) (σ m)) ≡ true) × (∀ m → ProveTree (k m) (σ m) (l m) g)
  ProveTree (challenge C k) (a , σ) ((n , d , pick) , l) g =
    (is-doomed a ≡ true → Pr (weights d) (λ i → not (is-doomed (here (k (pick i)) (σ (pick i)))) ∧ not g) ≤ ε) ×
    (∀ c → ProveTree (k c) (σ c) (l c) g)

  -- The whole interaction: commit, statement, prove.
  Interaction : (sc : Spec) → (Transcript sc → X → Spec) → Spec
  Interaction sc sp = sc ⊕ (λ θ → send X (λ x → sp θ x))

  parts : ∀ s (f : Transcript s → X → Spec) → Transcript (Interaction s f) →
    Σ (Transcript s) (λ θ → Σ X (λ x → Transcript (f θ x)))
  parts done f (x , π) = tt , x , π
  parts (send M k) f (m , t) = let r = parts (k m) (λ θ → f (m , θ)) t in (m , proj₁ r) , proj₂ r
  parts (challenge C k) f (c , t) = let r = parts (k c) (λ θ → f (c , θ)) t in (c , proj₁ r) , proj₂ r

  laws : ∀ s (f : Transcript s → X → Spec) → Law s → ((θ : Transcript s) (x : X) → Law (f θ x)) → Law (Interaction s f)
  laws s f l l′ = law-⊕ s (λ θ → send X (λ x → f θ x)) l (λ θ x → l′ θ x)

  -- "Safe" labels of the whole interaction.
  safe : ∀ s (f : Transcript s → X → Spec) → Label CState s → ((θ : Transcript s) (x : X) → Label PState (f θ x)) →
    (Transcript s → X → Bool) → Label Bool (Interaction s f)
  safe done f σ ps e = not (is-cheating σ) , λ x → mapL (f tt x) (λ q → is-doomed q ∨ (is-legit σ ∧ e tt x)) (ps tt x)
  safe (send M k) f (a , σ) ps e = not (is-cheating a) , λ m → safe (k m) (λ θ → f (m , θ)) (σ m) (λ θ → ps (m , θ)) (λ θ → e (m , θ))
  safe (challenge C k) f (a , σ) ps e = not (is-cheating a) , λ c → safe (k c) (λ θ → f (c , θ)) (σ c) (λ θ → ps (c , θ)) (λ θ → e (c , θ))

  here-safe : ∀ s f σ ps e → here (Interaction s f) (safe s f σ ps e) ≡ not (is-cheating (here s σ))
  here-safe done f σ ps e = P.refl
  here-safe (send M k) f σ ps e = P.refl
  here-safe (challenge C k) f σ ps e = P.refl

  final-safe : ∀ s f σ ps e t → let r = parts s f t ; θ = proj₁ r ; x = proj₁ (proj₂ r) ; π = proj₂ (proj₂ r) in
    final (Interaction s f) (safe s f σ ps e) t ≡ (is-doomed (final (f θ x) (ps θ x) π) ∨ (is-legit (final s σ θ) ∧ e θ x))
  final-safe done f σ ps e (x , π) = final-map (f tt x) (λ q → is-doomed q ∨ (is-legit σ ∧ e tt x)) (ps tt x) π
  final-safe (send M k) f (a , σ) ps e (m , t) = final-safe (k m) (λ θ → f (m , θ)) (σ m) (λ θ → ps (m , θ)) (λ θ → e (m , θ)) t
  final-safe (challenge C k) f (a , σ) ps e (c , t) = final-safe (k c) (λ θ → f (c , θ)) (σ c) (λ θ → ps (c , θ)) (λ θ → e (c , θ)) t

  -- The prove phase keeps "doomed ∨ g".
  private
    all-safe : ∀ s σ l → 0ℚ ≤ ε → Preserves (λ b → b) ε s (mapL s (λ q → is-doomed q ∨ true) σ) l
    all-safe done σ l _ = tt
    all-safe (send M k) (a , σ) l 0≤ε =
      (λ _ m → P.trans (here-map (k m) _ (σ m)) (BP.∨-zeroʳ _)) , λ m → all-safe (k m) (σ m) (l m) 0≤ε
    all-safe (challenge C k) (a , σ) ((n , d , pick) , l) 0≤ε =
      (λ _ → QP.≤-trans (QP.≤-reflexive (P.trans (Pr-cong d (λ i → P.cong not (P.trans (here-map (k (pick i)) _ (σ (pick i))) (BP.∨-zeroʳ _)))) (Pr-false d))) 0≤ε) ,
      λ c → all-safe (k c) (σ c) (l c) 0≤ε

    doom : ∀ s σ l → ProveTree s σ l false → Preserves (λ b → b) ε s (mapL s (λ q → is-doomed q ∨ false) σ) l
    doom done σ l _ = tt
    doom (send M k) (a , σ) l (keep , ps) =
      (λ h m → P.trans (here-map (k m) _ (σ m)) (P.trans (BP.∨-identityʳ _) (keep (P.trans (P.sym (BP.∨-identityʳ _)) h) m))) ,
      λ m → doom (k m) (σ m) (l m) (ps m)
    doom (challenge C k) (a , σ) ((n , d , pick) , l) (esc , ps) =
      (λ h → QP.≤-trans (QP.≤-reflexive (Pr-cong d (λ i → P.trans (P.cong not (here-map (k (pick i)) _ (σ (pick i)))) (not-∨ _ false))))
                        (esc (P.trans (P.sym (BP.∨-identityʳ _)) h))) ,
      λ c → doom (k c) (σ c) (l c) (ps c)

  prove-preserves : ∀ s σ l g → 0ℚ ≤ ε → ProveTree s σ l g → Preserves (λ b → b) ε s (mapL s (λ q → is-doomed q ∨ g) σ) l
  prove-preserves s σ l true 0≤ε _ = all-safe s σ l 0≤ε
  prove-preserves s σ l false 0≤ε pt = doom s σ l pt

  -- The whole interaction keeps "safe".
  safe-preserves : ∀ s f σ ps (e : Transcript s → X → Bool) l (l′ : (θ : Transcript s) (x : X) → Law (f θ x)) → 0ℚ ≤ ε →
    CommitTree s σ l →
    (∀ θ x → final s σ θ ≡ trashed → here (f θ x) (ps θ x) ≡ doomed) →
    (∀ θ x → final s σ θ ≡ legit → here (f θ x) (ps θ x) ≡ alive → e θ x ≡ true) →
    (∀ θ x → ProveTree (f θ x) (ps θ x) (l′ θ x) (is-legit (final s σ θ) ∧ e θ x)) →
    Preserves (λ b → b) ε (Interaction s f) (safe s f σ ps e) (laws s f l l′)
  safe-preserves done f σ ps e l l′ 0≤ε _ trash lg pt = arrive , λ x → prove-preserves (f tt x) (ps tt x) (l′ tt x) _ 0≤ε (pt tt x)
    where
    arrive : not (is-cheating σ) ≡ true → ∀ x → here (f tt x) (mapL (f tt x) (λ q → is-doomed q ∨ (is-legit σ ∧ e tt x)) (ps tt x)) ≡ true
    arrive h x rewrite here-map (f tt x) (λ q → is-doomed q ∨ (is-legit σ ∧ e tt x)) (ps tt x) = go σ P.refl h
      where
      go : ∀ c → σ ≡ c → not (is-cheating c) ≡ true → (is-doomed (here (f tt x) (ps tt x)) ∨ (is-legit σ ∧ e tt x)) ≡ true
      go trashed eq _ rewrite trash tt x eq = P.refl
      go legit eq _ with here (f tt x) (ps tt x) in hp
      ... | doomed = P.refl
      ... | alive rewrite lg tt x eq hp | eq = P.refl
      go cheating eq ()
  safe-preserves (send M k) f (a , σ) ps e l l′ 0≤ε (keep , cs) trash lg pt =
    (λ h m → P.trans (here-safe (k m) (λ θ → f (m , θ)) (σ m) (λ θ → ps (m , θ)) (λ θ → e (m , θ))) (keep h m)) ,
    λ m → safe-preserves (k m) (λ θ → f (m , θ)) (σ m) (λ θ → ps (m , θ)) (λ θ → e (m , θ)) (l m) (λ θ → l′ (m , θ)) 0≤ε (cs m)
            (λ θ → trash (m , θ)) (λ θ → lg (m , θ)) (λ θ → pt (m , θ))
  safe-preserves (challenge C k) f (a , σ) ps e ((n , d , pick) , l) l′ 0≤ε (esc , cs) trash lg pt =
    (λ h → QP.≤-trans (QP.≤-reflexive (Pr-cong d (λ i → P.cong not (here-safe (k (pick i)) _ (σ (pick i)) _ _)))) (esc h)) ,
    λ c → safe-preserves (k c) (λ θ → f (c , θ)) (σ c) (λ θ → ps (c , θ)) (λ θ → e (c , θ)) (l c) (λ θ → l′ (c , θ)) 0≤ε (cs c)
            (λ θ → trash (c , θ)) (λ θ → lg (c , θ)) (λ θ → pt (c , θ))

  ------------------------------------------------------------------------
  -- Definitions 8–9 and the knowledge bound.

  record RBRKnowledge (sc : Spec) (sp : Transcript sc → X → Spec) (lc : Law sc) (lp : (θ : Transcript sc) (x : X) → Law (sp θ x))
    (valid : W → X → Bool) (verify : Transcript (Interaction sc sp) → Bool) : Set where
    field
      cstate : Label CState sc
      pstate : (θ : Transcript sc) (x : X) → Label PState (sp θ x)
      extract : Transcript sc → Maybe W
      -- Definition 8.
      initial : here sc cstate ≡ legit
      arrival-trashed : ∀ θ x → final sc cstate θ ≡ trashed → here (sp θ x) (pstate θ x) ≡ doomed
      arrival-cheating : ∀ θ x → final sc cstate θ ≡ cheating → here (sp θ x) (pstate θ x) ≡ alive
      rejects : ∀ t → let r = parts sc sp t in
        final (sp (proj₁ r) (proj₁ (proj₂ r))) (pstate (proj₁ r) (proj₁ (proj₂ r))) (proj₂ (proj₂ r)) ≡ doomed → verify t ≡ false
      -- Definition 8.2 and 9.1.
      commit-phase : CommitTree sc cstate lc
      -- Definition 9.2.
      arrival-legit : ∀ θ x → final sc cstate θ ≡ legit →
        (here (sp θ x) (pstate θ x) ≡ alive → maybe (λ w → valid w x) false (extract θ) ≡ true) ×
        (maybe (λ w → valid w x) false (extract θ) ≡ true → here (sp θ x) (pstate θ x) ≡ alive)
      -- Definition 8.4 and 9.3.
      prove-phase : ∀ θ x → ProveTree (sp θ x) (pstate θ x) (lp θ x)
        (is-legit (final sc cstate θ) ∧ maybe (λ w → valid w x) false (extract θ))

  module Bound {sc sp lc lp valid verify} (K : RBRKnowledge sc sp lc lp valid verify) where
    open RBRKnowledge K

    extracted : Transcript sc → X → Bool
    extracted θ x = maybe (λ w → valid w x) false (extract θ)

    -- Accepted, but the commitment is not legit or extraction fails.
    fails : Transcript (Interaction sc sp) → Bool
    fails t = let r = parts sc sp t in verify t ∧ not (is-legit (final sc cstate (proj₁ r)) ∧ extracted (proj₁ r) (proj₁ (proj₂ r)))

    knowledge-bound : ∀ rc rp → Rounds sc rc → (∀ θ x → Rounds (sp θ x) rp) → 0ℚ ≤ ε →
      ∀ {A} (P̃ : Strategy (Interaction sc sp) A) →
      expect (Interaction sc sp) P̃ (laws sc sp lc lp) (λ t _ → indicator (fails t)) ≤ ofℕ (rc N.+ rp) ℚ.* ε
    knowledge-bound rc rp rs₁ rs₂ 0≤ε P̃ = QP.≤-trans
      (expect-mono (Interaction sc sp) P̃ (laws sc sp lc lp) (λ t _ → leaf t))
      (doomed-bound (λ b → b) ε (Interaction sc sp) (rc N.+ rp) (Rounds-⊕ sc _ rc (suc rp N.∸ 1) rs₁ (λ θ x → rs₂ θ x)) 0≤ε
         (safe sc sp cstate pstate extracted) (laws sc sp lc lp)
         (safe-preserves sc sp cstate pstate extracted lc lp 0≤ε commit-phase arrival-trashed (λ θ x l a → proj₁ (arrival-legit θ x l) a) prove-phase)
         (P.trans (here-safe sc sp cstate pstate extracted) (P.cong (λ c → not (is-cheating c)) initial)) P̃)
      where
      leaf : ∀ t → indicator (fails t) ≤ indicator (not (final (Interaction sc sp) (safe sc sp cstate pstate extracted) t))
      leaf t rewrite final-safe sc sp cstate pstate extracted t with final (sp (proj₁ (parts sc sp t)) (proj₁ (proj₂ (parts sc sp t)))) (pstate (proj₁ (parts sc sp t)) (proj₁ (proj₂ (parts sc sp t)))) (proj₂ (proj₂ (parts sc sp t))) in fs
      ... | doomed rewrite rejects t fs = QP.≤-refl
      ... | alive with is-legit (final sc cstate (proj₁ (parts sc sp t))) ∧ extracted (proj₁ (parts sc sp t)) (proj₁ (proj₂ (parts sc sp t)))
      ...   | true rewrite BP.∧-zeroʳ (verify t) = QP.≤-refl
      ...   | false with verify t
      ...     | true = QP.≤-refl
      ...     | false = QP.nonNegative⁻¹ 1ℚ
