{-# OPTIONS --safe --without-K #-}
-- Round-by-round knowledge soundness of commit-and-prove systems
-- (ePrint 2026/2880, Definitions 8 and 9).
--
-- The interaction is: the commit protocol `sc`, then the prover's choice
-- of statement x (a prover message), then the prove protocol `sp θ x`
-- (`Interaction`). A state function assigns commit states
-- {legit, trashed, cheating} to the nodes of `sc` and prove states
-- {alive, doomed} to the nodes of each `sp θ x`. The extractor maps a
-- complete commit transcript to a candidate witness or nothing.
-- `RBRKnowledgeBy` collects conditions 1–5 of Definition 8 and
-- conditions 1–3 of Definition 9; Definition 8.6 and 9.4 (hash queries)
-- are replaced by the event `hash-bad`.
--
-- `BoundBy.knowledge-budget`: each challenge node has its own error
-- (labels `cerr`, `perr`), and `hash-bad` marks transcripts on which a
-- hash-related failure occurred; outside that event a doomed final state
-- rejects (`rejects`). For every malicious prover,
--   Pr[accept ∧ ¬(legit ∧ extracted witness valid)]
--     ≤ B_c + B_p + Pr[hash-bad],
-- where B_c and B_p bound the summed errors along every path of the two
-- phases (`RoundByRound.Within`). The proof is the event containment
-- [fails] ≤ [safe label left] + [hash-bad] (`leaf`), linearity of
-- expectation and `RoundByRound.doomed-budget` applied once to the label
-- safe = not cheating (commit phase), doomed ∨ (legit ∧ extraction valid)
-- (prove phase).
--
-- `Bound.knowledge-bound` is the uniform special case of the earlier
-- statement: every round has error ε, at most r_c + r_p rounds, and no
-- hash failures, giving (r_c + r_p)·ε.
--
-- The hash event is an assumption interface: its probability bound
-- (ε_H in Theorem 1) must be proved in an oracle model, which is not
-- formalized. Commit-phase challenges are ordinary `Law` nodes, so Fig. 4's
-- Γ is sampled after the root (`SmallWood.DECS.CommitSpec`).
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
open import SmallWood.Probability using (Law; expect; law-⊕; ofℕ-+)
open import SmallWood.Statistical using (expect-mono; expect-+; expect-const)
open import SmallWood.RoundByRound using (Label; here; final; Rounds; Preserves; PreservesBy; Within; Within-weaken; Within-const; constL; preserves-const; doomed-budget)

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

  ind-nonneg : ∀ b → 0ℚ ≤ indicator b
  ind-nonneg true = QP.nonNegative⁻¹ 1ℚ
  ind-nonneg false = QP.≤-refl

  ind-le1 : ∀ b → indicator b ≤ 1ℚ
  ind-le1 true = QP.≤-refl
  ind-le1 false = QP.nonNegative⁻¹ 1ℚ

  sum-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a ℚ.+ b
  sum-nonneg {a} {b} p q = QP.≤-trans (QP.≤-reflexive (P.sym (QP.+-identityʳ 0ℚ))) (QP.+-mono-≤ p q)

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

------------------------------------------------------------------------
-- The whole interaction: commit, statement, prove.

module _ {X : Set} where

  Interaction : (sc : Spec) → (Transcript sc → X → Spec) → Spec
  Interaction sc sp = sc ⊕ (λ θ → send X (λ x → sp θ x))

  parts : ∀ s (f : Transcript s → X → Spec) → Transcript (Interaction s f) →
    Σ (Transcript s) (λ θ → Σ X (λ x → Transcript (f θ x)))
  parts done f (x , π) = tt , x , π
  parts (send M k) f (m , t) = let r = parts (k m) (λ θ → f (m , θ)) t in (m , proj₁ r) , proj₂ r
  parts (challenge C k) f (c , t) = let r = parts (k c) (λ θ → f (c , θ)) t in (c , proj₁ r) , proj₂ r

  laws : ∀ s (f : Transcript s → X → Spec) → Law s → ((θ : Transcript s) (x : X) → Law (f θ x)) → Law (Interaction s f)
  laws s f l l′ = law-⊕ s (λ θ → send X (λ x → f θ x)) l (λ θ x → l′ θ x)

  -- Round errors of the whole interaction; the statement message has none.
  errors : ∀ s (f : Transcript s → X → Spec) → Label ℚ s → ((θ : Transcript s) (x : X) → Label ℚ (f θ x)) → Label ℚ (Interaction s f)
  errors done f e ep = 0ℚ , λ x → ep tt x
  errors (send M k) f (a , e) ep = a , λ m → errors (k m) (λ θ → f (m , θ)) (e m) (λ θ → ep (m , θ))
  errors (challenge C k) f (a , e) ep = a , λ c → errors (k c) (λ θ → f (c , θ)) (e c) (λ θ → ep (c , θ))

  -- Budgets add along the composition.
  Within-⊕ : ∀ s f ec ep Bc Bp → 0ℚ ≤ Bp → Within s ec Bc → (∀ θ x → Within (f θ x) (ep θ x) Bp) →
    Within (Interaction s f) (errors s f ec ep) (Bc ℚ.+ Bp)
  Within-⊕ done f ec ep Bc Bp 0≤Bp w wp = sum-nonneg w 0≤Bp , λ x → Within-weaken (f tt x) (ep tt x) (le Bc Bp w) (wp tt x)
    where
    le : ∀ a b → 0ℚ ≤ a → b ≤ a ℚ.+ b
    le a b 0≤a = QP.≤-trans (QP.≤-reflexive (P.sym (QP.+-identityˡ b))) (QP.+-monoˡ-≤ b 0≤a)
  Within-⊕ (send M k) f (a , ec) ep Bc Bp 0≤Bp (b , w) wp =
    sum-nonneg b 0≤Bp , λ m → Within-⊕ (k m) (λ θ → f (m , θ)) (ec m) (λ θ → ep (m , θ)) Bc Bp 0≤Bp (w m) (λ θ → wp (m , θ))
  Within-⊕ (challenge C k) f (a , ec) ep Bc Bp 0≤Bp (b , w) wp =
    sum-nonneg b 0≤Bp , λ c → P.subst (Within (Interaction (k c) (λ θ → f (c , θ))) (errors (k c) (λ θ → f (c , θ)) (ec c) (λ θ → ep (c , θ))))
      (re Bc a Bp) (Within-⊕ (k c) (λ θ → f (c , θ)) (ec c) (λ θ → ep (c , θ)) (Bc ℚ.- a) Bp 0≤Bp (w c) (λ θ → wp (c , θ)))
    where
    re : ∀ x e y → (x ℚ.- e) ℚ.+ y ≡ (x ℚ.+ y) ℚ.- e
    re = solve-∀

module _ {X W : Set} where

  -- Commit phase: Definition 8 condition 2 and Definition 9 condition 1,
  -- with error e(node) at each challenge.
  CommitTree : ∀ s → Label CState s → Label ℚ s → Law s → Set
  CommitTree s σ e l = PreservesBy (λ c → not (is-cheating c)) s σ e l

  -- Prove phase: Definition 8 condition 4 and Definition 9 condition 3,
  -- with g = [legit commitment and valid extracted witness].
  ProveTree : ∀ s → Label PState s → Label ℚ s → Law s → Bool → Set
  ProveTree done σ e l g = ⊤
  ProveTree (send M k) (a , σ) (_ , e) l g =
    (is-doomed a ≡ true → ∀ m → is-doomed (here (k m) (σ m)) ≡ true) × (∀ m → ProveTree (k m) (σ m) (e m) (l m) g)
  ProveTree (challenge C k) (a , σ) (ε , e) ((n , d , pick) , l) g =
    (0ℚ ≤ ε) ×
    (is-doomed a ≡ true → Pr (weights d) (λ i → not (is-doomed (here (k (pick i)) (σ (pick i)))) ∧ not g) ≤ ε) ×
    (∀ c → ProveTree (k c) (σ c) (e c) (l c) g)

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
    all-safe : ∀ s σ e l → ProveTree s σ e l true → PreservesBy (λ b → b) s (mapL s (λ q → is-doomed q ∨ true) σ) e l
    all-safe done σ e l _ = tt
    all-safe (send M k) (a , σ) (_ , e) l (_ , ps) =
      (λ _ m → P.trans (here-map (k m) _ (σ m)) (BP.∨-zeroʳ _)) , λ m → all-safe (k m) (σ m) (e m) (l m) (ps m)
    all-safe (challenge C k) (a , σ) (ε , e) ((n , d , pick) , l) (0≤ε , _ , ps) =
      (λ _ → QP.≤-trans (QP.≤-reflexive (P.trans (Pr-cong d (λ i → P.cong not (P.trans (here-map (k (pick i)) _ (σ (pick i))) (BP.∨-zeroʳ _)))) (Pr-false d))) 0≤ε) ,
      λ c → all-safe (k c) (σ c) (e c) (l c) (ps c)

    doom : ∀ s σ e l → ProveTree s σ e l false → PreservesBy (λ b → b) s (mapL s (λ q → is-doomed q ∨ false) σ) e l
    doom done σ e l _ = tt
    doom (send M k) (a , σ) (_ , e) l (keep , ps) =
      (λ h m → P.trans (here-map (k m) _ (σ m)) (P.trans (BP.∨-identityʳ _) (keep (P.trans (P.sym (BP.∨-identityʳ _)) h) m))) ,
      λ m → doom (k m) (σ m) (e m) (l m) (ps m)
    doom (challenge C k) (a , σ) (ε , e) ((n , d , pick) , l) (_ , esc , ps) =
      (λ h → QP.≤-trans (QP.≤-reflexive (Pr-cong d (λ i → P.trans (P.cong not (here-map (k (pick i)) _ (σ (pick i)))) (not-∨ _ false))))
                        (esc (P.trans (P.sym (BP.∨-identityʳ _)) h))) ,
      λ c → doom (k c) (σ c) (e c) (l c) (ps c)

  prove-preserves : ∀ s σ e l g → ProveTree s σ e l g → PreservesBy (λ b → b) s (mapL s (λ q → is-doomed q ∨ g) σ) e l
  prove-preserves s σ e l true pt = all-safe s σ e l pt
  prove-preserves s σ e l false pt = doom s σ e l pt

  -- The whole interaction keeps "safe".
  safe-preserves : ∀ s f σ ps (e : Transcript s → X → Bool) ec (ep : (θ : Transcript s) (x : X) → Label ℚ (f θ x)) l
    (l′ : (θ : Transcript s) (x : X) → Law (f θ x)) →
    CommitTree s σ ec l →
    (∀ θ x → final s σ θ ≡ trashed → here (f θ x) (ps θ x) ≡ doomed) →
    (∀ θ x → final s σ θ ≡ legit → here (f θ x) (ps θ x) ≡ alive → e θ x ≡ true) →
    (∀ θ x → ProveTree (f θ x) (ps θ x) (ep θ x) (l′ θ x) (is-legit (final s σ θ) ∧ e θ x)) →
    PreservesBy (λ b → b) (Interaction s f) (safe s f σ ps e) (errors s f ec ep) (laws s f l l′)
  safe-preserves done f σ ps e ec ep l l′ _ trash lg pt = arrive , λ x → prove-preserves (f tt x) (ps tt x) (ep tt x) (l′ tt x) _ (pt tt x)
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
  safe-preserves (send M k) f (a , σ) ps e (_ , ec) ep l l′ (keep , cs) trash lg pt =
    (λ h m → P.trans (here-safe (k m) (λ θ → f (m , θ)) (σ m) (λ θ → ps (m , θ)) (λ θ → e (m , θ))) (keep h m)) ,
    λ m → safe-preserves (k m) (λ θ → f (m , θ)) (σ m) (λ θ → ps (m , θ)) (λ θ → e (m , θ)) (ec m) (λ θ → ep (m , θ)) (l m) (λ θ → l′ (m , θ)) (cs m)
            (λ θ → trash (m , θ)) (λ θ → lg (m , θ)) (λ θ → pt (m , θ))
  safe-preserves (challenge C k) f (a , σ) ps e (ε , ec) ep ((n , d , pick) , l) l′ (esc , cs) trash lg pt =
    (λ h → QP.≤-trans (QP.≤-reflexive (Pr-cong d (λ i → P.cong not (here-safe (k (pick i)) _ (σ (pick i)) _ _)))) (esc h)) ,
    λ c → safe-preserves (k c) (λ θ → f (c , θ)) (σ c) (λ θ → ps (c , θ)) (λ θ → e (c , θ)) (ec c) (λ θ → ep (c , θ)) (l c) (λ θ → l′ (c , θ)) (cs c)
            (λ θ → trash (c , θ)) (λ θ → lg (c , θ)) (λ θ → pt (c , θ))

  ------------------------------------------------------------------------
  -- Definitions 8–9 with per-round errors and a hash-failure event.

  record RBRKnowledgeBy (sc : Spec) (sp : Transcript sc → X → Spec) (lc : Law sc) (lp : (θ : Transcript sc) (x : X) → Law (sp θ x))
    (valid : W → X → Bool) (verify : Transcript (Interaction sc sp) → Bool) : Set where
    field
      cstate : Label CState sc
      pstate : (θ : Transcript sc) (x : X) → Label PState (sp θ x)
      extract : Transcript sc → Maybe W
      -- Round errors of the commit and prove phases.
      cerr : Label ℚ sc
      perr : (θ : Transcript sc) (x : X) → Label ℚ (sp θ x)
      -- Transcripts on which a hash-related failure occurred (e.g. a
      -- collision or an inconsistent oracle answer used by the prover).
      -- Outside this event a doomed final state rejects.
      hash-bad : Transcript (Interaction sc sp) → Bool
      -- Definition 8.
      initial : here sc cstate ≡ legit
      arrival-trashed : ∀ θ x → final sc cstate θ ≡ trashed → here (sp θ x) (pstate θ x) ≡ doomed
      arrival-cheating : ∀ θ x → final sc cstate θ ≡ cheating → here (sp θ x) (pstate θ x) ≡ alive
      rejects : ∀ t → let r = parts sc sp t in
        final (sp (proj₁ r) (proj₁ (proj₂ r))) (pstate (proj₁ r) (proj₁ (proj₂ r))) (proj₂ (proj₂ r)) ≡ doomed →
        hash-bad t ≡ false → verify t ≡ false
      -- Definition 8.2 and 9.1.
      commit-phase : CommitTree sc cstate cerr lc
      -- Definition 9.2.
      arrival-legit : ∀ θ x → final sc cstate θ ≡ legit →
        (here (sp θ x) (pstate θ x) ≡ alive → maybe (λ w → valid w x) false (extract θ) ≡ true) ×
        (maybe (λ w → valid w x) false (extract θ) ≡ true → here (sp θ x) (pstate θ x) ≡ alive)
      -- Definition 8.4 and 9.3.
      prove-phase : ∀ θ x → ProveTree (sp θ x) (pstate θ x) (perr θ x) (lp θ x)
        (is-legit (final sc cstate θ) ∧ maybe (λ w → valid w x) false (extract θ))

  module BoundBy {sc sp lc lp valid verify} (K : RBRKnowledgeBy sc sp lc lp valid verify) where
    open RBRKnowledgeBy K

    extracted : Transcript sc → X → Bool
    extracted θ x = maybe (λ w → valid w x) false (extract θ)

    -- Accepted, but the commitment is not legit or extraction fails.
    fails : Transcript (Interaction sc sp) → Bool
    fails t = let r = parts sc sp t in verify t ∧ not (is-legit (final sc cstate (proj₁ r)) ∧ extracted (proj₁ r) (proj₁ (proj₂ r)))

    private
      S = safe sc sp cstate pstate extracted

      -- [fails] ≤ [the safe label was left] + [hash failure].
      leaf : ∀ t → indicator (fails t) ≤ indicator (not (final (Interaction sc sp) S t)) ℚ.+ indicator (hash-bad t)
      leaf t with hash-bad t in hb
      ... | true = QP.≤-trans (ind-le1 (fails t)) (QP.≤-trans (QP.≤-reflexive (P.sym (QP.+-identityˡ 1ℚ))) (QP.+-monoˡ-≤ 1ℚ (ind-nonneg (not (final (Interaction sc sp) S t)))))
      ... | false = QP.≤-trans (core t hb) (QP.≤-reflexive (P.sym (QP.+-identityʳ _)))
        where
        core : ∀ t → hash-bad t ≡ false → indicator (fails t) ≤ indicator (not (final (Interaction sc sp) S t))
        core t hb rewrite final-safe sc sp cstate pstate extracted t with final (sp (proj₁ (parts sc sp t)) (proj₁ (proj₂ (parts sc sp t)))) (pstate (proj₁ (parts sc sp t)) (proj₁ (proj₂ (parts sc sp t)))) (proj₂ (proj₂ (parts sc sp t))) in fs
        ... | doomed rewrite rejects t fs hb = QP.≤-refl
        ... | alive with is-legit (final sc cstate (proj₁ (parts sc sp t))) ∧ extracted (proj₁ (parts sc sp t)) (proj₁ (proj₂ (parts sc sp t)))
        ...   | true rewrite BP.∧-zeroʳ (verify t) = QP.≤-refl
        ...   | false with verify t
        ...     | true = QP.≤-refl
        ...     | false = QP.nonNegative⁻¹ 1ℚ

    -- Pr[accept ∧ extraction fails] ≤ Bc + Bp + Pr[hash failure].
    knowledge-budget : ∀ Bc Bp → 0ℚ ≤ Bp → Within sc cerr Bc → (∀ θ x → Within (sp θ x) (perr θ x) Bp) →
      ∀ {A} (P̃ : Strategy (Interaction sc sp) A) →
      expect (Interaction sc sp) P̃ (laws sc sp lc lp) (λ t _ → indicator (fails t)) ≤
      (Bc ℚ.+ Bp) ℚ.+ expect (Interaction sc sp) P̃ (laws sc sp lc lp) (λ t _ → indicator (hash-bad t))
    knowledge-budget Bc Bp 0≤Bp wc wp P̃ = QP.≤-trans
      (expect-mono (Interaction sc sp) P̃ L (λ t _ → leaf t))
      (QP.≤-trans (QP.≤-reflexive (expect-+ (Interaction sc sp) P̃ L _ _))
        (QP.+-monoˡ-≤ _ (doomed-budget (λ b → b) (Interaction sc sp) S (errors sc sp cerr perr) (Bc ℚ.+ Bp) L
          (Within-⊕ sc sp cerr perr Bc Bp 0≤Bp wc wp)
          (safe-preserves sc sp cstate pstate extracted cerr perr lc lp commit-phase arrival-trashed (λ θ x l a → proj₁ (arrival-legit θ x l) a) prove-phase)
          (P.trans (here-safe sc sp cstate pstate extracted) (P.cong (λ c → not (is-cheating c)) initial)) P̃)))
      where L = laws sc sp lc lp

    -- With an assumed bound ε_H on Pr[hash-bad] (Theorem 1's ε_H; e.g.
    -- `DECSExtraction.Extractor.hash-sound`), the bound is constant.
    knowledge-budget-ε : ∀ Bc Bp εH → 0ℚ ≤ Bp → Within sc cerr Bc → (∀ θ x → Within (sp θ x) (perr θ x) Bp) →
      ∀ {A} (P̃ : Strategy (Interaction sc sp) A) →
      expect (Interaction sc sp) P̃ (laws sc sp lc lp) (λ t _ → indicator (hash-bad t)) ≤ εH →
      expect (Interaction sc sp) P̃ (laws sc sp lc lp) (λ t _ → indicator (fails t)) ≤ (Bc ℚ.+ Bp) ℚ.+ εH
    knowledge-budget-ε Bc Bp εH 0≤Bp wc wp P̃ hs = QP.≤-trans (knowledge-budget Bc Bp 0≤Bp wc wp P̃) (QP.+-monoʳ-≤ (Bc ℚ.+ Bp) hs)

  ------------------------------------------------------------------------
  -- The uniform, hash-free special case.

  record RBRKnowledge (ε : ℚ) (sc : Spec) (sp : Transcript sc → X → Spec) (lc : Law sc) (lp : (θ : Transcript sc) (x : X) → Law (sp θ x))
    (valid : W → X → Bool) (verify : Transcript (Interaction sc sp) → Bool) : Set where
    field
      cstate : Label CState sc
      pstate : (θ : Transcript sc) (x : X) → Label PState (sp θ x)
      extract : Transcript sc → Maybe W
      initial : here sc cstate ≡ legit
      arrival-trashed : ∀ θ x → final sc cstate θ ≡ trashed → here (sp θ x) (pstate θ x) ≡ doomed
      arrival-cheating : ∀ θ x → final sc cstate θ ≡ cheating → here (sp θ x) (pstate θ x) ≡ alive
      rejects : ∀ t → let r = parts sc sp t in
        final (sp (proj₁ r) (proj₁ (proj₂ r))) (pstate (proj₁ r) (proj₁ (proj₂ r))) (proj₂ (proj₂ r)) ≡ doomed → verify t ≡ false
      commit-phase : Preserves (λ c → not (is-cheating c)) ε sc cstate lc
      arrival-legit : ∀ θ x → final sc cstate θ ≡ legit →
        (here (sp θ x) (pstate θ x) ≡ alive → maybe (λ w → valid w x) false (extract θ) ≡ true) ×
        (maybe (λ w → valid w x) false (extract θ) ≡ true → here (sp θ x) (pstate θ x) ≡ alive)
      prove-phase : ∀ θ x → ProveTree (sp θ x) (pstate θ x) (constL (sp θ x) ε) (lp θ x)
        (is-legit (final sc cstate θ) ∧ maybe (λ w → valid w x) false (extract θ))

  budgeted : ∀ {ε sc sp lc lp valid verify} → RBRKnowledge ε sc sp lc lp valid verify → RBRKnowledgeBy sc sp lc lp valid verify
  budgeted {ε} {sc} {sp} K = record
    { cstate = cstate ; pstate = pstate ; extract = extract
    ; cerr = constL sc ε ; perr = λ θ x → constL (sp θ x) ε ; hash-bad = λ _ → false
    ; initial = initial ; arrival-trashed = arrival-trashed ; arrival-cheating = arrival-cheating
    ; rejects = λ t d _ → rejects t d
    ; commit-phase = preserves-const (λ c → not (is-cheating c)) sc cstate _ commit-phase
    ; arrival-legit = arrival-legit ; prove-phase = prove-phase }
    where open RBRKnowledge K

  module Bound {ε sc sp lc lp valid verify} (K : RBRKnowledge ε sc sp lc lp valid verify) where
    open BoundBy (budgeted K) public using (extracted; fails)

    knowledge-bound : ∀ rc rp → Rounds sc rc → (∀ θ x → Rounds (sp θ x) rp) → 0ℚ ≤ ε →
      ∀ {A} (P̃ : Strategy (Interaction sc sp) A) →
      expect (Interaction sc sp) P̃ (laws sc sp lc lp) (λ t _ → indicator (fails t)) ≤ ofℕ (rc N.+ rp) ℚ.* ε
    knowledge-bound rc rp rs₁ rs₂ 0≤ε P̃ = QP.≤-trans
      (BoundBy.knowledge-budget (budgeted K) (ofℕ rc ℚ.* ε) (ofℕ rp ℚ.* ε) (rε rp)
        (Within-const sc rc ε 0≤ε rs₁) (λ θ x → Within-const (sp θ x) rp ε 0≤ε (rs₂ θ x)) P̃)
      (QP.≤-reflexive (P.trans (P.cong ((ofℕ rc ℚ.* ε ℚ.+ ofℕ rp ℚ.* ε) ℚ.+_) (expect-const (Interaction sc sp) P̃ (laws sc sp lc lp) 0ℚ))
        (P.trans (QP.+-identityʳ _) (P.trans (P.sym (QP.*-distribʳ-+ ε (ofℕ rc) (ofℕ rp))) (P.cong (ℚ._* ε) (P.sym (ofℕ-+ rc rp)))))))
      where
      rε : ∀ r → 0ℚ ≤ ofℕ r ℚ.* ε
      rε r = QP.nonNegative⁻¹ _ {{QP.nonNeg*nonNeg⇒nonNeg (ofℕ r) {{ℚ.nonNegative (Probability.Rational.ofℕ-nonneg r)}} ε {{ℚ.nonNegative 0≤ε}}}}
        where import Probability.Rational
