{-# OPTIONS --safe --without-K #-}
-- Round-by-round soundness over interaction trees: the doomed-state bound.
--
-- A state function labels every node of the interaction tree (every
-- partial transcript) with a state (`Label`). A predicate `doomed` on
-- states is preserved round by round (`Preserves`) when
--   * a prover message never leaves doom, and
--   * at a challenge node in doom, the challenge leaves doom with
--     probability at most ε.
-- `doomed-bound`: if the root is doomed and every path has at most r
-- challenges (`Rounds`), then for every prover strategy the final
-- transcript leaves doom with probability at most r·ε. This is the
-- union-bound core of round-by-round soundness (Canetti et al., "Fiat–
-- Shamir: from practice to theory", STOC 2019, Definition 5.1 and
-- Claim 5.4; ePrint 2026/2880, Definitions 8–9).
module SmallWood.RoundByRound where

open import Data.Nat.Base as N using (ℕ; zero; suc)
open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _≤_)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Probability.Rational using (Distribution; weights; nonneg; normalized; E; E-mono; Pr; indicator; ofℕ; ofℕ-nonneg)
open import SmallWood.Interaction using (Spec; done; send; challenge; Transcript; Strategy)
open import SmallWood.Probability using (Law; expect)
open import SmallWood.Statistical using (E-shift; expect-bounded)

Label : Set → Spec → Set
Label S done = S
Label S (send M k) = S × ((m : M) → Label S (k m))
Label S (challenge C k) = S × ((c : C) → Label S (k c))

here : ∀ {S} s → Label S s → S
here done σ = σ
here (send M k) (a , _) = a
here (challenge C k) (a , _) = a

-- The state of a complete transcript.
final : ∀ {S} s → Label S s → Transcript s → S
final done σ tt = σ
final (send M k) (_ , σ) (m , t) = final (k m) (σ m) t
final (challenge C k) (_ , σ) (c , t) = final (k c) (σ c) t

-- At most r challenges on every path.
Rounds : Spec → ℕ → Set
Rounds done r = ⊤
Rounds (send M k) r = ∀ m → Rounds (k m) r
Rounds (challenge C k) zero = ⊥
Rounds (challenge C k) (suc r) = ∀ c → Rounds (k c) r

module _ {S : Set} (doomed : S → Bool) (ε : ℚ) where

  Preserves : ∀ s → Label S s → Law s → Set
  Preserves done σ l = ⊤
  Preserves (send M k) (a , σ) l =
    (doomed a ≡ true → ∀ m → doomed (here (k m) (σ m)) ≡ true) × (∀ m → Preserves (k m) (σ m) (l m))
  Preserves (challenge C k) (a , σ) ((n , d , pick) , l) =
    (doomed a ≡ true → Pr (weights d) (λ i → not (doomed (here (k (pick i)) (σ (pick i))))) ≤ ε) ×
    (∀ c → Preserves (k c) (σ c) (l c))

  -- The probability of ending outside doom.
  escape : ∀ s {A} → Strategy s A → Label S s → Law s → ℚ
  escape s p σ l = expect s p l (λ t _ → indicator (not (doomed (final s σ t))))

  private
    ind-bounded : ∀ b → (0ℚ ≤ indicator b) × (indicator b ≤ 1ℚ)
    ind-bounded true = QP.nonNegative⁻¹ 1ℚ , QP.≤-refl
    ind-bounded false = QP.≤-refl , QP.nonNegative⁻¹ 1ℚ

    rε-nonneg : ∀ r → 0ℚ ≤ ε → 0ℚ ≤ ofℕ r ℚ.* ε
    rε-nonneg r 0≤ε = QP.nonNegative⁻¹ _ {{QP.nonNeg*nonNeg⇒nonNeg (ofℕ r) {{ℚ.nonNegative (ofℕ-nonneg r)}} ε {{ℚ.nonNegative 0≤ε}}}}

    suc-ε : ∀ r → ε ℚ.+ ofℕ r ℚ.* ε ≡ ofℕ (suc r) ℚ.* ε
    suc-ε r = re ε (ofℕ r)
      where
      re : ∀ e x → e ℚ.+ x ℚ.* e ≡ (1ℚ ℚ.+ x) ℚ.* e
      re = solve-∀

  doomed-bound : ∀ s r → Rounds s r → 0ℚ ≤ ε → ∀ σ l → Preserves s σ l → doomed (here s σ) ≡ true →
    ∀ {A} (p : Strategy s A) → escape s p σ l ≤ ofℕ r ℚ.* ε
  doomed-bound done r _ 0≤ε σ l _ dm a rewrite dm = rε-nonneg r 0≤ε
  doomed-bound (send M k) r rs 0≤ε (a , σ) l (keep , ps) dm (m , p) =
    doomed-bound (k m) r (rs m) 0≤ε (σ m) (l m) (ps m) (keep dm m) p
  doomed-bound (challenge C k) (suc r) rs 0≤ε (a , σ) ((n , d , pick) , l) (esc , ps) dm p = begin
    E (weights d) (λ i → escape (k (pick i)) (p (pick i)) (σ (pick i)) (l (pick i)))
      ≤⟨ E-mono (nonneg d) (λ i → split i (doomed (here (k (pick i)) (σ (pick i)))) P.refl) ⟩
    E (weights d) (λ i → indicator (not (doomed (here (k (pick i)) (σ (pick i))))) ℚ.+ ofℕ r ℚ.* ε)
      ≡⟨ E-shift d _ (ofℕ r ℚ.* ε) ⟩
    Pr (weights d) (λ i → not (doomed (here (k (pick i)) (σ (pick i))))) ℚ.+ ofℕ r ℚ.* ε
      ≤⟨ QP.+-monoˡ-≤ (ofℕ r ℚ.* ε) (esc dm) ⟩
    ε ℚ.+ ofℕ r ℚ.* ε
      ≡⟨ suc-ε r ⟩
    ofℕ (suc r) ℚ.* ε ∎
    where
    open QP.≤-Reasoning
    -- Below a doomed child the IH applies; otherwise the escape
    -- probability is at most 1.
    split : ∀ i b → doomed (here (k (pick i)) (σ (pick i))) ≡ b →
      escape (k (pick i)) (p (pick i)) (σ (pick i)) (l (pick i)) ≤ indicator (not b) ℚ.+ ofℕ r ℚ.* ε
    split i true e = QP.≤-trans (doomed-bound (k (pick i)) r (rs (pick i)) 0≤ε (σ (pick i)) (l (pick i)) (ps (pick i)) e (p (pick i)))
                                (QP.≤-reflexive (P.sym (QP.+-identityˡ _)))
    split i false e = QP.≤-trans (proj₂ (expect-bounded (k (pick i)) (p (pick i)) (l (pick i)) (λ t _ → ind-bounded (not (doomed (final (k (pick i)) (σ (pick i)) t))))))
      (QP.≤-trans (QP.≤-reflexive (P.sym (QP.+-identityʳ 1ℚ))) (QP.+-monoʳ-≤ 1ℚ (rε-nonneg r 0≤ε)))

------------------------------------------------------------------------
-- Per-round error budgets.
--
-- Each challenge node has its own error (a `Label ℚ`). `Within s e B`:
-- every path's errors sum to at most B. Then a doomed root escapes with
-- probability at most B (`doomed-budget`), which is tighter than r·max ε
-- when the rounds have different errors.

Within : ∀ s → Label ℚ s → ℚ → Set
Within done e B = 0ℚ ≤ B
Within (send M k) (_ , e) B = (0ℚ ≤ B) × (∀ m → Within (k m) (e m) B)
Within (challenge C k) (ε , e) B = (0ℚ ≤ B) × (∀ c → Within (k c) (e c) (B ℚ.- ε))

Within-nonneg : ∀ s e B → Within s e B → 0ℚ ≤ B
Within-nonneg done e B w = w
Within-nonneg (send M k) (_ , e) B w = proj₁ w
Within-nonneg (challenge C k) (ε , e) B w = proj₁ w

Within-weaken : ∀ s e {B B′} → B ≤ B′ → Within s e B → Within s e B′
Within-weaken done e le w = QP.≤-trans w le
Within-weaken (send M k) (_ , e) le (b , w) = QP.≤-trans b le , λ m → Within-weaken (k m) (e m) le (w m)
Within-weaken (challenge C k) (ε , e) {B} {B′} le (b , w) =
  QP.≤-trans b le , λ c → Within-weaken (k c) (e c) (QP.+-monoˡ-≤ (ℚ.- ε) le) (w c)

-- The same error at every node.
constL : ∀ {A : Set} s → A → Label A s
constL done a = a
constL (send M k) a = a , λ m → constL (k m) a
constL (challenge C k) a = a , λ c → constL (k c) a

-- r rounds of error ε fit the budget r·ε.
Within-const : ∀ s r ε → 0ℚ ≤ ε → Rounds s r → Within s (constL s ε) (ofℕ r ℚ.* ε)
Within-const done r ε 0≤ε _ = rε r
  where
  rε : ∀ r → 0ℚ ≤ ofℕ r ℚ.* ε
  rε r = QP.nonNegative⁻¹ _ {{QP.nonNeg*nonNeg⇒nonNeg (ofℕ r) {{ℚ.nonNegative (ofℕ-nonneg r)}} ε {{ℚ.nonNegative 0≤ε}}}}
Within-const (send M k) r ε 0≤ε rs =
  QP.nonNegative⁻¹ _ {{QP.nonNeg*nonNeg⇒nonNeg (ofℕ r) {{ℚ.nonNegative (ofℕ-nonneg r)}} ε {{ℚ.nonNegative 0≤ε}}}} ,
  λ m → Within-const (k m) r ε 0≤ε (rs m)
Within-const (challenge C k) (suc r) ε 0≤ε rs =
  QP.nonNegative⁻¹ _ {{QP.nonNeg*nonNeg⇒nonNeg (ofℕ (suc r)) {{ℚ.nonNegative (ofℕ-nonneg (suc r))}} ε {{ℚ.nonNegative 0≤ε}}}} ,
  λ c → P.subst (Within (k c) (constL (k c) ε)) (re (ofℕ r) ε) (Within-const (k c) r ε 0≤ε (rs c))
  where
  re : ∀ x e → x ℚ.* e ≡ (1ℚ ℚ.+ x) ℚ.* e ℚ.- e
  re = solve-∀

module _ {S : Set} (doomed : S → Bool) where

  PreservesBy : ∀ s → Label S s → Label ℚ s → Law s → Set
  PreservesBy done σ e l = ⊤
  PreservesBy (send M k) (a , σ) (_ , e) l =
    (doomed a ≡ true → ∀ m → doomed (here (k m) (σ m)) ≡ true) × (∀ m → PreservesBy (k m) (σ m) (e m) (l m))
  PreservesBy (challenge C k) (a , σ) (ε , e) ((n , d , pick) , l) =
    (doomed a ≡ true → Pr (weights d) (λ i → not (doomed (here (k (pick i)) (σ (pick i))))) ≤ ε) ×
    (∀ c → PreservesBy (k c) (σ c) (e c) (l c))

  private
    ind-bounded′ : ∀ b → (0ℚ ≤ indicator b) × (indicator b ≤ 1ℚ)
    ind-bounded′ true = QP.nonNegative⁻¹ 1ℚ , QP.≤-refl
    ind-bounded′ false = QP.≤-refl , QP.nonNegative⁻¹ 1ℚ

  doomed-budget : ∀ s σ e B l → Within s e B → PreservesBy s σ e l → doomed (here s σ) ≡ true →
    ∀ {A} (p : Strategy s A) → escape doomed 0ℚ s p σ l ≤ B
  doomed-budget done σ e B l w _ dm a rewrite dm = w
  doomed-budget (send M k) (a , σ) (_ , e) B l w (keep , ps) dm (m , p) =
    doomed-budget (k m) (σ m) (e m) B (l m) (proj₂ w m) (ps m) (keep dm m) p
  doomed-budget (challenge C k) (a , σ) (ε , e) B ((n , d , pick) , l) (_ , w) (esc , ps) dm p = begin
    E (weights d) (λ i → escape doomed 0ℚ (k (pick i)) (p (pick i)) (σ (pick i)) (l (pick i)))
      ≤⟨ E-mono (nonneg d) (λ i → split i (doomed (here (k (pick i)) (σ (pick i)))) P.refl) ⟩
    E (weights d) (λ i → indicator (not (doomed (here (k (pick i)) (σ (pick i))))) ℚ.+ (B ℚ.- ε))
      ≡⟨ E-shift d _ (B ℚ.- ε) ⟩
    Pr (weights d) (λ i → not (doomed (here (k (pick i)) (σ (pick i))))) ℚ.+ (B ℚ.- ε)
      ≤⟨ QP.+-monoˡ-≤ (B ℚ.- ε) (esc dm) ⟩
    ε ℚ.+ (B ℚ.- ε)
      ≡⟨ re ε B ⟩
    B ∎
    where
    open QP.≤-Reasoning
    re : ∀ ε B → ε ℚ.+ (B ℚ.- ε) ≡ B
    re = solve-∀
    split : ∀ i b → doomed (here (k (pick i)) (σ (pick i))) ≡ b →
      escape doomed 0ℚ (k (pick i)) (p (pick i)) (σ (pick i)) (l (pick i)) ≤ indicator (not b) ℚ.+ (B ℚ.- ε)
    split i true h = QP.≤-trans (doomed-budget (k (pick i)) (σ (pick i)) (e (pick i)) (B ℚ.- ε) (l (pick i)) (w (pick i)) (ps (pick i)) h (p (pick i)))
                                (QP.≤-reflexive (P.sym (QP.+-identityˡ _)))
    split i false h = QP.≤-trans (proj₂ (expect-bounded (k (pick i)) (p (pick i)) (l (pick i)) (λ t _ → ind-bounded′ (not (doomed (final (k (pick i)) (σ (pick i)) t))))))
      (QP.≤-trans (QP.≤-reflexive (P.sym (QP.+-identityʳ 1ℚ))) (QP.+-monoʳ-≤ 1ℚ (Within-nonneg (k (pick i)) (e (pick i)) (B ℚ.- ε) (w (pick i)))))

module _ {S : Set} (doomed : S → Bool) where

  -- A uniform error is a constant label.
  preserves-const : ∀ {ε} s σ l → Preserves doomed ε s σ l → PreservesBy doomed s σ (constL s ε) l
  preserves-const done σ l _ = tt
  preserves-const (send M k) (a , σ) l (keep , ps) = keep , λ m → preserves-const (k m) (σ m) (l m) (ps m)
  preserves-const (challenge C k) (a , σ) ((n , d , pick) , l) (esc , ps) = esc , λ c → preserves-const (k c) (σ c) (l c) (ps c)

