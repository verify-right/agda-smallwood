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
