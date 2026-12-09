{-# OPTIONS --safe --without-K #-}
-- SmallWood-MPCS (ePrint 2026/2880, Fig. 9) over an abstract DECS, and its
-- completeness as a commit-and-prove system.
--
-- The commitment is the LCS commitment of `SmallWood.LCS` with an
-- unrestricted mask M. A statement (v_l, v_r, v) claims the rank-one
-- evaluation Σⱼ v_r[j]·Σᵣ v_l[r]·W[r][j] = v; with v_l, v_r from
-- Equation (6) this is w̃(r) = v.
--   * P sends δ = ⟨M(Ω), v_r⟩; V sends γ;
--   * P sends Q = M + γ·Q′ with Q′ = Σᵣ v_l[r]·Pᵣ; V checks
--     ⟨Q(Ω), v_r⟩ = δ + γ·v;
--   * V sends points E; P opens the DECS at E; V checks each opening and
--     Q(e) = M(e) + γ·Σᵣ v_l[r]·Pᵣ(e).
-- `prove-complete`: the honest prover is accepted. The rows Pᵣ take the
-- values of W on Ω (`SmallWood.LCS.row-at`); the rest is linearity of
-- evaluation. Binding, hiding and soundness (Theorem 5) are not used.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Vec.Base using (Vec; _++_)
open import Relation.Binary.Definitions using (Decidable)
import Polynomial.Newton
module SmallWood.MPCS {ℓ} (K : CommutativeRing 0ℓ ℓ) (_≟_ : Decidable (CommutativeRing._≈_ K))
  (n s₀ s′ : ℕ) (Ω : Vec (CommutativeRing.Carrier K) (suc s₀)) (Ω′ : Vec (CommutativeRing.Carrier K) s′)
  (units : Polynomial.Newton.Units K (Ω ++ Ω′)) (units-Ω : Polynomial.Newton.Units K Ω) where

import Data.Nat.Base as N
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using ([]; _∷_; lookup; map)
import Data.Vec.Properties as VecP
open import Data.List.Base as List using (List)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Decidable using (does; yes; no)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import SmallWood.Interaction using (Spec; send; challenge; done; Strategy; Transcript; Reduction; Complete; Run)
open import SmallWood.Commitment using (Scheme; CommitProve; Opens)
import SmallWood.LCS K _≟_ n s₀ s′ Ω Ω′ units units-Ω as LCS
open LCS using (s; dP; dQ; Matrix; psum; psum-eval; DecsData; Evaluations; evaluations)

open CommutativeRing K
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+; ∑-comm)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)
open import Polynomial.Dense K using (Poly; eval; addP; scale; pad; pad-eval)
open import Polynomial.DenseLaws K using (add-eval; scale-eval)

-- (v_l, v_r, v).
Stmt : Set
Stmt = Vec Carrier n × Vec Carrier s × Carrier

-- ⟨v_l ⊗ v_r, W⟩.
rank-one : Vec Carrier n → Vec Carrier s → Matrix s → Carrier
rank-one vl vr W = sum (λ j → lookup vr j * sum (λ r → lookup vl r * lookup (lookup W r) j))

Rel : Stmt → Matrix s → Set ℓ
Rel (vl , vr , v) W = rank-one vl vr W ≈ v

-- ⟨f(Ω), v_r⟩.
weighted : Vec Carrier s → (Carrier → Carrier) → Carrier
weighted vr f = sum (λ j → lookup vr j * f (lookup Ω j))

-- Q′ = Σᵣ v_l[r]·Pᵣ, of degree ≤ dQ.
combined : Vec Carrier n → Vec (Poly dP) n → Poly dQ
combined vl Ps = pad (NP.m≤n+m dP s₀) (psum (λ r → scale (lookup vl r) (lookup Ps r)))

combined-eval : ∀ vl Ps x → eval (combined vl Ps) x ≈ sum (λ r → lookup vl r * eval (lookup Ps r) x)
combined-eval vl Ps x = trans (pad-eval (NP.m≤n+m dP s₀) (psum (λ r → scale (lookup vl r) (lookup Ps r))) x) (trans (psum-eval (λ r → scale (lookup vl r) (lookup Ps r)) x)
  (sum-cong-≋ (λ r → scale-eval (lookup vl r) (lookup Ps r) x)))

module _ {RandD : Set} (decs : Scheme DecsData RandD Carrier Evaluations)
  (decs-meaning : ∀ d e → Scheme.answer decs d e ≡ evaluations d e) where

  private module D = Scheme decs
  open LCS.Protocol decs decs-meaning using (rows; row-at; State)

  Rand : Set
  Rand = Matrix s′ × Poly dQ × RandD

  commit : Matrix s → Rand → D.Com × State
  commit W (R , M , ρ) = let Ps = rows W R ; cs = D.commit (Ps , M) ρ in proj₁ cs , (Ps , M , proj₂ cs)

  spec : Stmt × D.Com → Spec
  spec _ = send Carrier λ _ → challenge Carrier λ _ → send (Poly dQ) λ _ →
           challenge (List Carrier) λ _ → send (List (Evaluations × D.Proof)) λ _ → done

  prover : (y : Stmt × D.Com) → Matrix s × State → Strategy (spec y) ⊤
  prover ((vl , vr , v) , _) (_ , Ps , M , st) =
    weighted vr (eval M) , λ γ → addP M (scale γ (combined vl Ps)) , λ E → List.map (D.reveal st) E , tt

  opened : Vec Carrier n → Carrier → Poly dQ → D.Com → Carrier → Evaluations × D.Proof → Bool
  opened vl γ Q c e o =
    D.check c e (proj₁ o) (proj₂ o) ∧
    does (eval Q e ≟ (proj₂ (proj₁ o) + γ * sum (λ r → lookup vl r * lookup (proj₁ (proj₁ o)) r)))

  openings : Vec Carrier n → Carrier → Poly dQ → D.Com → List Carrier → List (Evaluations × D.Proof) → Bool
  openings vl γ Q c List.[] List.[] = true
  openings vl γ Q c (e List.∷ E) (o List.∷ os) = opened vl γ Q c e o ∧ openings vl γ Q c E os
  openings vl γ Q c _ _ = false

  verify : (y : Stmt × D.Com) → Transcript (spec y) → Bool
  verify ((vl , vr , v) , c) (δ , γ , Q , E , os , tt) =
    does (weighted vr (eval Q) ≟ (δ + γ * v)) ∧ openings vl γ Q c E os

  prove : Reduction (Stmt × D.Com) (Matrix s × State) Bool ⊤
  prove = record { spec = spec ; prover = prover ; verify = λ y t → verify y t }

  ------------------------------------------------------------------------
  -- Completeness.

  private
    accept : ∀ {u v} → u ≈ v → does (u ≟ v) ≡ true
    accept {u} {v} h with u ≟ v
    ... | yes _ = P.refl
    ... | no ne = Data.Empty.⊥-elim (ne h)
      where import Data.Empty

    swap : ∀ a b c → a * (b * c) ≈ b * (a * c)
    swap a b c = trans (sym (*-assoc a b c)) (trans (*-cong (*-comm a b) refl) (*-assoc b a c))

  -- ⟨Q(Ω), v_r⟩ = δ + γ·⟨v_l ⊗ v_r, W⟩.
  weighted-identity : ∀ vl vr W R M γ →
    weighted vr (eval (addP M (scale γ (combined vl (rows W R))))) ≈ weighted vr (eval M) + γ * rank-one vl vr W
  weighted-identity vl vr W R M γ = begin
    sum (λ j → lookup vr j * eval (addP M (scale γ (combined vl Ps))) (lookup Ω j))
      ≈⟨ sum-cong-≋ (λ j → trans (*-cong refl (trans (add-eval M (scale γ (combined vl Ps)) (lookup Ω j)) (+-cong refl (trans (scale-eval γ (combined vl Ps) (lookup Ω j)) (*-cong refl (on-node j))))))
                                  (trans (distribˡ (lookup vr j) (eval M (lookup Ω j)) (γ * S j)) (+-cong refl (swap (lookup vr j) γ (S j))))) ⟩
    sum (λ j → lookup vr j * eval M (lookup Ω j) + γ * (lookup vr j * S j))
      ≈⟨ ∑-distrib-+ {s} (λ j → lookup vr j * eval M (lookup Ω j)) (λ j → γ * (lookup vr j * S j)) ⟩
    weighted vr (eval M) + sum (λ j → γ * (lookup vr j * S j))
      ≈⟨ +-cong refl (sym (*-distribˡ-sum {s} γ (λ j → lookup vr j * S j))) ⟩
    weighted vr (eval M) + γ * rank-one vl vr W ∎
    where
    Ps = rows W R
    S : Fin s → Carrier
    S j = sum (λ r → lookup vl r * lookup (lookup W r) j)
    on-node : ∀ j → eval (combined vl Ps) (lookup Ω j) ≈ S j
    on-node j = trans (combined-eval vl Ps (lookup Ω j)) (sum-cong-≋ (λ r → *-cong refl
      (trans (reflexive (P.cong (λ p → eval p (lookup Ω j)) (VecP.lookup-zipWith LCS.row r W R))) (row-at (lookup W r) (lookup R r) j))))

  prove-complete : Complete (λ yc ds → Rel (proj₁ yc) (proj₁ ds) × Opens commit (proj₂ yc) (proj₁ ds) (proj₂ ds))
                            (λ b _ → b ≡ true) prove
  prove-complete ((vl , vr , v) , c) (W , st) (rel , (R , M , ρ) , eq) t tt r = go c st eq t r
    where
    Ps = rows W R
    cm = D.commit (Ps , M) ρ

    f : Carrier → Carrier → Evaluations → Carrier
    f γ e o = proj₂ o + γ * sum (λ r → lookup vl r * lookup (proj₁ o) r)

    value : ∀ e → proj₁ (D.reveal (proj₂ cm) e) ≡ evaluations (Ps , M) e
    value e = P.trans (D.reveal-answer (Ps , M) ρ e) (decs-meaning (Ps , M) e)

    core : ∀ γ e → eval (addP M (scale γ (combined vl Ps))) e ≈ f γ e (proj₁ (D.reveal (proj₂ cm) e))
    core γ e = trans (add-eval M (scale γ (combined vl Ps)) e) (trans (+-cong refl (trans (scale-eval γ (combined vl Ps) e) (*-cong refl (trans (combined-eval vl Ps e)
      (sum-cong-≋ (λ r → *-cong refl (reflexive (P.sym (VecP.lookup-map r (λ p → eval p e) Ps)))))))))
      (sym (reflexive (P.cong (f γ e) (value e)))))

    opens : ∀ γ E → openings vl γ (addP M (scale γ (combined vl Ps))) (proj₁ cm) E (List.map (D.reveal (proj₂ cm)) E) ≡ true
    opens γ List.[] = P.refl
    opens γ (e List.∷ E) rewrite D.reveal-check (Ps , M) ρ e | accept (core γ e) | opens γ E = P.refl

    go : ∀ c st → commit W (R , M , ρ) ≡ (c , st) → ∀ t → Run (spec ((vl , vr , v) , c)) (prover ((vl , vr , v) , c) (W , st)) t tt →
      verify ((vl , vr , v) , c) t ≡ true
    go .(proj₁ cm) .(Ps , M , proj₂ cm) P.refl (.(weighted vr (eval M)) , γ , .(addP M (scale γ (combined vl Ps))) , E , .(List.map (D.reveal (proj₂ cm)) E) , tt)
      (P.refl , P.refl , P.refl , P.refl)
      rewrite accept {weighted vr (eval (addP M (scale γ (combined vl Ps))))} (trans (weighted-identity vl vr W R M γ) (+-cong refl (*-cong refl rel)))
      = opens γ E

  mpcs : CommitProve (Matrix s) Rand Stmt ℓ
  mpcs = record { commit = commit ; Rel = Rel ; prove = prove ; prove-complete = prove-complete }
