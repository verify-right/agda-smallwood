{-# OPTIONS --safe --without-K #-}
-- Round-by-round soundness of the multilinear sum-check SC-IP
-- (`SmallWood.Sumcheck.Protocol`) relative to the witness
-- (ePrint 2026/2880, Definition 13; Lund–Fortnow–Karloff–Nisan, J. ACM
-- 39(4), 1992; Thaler, "Proofs, Arguments, and Zero-Knowledge", §4.2).
--
-- State after a prefix (`state`): the table T obtained by folding w with
-- the challenges so far, the current claim c, and whether every round
-- check so far held (`ok`). The state is alive iff ok and Σ T = c.
--   * The root is alive iff Σ w = x (the relation `Sum`).
--   * Prover messages do not change the state.
--   * Challenge round (`preserves`): if Σ T ≠ c but y₀ + y₁ = c, the true
--     half sums (s₀, s₁) differ from (y₀, y₁); the next state is alive iff
--     (1 − r)s₀ + r s₁ = (1 − r)y₀ + r y₁, i.e. r is a root of the nonzero
--     polynomial Δ₀ + X(Δ₁ − Δ₀), Δᵢ = sᵢ − yᵢ, of degree ≤ 1. With r
--     uniform on K (listed as c ∷ cs) this has probability ≤ 1/|K|
--     (`Polynomial.Roots.IntegralDomain.roots-bound`,
--     `Probability.DistinctCount.count-bound`, `SmallWood.Transition`).
--   * Complete transcripts (`alive-if-holds`): if the residual checks of
--     the SC-IP hold for (w, messages), the final state is alive.
-- `sound`: if Σ w ≠ x, every prover makes the residual checks hold with
-- probability at most n/|K|.
-- Assumptions: K finite, without zero divisors. Only the direction of
-- Definition 13 condition 2 needed for soundness (checks ⇒ alive) is
-- proved.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Sum.Base using (_⊎_)
open import Probability.Finite using (Finite)
module SmallWood.SumcheckSoundness {ℓ} (K : CommutativeRing 0ℓ ℓ) (FK : Finite (CommutativeRing.setoid K))
  (no-zero-divisors : let open CommutativeRing K in ∀ u w → u * w ≈ 0# → u ≈ 0# ⊎ w ≈ 0#)
  (ρ n : ℕ) where

import Data.Nat.Base as N
import Data.Nat.Properties as NP
open import Function.Base using (id; _∘_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool.Base using (Bool; true; false; not; _∧_)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base as Vec using (Vec; []; _∷_; _++_; map; replicate; zipWith; lookup)
import Data.Vec.Properties as VecP
open import Data.List.Base as List using (List; length)
open import Data.List.Relation.Unary.All as LAll using (All)
import Data.List.Relation.Unary.All.Properties as AllP
import Data.Vec.Relation.Unary.All as VAll
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Decidable using (Dec; yes; no; does; dec-true; dec-false; _×-dec_)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _≤_)
import Data.Rational.Properties as QP
open import Probability.Rational using (Distribution; weights; E; E-cong; E-scale; Pr; indicator; ofℕ; ofℕ-nonneg; ofℕ-suc-positive; uniform)
import Probability.FixedWeight as FW
open import Probability.DistinctCount using (count-bound)
open import SmallWood.Interaction using (Spec; done; send; challenge; Transcript; Strategy)
open import SmallWood.Probability using (Law; expect)
open import SmallWood.Statistical using (expect-mono)
open import SmallWood.RoundByRound using (Label; final; Rounds; Within; Within-const; PreservesBy; constL; doomed-budget)
import SmallWood.RoundByRound as RBR
open import SmallWood.KnowledgeSoundness using (PState; alive; doomed; is-doomed)
open import SmallWood.Transition using (listSampler; inv; uniform-list-bound)
open import SmallWood.Sumcheck K ρ
open import Polynomial.Dense K using (Poly; con; _▹_; eval)
open import Polynomial.Roots K using (Zero; module IntegralDomain)

open CommutativeRing K
open Finite FK using (_≟_; elements)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Ring ring using (-‿+-comm; -‿distribʳ-*; -‿distribˡ-*)
open import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup using (medial)
open Protocol n
open import SmallWood.SVCS K {Carrier} id
open import SmallWood.CBIP K {Carrier} id (size n) ρ

private
  -- (a + b) − (c + d) ≈ (a − c) + (b − d).
  sub-medial : ∀ a b c d → (a + b) - (c + d) ≈ (a - c) + (b - d)
  sub-medial a b c d = trans (+-cong refl (sym (-‿+-comm c d))) (medial a b (- c) (- d))

  -- u·a − u·c ≈ u·(a − c).
  sub-distrib : ∀ u a c → u * a - u * c ≈ u * (a - c)
  sub-distrib u a c = trans (+-cong refl (-‿distribʳ-* u c)) (sym (distribˡ u a (- c)))

  difference : ∀ r s₀ s₁ y₀ y₁ → ((1# - r) * s₀ + r * s₁) - ((1# - r) * y₀ + r * y₁) ≈ (s₀ - y₀) + r * ((s₁ - y₁) - (s₀ - y₀))
  difference r s₀ s₁ y₀ y₁ = begin
    ((1# - r) * s₀ + r * s₁) - ((1# - r) * y₀ + r * y₁)
      ≈⟨ sub-medial _ _ _ _ ⟩
    ((1# - r) * s₀ - (1# - r) * y₀) + (r * s₁ - r * y₁)
      ≈⟨ +-cong (sub-distrib (1# - r) s₀ y₀) (sub-distrib r s₁ y₁) ⟩
    (1# - r) * Δ₀ + r * Δ₁
      ≈⟨ +-cong (trans (distribʳ Δ₀ 1# (- r)) (+-cong (*-identityˡ Δ₀) (sym (-‿distribˡ-* r Δ₀)))) refl ⟩
    (Δ₀ - r * Δ₀) + r * Δ₁
      ≈⟨ +-assoc Δ₀ (- (r * Δ₀)) (r * Δ₁) ⟩
    Δ₀ + (- (r * Δ₀) + r * Δ₁)
      ≈⟨ +-cong refl (trans (+-comm _ _) (sub-distrib r Δ₁ Δ₀)) ⟩
    Δ₀ + r * (Δ₁ - Δ₀) ∎
    where
    Δ₀ = s₀ - y₀
    Δ₁ = s₁ - y₁

  halves : ∀ s₀ s₁ y₀ y₁ → (s₀ - y₀) + (s₁ - y₁) ≈ (s₀ + s₁) - (y₀ + y₁)
  halves s₀ s₁ y₀ y₁ = sym (sub-medial s₀ s₁ y₀ y₁)

  -- a − b ≈ 0 ⇔ a ≈ b.
  sub-zero : ∀ {a b} → a - b ≈ 0# → a ≈ b
  sub-zero {a} {b} h = trans (sym (trans (+-assoc a (- b) b) (trans (+-cong refl (-‿inverseˡ b)) (+-identityʳ a))))
    (trans (+-cong h refl) (+-identityˡ b))

  zero-sub : ∀ {a b} → a ≈ b → a - b ≈ 0#
  zero-sub {a} {b} h = trans (+-cong h refl) (-‿inverseʳ b)

  st : Bool → PState
  st true = alive
  st false = doomed

  alive-st : ∀ b → not (is-doomed (st b)) ≡ b
  alive-st true = P.refl
  alive-st false = P.refl

  -- Decisions respect ≈.
  dec-cong : ∀ {a c c′} → c ≈ c′ → does (a ≟ c) ≡ does (a ≟ c′)
  dec-cong {a} {c} {c′} e with a ≟ c | a ≟ c′
  ... | yes _ | yes _ = P.refl
  ... | no _ | no _ = P.refl
  ... | yes p | no q = ⊥-elim (q (trans p e))
  ... | no p | yes q = ⊥-elim (p (trans q (sym e)))

  Pr-false : ∀ {m} (d : Distribution m) → Pr (weights d) (λ _ → false) ≡ 0ℚ
  Pr-false d = P.trans (E-cong {w = weights d} (λ _ → P.refl) (λ _ → P.sym (QP.*-zeroˡ 0ℚ)))
    (P.trans (E-scale (weights d) 0ℚ (λ _ → 0ℚ)) (QP.*-zeroˡ (E (weights d) (λ _ → 0ℚ))))

  Pr-cong : ∀ {m} (d : Distribution m) {a b : Fin m → Bool} → (∀ i → a i ≡ b i) → Pr (weights d) a ≡ Pr (weights d) b
  Pr-cong d eq = E-cong {w = weights d} (λ _ → P.refl) (λ i → P.cong indicator (eq i))

------------------------------------------------------------------------
-- The state function.

y₀ y₁ : Vec Carrier 2 → Carrier
y₀ m = lookup m F.zero
y₁ m = lookup m (F.suc F.zero)

-- The claim for the next round, (1 − r)y₀ + r·y₁.
next : Vec Carrier 2 → Carrier → Carrier
next m r = (1# - r) * y₀ m + r * y₁ m

state : ∀ k → Vec Carrier (size k) → Carrier → Bool → Label PState (rounds (shape k))
state zero T c ok = st (ok ∧ does (vsum T ≟ c))
state (suc k) T c ok =
  st (ok ∧ does (vsum T ≟ c)) , λ m → st (ok ∧ does (vsum T ≟ c)) ,
  λ r → state k (fold r (take (size k) T) (drop (size k) T)) (next m r) (ok ∧ does ((y₀ m + y₁ m) ≟ c))

here-state : ∀ k T c ok → RBR.here (rounds (shape k)) (state k T c ok) ≡ st (ok ∧ does (vsum T ≟ c))
here-state zero T c ok = P.refl
here-state (suc k) T c ok = P.refl

state-cong : ∀ k T {c c′} ok → c ≈ c′ → ∀ t → final (rounds (shape k)) (state k T c ok) t ≡ final (rounds (shape k)) (state k T c′ ok) t
state-cong zero T ok e tt = P.cong (λ b → st (ok ∧ b)) (dec-cong e)
state-cong (suc k) T ok e (m , r , t) rewrite dec-cong {a = y₀ m + y₁ m} e = P.refl

------------------------------------------------------------------------
-- Round transitions.

module _ (c : Carrier) (cs : List Carrier) (all : c List.∷ cs ≡ elements) where

  -- r uniform on K at every round.
  law : ∀ k → Law (rounds (shape k))
  law zero = tt
  law (suc k) = λ m → listSampler c cs , λ r → law k

  -- 1/|K|.
  ε : ℚ
  ε = inv (length cs) ℚ.* ofℕ 1

  private
    0≤ε : 0ℚ ≤ ε
    0≤ε = QP.nonNegative⁻¹ _ {{QP.nonNeg*nonNeg⇒nonNeg (inv (length cs)) {{inv-nn}} (ofℕ 1) {{ℚ.nonNegative (ofℕ-nonneg 1)}}}}
      where inv-nn = QP.pos⇒nonNeg (inv (length cs)) {{QP.1/pos⇒pos (ofℕ (suc (length cs))) {{ofℕ-suc-positive (length cs)}}}}

    -- If the claim is false but y₀ + y₁ matches it, at most one r revives it.
    one-root : ∀ {k} (T : Vec Carrier (size (suc k))) cl m → ¬ vsum T ≈ cl → y₀ m + y₁ m ≈ cl →
      FW.count (λ r → does (vsum (fold r (take (size k) T) (drop (size k) T)) ≟ next m r)) (c List.∷ cs) N.≤ 1
    one-root {k} T cl m false-claim matched = P.subst (λ L → FW.count (λ r → does (vsum (fold r T₀ T₁) ≟ next m r)) L N.≤ 1) (P.sym all)
      (count-bound FK (λ r → vsum (fold r T₀ T₁) ≟ next m r)
        (λ rs dist evs → IntegralDomain.roots-bound no-zero-divisors p nonzero rs dist (LAll.map root evs)))
      where
      T₀ = take (size k) T
      T₁ = drop (size k) T
      s₀ = vsum T₀
      s₁ = vsum T₁
      Δ₀ = s₀ - y₀ m
      Δ₁ = s₁ - y₁ m
      p : Poly 1
      p = Δ₀ ▹ con (Δ₁ - Δ₀)
      root : ∀ {r} → vsum (fold r T₀ T₁) ≈ next m r → eval p r ≈ 0#
      root {r} h = trans (sym (difference r s₀ s₁ (y₀ m) (y₁ m))) (zero-sub (trans (sym (vsum-fold r T₀ T₁)) h))
      split : vsum T ≈ s₀ + s₁
      split = trans (reflexive (P.cong vsum (P.sym (take-drop (size k) T)))) (vsum-++ T₀ T₁)
      nonzero : Zero p → ⊥
      nonzero (z₀ , z₁) = false-claim (trans split (trans (sub-zero (trans (sym (halves s₀ s₁ (y₀ m) (y₁ m)))
        (trans (+-cong z₀ (trans (sub-zero z₁) z₀)) (+-identityʳ 0#)))) matched))

  preserves : ∀ k T cl ok → PreservesBy is-doomed (rounds (shape k)) (state k T cl ok) (constL (rounds (shape k)) ε) (law k)
  preserves zero T cl ok = tt
  preserves (suc k) T cl ok =
    (λ h m → h) ,
    λ m → (λ h → QP.≤-trans (QP.≤-reflexive (Pr-cong (uniform (length cs))
              (λ i → let r = List.lookup (c List.∷ cs) i ; o = ok ∧ does ((y₀ m + y₁ m) ≟ cl) in
                 P.trans (P.cong (λ q → not (is-doomed q)) (here-state k (fold r T₀ T₁) (next m r) o))
                   (alive-st (o ∧ does (vsum (fold r T₀ T₁) ≟ next m r)))))) (step ok m h)) ,
          λ r → preserves k (fold r T₀ T₁) (next m r) (ok ∧ does ((y₀ m + y₁ m) ≟ cl))
    where
    T₀ = take (size k) T
    T₁ = drop (size k) T
    step : ∀ o m → is-doomed (st (o ∧ does (vsum T ≟ cl))) ≡ true →
      Pr (weights (uniform (length cs))) (λ i → let r = List.lookup (c List.∷ cs) i in
        (o ∧ does ((y₀ m + y₁ m) ≟ cl)) ∧ does (vsum (fold r T₀ T₁) ≟ next m r)) ≤ ε
    step o m h with o | (y₀ m + y₁ m) ≟ cl | vsum T ≟ cl
    ... | false | _ | _ = QP.≤-trans (QP.≤-reflexive (Pr-false (uniform (length cs)))) 0≤ε
    ... | true | no _ | _ = QP.≤-trans (QP.≤-reflexive (Pr-false (uniform (length cs)))) 0≤ε
    ... | true | yes matched | no false-claim =
      uniform-list-bound (λ r → does (vsum (fold r T₀ T₁) ≟ next m r)) c cs (one-root {k} T cl m false-claim matched)

  rounds-n : ∀ k → Rounds (rounds (shape k)) k
  rounds-n zero = tt
  rounds-n (suc k) = λ m r → rounds-n k

------------------------------------------------------------------------
-- Residual checks that hold make the final state alive.

private
  round-ok : ∀ w M (φ : Vec Carrier (total (shape n))) c₀ e₀ e₁ → Check w M (round-check (φ , c₀) e₀ e₁) →
    dot e₀ M + dot e₁ M ≈ dot φ M + c₀
  round-ok w M φ c₀ e₀ e₁ h = begin
    S              ≈⟨ sym (trans (+-assoc S (- dot φ M) (dot φ M)) (trans (+-cong refl (-‿inverseˡ _)) (+-identityʳ S))) ⟩
    (S - dot φ M) + dot φ M  ≈⟨ +-cong (sym rhs) refl ⟩
    c₀ + dot φ M   ≈⟨ +-comm c₀ _ ⟩
    dot φ M + c₀ ∎
    where
    S = dot e₀ M + dot e₁ M
    rhs : c₀ ≈ S - dot φ M
    rhs = trans (sym (trans (+-cong (dot-zeros (map id w)) refl) (+-identityˡ c₀)))
      (trans h (trans (+-identityʳ _) (trans (dot-+ˡ (zipWith _+_ e₀ e₁) (map -_ φ) M)
        (+-cong (dot-+ˡ e₀ e₁ M) (dot-neg φ M)))))

  next-ok : ∀ M r (e₀ e₁ : Vec Carrier (total (shape n))) → affine (next-claim r e₀ e₁) M ≈ (1# - r) * dot e₀ M + r * dot e₁ M
  next-ok M r e₀ e₁ = trans (+-identityʳ _) (trans (dot-+ˡ (map ((1# - r) *_) e₀) (map (r *_) e₁) M)
    (+-cong (dot-scale (1# - r) e₀ M) (dot-scale r e₁ M)))

alive-if-holds : ∀ k (at : Fin (total (shape k)) → Fin (total (shape n))) w M c (T : Vec Carrier (size k)) t →
  (∀ j → lookup M (at j) ≡ lookup (messages (shape k) t) j) →
  All (Check w M) (proj₁ (rounds-checks k at c (coins (shape k) t))) →
  dot (χ k (coins (shape k) t)) T ≈ affine (proj₂ (rounds-checks k at c (coins (shape k) t))) M →
  final (rounds (shape k)) (state k T (affine c M) true) t ≡ alive
alive-if-holds zero at w M c (a ∷ []) tt pos _ h =
  P.cong (λ b → st b) (dec-true (vsum (a ∷ []) ≟ affine c M) (trans (+-cong (sym (*-identityˡ a)) refl) h))
alive-if-holds (suc k) at w M (φ , c₀) T ((m₀ ∷ m₁ ∷ []) , r , t) pos (h₀ LAll.∷ hs) hχ
  rewrite dec-true ((m₀ + m₁) ≟ (dot φ M + c₀))
            (trans (sym (+-cong (trans (dot-unit (at F.zero) M) (reflexive (pos F.zero))) (trans (dot-unit (at (F.suc F.zero)) M) (reflexive (pos (F.suc F.zero))))))
              (round-ok w M φ c₀ (unit (at F.zero)) (unit (at (F.suc F.zero))) h₀)) =
  P.trans (state-cong k (fold r T₀ T₁) true claim t)
    (alive-if-holds k (at ∘ F.suc ∘ F.suc) w M (next-claim r e₀ e₁) (fold r T₀ T₁) t (λ j → pos (F.suc (F.suc j))) hs
      (trans (sym (dot-χ k r (coins (shape k) t) T)) hχ))
  where
  e₀ = unit (at F.zero)
  e₁ = unit (at (F.suc F.zero))
  T₀ = take (size k) T
  T₁ = drop (size k) T
  claim : next (m₀ ∷ m₁ ∷ []) r ≈ affine (next-claim r e₀ e₁) M
  claim = sym (trans (next-ok M r e₀ e₁) (+-cong (*-cong refl (trans (dot-unit (at F.zero) M) (reflexive (pos F.zero))))
                                                 (*-cong refl (trans (dot-unit (at (F.suc F.zero)) M) (reflexive (pos (F.suc F.zero)))))))

------------------------------------------------------------------------
-- Soundness.

holds? : ∀ x w t → Dec (Holds (checks x (coins (shape n) t)) w (messages (shape n) t))
holds? x w t = LAll.all? (λ e → _ ≟ _) _ ×-dec VAll.all? (λ f → _ ≟ _) _

module _ (c : Carrier) (cs : List Carrier) (all : c List.∷ cs ≡ elements) (x : Carrier) (w : Vec Carrier (size n)) where

  -- Checks that hold make the final state alive.
  alive-final : ∀ t → Holds (checks x (coins (shape n) t)) w (messages (shape n) t) →
    final (rounds (shape n)) (state n w x true) t ≡ alive
  alive-final t (evals , _) = P.trans (state-cong n w true (sym x≈) t)
    (alive-if-holds n id w (messages (shape n) t) (replicate _ 0# , x) w t (λ j → P.refl) (proj₁ (AllP.++⁻ (proj₁ g) evals)) final-eval)
    where
    g = rounds-checks n id (replicate _ 0# , x) (coins (shape n) t)
    x≈ : affine (replicate _ 0# , x) (messages (shape n) t) ≈ x
    x≈ = trans (+-cong (dot-zeros (messages (shape n) t)) refl) (+-identityˡ x)
    final-eval : dot (χ n (coins (shape n) t)) w ≈ affine (proj₂ g) (messages (shape n) t)
    final-eval = trans (sym (trans (+-cong (reflexive (P.cong (dot (χ n (coins (shape n) t))) (VecP.map-id w))) refl) (+-identityʳ _)))
      (LAll.head (proj₂ (AllP.++⁻ (proj₁ g) evals)))

  private
    ind-nn : ∀ b → 0ℚ ≤ indicator b
    ind-nn true = QP.nonNegative⁻¹ 1ℚ
    ind-nn false = QP.≤-refl

    leaf′ : ∀ t (d : Dec (Holds (checks x (coins (shape n) t)) w (messages (shape n) t))) →
      indicator (does d) ≤ indicator (not (is-doomed (final (rounds (shape n)) (state n w x true) t)))
    leaf′ t (no _) = ind-nn (not (is-doomed (final (rounds (shape n)) (state n w x true) t)))
    leaf′ t (yes h) rewrite alive-final t h = QP.≤-refl

    leaf : ∀ t → indicator (does (holds? x w t)) ≤ indicator (not (is-doomed (final (rounds (shape n)) (state n w x true) t)))
    leaf t = leaf′ t (holds? x w t)

  -- If Σ w ≠ x, the residual checks hold with probability at most n/|K|.
  sound : ¬ Sum x w → ∀ {B} (P̃ : Strategy (rounds (shape n)) B) →
    expect (rounds (shape n)) P̃ (law c cs all n) (λ t _ → indicator (does (holds? x w t))) ≤ ofℕ n ℚ.* ε c cs all
  sound ¬sum P̃ = QP.≤-trans (expect-mono (rounds (shape n)) P̃ (law c cs all n) (λ t _ → leaf t))
    (doomed-budget is-doomed (rounds (shape n)) (state n w x true) (constL (rounds (shape n)) (ε c cs all)) _ (law c cs all n)
      (Within-const (rounds (shape n)) n (ε c cs all) (0≤ε′) (rounds-n c cs all n))
      (preserves c cs all n w x true) root P̃)
    where
    0≤ε′ : 0ℚ ≤ ε c cs all
    0≤ε′ = QP.nonNegative⁻¹ _ {{QP.nonNeg*nonNeg⇒nonNeg (inv (length cs)) {{QP.pos⇒nonNeg (inv (length cs)) {{QP.1/pos⇒pos (ofℕ (suc (length cs))) {{ofℕ-suc-positive (length cs)}}}}}} (ofℕ 1) {{ℚ.nonNegative (ofℕ-nonneg 1)}}}}
    root : is-doomed (RBR.here (rounds (shape n)) (state n w x true)) ≡ true
    root rewrite here-state n w x true | dec-false (vsum w ≟ x) ¬sum = P.refl
