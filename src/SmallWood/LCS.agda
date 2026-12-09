{-# OPTIONS --safe --without-K #-}
-- SmallWood-LCS (ePrint 2026/2880, Fig. 8) over an abstract DECS, and its
-- completeness as a commit-and-prove system.
--
-- The witness is a matrix W ∈ K^(n×s), s = s₀ + 1. A statement is a list
-- of linear constraints ⟨Aᵢ, W⟩ = bᵢ (Aᵢ ∈ K^(n×s)).
--   * Commit: row r of P interpolates Wᵣ on Ω and the mask row Rᵣ on Ω′
--     (degree ≤ s₀ + s′); M has degree ≤ dQ = s₀ + (s₀ + s′) and
--     Σ_{x∈Ω} M(x) = 0. (P, M) is committed with the DECS.
--   * Prove: V sends γ ∈ K^m; P sends Q = M + Σᵢ γᵢ·Σᵣ Aᵢ,ᵣ·Pᵣ, where Aᵢ,ᵣ
--     interpolates row r of Aᵢ on Ω; V checks Σ_{x∈Ω} Q(x) = Σᵢ γᵢbᵢ;
--     V sends points E; P opens the DECS at E; V checks each opening and
--     Q(e) = M(e) + Σᵢ γᵢ·Σᵣ Aᵢ,ᵣ(e)·Pᵣ(e).
-- The DECS is any `Scheme` whose queries are points and whose answers are
-- the evaluations of (P, M) (`decs-meaning`); its laws give the honest
-- openings. `lcs` is the resulting `CommitProve`; its completeness is
-- `prove-complete`:
--   * `project-sum`: masks M = M′ − (Σ_Ω M′)·L₀ satisfy Σ_Ω M = 0;
--   * `sum-identity`: Σ_{x∈Ω} Q(x) = Σᵢ γᵢ⟨Aᵢ, W⟩, because P and Aᵢ take
--     the values of W and Aᵢ on Ω (`row-at`, `shape-at`);
--   * `batched-eval`, `paired-eval`: Q(e) is what V recomputes from the
--     opened P(e), M(e).
-- Binding, hiding and soundness (Theorem 4) are not used.
--
-- Specializations: one field K (the paper allows P over F ⊆ K); the
-- matrix shape is exact (no padding); the E-points are any list (the
-- paper samples s′ points of a fixed domain).
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Vec.Base using (Vec; _++_)
open import Relation.Binary.Definitions using (Decidable)
import Polynomial.Newton
module SmallWood.LCS {ℓ} (K : CommutativeRing 0ℓ ℓ) (_≟_ : Decidable (CommutativeRing._≈_ K))
  (n s₀ s′ : ℕ) (Ω : Vec (CommutativeRing.Carrier K) (suc s₀)) (Ω′ : Vec (CommutativeRing.Carrier K) s′)
  (units : Polynomial.Newton.Units K (Ω ++ Ω′)) (units-Ω : Polynomial.Newton.Units K Ω) where

import Data.Nat.Base as N
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Fin.Base as F using (Fin; _↑ˡ_)
open import Data.Vec.Base using ([]; _∷_; lookup; map; zip; fromList)
import Data.Vec.Properties as VecP
open import Data.List.Base as List using (List; length)
open import Data.List.Relation.Unary.All as All using (All)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Decidable using (does; yes; no)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import SmallWood.Interaction
open import SmallWood.Commitment using (Scheme; CommitProve; Opens)

open CommutativeRing K
open import SmallWood.RankOne K using (inner)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+; ∑-comm)
open import Algebra.Properties.Monoid.Sum +-monoid using (sum-replicate-zero)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)
open import Polynomial.Newton K using (interpolate; at-nodes)
open import Polynomial.Dense K using (Poly; eval; addP; scale; mulP; zeroP; zero-eval; pad; pad-eval)
import Data.Nat.Properties as NP
open import SmallWood.Lagrange K using (δ; select; module Weights)
open import Polynomial.DenseLaws K using (fromVec; to-from; eval-toVec; add-eval; scale-eval; mul-eval)
open import Polynomial.Vector semiring using () renaming (eval to evalᵛ)

------------------------------------------------------------------------
-- Shapes.

s = suc s₀
dP = s₀ N.+ s′
dQ = s₀ N.+ dP

Matrix : ℕ → Set
Matrix k = Vec (Vec Carrier k) n

-- Σ_{x∈Ω} f(x).
onΩ : (Carrier → Carrier) → Carrier
onΩ f = sum (λ j → f (lookup Ω j))


Stmt : Set
Stmt = List (Matrix s × Carrier)

Rel : Stmt → Matrix s → Set ℓ
Rel cs W = All (λ ab → inner (proj₁ ab) W ≈ proj₂ ab) cs

------------------------------------------------------------------------
-- Polynomials of the protocol.

private
  eval-fromVec : ∀ {k} (v : Vec Carrier (suc k)) x → eval (fromVec v) x ≈ evalᵛ v x
  eval-fromVec v x = trans (sym (eval-toVec (fromVec v) x)) (reflexive (P.cong (λ u → evalᵛ u x) (to-from v)))

-- Σᵢ fᵢ as a polynomial.
psum : ∀ {k d} → (Fin k → Poly d) → Poly d
psum {N.zero} {d} f = zeroP d
psum {suc k} f = addP (f F.zero) (psum (λ i → f (F.suc i)))

psum-eval : ∀ {k d} (f : Fin k → Poly d) x → eval (psum f) x ≈ sum (λ i → eval (f i) x)
psum-eval {N.zero} {d} f x = zero-eval d x
psum-eval {suc k} f x = trans (add-eval (f F.zero) (psum (λ i → f (F.suc i))) x) (+-cong refl (psum-eval (λ i → f (F.suc i)) x))

-- Row r of P: Wᵣ on Ω, Rᵣ on Ω′.
row : Vec Carrier s → Vec Carrier s′ → Poly dP
row w r = fromVec (interpolate (Ω ++ Ω′) units (lookup (w ++ r)))

-- Row r of Aᵢ, interpolated on Ω.
shape-row : Vec Carrier s → Poly s₀
shape-row a = fromVec (interpolate Ω units-Ω (lookup a))

-- ⟨A, P⟩ = Σᵣ Aᵣ·Pᵣ.
paired : Matrix s → Vec (Poly dP) n → Poly dQ
paired A Ps = psum (λ r → mulP (shape-row (lookup A r)) (lookup Ps r))

-- Q = M + Σᵢ γᵢ·⟨Aᵢ, P⟩.
batched : ∀ {m} → Vec (Matrix s × Carrier) m → Vec Carrier m → Poly dQ → Vec (Poly dP) n → Poly dQ
batched cs γ M Ps = addP M (psum (λ i → scale (lookup γ i) (paired (proj₁ (lookup cs i)) Ps)))

-- What V computes at an opened point e from P(e).
paired-at : Matrix s → Vec Carrier n → Carrier → Carrier
paired-at A Pe e = sum (λ r → eval (shape-row (lookup A r)) e * lookup Pe r)

------------------------------------------------------------------------
-- The protocol over a DECS.

DecsData = Vec (Poly dP) n × Poly dQ
Evaluations = Vec Carrier n × Carrier

-- The DECS answer: the evaluations of (P, M) at a point.
evaluations : DecsData → Carrier → Evaluations
evaluations (Ps , M) e = map (λ p → eval p e) Ps , eval M e

-- Masks with Σ_{x∈Ω} M(x) = 0: the projection M′ ↦ M′ − (Σ_Ω M′)·L₀,
-- where L₀ is the Lagrange basis polynomial of the first node of Ω, so
-- Σ_Ω L₀ = 1. Every M′ gives a valid mask, and the projection fixes the
-- valid ones, so uniform M′ gives a uniform valid mask.
private
  first-basis : Poly dQ
  first-basis = pad (NP.m≤m+n s₀ dP) (fromVec (interpolate Ω units-Ω (δ F.zero)))

project : Poly dQ → Poly dQ
project M′ = addP M′ (scale (- onΩ (eval M′)) first-basis)

-- The DECS is queried at points of type Pt, located in K by `at`
-- (e.g. indices into the evaluation domain).
module Protocol {Pt : Set} (at : Pt → Carrier) {RandD : Set} (decs : Scheme DecsData RandD Pt Evaluations)
  (decs-meaning : ∀ d e → Scheme.answer decs d e ≡ evaluations d (at e)) where

  private module D = Scheme decs

  Rand : Set
  Rand = Matrix s′ × Poly dQ × RandD

  State : Set
  State = Vec (Poly dP) n × Poly dQ × D.State

  -- The committed rows of P.
  rows : Matrix s → Matrix s′ → Vec (Poly dP) n
  rows = Data.Vec.Base.zipWith row
    where import Data.Vec.Base

  commit : Matrix s → Rand → D.Com × State
  commit W (R , M′ , ρ) =
    let Ps = rows W R ; M = project M′ ; cs = D.commit (Ps , M) ρ
    in proj₁ cs , (Ps , M , proj₂ cs)

  spec : Stmt × D.Com → Spec
  spec (cs , _) =
    challenge (Vec Carrier (length cs)) λ _ → send (Poly dQ) λ _ →
    challenge (List Pt) λ _ → send (List (Evaluations × D.Proof)) λ _ → done

  prover : (y : Stmt × D.Com) → Matrix s × State → Strategy (spec y) ⊤
  prover (cs , _) (_ , Ps , M , st) =
    λ γ → batched (fromList cs) γ M Ps , λ E → List.map (D.reveal st) E , tt

  -- V's check at one opened point.
  opened : ∀ {m} → Vec (Matrix s × Carrier) m → Vec Carrier m → Poly dQ → D.Com → Pt → Evaluations × D.Proof → Bool
  opened cs γ Q c e o =
    D.check c e (proj₁ o) (proj₂ o) ∧
    does (eval Q (at e) ≟ (proj₂ (proj₁ o) + sum (λ i → lookup γ i * paired-at (proj₁ (lookup cs i)) (proj₁ (proj₁ o)) (at e))))

  openings : ∀ {m} → Vec (Matrix s × Carrier) m → Vec Carrier m → Poly dQ → D.Com → List Pt → List (Evaluations × D.Proof) → Bool
  openings cs γ Q c List.[] List.[] = true
  openings cs γ Q c (e List.∷ E) (o List.∷ os) = opened cs γ Q c e o ∧ openings cs γ Q c E os
  openings cs γ Q c _ _ = false

  verify : (y : Stmt × D.Com) → Transcript (spec y) → Bool
  verify (cs , c) (γ , Q , E , os , tt) =
    does (onΩ (eval Q) ≟ sum (λ i → lookup γ i * proj₂ (lookup (fromList cs) i)))
    ∧ openings (fromList cs) γ Q c E os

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

    -- Σⱼ δ₀ⱼ = 1.
    sum-δ : sum (λ (j : Fin s) → δ F.zero j) ≈ 1#
    sum-δ = trans (+-cong refl (sum-replicate-zero s₀)) (+-identityʳ 1#)

    basis-at : ∀ j → eval first-basis (lookup Ω j) ≈ δ F.zero j
    basis-at j = trans (pad-eval (NP.m≤m+n s₀ dP) (fromVec (interpolate Ω units-Ω (δ F.zero))) (lookup Ω j)) (trans (eval-fromVec (interpolate Ω units-Ω (δ F.zero)) (lookup Ω j)) (at-nodes Ω units-Ω (δ F.zero) j))

  project-sum : ∀ M′ → onΩ (eval (project M′)) ≈ 0#
  project-sum M′ = begin
    sum (λ j → eval (project M′) (lookup Ω j))
      ≈⟨ sum-cong-≋ (λ j → trans (add-eval M′ (scale c first-basis) (lookup Ω j)) (+-cong refl (trans (scale-eval c first-basis (lookup Ω j)) (*-cong refl (basis-at j))))) ⟩
    sum {s} (λ j → eval M′ (lookup Ω j) + c * δ F.zero j)
      ≈⟨ ∑-distrib-+ {s} (λ j → eval M′ (lookup Ω j)) (λ j → c * δ F.zero j) ⟩
    S + sum {s} (λ j → c * δ F.zero j)
      ≈⟨ +-cong refl (trans (sym (*-distribˡ-sum {s} c (δ F.zero))) (trans (*-cong refl sum-δ) (*-identityʳ c))) ⟩
    S + - S
      ≈⟨ -‿inverseʳ S ⟩
    0# ∎
    where
    S = onΩ (eval M′)
    c = - S

  private
    lookup-Ω : ∀ j → lookup (Ω ++ Ω′) (j ↑ˡ s′) ≡ lookup Ω j
    lookup-Ω j = VecP.lookup-++ˡ Ω Ω′ j

  row-at : ∀ w r j → eval (row w r) (lookup Ω j) ≈ lookup w j
  row-at w r j = begin
    eval (row w r) (lookup Ω j)
      ≈⟨ eval-fromVec (interpolate (Ω ++ Ω′) units (lookup (w ++ r))) (lookup Ω j) ⟩
    evalᵛ (interpolate (Ω ++ Ω′) units (lookup (w ++ r))) (lookup Ω j)
      ≈⟨ reflexive (P.cong (evalᵛ (interpolate (Ω ++ Ω′) units (lookup (w ++ r)))) (P.sym (lookup-Ω j))) ⟩
    evalᵛ (interpolate (Ω ++ Ω′) units (lookup (w ++ r))) (lookup (Ω ++ Ω′) (j ↑ˡ s′))
      ≈⟨ at-nodes (Ω ++ Ω′) units (lookup (w ++ r)) (j ↑ˡ s′) ⟩
    lookup (w ++ r) (j ↑ˡ s′)
      ≡⟨ VecP.lookup-++ˡ w r j ⟩
    lookup w j ∎

  shape-at : ∀ a j → eval (shape-row a) (lookup Ω j) ≈ lookup a j
  shape-at a j = trans (eval-fromVec (interpolate Ω units-Ω (lookup a)) (lookup Ω j)) (at-nodes Ω units-Ω (lookup a) j)

  paired-eval : ∀ A Ps x → eval (paired A Ps) x ≈ sum (λ r → eval (shape-row (lookup A r)) x * eval (lookup Ps r) x)
  paired-eval A Ps x = trans (psum-eval (λ r → mulP (shape-row (lookup A r)) (lookup Ps r)) x) (sum-cong-≋ (λ r → mul-eval (shape-row (lookup A r)) (lookup Ps r) x))

  batched-eval : ∀ {m} (cs : Vec (Matrix s × Carrier) m) γ M Ps x →
    eval (batched cs γ M Ps) x ≈ eval M x + sum (λ i → lookup γ i * eval (paired (proj₁ (lookup cs i)) Ps) x)
  batched-eval cs γ M Ps x = trans (add-eval M (psum (λ i → scale (lookup γ i) (paired (proj₁ (lookup cs i)) Ps))) x) (+-cong refl (trans (psum-eval (λ i → scale (lookup γ i) (paired (proj₁ (lookup cs i)) Ps)) x)
    (sum-cong-≋ (λ i → scale-eval (lookup γ i) (paired (proj₁ (lookup cs i)) Ps) x))))

  -- Σ_{x∈Ω} Q(x) = Σ_{x∈Ω} M(x) + Σᵢ γᵢ⟨Aᵢ, W⟩, for any rows P that take
  -- the values W on Ω.
  sum-identity-at : ∀ {m} (cs : Vec (Matrix s × Carrier) m) γ M Ps W →
    (∀ r j → eval (lookup Ps r) (lookup Ω j) ≈ lookup (lookup W r) j) →
    onΩ (eval (batched cs γ M Ps)) ≈ onΩ (eval M) + sum (λ i → lookup γ i * inner (proj₁ (lookup cs i)) W)
  sum-identity-at {m} cs γ M Ps W values = begin
    sum (λ j → eval (batched cs γ M Ps) (lookup Ω j))
      ≈⟨ sum-cong-≋ (λ j → trans (batched-eval cs γ M Ps (lookup Ω j)) (+-cong refl (sum-cong-≋ (λ i → *-cong refl (on-nodes i j))))) ⟩
    sum (λ j → eval M (lookup Ω j) + sum (λ i → lookup γ i * T i j))
      ≈⟨ ∑-distrib-+ {s} (λ j → eval M (lookup Ω j)) (λ j → sum (λ i → lookup γ i * T i j)) ⟩
    onΩ (eval M) + sum (λ j → sum (λ i → lookup γ i * T i j))
      ≈⟨ +-cong refl (∑-comm {s} {m} (λ j i → lookup γ i * T i j)) ⟩
    onΩ (eval M) + sum (λ i → sum (λ j → lookup γ i * T i j))
      ≈⟨ +-cong refl (sum-cong-≋ (λ i → sym (*-distribˡ-sum {s} (lookup γ i) (T i)))) ⟩
    onΩ (eval M) + sum (λ i → lookup γ i * sum (λ j → T i j))
      ≈⟨ +-cong refl (sum-cong-≋ (λ i → *-cong refl (∑-comm {s} {n} (λ j r → E i r j)))) ⟩
    onΩ (eval M) + sum (λ i → lookup γ i * inner (proj₁ (lookup cs i)) W) ∎
    where
    -- Aᵢ[r][j]·W[r][j].
    E : _ → Fin n → Fin s → Carrier
    E i r j = lookup (lookup (proj₁ (lookup cs i)) r) j * lookup (lookup W r) j
    T : _ → Fin s → Carrier
    T i j = sum (λ r → E i r j)
    on-nodes : ∀ i j → eval (paired (proj₁ (lookup cs i)) Ps) (lookup Ω j) ≈ T i j
    on-nodes i j = trans (paired-eval (proj₁ (lookup cs i)) Ps (lookup Ω j))
      (sum-cong-≋ (λ r → *-cong (shape-at (lookup (proj₁ (lookup cs i)) r) j) (values r j)))

  -- Σ_{x∈Ω} Q(x) = Σᵢ γᵢ⟨Aᵢ, W⟩ for the honest rows and a projected mask.
  sum-identity : ∀ {m} (cs : Vec (Matrix s × Carrier) m) γ W R M′ →
    onΩ (eval (batched cs γ (project M′) (rows W R))) ≈ sum (λ i → lookup γ i * inner (proj₁ (lookup cs i)) W)
  sum-identity cs γ W R M′ =
    trans (sum-identity-at cs γ (project M′) (rows W R) W
            (λ r j → trans (reflexive (P.cong (λ p → eval p (lookup Ω j)) (VecP.lookup-zipWith row r W R))) (row-at (lookup W r) (lookup R r) j)))
      (trans (+-cong (project-sum M′) refl) (+-identityˡ _))

  private
    -- The targets of a satisfied statement.
    targets : ∀ (cs : Stmt) W → Rel cs W → ∀ γ →
      sum (λ i → lookup γ i * inner (proj₁ (lookup (fromList cs) i)) W) ≈ sum (λ i → lookup γ i * proj₂ (lookup (fromList cs) i))
    targets List.[] W All.[] γ = refl
    targets (c List.∷ cs) W (h All.∷ hs) (g ∷ γ) = +-cong (*-cong refl h) (targets cs W hs γ)

  prove-complete : Complete (λ yc ds → Rel (proj₁ yc) (proj₁ ds) × Opens commit (proj₂ yc) (proj₁ ds) (proj₂ ds))
                            (λ b _ → b ≡ true) prove
  prove-complete (cs , c) (W , st) (rel , (R , M′ , ρ) , eq) t tt r = go c st eq t r
    where
    Ps = rows W R
    M = project M′
    cm = D.commit (Ps , M) ρ

    f : ∀ {m} → Vec (Matrix s × Carrier) m → Vec Carrier m → Carrier → Evaluations → Carrier
    f ds γ e v = proj₂ v + sum (λ i → lookup γ i * paired-at (proj₁ (lookup ds i)) (proj₁ v) e)

    value : ∀ e → proj₁ (D.reveal (proj₂ cm) e) ≡ evaluations (Ps , M) (at e)
    value e = P.trans (D.reveal-answer (Ps , M) ρ e) (decs-meaning (Ps , M) e)

    core-at : ∀ γ x → eval (batched (fromList cs) γ M Ps) x ≈ f (fromList cs) γ x (evaluations (Ps , M) x)
    core-at γ e = trans (batched-eval (fromList cs) γ M Ps e) (+-cong refl (sum-cong-≋ term))
      where
      at-e : ∀ A → eval (paired A Ps) e ≈ paired-at A (Data.Vec.Base.map (λ p → eval p e) Ps) e
      at-e A = trans (paired-eval A Ps e) (sum-cong-≋ (λ r → *-cong refl (reflexive (P.sym (VecP.lookup-map r (λ p → eval p e) Ps)))))
        where import Data.Vec.Base
      term = λ i → *-cong refl (at-e (proj₁ (lookup (fromList cs) i)))

    core : ∀ γ e → eval (batched (fromList cs) γ M Ps) (at e) ≈ f (fromList cs) γ (at e) (proj₁ (D.reveal (proj₂ cm) e))
    core γ e = trans (core-at γ (at e)) (sym (reflexive (P.cong (f (fromList cs) γ (at e)) (value e))))

    opens : ∀ γ E → openings (fromList cs) γ (batched (fromList cs) γ M Ps) (proj₁ cm) E (List.map (D.reveal (proj₂ cm)) E) ≡ true
    opens γ List.[] = P.refl
    opens γ (e List.∷ E) rewrite D.reveal-check (Ps , M) ρ e | accept (core γ e) | opens γ E = P.refl

    go : ∀ c st → commit W (R , M′ , ρ) ≡ (c , st) → ∀ t → Run (spec (cs , c)) (prover (cs , c) (W , st)) t tt → verify (cs , c) t ≡ true
    go .(proj₁ cm) .(Ps , M , proj₂ cm) P.refl (γ , .(batched (fromList cs) γ M Ps) , E , .(List.map (D.reveal (proj₂ cm)) E) , tt) (P.refl , P.refl , P.refl)
      rewrite accept {onΩ (eval (batched (fromList cs) γ M Ps))} (trans (sum-identity (fromList cs) γ W R M′) (targets cs W rel γ))
      = opens γ E

  lcs : CommitProve (Matrix s) Rand Stmt ℓ
  lcs = record { commit = commit ; Rel = Rel ; prove = prove ; prove-complete = prove-complete }

open Protocol public
