{-# OPTIONS --safe --without-K #-}
-- The degree-enforcing commitment scheme (DECS) of ePrint 2026/2880,
-- Fig. 4 (from [FR25, FR26]), as a `Scheme` with honest correctness.
--
-- Data d carries k polynomials P(d) of degree ≤ d₀ (`polys`) and answers
-- `answer d j` at the domain points 𝔼[j] (e.g. the evaluations P(𝔼[j]));
-- `vals` reads P(𝔼[j]) back from an answer (`vals-answer`).
--   * Commit: sample masks M ∈ (K[X]≤d₀)^η and seeds ρⱼ; leaf
--     uⱼ = leaf(answer d j, M(𝔼[j]), j, ρⱼ); root = MerkleRoot(u);
--     R = M + Γ·P. The commitment is (root, R).
--   * Open at index j: the answer, M(𝔼[j]), ρⱼ and the Merkle path.
--   * Check: the path climbs to root, and R(𝔼[j]) = M(𝔼[j]) + Γ·vals.
-- `reveal-check` is the honest correctness of commitment and opening.
--
-- Specializations, all relative to Fig. 4:
--   * `decs Γ` is the scheme for a fixed Γ. `CommitSpec` is the 3-pass
--     commitment of Fig. 4 (root, then the challenge Γ, then R);
--     `commit-complete`: honest openings verify for every Γ. The root
--     does not depend on Γ, by its definition outside the Γ module.
--     Binding and degree soundness are not addressed here.
--   * R is sent in the clear, as in [FR26]; Fig. 4 instead sends
--     Hash(R) and the missing evaluations (Remark 2). Deg R ≤ d₀ holds by
--     the type `Poly d₀`.
--   * Openings are per index; Fig. 4 opens a set jointly.
--   * `leaf` and `node` are arbitrary functions. Correctness holds for
--     every choice; binding and hiding need the random-oracle model and
--     are not claimed.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using (Vec)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.Definitions using (Decidable; DecidableEquality)
import SmallWood.Merkle
module SmallWood.DECS {ℓ} (K : CommutativeRing 0ℓ ℓ) (_≟_ : Decidable (CommutativeRing._≈_ K))
  (d₀ η k h : ℕ)
  (𝔼 : Vec (CommutativeRing.Carrier K) (SmallWood.Merkle.leaves h))
  -- The hash model.
  {Digest Seed : Set} (_≟ᴰ_ : DecidableEquality Digest) (node : Digest → Digest → Digest)
  -- The committed data.
  {Data Ans : Set}
  (leaf : Ans → Vec (CommutativeRing.Carrier K) η → Fin (SmallWood.Merkle.leaves h) → Seed → Digest)
  where

open import Data.Bool.Base using (Bool; true; _∧_)
open import Data.Vec.Base using ([]; _∷_; lookup; map; zipWith; tabulate)
import Data.Vec.Properties as VecP
open import Data.Vec.Relation.Binary.Pointwise.Inductive as PW using (Pointwise; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Decidable using (does; dec-true)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import SmallWood.Commitment using (Scheme)
open import SmallWood.Interaction using (Spec; done; send; challenge; Transcript; Strategy; Run)
open import Data.Unit.Base using (tt)
open SmallWood.Merkle using (leaves)
open SmallWood.Merkle.Tree node using (root; path; climb; climb-path)

open CommutativeRing K
open import Polynomial.Dense K using (Poly; eval; zeroP; zero-eval; addP; scale)
open import Polynomial.DenseLaws K using (add-eval; scale-eval)

private
  N = leaves h

  -- ⟨u, v⟩.
  ⟨_,_⟩ : ∀ {m} → Vec Carrier m → Vec Carrier m → Carrier
  ⟨ [] , [] ⟩ = 0#
  ⟨ a ∷ u , b ∷ v ⟩ = a * b + ⟨ u , v ⟩

  ⟨⟩-cong : ∀ {m} (u : Vec Carrier m) {v w} → Pointwise _≈_ v w → ⟨ u , v ⟩ ≈ ⟨ u , w ⟩
  ⟨⟩-cong [] [] = refl
  ⟨⟩-cong (a ∷ u) (e ∷ es) = +-cong (*-cong refl e) (⟨⟩-cong u es)

-- Σᵢ γᵢ·Pᵢ.
comb : ∀ {m} → Vec Carrier m → Vec (Poly d₀) m → Poly d₀
comb [] [] = zeroP d₀
comb (g ∷ γ) (p ∷ ps) = addP (scale g p) (comb γ ps)

comb-eval : ∀ {m} (γ : Vec Carrier m) ps x → eval (comb γ ps) x ≈ ⟨ γ , map (λ p → eval p x) ps ⟩
comb-eval [] [] x = zero-eval d₀ x
comb-eval (g ∷ γ) (p ∷ ps) x = trans (add-eval (scale g p) (comb γ ps) x) (+-cong (scale-eval g p x) (comb-eval γ ps x))

module _ (polys : Data → Vec (Poly d₀) k) (answer : Data → Fin N → Ans) (vals : Ans → Vec Carrier k)
  (vals-answer : ∀ d j → Pointwise _≈_ (vals (answer d j)) (map (λ p → eval p (lookup 𝔼 j)) (polys d))) where

  Rand : Set
  Rand = Vec (Poly d₀) η × Vec Seed N

  at-point : ∀ {m} → Vec (Poly d₀) m → Fin N → Vec Carrier m
  at-point ps j = map (λ p → eval p (lookup 𝔼 j)) ps

  leafs : Data → Rand → Vec Digest N
  leafs d (M , ρ) = tabulate (λ j → leaf (answer d j) (at-point M j) j (lookup ρ j))

  -- The challenge Γ: one row of k coefficients per mask.
  Challenge : Set
  Challenge = Vec (Vec Carrier k) η

  -- Everything below depends on Γ; the Merkle root above does not.
  module _ (Γ : Challenge) where

    -- R = M + Γ·P.
    degree-poly : Data → Vec (Poly d₀) η → Vec (Poly d₀) η
    degree-poly d M = zipWith (λ m γ → addP m (comb γ (polys d))) M Γ

    -- R(𝔼[j]) = M(𝔼[j]) + Γ·vals.
    consistent : Vec (Poly d₀) η → Fin N → Ans → Vec Carrier η → Bool
    consistent R j a m = does (PW.decidable _≟_ (at-point R j) (zipWith (λ mk γ → mk + ⟨ γ , vals a ⟩) m Γ))

    decs : Scheme Data Rand (Fin N) Ans
    decs = record
      { Com = Digest × Vec (Poly d₀) η
      ; State = Data × Rand
      ; Proof = Vec Carrier η × Seed × Vec Digest h
      ; commit = λ d r → (root h (leafs d r) , degree-poly d (proj₁ r)) , (d , r)
      ; answer = answer
      ; reveal = λ { (d , M , ρ) j → answer d j , at-point M j , lookup ρ j , path h (leafs d (M , ρ)) j }
      ; check = λ { (rt , R) j a (m , s , p) → does (climb h j (leaf a m j s) p ≟ᴰ rt) ∧ consistent R j a m }
      ; reveal-answer = λ d r j → P.refl
      ; reveal-check = λ { d (M , ρ) j → correct d M ρ j } }
      where
      merkle : ∀ d M ρ j → does (climb h j (leaf (answer d j) (at-point M j) j (lookup ρ j)) (path h (leafs d (M , ρ)) j) ≟ᴰ root h (leafs d (M , ρ))) ≡ true
      merkle d M ρ j = dec-true (_ ≟ᴰ _) (P.trans
        (P.cong (λ u → climb h j u (path h (leafs d (M , ρ)) j)) (P.sym (VecP.lookup∘tabulate (λ j → leaf (answer d j) (at-point M j) j (lookup ρ j)) j)))
        (climb-path h (leafs d (M , ρ)) j))

      rows : ∀ {m} d (M : Vec (Poly d₀) m) (G : Vec (Vec Carrier k) m) j →
        Pointwise _≈_ (map (λ p → eval p (lookup 𝔼 j)) (zipWith (λ m γ → addP m (comb γ (polys d))) M G))
                      (zipWith (λ mk γ → mk + ⟨ γ , vals (answer d j) ⟩) (map (λ p → eval p (lookup 𝔼 j)) M) G)
      rows d [] [] j = []
      rows d (m ∷ M) (γ ∷ G) j =
        trans (add-eval m (comb γ (polys d)) x) (+-cong refl (trans (comb-eval γ (polys d) x) (⟨⟩-cong γ (PW.sym sym (vals-answer d j)))))
        ∷ rows d M G j
        where x = lookup 𝔼 j

      correct : ∀ d M ρ j → (does (climb h j (leaf (answer d j) (at-point M j) j (lookup ρ j)) (path h (leafs d (M , ρ)) j) ≟ᴰ root h (leafs d (M , ρ)))
                             ∧ consistent (degree-poly d M) j (answer d j) (at-point M j)) ≡ true
      correct d M ρ j rewrite merkle d M ρ j = dec-true (PW.decidable _≟_ _ _) (rows d M Γ j)

  ------------------------------------------------------------------------
  -- The interactive commitment of Fig. 4: P sends the Merkle root, V
  -- samples Γ, P sends R = M + Γ·P.

  CommitSpec : Spec
  CommitSpec = send Digest (λ _ → challenge Challenge (λ _ → send (Vec (Poly d₀) η) (λ _ → done)))

  commit-prover : Data → Rand → Strategy CommitSpec (Data × Rand)
  commit-prover d r = root h (leafs d r) , λ Γ → degree-poly Γ d (proj₁ r) , d , r

  -- The commitment (root, R) of a commit transcript, and its Γ.
  commitment : Transcript CommitSpec → Digest × Vec (Poly d₀) η
  commitment (rt , Γ , R , tt) = rt , R

  challenge-of : Transcript CommitSpec → Challenge
  challenge-of (rt , Γ , R , tt) = Γ

  -- Honest openings verify for every Γ the verifier samples.
  commit-complete : ∀ d r t s → Run CommitSpec (commit-prover d r) t s → ∀ j →
    let vp = Scheme.reveal (decs (challenge-of t)) s j in Scheme.check (decs (challenge-of t)) (commitment t) j (proj₁ vp) (proj₂ vp) ≡ true
  commit-complete d r (._ , Γ , ._ , tt) ._ (P.refl , P.refl , P.refl) j = Scheme.reveal-check (decs Γ) d r j
