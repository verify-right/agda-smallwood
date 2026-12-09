{-# OPTIONS --safe --without-K #-}
-- Degree extraction for the DECS of Fig. 4 (ePrint 2026/2880, Appendix
-- D.1; Feneuil–Rivain, ePrint 2025/1085, Theorem 1), separated from the
-- hash assumptions.
--
-- Hash interface (`HashTable`, assumed): a table of leaf contents
-- (answer and mask values) recovered from the root, so fixed before Γ,
-- and a hash-bad event outside which every accepted opening agrees with
-- the table (`table-correct`). Its probability is bounded by ε_H.
--
-- Proved here, for Γ uniform on (K^k)^η:
--   * `degree-sound`: Pr[degree-bad] ≤ C(N, d₀ + 2)/|K|^η, where
--     degree-bad means that some (d₀ + 2)-subset of the points at which
--     R fits the table has a column with nonzero top
--     (`DegreeExtractionEvent`).
--   * `poly-binding`: outside both bad events, every accepted opening at
--     j carries the values at 𝔼[j] of the extracted polynomials
--     `ext-polys t` (degree ≤ d₀).
-- The extracted polynomials depend on the root and on R; R is part of
-- the commitment.
-- Assumptions: K a finite field (decidable equality, inverses, no zero
-- divisors); the points 𝔼 pairwise apart.
open import Level using (0ℓ)
import Level
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _^_)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec)
open import Data.List.Base using (List; _∷_)
open import Data.Product.Base using (Σ; _×_)
open import Data.Sum.Base using (_⊎_)
open import Data.Maybe.Base using (Maybe)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary.Negation using (¬_)
open import Probability.Finite using (Finite)
import SmallWood.Merkle
import SmallWood.MaskSpace
import Probability.Finite
import Polynomial.Dense
import Data.Vec.Base
import Data.Vec.Relation.Binary.Pointwise.Inductive
module SmallWood.DECSDegree {ℓ} (K : CommutativeRing 0ℓ ℓ) (FK : Finite (CommutativeRing.setoid K))
  (no-zero-divisors : let open CommutativeRing K in ∀ u w → u * w ≈ 0# → u ≈ 0# ⊎ w ≈ 0#)
  (inverse : let open CommutativeRing K in ∀ x → ¬ x ≈ 0# → Σ Carrier (λ u → x * u ≈ 1#))
  (d₀ η k h : ℕ)
  (𝔼 : Vec (CommutativeRing.Carrier K) (SmallWood.Merkle.leaves h))
  (apart : let open CommutativeRing K in ∀ i j → ¬ i ≡ j →
    Σ Carrier (λ u → (Data.Vec.Base.lookup 𝔼 i - Data.Vec.Base.lookup 𝔼 j) * u ≈ 1#))
  {Digest Seed : Set} (_≟ᴰ_ : DecidableEquality Digest) (node : Digest → Digest → Digest)
  {Data Ans : Set}
  (leaf : Ans → Vec (CommutativeRing.Carrier K) η → Fin (SmallWood.Merkle.leaves h) → Seed → Digest)
  (polys : Data → Vec (Polynomial.Dense.Poly K d₀) k) (answer : Data → Fin (SmallWood.Merkle.leaves h) → Ans)
  (vals : Ans → Vec (CommutativeRing.Carrier K) k)
  (vals-answer : ∀ d j → Data.Vec.Relation.Binary.Pointwise.Inductive.Pointwise (CommutativeRing._≈_ K) (vals (answer d j))
    (Data.Vec.Base.map (λ p → Polynomial.Dense.eval K p (Data.Vec.Base.lookup 𝔼 j)) (polys d)))
  -- Γ is uniform: the rows listed as c₀ ∷ cs, and |K|^η = suc qη.
  (c₀ : Vec (Fin k → CommutativeRing.Carrier K) η) (cs : List (Vec (Fin k → CommutativeRing.Carrier K) η))
  (all : c₀ ∷ cs ≡ Finite.elements (Probability.Finite.vectors (SmallWood.MaskSpace.Masks.finite K FK k) η))
  (qη : ℕ) (pos : Finite.size FK ^ η ≡ suc qη)
  where

open import Data.Nat.Base using (zero)
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_)
open import Data.Fin.Base using () renaming (zero to fzero; suc to fsuc)
open import Data.Vec.Base using ([]; _∷_; lookup; map; tabulate; zipWith)
import Data.Vec.Properties as VecP
open import Data.Vec.Relation.Binary.Pointwise.Inductive as PW using (Pointwise)
import Data.List.Base as List
open import Data.Maybe.Base using (just; nothing; maybe)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Rational.Base as ℚ using (ℚ; _≤_)
import Data.Rational.Properties as QP
open import Relation.Nullary.Decidable using (yes; no; does)
open import Relation.Binary.PropositionalEquality as P using ()
open import Probability.Rational using (uniform; weights; E; E-mono; E-cong; indicator; nonneg; ofℕ)
open import Probability.FixedWeight using (Vector; vectors; choose)
open import SmallWood.Interaction using (Spec; Transcript; Strategy)
open import SmallWood.Probability using (Sampler; Law; expect)
open import SmallWood.Commitment using (Scheme)
open import SmallWood.Transition using () renaming (inv to inv′)

open CommutativeRing K hiding (zero)
open import Polynomial.Dense K using (Poly; con; _▹_; eval)
import Polynomial.Vector semiring as V
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum)

private
  module FK = Finite FK
  N = SmallWood.Merkle.leaves h

  inv : Carrier → Carrier
  inv x with x FK.≟ 0#
  ... | yes _ = 0#
  ... | no ne = proj₁ (inverse x ne)

  inv-law : ∀ x → ¬ x ≈ 0# → x * inv x ≈ 1#
  inv-law x ne with x FK.≟ 0#
  ... | yes z with () ← ne z
  ... | no ne′ = proj₂ (inverse x ne′)

import SmallWood.DECS K FK._≟_ d₀ η k h 𝔼 _≟ᴰ_ node {Data} {Ans} leaf as DM
open DM using (⟨_,_⟩)
import SmallWood.DegreeExtractionEvent K FK no-zero-divisors inv inv-law 𝔼 apart d₀ k η as Ev

Spec′ : Spec
Spec′ = DM.CommitSpec polys answer vals vals-answer

Challenge : Set
Challenge = DM.Challenge polys answer vals vals-answer

-- Γ uniform: the listed rows, each turned into a vector of vectors.
σ : Sampler Challenge
σ = suc (List.length cs) , uniform (List.length cs) , λ i → map tabulate (List.lookup (c₀ ∷ cs) i)

claw : Law Spec′
claw = λ rt → σ , λ Γ R → tt

Proof : Set
Proof = Vec Carrier η × Seed × Vec Digest h

-- The verifier accepts the opening (a, π) at j of the commitment of t.
accepts : Transcript Spec′ → Fin N → Ans → Proof → Bool
accepts t j a π = Scheme.check (DM.decs polys answer vals vals-answer (DM.challenge-of polys answer vals vals-answer t))
  (DM.commitment polys answer vals vals-answer t) j a π

------------------------------------------------------------------------
-- The hash assumption.

record HashTable (ε-H : ℚ) : Set₁ where
  field
    -- Leaf contents (answer, mask values) recovered from the root.
    table : Digest → Fin N → Maybe (Ans × Vec Carrier η)
    hash-bad : Transcript Spec′ → Bool
    hash-sound : ∀ {B} (P : Strategy Spec′ B) → expect Spec′ P claw (λ t _ → indicator (hash-bad t)) ≤ ε-H
    -- Outside hash-bad, accepted openings are the table entries.
    table-correct : ∀ t → hash-bad t ≡ false → ∀ j a π → accepts t j a π ≡ true → table (proj₁ t) j ≡ just (a , proj₁ π)

------------------------------------------------------------------------
-- Dense and coefficient-vector polynomials.

private
  toV : ∀ {d} → Poly d → Vec Carrier (suc d)
  toV (con a) = a ∷ []
  toV (a ▹ p) = a ∷ toV p

  toV-eval : ∀ {d} (p : Poly d) x → eval p x ≈ V.eval (toV p) x
  toV-eval (con a) x = sym (trans (+-cong refl (zeroʳ x)) (+-identityʳ a))
  toV-eval (a ▹ p) x = +-cong refl (*-cong refl (toV-eval p x))

  fromV : ∀ {d} → Vec Carrier (suc d) → Poly d
  fromV {zero} (a ∷ []) = con a
  fromV {suc d} (a ∷ v) = a ▹ fromV v

  fromV-eval : ∀ {d} (v : Vec Carrier (suc d)) x → eval (fromV v) x ≈ V.eval v x
  fromV-eval {zero} (a ∷ []) x = sym (trans (+-cong refl (zeroʳ x)) (+-identityʳ a))
  fromV-eval {suc d} (a ∷ v) x = +-cong refl (*-cong refl (fromV-eval v x))

  ⟨⟩-sum : ∀ {m} (u v : Vec Carrier m) → ⟨ u , v ⟩ ≈ sum (λ c → lookup u c * lookup v c)
  ⟨⟩-sum [] [] = refl
  ⟨⟩-sum (a ∷ u) (b ∷ v) = +-cong refl (⟨⟩-sum u v)

  pointwise : ∀ {m} {u v : Vec Carrier m} → (∀ c → lookup u c ≈ lookup v c) → Pointwise _≈_ u v
  pointwise {u = []} {[]} h = PW.[]
  pointwise {u = a ∷ u} {b ∷ v} h = h fzero PW.∷ pointwise (λ c → h (fsuc c))

  does-true : ∀ {p} {A : Set p} (a? : Relation.Nullary.Decidable.Dec A) → does a? ≡ true → A
  does-true (yes a) _ = a

  ∧-right : ∀ a b → a ∧ b ≡ true → b ≡ true
  ∧-right true b e = e

  any-mono : ∀ {A : Set} (f g : A → Bool) → (∀ x → f x ≡ true → g x ≡ true) → ∀ xs → List.any f xs ≡ true → List.any g xs ≡ true
  any-mono f g fg (x ∷ xs) e with f x in fx
  ... | true rewrite fg x fx = P.refl
  ... | false with g x
  ...   | true = P.refl
  ...   | false = any-mono f g fg xs e

  any-cong : ∀ {A : Set} (f g : A → Bool) → (∀ x → f x ≡ g x) → ∀ xs → List.any f xs ≡ List.any g xs
  any-cong f g fg List.[] = P.refl
  any-cong f g fg (x ∷ xs) = P.cong₂ _∨_ (fg x) (any-cong f g fg xs)

  ind-mono : ∀ {a b} → (a ≡ true → b ≡ true) → indicator a ≤ indicator b
  ind-mono {false} {b} _ = Probability.Rational.indicator-nonneg b
  ind-mono {true} h rewrite h P.refl = QP.≤-refl

------------------------------------------------------------------------
-- The table, the fitting set and the extracted polynomials.

module Extraction {ε-H} (H : HashTable ε-H) where
  open HashTable H

  -- Column c and mask r of the table.
  y : Digest → Fin k → Fin N → Carrier
  y rt c j = maybe (λ am → lookup (vals (proj₁ am)) c) 0# (table rt j)

  mk : Digest → Fin η → Fin N → Carrier
  mk rt r j = maybe (λ am → lookup (proj₂ am) r) 0# (table rt j)

  private
    fits-at : Challenge → Vec (Poly d₀) η → Fin N → Maybe (Ans × Vec Carrier η) → Bool
    fits-at Γ R j (just (a , m)) = DM.consistent polys answer vals vals-answer Γ R j a m
    fits-at Γ R j nothing = false

  -- The points at which R fits the table.
  fits : Transcript Spec′ → Vector N
  fits (rt , Γ , R , tt) j = fits-at Γ R j (table rt j)

  module T (rt : Digest) = Ev.Table (y rt) (mk rt)

  degree-bad : Transcript Spec′ → Bool
  degree-bad t = T.degree-bad (proj₁ t) (fits t)

  ext-polys : Transcript Spec′ → Vec (Poly d₀) k
  ext-polys t = tabulate (λ c → fromV (T.ext (proj₁ t) (fits t) c))

  private
    at-point = DM.at-point polys answer vals vals-answer

    -- R fits the table on the fitting set.
    fit : ∀ t → Ev.Table.Fit (y (proj₁ t)) (mk (proj₁ t)) (map lookup (DM.challenge-of polys answer vals vals-answer t))
      (map toV (proj₂ (DM.commitment polys answer vals vals-answer t))) (fits t)
    fit (rt , Γ , R , tt) j fj r with table rt j
    ... | just (a , m) = begin
      lookup m r + sum (λ c → lookup (map lookup Γ) r c * lookup (vals a) c)
        ≈⟨ +-cong refl (reflexive (P.cong (λ g → sum (λ c → g c * lookup (vals a) c)) (VecP.lookup-map r lookup Γ))) ⟩
      lookup m r + sum (λ c → lookup (lookup Γ r) c * lookup (vals a) c)
        ≈⟨ +-cong refl (sym (⟨⟩-sum (lookup Γ r) (vals a))) ⟩
      lookup m r + ⟨ lookup Γ r , vals a ⟩
        ≈⟨ reflexive (P.sym (VecP.lookup-zipWith (λ mk γ → mk + ⟨ γ , vals a ⟩) r m Γ)) ⟩
      lookup (zipWith (λ mk γ → mk + ⟨ γ , vals a ⟩) m Γ) r
        ≈⟨ sym (PW.lookup (does-true (PW.decidable FK._≟_ (at-point R j) (zipWith (λ mk γ → mk + ⟨ γ , vals a ⟩) m Γ)) fj) r) ⟩
      lookup (at-point R j) r
        ≈⟨ reflexive (VecP.lookup-map r (λ p → eval p (lookup 𝔼 j)) R) ⟩
      eval (lookup R r) (lookup 𝔼 j)
        ≈⟨ toV-eval (lookup R r) (lookup 𝔼 j) ⟩
      V.eval (toV (lookup R r)) (lookup 𝔼 j)
        ≈⟨ reflexive (P.cong (λ p → V.eval p (lookup 𝔼 j)) (P.sym (VecP.lookup-map r toV R))) ⟩
      V.eval (lookup (map toV R) r) (lookup 𝔼 j) ∎
      where open import Relation.Binary.Reasoning.Setoid setoid

  -- Pr[degree-bad] ≤ C(N, d₀ + 2)/|K|^η.
  degree-sound : ∀ {B} (P : Strategy Spec′ B) →
    expect Spec′ P claw (λ t _ → indicator (degree-bad t)) ≤ ofℕ (choose N (suc (suc d₀))) ℚ.* inv′ qη
  degree-sound (rt , strat) = QP.≤-trans (E-mono (nonneg (uniform (List.length cs))) (λ i → ind-mono (bad→pass i)))
    (QP.≤-trans (QP.≤-reflexive (E-cong {w = weights (uniform (List.length cs))} (λ _ → P.refl)
      (λ i → P.cong indicator (any-cong (λ v → T.passV rt v (map lookup (Γ i))) (λ v → T.passV rt v (List.lookup (c₀ ∷ cs) i))
        (λ v → T.passV-cong rt v {map lookup (Γ i)} {List.lookup (c₀ ∷ cs) i} (rows-eq (List.lookup (c₀ ∷ cs) i))) (vectors N)))))
      (U.pass-union))
    where
    module U = T.Union rt c₀ cs all qη pos
    Γ : Fin (suc (List.length cs)) → Challenge
    Γ i = map tabulate (List.lookup (c₀ ∷ cs) i)
    bad→pass : ∀ i → degree-bad (rt , Γ i , proj₁ (strat (Γ i)) , tt) ≡ true →
      List.any (λ v → T.passV rt v (map lookup (Γ i))) (vectors N) ≡ true
    bad→pass i = any-mono _ _ (T.bad-pass rt (map lookup (Γ i)) (map toV R) (fits t) (fit t)) (vectors N)
      where
      R = proj₁ (strat (Γ i))
      t = (rt , Γ i , R , tt)
    rows-eq : ∀ g r c → lookup (map lookup (map tabulate g)) r c ≡ lookup g r c
    rows-eq g r c = P.trans (P.cong (λ f → f c) (VecP.lookup-map r lookup (map tabulate g)))
      (P.trans (P.cong (λ v → lookup v c) (VecP.lookup-map r tabulate g)) (VecP.lookup∘tabulate (lookup g r) c))

  -- Outside both bad events, accepted openings carry the values of the
  -- extracted polynomials.
  poly-binding : ∀ t → hash-bad t ≡ false → degree-bad t ≡ false → ∀ j a π → accepts t j a π ≡ true →
    Pointwise _≈_ (vals a) (at-point (ext-polys t) j)
  poly-binding (rt , Γ , R , tt) hb db j a π acc = pointwise column
    where
    t = (rt , Γ , R , tt)
    te = table-correct t hb j a π acc
    fj : fits t j ≡ true
    fj rewrite te = ∧-right _ _ acc
    column : ∀ c → lookup (vals a) c ≈ lookup (at-point (ext-polys t) j) c
    column c = trans (reflexive (P.cong (maybe (λ am → lookup (vals (proj₁ am)) c) 0#) (P.sym te)))
      (trans (sym (T.extract-fits rt (fits t) db c j fj))
        (trans (sym (fromV-eval (T.ext rt (fits t) c) (lookup 𝔼 j)))
          (reflexive (P.sym (P.trans (VecP.lookup-map c (λ p → eval p (lookup 𝔼 j)) (ext-polys t))
            (P.cong (λ p → eval p (lookup 𝔼 j)) (VecP.lookup∘tabulate (λ c → fromV (T.ext rt (fits t) c)) c)))))))
