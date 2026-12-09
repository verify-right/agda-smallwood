{-# OPTIONS --safe --without-K #-}
-- Merkle extraction from a finite log of hash queries: the deterministic
-- kernel of the hash part of DECS extraction (ePrint 2026/2880, Theorem 1,
-- ε_H; the straight-line extractor of [FR25, FR26]).
--
-- Hash queries are typed (`Query`): a node query (l, r) for the
-- compression function, or a leaf query ℓ. A log is an ordered list of
-- (query, answer) pairs. `extract log h d i` resolves the digest d
-- downwards: at height 0 it returns the input of the first leaf query
-- answered d; at height h + 1 it takes the first node query (l, r)
-- answered d and descends into l or r as `Merkle.Tree.climb` does.
--   * `extract-prefix`: a resolution in a log persists in every extension
--     of it (first matches are stable). No assumption.
--   * `opening-eq`: if every logged answer is the hash of its query
--     (`Consistent`), no two logged queries share an answer
--     (`CollisionFree`), and the verifier's queries for an opening
--     (`queries`) are all logged, then an opening (ℓ, path) that climbs to
--     d is the extracted one: extract log h d i = just ℓ.
--   * `disagreement`: split the log as log₀ ++ log₁ (log₀: the queries
--     before the root is sent). Under the hypotheses of `opening-eq` for
--     the whole log, if the extraction from log₀ does not return the
--     opened leaf, then some query of log₁ that is fresh (not asked in
--     log₀) is answered by a digest in `targets log₀ rt` (the root and
--     the children of the node queries of log₀), a set fixed before log₁.
-- So the hash-bad event is: a collision in the log, or a fresh answer in
-- a target set fixed by the earlier history. Its probability is bounded
-- separately (fresh answers are uniform).
--
-- The kernel follows the extractor of VCVio
-- (CryptoFoundations/MerkleTree/Extractor.lean, finite-log resolution and
-- `opening_eq_of_chainInLogAt`; ExtractionKernel.lean,
-- `fresh_extractedTarget_of_extractor_disagreement`), specialized to complete binary trees of
-- height h and first-match resolution; VCVio revision
-- 28871c55bf70bed7c03b47ee487c647ec2d0291b.
open import Relation.Binary.Definitions using (DecidableEquality)
module SmallWood.MerkleLog {D L : Set} (_≟ᴰ_ : DecidableEquality D)
  (node : D → D → D) (leaf : L → D) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Sum.Base using (inj₁; inj₂)
import Data.List.Membership.Propositional.Properties
import Data.List.Relation.Unary.All.Properties
open import Relation.Nullary.Negation using (¬_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import SmallWood.Merkle using (leaves; module Tree)
open Tree node using (climb)

------------------------------------------------------------------------
-- Typed queries and logs.

data Query : Set where
  node-q : D → D → Query
  leaf-q : L → Query

-- The hash of a query.
hash : Query → D
hash (node-q l r) = node l r
hash (leaf-q ℓ) = leaf ℓ

Log : Set
Log = List (Query × D)

-- Every logged answer is the hash of its query.
Consistent : Log → Set
Consistent log = All (λ e → proj₂ e ≡ hash (proj₁ e)) log

-- No two logged queries share an answer.
CollisionFree : Log → Set
CollisionFree log = ∀ {e e′} → e ∈ log → e′ ∈ log → proj₂ e ≡ proj₂ e′ → proj₁ e ≡ proj₁ e′

-- The logged queries.
queried : Log → List Query
queried = map proj₁

------------------------------------------------------------------------
-- First-match resolution.

node⁻¹ : Log → D → Maybe (D × D)
node⁻¹ [] d = nothing
node⁻¹ ((node-q l r , a) ∷ log) d with a ≟ᴰ d
... | yes _ = just (l , r)
... | no _ = node⁻¹ log d
node⁻¹ ((leaf-q _ , _) ∷ log) d = node⁻¹ log d

leaf⁻¹ : Log → D → Maybe L
leaf⁻¹ [] d = nothing
leaf⁻¹ ((leaf-q ℓ , a) ∷ log) d with a ≟ᴰ d
... | yes _ = just ℓ
... | no _ = leaf⁻¹ log d
leaf⁻¹ ((node-q _ _ , _) ∷ log) d = leaf⁻¹ log d

-- A resolved preimage is logged with answer d.
node⁻¹-sound : ∀ log d {l r} → node⁻¹ log d ≡ just (l , r) → (node-q l r , d) ∈ log
node⁻¹-sound ((node-q l r , a) ∷ log) d e with a ≟ᴰ d
node⁻¹-sound ((node-q l r , a) ∷ log) d P.refl | yes P.refl = here P.refl
... | no _ = there (node⁻¹-sound log d e)
node⁻¹-sound ((leaf-q _ , _) ∷ log) d e = there (node⁻¹-sound log d e)

leaf⁻¹-sound : ∀ log d {ℓ} → leaf⁻¹ log d ≡ just ℓ → (leaf-q ℓ , d) ∈ log
leaf⁻¹-sound ((leaf-q ℓ , a) ∷ log) d e with a ≟ᴰ d
leaf⁻¹-sound ((leaf-q ℓ , a) ∷ log) d P.refl | yes P.refl = here P.refl
... | no _ = there (leaf⁻¹-sound log d e)
leaf⁻¹-sound ((node-q _ _ , _) ∷ log) d e = there (leaf⁻¹-sound log d e)

-- A logged query with answer d is found.
node⁻¹-complete : ∀ log d {l r} → (node-q l r , d) ∈ log → Σ (D × D) (λ lr → node⁻¹ log d ≡ just lr)
node⁻¹-complete ((node-q l r , a) ∷ log) d (here P.refl) with a ≟ᴰ a
... | yes _ = (l , r) , P.refl
... | no a≢a with () ← a≢a P.refl
node⁻¹-complete ((node-q l r , a) ∷ log) d (there m) with a ≟ᴰ d
... | yes _ = (l , r) , P.refl
... | no _ = node⁻¹-complete log d m
node⁻¹-complete ((leaf-q _ , _) ∷ log) d (there m) = node⁻¹-complete log d m

leaf⁻¹-complete : ∀ log d {ℓ} → (leaf-q ℓ , d) ∈ log → Σ L (λ ℓ′ → leaf⁻¹ log d ≡ just ℓ′)
leaf⁻¹-complete ((leaf-q ℓ , a) ∷ log) d (here P.refl) with a ≟ᴰ a
... | yes _ = ℓ , P.refl
... | no a≢a with () ← a≢a P.refl
leaf⁻¹-complete ((leaf-q ℓ , a) ∷ log) d (there m) with a ≟ᴰ d
... | yes _ = ℓ , P.refl
... | no _ = leaf⁻¹-complete log d m
leaf⁻¹-complete ((node-q _ _ , _) ∷ log) d (there m) = leaf⁻¹-complete log d m

-- First matches are stable under extension.
node⁻¹-prefix : ∀ log log′ d {lr} → node⁻¹ log d ≡ just lr → node⁻¹ (log ++ log′) d ≡ just lr
node⁻¹-prefix ((node-q l r , a) ∷ log) log′ d e with a ≟ᴰ d
... | yes _ = e
... | no _ = node⁻¹-prefix log log′ d e
node⁻¹-prefix ((leaf-q _ , _) ∷ log) log′ d e = node⁻¹-prefix log log′ d e

leaf⁻¹-prefix : ∀ log log′ d {ℓ} → leaf⁻¹ log d ≡ just ℓ → leaf⁻¹ (log ++ log′) d ≡ just ℓ
leaf⁻¹-prefix ((leaf-q ℓ , a) ∷ log) log′ d e with a ≟ᴰ d
... | yes _ = e
... | no _ = leaf⁻¹-prefix log log′ d e
leaf⁻¹-prefix ((node-q _ _ , _) ∷ log) log′ d e = leaf⁻¹-prefix log log′ d e

------------------------------------------------------------------------
-- Extraction.

extract : Log → ∀ h → D → Fin (leaves h) → Maybe L
extract log zero d i = leaf⁻¹ log d
extract log (suc h) d i with node⁻¹ log d
... | nothing = nothing
... | just (l , r) with Fin.splitAt (leaves h) i
...   | inj₁ i′ = extract log h l i′
...   | inj₂ i′ = extract log h r i′

extract-prefix : ∀ log log′ h d i {ℓ} → extract log h d i ≡ just ℓ → extract (log ++ log′) h d i ≡ just ℓ
extract-prefix log log′ zero d i e = leaf⁻¹-prefix log log′ d e
extract-prefix log log′ (suc h) d i e with node⁻¹ log d in found
... | just (l , r) rewrite node⁻¹-prefix log log′ d found with Fin.splitAt (leaves h) i
...   | inj₁ i′ = extract-prefix log log′ h l i′ e
...   | inj₂ i′ = extract-prefix log log′ h r i′ e

-- The verifier's hash queries when it climbs from the leaf input ℓ.
queries : ∀ h → Fin (leaves h) → L → Vec D h → List Query
queries zero i ℓ [] = leaf-q ℓ ∷ []
queries (suc h) i ℓ (s ∷ p) with Fin.splitAt (leaves h) i
... | inj₁ i′ = node-q (climb h i′ (leaf ℓ) p) s ∷ queries h i′ ℓ p
... | inj₂ i′ = node-q s (climb h i′ (leaf ℓ) p) ∷ queries h i′ ℓ p

private
  -- A logged query, with the consistency of the log, is logged with its hash.
  logged : ∀ {log} → Consistent log → ∀ q → q ∈ queried log → (q , hash q) ∈ log
  logged {(q′ , a) ∷ log} (c All.∷ cs) q (here P.refl) rewrite c = here P.refl
  logged {_ ∷ log} (c All.∷ cs) q (there m) = there (logged cs q m)

  node-injective : ∀ {l r l′ r′} → node-q l r ≡ node-q l′ r′ → l ≡ l′ × r ≡ r′
  node-injective P.refl = P.refl , P.refl

  leaf-injective : ∀ {ℓ ℓ′} → leaf-q ℓ ≡ leaf-q ℓ′ → ℓ ≡ ℓ′
  leaf-injective P.refl = P.refl

-- An opening that climbs to d, with all its queries logged in a
-- consistent, collision-free log, is the extracted leaf.
opening-eq : ∀ log → Consistent log → CollisionFree log →
  ∀ h i ℓ p → All (_∈ queried log) (queries h i ℓ p) → ∀ d → climb h i (leaf ℓ) p ≡ d → extract log h d i ≡ just ℓ
opening-eq log cons cf zero i ℓ [] (q All.∷ _) d P.refl with leaf⁻¹-complete log (leaf ℓ) (logged cons (leaf-q ℓ) q)
... | ℓ′ , found = P.trans found (P.cong just (P.sym (leaf-injective
  (cf (logged cons (leaf-q ℓ) q) (leaf⁻¹-sound log (leaf ℓ) found) P.refl))))
opening-eq log cons cf (suc h) i ℓ (s ∷ p) qs d climbs with Fin.splitAt (leaves h) i in sp
opening-eq log cons cf (suc h) i ℓ (s ∷ p) (q All.∷ qs) d P.refl | inj₁ i′
  with node⁻¹-complete log _ (logged cons (node-q (climb h i′ (leaf ℓ) p) s) q)
... | (l , r) , found rewrite found with node-injective (cf (logged cons (node-q (climb h i′ (leaf ℓ) p) s) q) (node⁻¹-sound log _ found) P.refl)
...   | P.refl , P.refl rewrite sp = opening-eq log cons cf h i′ ℓ p qs _ P.refl
opening-eq log cons cf (suc h) i ℓ (s ∷ p) (q All.∷ qs) d P.refl | inj₂ i′
  with node⁻¹-complete log _ (logged cons (node-q s (climb h i′ (leaf ℓ) p)) q)
... | (l , r) , found rewrite found with node-injective (cf (logged cons (node-q s (climb h i′ (leaf ℓ) p)) q) (node⁻¹-sound log _ found) P.refl)
...   | P.refl , P.refl rewrite sp = opening-eq log cons cf h i′ ℓ p qs _ P.refl

------------------------------------------------------------------------
-- Disagreement with the extraction at an earlier point of the log.

-- The children of the logged node queries.
children : Log → List D
children [] = []
children ((node-q l r , _) ∷ log) = l ∷ r ∷ children log
children ((leaf-q _ , _) ∷ log) = children log

-- Digests fixed by the log log₀ and the root rt.
targets : Log → D → List D
targets log₀ rt = rt ∷ children log₀

private
  children-of : ∀ log {l r d} → (node-q l r , d) ∈ log → l ∈ children log × r ∈ children log
  children-of ((node-q l r , d) ∷ log) (here P.refl) = here P.refl , there (here P.refl)
  children-of ((node-q _ _ , _) ∷ log) (there m) with children-of log m
  ... | a , b = there (there a) , there (there b)
  children-of ((leaf-q _ , _) ∷ log) (there m) = children-of log m

  -- A query logged in log₀ ++ log₁ with answer d, absent from log₀ as a
  -- query answered d, is a fresh query of log₁ when the log is consistent.
  fresh-in-suffix : ∀ log₀ log₁ → Consistent (log₀ ++ log₁) → ∀ {q d} → (q , d) ∈ log₀ ++ log₁ → ¬ (q , d) ∈ log₀ →
    (q , d) ∈ log₁ × ¬ q ∈ queried log₀
  fresh-in-suffix log₀ log₁ cons {q} {d} m ¬m₀ with Data.List.Membership.Propositional.Properties.∈-++⁻ log₀ m
  ... | inj₁ m₀ with () ← ¬m₀ m₀
  ... | inj₂ m₁ = m₁ , λ q₀ → ¬m₀ (P.subst (λ a → (q , a) ∈ log₀) (P.sym (answer-is-hash m)) (logged (Data.List.Relation.Unary.All.Properties.++⁻ˡ log₀ cons) q q₀))
    where
    answer-is-hash : ∀ {e} → e ∈ log₀ ++ log₁ → proj₂ e ≡ hash (proj₁ e)
    answer-is-hash m = All.lookup cons m

  step₁ : ∀ log h d i {l r i′} → node⁻¹ log d ≡ just (l , r) → Fin.splitAt (leaves h) i ≡ inj₁ i′ → extract log (suc h) d i ≡ extract log h l i′
  step₁ log h d i f e rewrite f | e = P.refl

  step₂ : ∀ log h d i {l r i′} → node⁻¹ log d ≡ just (l , r) → Fin.splitAt (leaves h) i ≡ inj₂ i′ → extract log (suc h) d i ≡ extract log h r i′
  step₂ log h d i f e rewrite f | e = P.refl

  -- An unresolved logged node query is a fresh query of log₁.
  step-fresh : ∀ log₀ log₁ → Consistent (log₀ ++ log₁) → ∀ {l r d rt} → (node-q l r , d) ∈ log₀ ++ log₁ → node⁻¹ log₀ d ≡ nothing →
    d ∈ targets log₀ rt → Σ (Query × D) (λ e → e ∈ log₁ × ¬ proj₁ e ∈ queried log₀ × proj₂ e ∈ targets log₀ rt)
  step-fresh log₀ log₁ cons {l} {r} {d} m none t with fresh-in-suffix log₀ log₁ cons m (λ m₀ → just≢nothing (P.trans (P.sym (proj₂ (node⁻¹-complete log₀ d m₀))) none))
    where
    just≢nothing : ∀ {x : D × D} → ¬ just x ≡ nothing
    just≢nothing ()
  ... | m₁ , fresh = (node-q l r , d) , m₁ , fresh , t

-- If the extraction from log₀ does not return the opened leaf, some
-- fresh query of the later part log₁ is answered by a target of log₀.
disagreement : ∀ log₀ log₁ → Consistent (log₀ ++ log₁) → CollisionFree (log₀ ++ log₁) →
  ∀ h i ℓ p → All (_∈ queried (log₀ ++ log₁)) (queries h i ℓ p) → ∀ rt d → d ∈ targets log₀ rt →
  climb h i (leaf ℓ) p ≡ d → ¬ extract log₀ h d i ≡ just ℓ →
  Σ (Query × D) (λ e → e ∈ log₁ × ¬ proj₁ e ∈ queried log₀ × proj₂ e ∈ targets log₀ rt)
disagreement log₀ log₁ cons cf zero i ℓ [] (q All.∷ _) rt d t P.refl ne with leaf⁻¹ log₀ (leaf ℓ) in found
... | just ℓ′ with () ← ne (P.cong just (leaf-injective
  (cf (Data.List.Membership.Propositional.Properties.∈-++⁺ˡ (leaf⁻¹-sound log₀ (leaf ℓ) found)) (logged cons (leaf-q ℓ) q) P.refl)))
... | nothing with fresh-in-suffix log₀ log₁ cons (logged cons (leaf-q ℓ) q) (λ m₀ → just≢nothing (P.trans (P.sym (proj₂ (leaf⁻¹-complete log₀ _ m₀))) found))
  where
  just≢nothing : ∀ {x} → ¬ just x ≡ nothing
  just≢nothing ()
...   | m₁ , fresh = (leaf-q ℓ , leaf ℓ) , m₁ , fresh , t
disagreement log₀ log₁ cons cf (suc h) i ℓ (s ∷ p) qs rt d t climbs ne with Fin.splitAt (leaves h) i in sp
disagreement log₀ log₁ cons cf (suc h) i ℓ (s ∷ p) (q All.∷ qs) rt d t P.refl ne | inj₁ i′ = case (node⁻¹ log₀ (node x s)) P.refl
  where
  x = climb h i′ (leaf ℓ) p
  case : ∀ m → node⁻¹ log₀ (node x s) ≡ m → Σ (Query × D) (λ e → e ∈ log₁ × ¬ proj₁ e ∈ queried log₀ × proj₂ e ∈ targets log₀ rt)
  case nothing found = step-fresh log₀ log₁ cons (logged cons _ q) found t
  case (just (l , r)) found with node-injective (cf (Data.List.Membership.Propositional.Properties.∈-++⁺ˡ (node⁻¹-sound log₀ _ found)) (logged cons _ q) P.refl)
  ... | P.refl , P.refl = disagreement log₀ log₁ cons cf h i′ ℓ p qs rt l (there (proj₁ (children-of log₀ (node⁻¹-sound log₀ _ found)))) P.refl
    (λ e → ne (P.trans (step₁ log₀ h (node x s) i found sp) e))
disagreement log₀ log₁ cons cf (suc h) i ℓ (s ∷ p) (q All.∷ qs) rt d t P.refl ne | inj₂ i′ = case (node⁻¹ log₀ (node s x)) P.refl
  where
  x = climb h i′ (leaf ℓ) p
  case : ∀ m → node⁻¹ log₀ (node s x) ≡ m → Σ (Query × D) (λ e → e ∈ log₁ × ¬ proj₁ e ∈ queried log₀ × proj₂ e ∈ targets log₀ rt)
  case nothing found = step-fresh log₀ log₁ cons (logged cons _ q) found t
  case (just (l , r)) found with node-injective (cf (Data.List.Membership.Propositional.Properties.∈-++⁺ˡ (node⁻¹-sound log₀ _ found)) (logged cons _ q) P.refl)
  ... | P.refl , P.refl = disagreement log₀ log₁ cons cf h i′ ℓ p qs rt r (there (proj₂ (children-of log₀ (node⁻¹-sound log₀ _ found)))) P.refl
    (λ e → ne (P.trans (step₂ log₀ h (node s x) i found sp) e))
