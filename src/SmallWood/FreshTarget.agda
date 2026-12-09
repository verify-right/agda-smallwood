{-# OPTIONS --safe --without-K #-}
-- Adaptive fresh-target bound for a lazily sampled random function.
--
-- A strategy queries labels adaptively (`Probability.RandomOracle`); a
-- fresh query (a label without a known answer) draws its answer uniformly
-- from ys, a repeated one returns the known answer. When the known
-- answers are K, a fresh answer y to the query x hits if T K x y; the
-- target set may depend on the whole history K, with at most b(|K|)
-- elements (count (T K x) ys ≤ b (length K)). Counting tapes as in
-- `Probability.RandomOracle` (`hits`),
--   hits (suc e) K s ≤ (Σ_{i ≤ depth s} b(|K| + i)) · |ys|^e
-- (`fresh-target-bound`), i.e. Pr[some fresh answer hits]
-- ≤ Σᵢ bᵢ/|ys|: a union bound over the fresh answers, the i-th of which
-- is uniform and independent of the history that fixed its target set.
-- With T independent of K and b constant this is
-- `Probability.RandomOracle.search-bound`.
--
-- Uses: answers hitting the digests fixed at commitment time
-- (`MerkleLog.disagreement`), and collisions (T K x y: y is a known
-- answer, b(k) = k). Classical random-oracle model only.
-- Reference: the lazy-sampling argument of VCVio
-- (OracleComp/QueryTracking/Unpredictability.lean, fresh-response
-- uniformity and target-set bound; revision
-- 28871c55bf70bed7c03b47ee487c647ec2d0291b).
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_)
module SmallWood.FreshTarget {X Y : Set} (_≟_ : DecidableEquality X) (ys : List Y)
  (T : List (X × Y) → X → Y → Bool) (b : ℕ → ℕ) where

open import Data.Nat.Base using (zero; suc; _+_; _*_; _^_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (_,_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong)
open import Probability.FixedWeight using (count)
-- Strategies, depth, known answers and lookups do not depend on the
-- acceptance predicate of `Probability.RandomOracle`.
open import Probability.RandomOracle _≟_ ys (λ _ _ → false) 0
  using (Strategy; done; query; size; depth; depths; Known; lookup; Valid; _∷_; lookup-valid)

-- Tapes in ys^d on which some fresh answer hits its target set.
hits : ℕ → Known → Strategy → ℕ
hits-list : ℕ → Known → X → (Y → Strategy) → List Y → ℕ
hits d K (done x) with lookup K x | d
... | just _  | _ = 0
... | nothing | zero = 0
... | nothing | suc e = count (T K x) ys * size ^ e
hits d K (query x k) with lookup K x | d
... | just y  | _ = hits d K (k y)
... | nothing | zero = 0
... | nothing | suc e = hits-list e K x k ys
hits-list e K x k [] = 0
hits-list e K x k (y ∷ zs) = (if T K x y then size ^ e else hits e ((x , y) ∷ K) (k y)) + hits-list e K x k zs

-- Σ_{i < n} b(k + i).
budget : ℕ → ℕ → ℕ
budget k zero = 0
budget k (suc n) = b k + budget (suc k) n

budget-mono : ∀ k {m n} → m ≤ n → budget k m ≤ budget k n
budget-mono k {zero} {n} z≤n = z≤n
budget-mono k (s≤s le) = NP.+-monoʳ-≤ (b k) (budget-mono (suc k) le)

private
  depths-member : ∀ k {y} zs → y ∈ zs → depth (k y) ≤ depths k zs
  depths-member k (z ∷ zs) (here refl) = NP.m≤m⊔n (depth (k z)) (depths k zs)
  depths-member k (z ∷ zs) (there m) = NP.≤-trans (depths-member k zs m) (NP.m≤n⊔m (depth (k z)) (depths k zs))

  if-le : ∀ (c : Bool) (p q : ℕ) → (if c then p else q) ≤ (if c then p else 0) + q
  if-le true p q = NP.m≤m+n p q
  if-le false p q = NP.≤-refl

  if-one : ∀ e (c : Bool) → (if c then size ^ e else 0) ≡ (if c then 1 else 0) * size ^ e
  if-one e true = sym (NP.*-identityˡ _)
  if-one e false = refl

  list-bound : ∀ e K x k B zs → (∀ {y} → y ∈ zs → hits e ((x , y) ∷ K) (k y) ≤ B) →
    hits-list e K x k zs ≤ count (T K x) zs * size ^ e + length zs * B
  list-bound e K x k B [] h = z≤n
  list-bound e K x k B (y ∷ zs) h =
    NP.≤-trans (NP.+-mono-≤ (NP.≤-trans (if-le (T K x y) (size ^ e) _) (NP.+-mono-≤ (NP.≤-reflexive (if-one e (T K x y))) (h (here refl))))
                            (list-bound e K x k B zs (λ m → h (there m))))
      (NP.≤-reflexive (re (if T K x y then 1 else 0) (count (T K x) zs) (size ^ e) B (length zs)))
    where
    re : ∀ c c′ p B l → c * p + B + (c′ * p + l * B) ≡ (c + c′) * p + (1 + l) * B
    re = solve-∀

-- The adaptive fresh-target bound.
fresh-target-bound : (∀ K x → count (T K x) ys ≤ b (length K)) →
  ∀ s K e → Valid K → depth s ≤ e → hits (suc e) K s ≤ budget (length K) (suc (depth s)) * size ^ e
fresh-target-bound acc (done x) K e V le with lookup K x
... | just _ = z≤n
... | nothing = NP.≤-trans (NP.*-monoˡ-≤ (size ^ e) (acc K x))
  (NP.*-monoˡ-≤ (size ^ e) (NP.≤-reflexive (sym (NP.+-identityʳ (b (length K))))))
fresh-target-bound acc (query x k) K zero V ()
fresh-target-bound acc (query x k) K (suc e) V (s≤s le) with lookup K x in eq
... | just y = NP.≤-trans (fresh-target-bound acc (k y) K (suc e) V (NP.≤-trans dy (NP.m≤n⇒m≤1+n le)))
    (NP.*-monoˡ-≤ (size ^ suc e) (budget-mono (length K) (s≤s (NP.≤-trans dy (NP.n≤1+n _)))))
  where dy = depths-member k ys (lookup-valid V x eq)
... | nothing =
  NP.≤-trans (list-bound (suc e) K x k B ys branch)
    (NP.≤-trans (NP.+-monoˡ-≤ (size * B) (NP.*-monoˡ-≤ (size ^ suc e) (acc K x)))
      (NP.≤-reflexive (re (b (length K)) (budget (suc (length K)) (suc D)) size (size ^ e))))
  where
  D = depths k ys
  B = budget (suc (length K)) (suc D) * size ^ e
  branch : ∀ {y} → y ∈ ys → hits (suc e) ((x , y) ∷ K) (k y) ≤ B
  branch {y} m = NP.≤-trans (fresh-target-bound acc (k y) ((x , y) ∷ K) e (m ∷ V) (NP.≤-trans (depths-member k ys m) le))
    (NP.*-monoˡ-≤ (size ^ e) (budget-mono (suc (length K)) (s≤s (depths-member k ys m))))
  re : ∀ c S s p → c * (s * p) + s * (S * p) ≡ (c + S) * (s * p)
  re = solve-∀
