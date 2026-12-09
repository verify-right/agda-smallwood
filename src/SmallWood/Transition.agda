{-# OPTIONS --safe --without-K #-}
-- From counting bounds to transition probabilities.
--
-- The soundness lemmas of SmallWood+ (linearization, batching, degree
-- tests, openings) are counts: among the challenges in a list, at most k
-- let a cheating prover escape. A round-by-round transition samples the
-- challenge uniformly from a nonempty list (`listSampler`). Then
--   Pr[escape] = #escaping / #challenges ≤ k / #challenges
-- (`uniform-list-bound`). `keep` restricts a challenge set (e.g. to points
-- outside the interpolation nodes), and `count-keep` moves the restriction
-- into the counted predicate, which is the form of the counting lemmas.
module SmallWood.Transition where

open import Data.Nat.Base as N using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.List.Base as List using (List; []; _∷_; length)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _≤_)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Probability.Rational using (uniform; weights; Pr; ofℕ; ofℕ-nonneg; ofℕ-suc-positive; uniform-Pr)
import Probability.Rational as R
import Probability.FixedWeight as FW
open import SmallWood.Probability using (Sampler; ofℕ-*)

listSampler : ∀ {C : Set} → C → List C → Sampler C
listSampler c cs = suc (length cs) , uniform (length cs) , List.lookup (c ∷ cs)

-- 1 / (n + 1).
inv : ℕ → ℚ
inv n = ℚ.1/_ (ofℕ (suc n)) {{QP.pos⇒nonZero (ofℕ (suc n)) {{ofℕ-suc-positive n}}}}

-- a/(q·a) = 1/q: if |cs| + 1 = q·a, then a/(|cs| + 1) = 1/q.
inv-scale : ∀ L q a → suc L ≡ suc q N.* a → inv L ℚ.* ofℕ a ≡ inv q
inv-scale L q a eq = begin
  inv L ℚ.* A                               ≡⟨ P.sym (QP.*-identityʳ _) ⟩
  (inv L ℚ.* A) ℚ.* 1ℚ                      ≡⟨ P.cong ((inv L ℚ.* A) ℚ.*_) (P.sym (QP.*-inverseʳ Y {{nz q}})) ⟩
  (inv L ℚ.* A) ℚ.* (Y ℚ.* inv q)           ≡⟨ P.sym (QP.*-assoc (inv L ℚ.* A) Y (inv q)) ⟩
  ((inv L ℚ.* A) ℚ.* Y) ℚ.* inv q           ≡⟨ P.cong (ℚ._* inv q) (QP.*-assoc (inv L) A Y) ⟩
  (inv L ℚ.* (A ℚ.* Y)) ℚ.* inv q           ≡⟨ P.cong (λ z → (inv L ℚ.* z) ℚ.* inv q) AY ⟩
  (inv L ℚ.* X) ℚ.* inv q                   ≡⟨ P.cong (ℚ._* inv q) (QP.*-inverseˡ X {{nz L}}) ⟩
  1ℚ ℚ.* inv q                              ≡⟨ QP.*-identityˡ (inv q) ⟩
  inv q ∎
  where
  open P.≡-Reasoning
  A = ofℕ a
  X = ofℕ (suc L)
  Y = ofℕ (suc q)
  nz : ∀ n → ℚ.NonZero (ofℕ (suc n))
  nz n = QP.pos⇒nonZero (ofℕ (suc n)) {{ofℕ-suc-positive n}}
  AY : A ℚ.* Y ≡ X
  AY = P.trans (QP.*-comm A Y) (P.trans (P.sym (ofℕ-* (suc q) a)) (P.cong ofℕ (P.sym eq)))

keep : ∀ {A : Set} → (A → Bool) → List A → List A
keep p [] = []
keep p (x ∷ xs) = if p x then x ∷ keep p xs else keep p xs

count-keep : ∀ {A : Set} (p b : A → Bool) xs → FW.count b (keep p xs) ≡ FW.count (λ x → p x ∧ b x) xs
count-keep p b [] = P.refl
count-keep p b (x ∷ xs) with p x
... | true = P.cong ((if b x then 1 else 0) N.+_) (count-keep p b xs)
... | false = count-keep p b xs

length-keep : ∀ {A : Set} (p : A → Bool) xs → length (keep p xs) ≡ FW.count p xs
length-keep p [] = P.refl
length-keep p (x ∷ xs) with p x
... | true = P.cong suc (length-keep p xs)
... | false = length-keep p xs

count-lookup : ∀ {C : Set} (b : C → Bool) (L : List C) → R.count {length L} (λ i → b (List.lookup L i)) ≡ FW.count b L
count-lookup b [] = P.refl
count-lookup b (x ∷ L) = P.cong ((if b x then 1 else 0) N.+_) (count-lookup b L)

ofℕ-mono : ∀ {a b} → a N.≤ b → ofℕ a ≤ ofℕ b
ofℕ-mono {zero} {b} _ = ofℕ-nonneg b
ofℕ-mono {suc a} {suc b} (N.s≤s le) = QP.+-monoʳ-≤ 1ℚ (ofℕ-mono le)

-- Uniform challenge from c ∷ cs: at most k escaping challenges give
-- Pr[escape] ≤ k / (|cs| + 1).
uniform-list-bound : ∀ {C : Set} (b : C → Bool) c cs {k} → FW.count b (c ∷ cs) N.≤ k →
  Pr (weights (uniform (length cs))) (λ i → b (List.lookup (c ∷ cs) i)) ≤ inv (length cs) ℚ.* ofℕ k
uniform-list-bound b c cs {k} le = QP.≤-trans (QP.≤-reflexive (uniform-Pr (length cs) (λ i → b (List.lookup (c ∷ cs) i))))
  (QP.*-monoˡ-≤-nonNeg (inv (length cs)) {{inv-nonneg}}
    (ofℕ-mono (NP.≤-trans (NP.≤-reflexive (count-lookup b (c ∷ cs))) le)))
  where
  inv-nonneg : ℚ.NonNegative (inv (length cs))
  inv-nonneg = QP.pos⇒nonNeg (inv (length cs)) {{QP.1/pos⇒pos (ofℕ (suc (length cs))) {{ofℕ-suc-positive (length cs)}}}}
