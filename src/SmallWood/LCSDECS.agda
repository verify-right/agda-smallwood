{-# OPTIONS --safe --without-K #-}
-- The DECS of Fig. 4 (`SmallWood.DECS`) as the commitment of
-- SmallWood-LCS and SmallWood-MPCS, following Remark 7 of ePrint
-- 2026/2880: the DECS commits to polynomials of the fixed degree dP. The
-- rows P₁, …, Pₙ have degree ≤ dP; the mask M of degree ≤ dQ = s₀ + dP is
-- committed as two polynomials of degree ≤ dP,
--   M = M₁ + X^{s₀}·M₂                                    (`split-eval`),
-- with M₁ the s₀ low coefficients and M₂ the rest (θ = 2 in Remark 7,
-- since s₀ ≤ dP).
--
-- `decs-lcs Γ` is the scheme seen by the LCS: it answers the evaluations
-- (P(e), M(e)) of `SmallWood.LCS.evaluations` (`meaning`), and an opening
-- carries (M₁(e), M₂(e)) and the DECS opening of (P(e), M₁(e), M₂(e)).
-- The verifier checks M(e) = M₁(e) + e^{s₀}·M₂(e) and the DECS opening.
-- So `lcs at decs meaning` and `mpcs at decs meaning` are complete with
-- this DECS. With the DECS degree test enforcing degree ≤ dP on every
-- committed polynomial, an extracted mask `join M₁ M₂` has degree ≤ dQ
-- (`join-eval`); see `SmallWood.LCSDECSExtraction`.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Vec.Base using (Vec; _++_)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.Definitions using (Decidable; DecidableEquality)
import Polynomial.Newton
import SmallWood.Merkle
open import Data.Product.Base using (_×_)
module SmallWood.LCSDECS {ℓ} (K : CommutativeRing 0ℓ ℓ) (_≟_ : Decidable (CommutativeRing._≈_ K))
  (n s₀ s′ : ℕ) (Ω : Vec (CommutativeRing.Carrier K) (suc s₀)) (Ω′ : Vec (CommutativeRing.Carrier K) s′)
  (units : Polynomial.Newton.Units K (Ω ++ Ω′)) (units-Ω : Polynomial.Newton.Units K Ω)
  (η h : ℕ) (𝔼 : Vec (CommutativeRing.Carrier K) (SmallWood.Merkle.leaves h))
  {Digest Seed : Set} (_≟ᴰ_ : DecidableEquality Digest) (node : Digest → Digest → Digest)
  -- Leaves hash the DECS answer (P(e), (M₁(e), M₂(e))), the mask values
  -- and the index.
  (leaf : (Vec (CommutativeRing.Carrier K) n × (CommutativeRing.Carrier K × CommutativeRing.Carrier K)) →
          Vec (CommutativeRing.Carrier K) η → Fin (SmallWood.Merkle.leaves h) → Seed → Digest) where

open import Data.Nat.Base using (zero; _≤_)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (_∧_)
open import Data.Vec.Base using ([]; _∷_; map; lookup)
open import Data.Vec.Relation.Binary.Pointwise.Inductive as PW using (Pointwise; _∷_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Nullary.Decidable using (does; dec-true)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import SmallWood.Commitment using (Scheme)
open import SmallWood.LCS K _≟_ n s₀ s′ Ω Ω′ units units-Ω using (dP; dQ; DecsData; Evaluations; evaluations)

open CommutativeRing K
open import Relation.Binary.Reasoning.Setoid setoid
open import Polynomial.DenseLaws K using (Poly; con; _▹_; eval; addP; add-eval; fromVec; toVec; to-from; eval-toVec)
import Polynomial.Dense K as Dense
import Polynomial.Vector semiring as V
import SmallWood.CoefficientPad K as CP

N = SmallWood.Merkle.leaves h

------------------------------------------------------------------------
-- Splitting the mask.

-- x^s.
pow : Carrier → ℕ → Carrier
pow x zero = 1#
pow x (suc s) = x * pow x s

private
  low-high : ∀ s → Poly (s Data.Nat.Base.+ dP) → Vec Carrier s × Poly dP
  low-high zero M = [] , M
  low-high (suc s) (a ▹ M) = a ∷ proj₁ (low-high s M) , proj₂ (low-high s M)

  low-high-eval : ∀ s M x → eval M x ≈ V.eval (proj₁ (low-high s M)) x + pow x s * eval (proj₂ (low-high s M)) x
  low-high-eval zero M x = sym (trans (+-identityˡ _) (*-identityˡ _))
  low-high-eval (suc s) (a ▹ M) x = begin
    a + x * eval M x                                ≈⟨ +-cong refl (*-cong refl (low-high-eval s M x)) ⟩
    a + x * (Vl + pow x s * H)                      ≈⟨ +-cong refl (distribˡ x Vl _) ⟩
    a + (x * Vl + x * (pow x s * H))                ≈⟨ sym (+-assoc a _ _) ⟩
    (a + x * Vl) + x * (pow x s * H)                ≈⟨ +-cong refl (sym (*-assoc x (pow x s) H)) ⟩
    (a + x * Vl) + (x * pow x s) * H ∎
    where
    Vl = V.eval (proj₁ (low-high s M)) x
    H = eval (proj₂ (low-high s M)) x

  low-fits : s₀ ≤ suc dP
  low-fits = NP.≤-trans (NP.m≤m+n s₀ s′) (NP.n≤1+n dP)

  eval-fromVec : ∀ {k} (v : Vec Carrier (suc k)) x → eval (fromVec v) x ≈ V.eval v x
  eval-fromVec v x = trans (sym (eval-toVec (fromVec v) x)) (reflexive (P.cong (λ u → V.eval u x) (to-from v)))

-- M₁: the s₀ low coefficients of M; M₂: the remaining dP + 1.
low high : Poly dQ → Poly dP
low M = fromVec (CP.pad low-fits (proj₁ (low-high s₀ M)))
high M = proj₂ (low-high s₀ M)

split-eval : ∀ M x → eval M x ≈ eval (low M) x + pow x s₀ * eval (high M) x
split-eval M x = trans (low-high-eval s₀ M x)
  (+-cong (sym (trans (eval-fromVec (CP.pad low-fits (proj₁ (low-high s₀ M))) x) (CP.eval-pad low-fits _ x))) refl)

-- The inverse direction: M₁ + X^{s₀}·M₂ as a polynomial of degree ≤ dQ.
private
  shift : ∀ s → Poly dP → Poly (s Data.Nat.Base.+ dP)
  shift zero p = p
  shift (suc s) p = 0# ▹ shift s p

  shift-eval : ∀ s p x → eval (shift s p) x ≈ pow x s * eval p x
  shift-eval zero p x = sym (*-identityˡ _)
  shift-eval (suc s) p x = trans (+-identityˡ _) (trans (*-cong refl (shift-eval s p x)) (sym (*-assoc x (pow x s) _)))

join : Poly dP → Poly dP → Poly dQ
join M₁ M₂ = addP (Dense.pad (NP.m≤n+m dP s₀) M₁) (shift s₀ M₂)

join-eval : ∀ M₁ M₂ x → eval (join M₁ M₂) x ≈ eval M₁ x + pow x s₀ * eval M₂ x
join-eval M₁ M₂ x = trans (add-eval (Dense.pad (NP.m≤n+m dP s₀) M₁) (shift s₀ M₂) x) (+-cong (Dense.pad-eval (NP.m≤n+m dP s₀) M₁ x) (shift-eval s₀ M₂ x))

------------------------------------------------------------------------
-- The DECS at degree dP.

-- (P(e), (M₁(e), M₂(e))).
Answer : Set
Answer = Vec Carrier n × (Carrier × Carrier)

-- The committed polynomials: M₁, M₂ and the rows P.
polys : DecsData → Vec (Poly dP) (suc (suc n))
polys (Ps , M) = low M ∷ high M ∷ Ps

vals : Answer → Vec Carrier (suc (suc n))
vals (v , (a , b)) = a ∷ b ∷ v

answer : DecsData → Fin N → Answer
answer (Ps , M) j = map (λ p → eval p (lookup 𝔼 j)) Ps , (eval (low M) (lookup 𝔼 j) , eval (high M) (lookup 𝔼 j))

vals-answer : ∀ d j → Pointwise _≈_ (vals (answer d j)) (map (λ p → eval p (lookup 𝔼 j)) (polys d))
vals-answer (Ps , M) j = refl ∷ refl ∷ PW.refl refl

open import SmallWood.DECS K _≟_ dP η (suc (suc n)) h 𝔼 _≟ᴰ_ node {DecsData} {Answer} leaf
  using (Rand; decs; Challenge; CommitSpec; commit-prover; commitment; challenge-of) public

------------------------------------------------------------------------
-- The scheme seen by the LCS.

-- M(e) = M₁(e) + e^{s₀}·M₂(e), decided.
recombines : Carrier → Fin N → Carrier × Carrier → Data.Bool.Base.Bool
recombines m j (m₁ , m₂) = does (m ≟ (m₁ + pow (lookup 𝔼 j) s₀ * m₂))

decs-lcs : Challenge polys answer vals vals-answer → Scheme DecsData (Rand polys answer vals vals-answer) (Fin N) Evaluations
decs-lcs Γ = record
  { Com = Scheme.Com D
  ; State = Scheme.State D
  ; Proof = (Carrier × Carrier) × Scheme.Proof D
  ; commit = Scheme.commit D
  ; answer = λ d j → evaluations d (lookup 𝔼 j)
  ; reveal = λ st j → evaluations (proj₁ st) (lookup 𝔼 j) , proj₂ (proj₁ (Scheme.reveal D st j)) , proj₂ (Scheme.reveal D st j)
  ; check = λ c j a pr → recombines (proj₂ a) j (proj₁ pr) ∧ Scheme.check D c j (proj₁ a , proj₁ pr) (proj₂ pr)
  ; reveal-answer = λ d ρ j → P.refl
  ; reveal-check = λ { (Ps , M) ρ j → P.cong₂ _∧_ (dec-true (_ ≟ _) (split-eval M (lookup 𝔼 j))) (Scheme.reveal-check D (Ps , M) ρ j) } }
  where D = decs polys answer vals vals-answer Γ

meaning : ∀ Γ d j → Scheme.answer (decs-lcs Γ) d j ≡ evaluations d (lookup 𝔼 j)
meaning Γ d j = P.refl
