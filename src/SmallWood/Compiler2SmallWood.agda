{-# OPTIONS --safe --without-K #-}
-- Compiler 2 with SmallWood-MPCS on w and SmallWood-LCS on t
-- (ePrint 2026/2880, Fig. 7 with Figs. 8 and 9).
--
-- The MPCS proves rank-one claims ⟨u ⊗ v, W⟩ = y. A claim ⟨a, ι(w)⟩ = y
-- on w is turned into one by a layout `lay` of vectors as matrices
-- (preserving inner products, `lay-inner`) and the pivot identity of
-- `SmallWood.RankOne`: for A = lay a of rank ≤ 1 and any pivot (r₀, j₀),
-- ⟨A[·][j₀] ⊗ A[r₀][·], W⟩ = A[r₀][j₀]·y. Rank ≤ 1 of every w-part is a
-- hypothesis on the SC-IP's checks (`ranked`), not on arbitrary forms;
-- `SmallWood.SumcheckRankOne` proves it for the multilinear sum-check.
-- The LCS proves ⟨chunks b, chunks t⟩ = y − c for each claim on t.
--
-- `compiler2-smallwood-complete` follows from `Compiler2.compiler2-on-complete`.
-- Assumptions: the SC-IP's completeness, a complete linearization stage
-- keeping the rank property, and the DECS laws. The pivot choice matters
-- only for soundness (A[r₀][j₀] must be invertible), which is not used.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Vec.Base using (Vec; _++_)
open import Relation.Binary.Definitions using (Decidable)
import Polynomial.Newton
module SmallWood.Compiler2SmallWood {ℓ} (K : CommutativeRing 0ℓ ℓ) (_≟_ : Decidable (CommutativeRing._≈_ K))
  {A : Set} (ι : A → CommutativeRing.Carrier K) (ω ρ : ℕ)
  -- MPCS parameters
  (n₁ s₁ s₁′ : ℕ) (Ω₁ : Vec (CommutativeRing.Carrier K) (suc s₁)) (Ω₁′ : Vec (CommutativeRing.Carrier K) s₁′)
  (units₁ : Polynomial.Newton.Units K (Ω₁ ++ Ω₁′)) (units-Ω₁ : Polynomial.Newton.Units K Ω₁)
  -- LCS parameters
  (n₂ s₂ s₂′ : ℕ) (Ω₂ : Vec (CommutativeRing.Carrier K) (suc s₂)) (Ω₂′ : Vec (CommutativeRing.Carrier K) s₂′)
  (units₂ : Polynomial.Newton.Units K (Ω₂ ++ Ω₂′)) (units-Ω₂ : Polynomial.Newton.Units K Ω₂) where

import Data.Nat.Base as N
open import Data.Bool.Base using (Bool; true)
open import Data.Unit.Base using (⊤)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (lookup; map)
open import Data.List.Base as List using (List)
open import Data.List.Relation.Unary.All as All using (All)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import SmallWood.Interaction
open import SmallWood.Commitment using (Scheme; CommitProve; reindex)
open import SmallWood.Conjunction using (allCP; Accept)
open import SmallWood.SVCS K ι
open import SmallWood.CBIP K ι ω ρ using (Shape; SCIP; Checks; total)
open import SmallWood.Compiler2 K _≟_ ι ω ρ
open import SmallWood.RankOne K using (Matrix; entry; inner; column; RankLeOne; pivot)
open import SmallWood.Layout K ι using (chunks; inner-chunks; dot-subst)
import SmallWood.LCS K _≟_ n₁ s₁ s₁′ Ω₁ Ω₁′ units₁ units-Ω₁ as L₁
import SmallWood.LCS K _≟_ n₂ s₂ s₂′ Ω₂ Ω₂′ units₂ units-Ω₂ as L₂
import SmallWood.MPCS K _≟_ n₁ s₁ s₁′ Ω₁ Ω₁′ units₁ units-Ω₁ as M

open CommutativeRing K
open import Relation.Binary.Reasoning.Setoid setoid

module _ {X : Set} {R : X → Vec A ω → Set ℓ} {sh : Shape} {m : ℕ} (ip : SCIP X R sh m)
  -- Layout of w-vectors for the MPCS.
  (lay : Vec Carrier ω → Matrix n₁ (suc s₁))
  (lay-inner : ∀ a x → inner (lay a) (lay x) ≈ dot a x)
  (piv : Matrix n₁ (suc s₁) → Fin n₁ × Fin (suc s₁))
  (ranked : ∀ x cs → All (λ e → RankLeOne (lay (proj₁ e))) (Checks.evals (SCIP.checks ip x cs)))
  -- Layout of t for the LCS.
  (fits : total sh N.+ ρ ≡ n₂ N.* suc s₂)
  {Pt₁ : Set} (at₁ : Pt₁ → Carrier) {RandD₁ : Set} (decs₁ : Scheme L₁.DecsData RandD₁ Pt₁ L₁.Evaluations)
  (meaning₁ : ∀ d e → Scheme.answer decs₁ d e ≡ L₁.evaluations d (at₁ e))
  {Pt₂ : Set} (at₂ : Pt₂ → Carrier) {RandD₂ : Set} (decs₂ : Scheme L₂.DecsData RandD₂ Pt₂ L₂.Evaluations)
  (meaning₂ : ∀ d e → Scheme.answer decs₂ d e ≡ L₂.evaluations d (at₂ e))
  {m′ : ℕ} (linearize : Stage (Instance ω (total sh N.+ ρ) m) (Witness ω (total sh N.+ ρ)) (Instance ω (total sh N.+ ρ) m′))
  (linearize-complete : StageComplete (λ i z → Satisfies ω (total sh N.+ ρ) i z × OnW ip (λ a → RankLeOne (lay a)) i)
                                      (λ i z → LinearHolds ω (total sh N.+ ρ) {m′} i z × OnW ip (λ a → RankLeOne (lay a)) i) linearize) where

  private
    τ = total sh N.+ ρ
    Pw : Vec Carrier ω → Set ℓ
    Pw a = RankLeOne (lay a)

  -- ⟨a, ι(w)⟩ = v as the rank-one claim at the pivot of lay a.
  stmt₁ : Q₁ ip → M.Stmt
  stmt₁ (a , v) = let r₀ = proj₁ (piv (lay a)) ; j₀ = proj₂ (piv (lay a))
                  in column (lay a) j₀ , lookup (lay a) r₀ , entry (lay a) r₀ j₀ * v

  cp₁ : CommitProve (Vec A ω) (M.Rand at₁ decs₁ meaning₁) (List (Q₁ ip)) ℓ
  cp₁ = reindex (λ w → lay (map ι w)) (List.map stmt₁) (allCP (M.mpcs at₁ decs₁ meaning₁))

  rel₁ : ∀ {qs w} → Holds₁ ip qs w → All (λ q → Pw (proj₁ q)) qs → CommitProve.Rel cp₁ qs w
  rel₁ {w = w} hs ps = AllP.map⁺ (go hs ps)
    where
    go : ∀ {qs} → Holds₁ ip qs w → All (λ q → Pw (proj₁ q)) qs → All (λ q → M.Rel (stmt₁ q) (lay (map ι w))) qs
    go All.[] All.[] = All.[]
    go {(a , v) List.∷ _} (h All.∷ hs) (rk All.∷ ps) = one All.∷ go hs ps
      where
      r₀ = proj₁ (piv (lay a))
      j₀ = proj₂ (piv (lay a))
      one = trans (sym (pivot (lay a) rk r₀ j₀ (lay (map ι w)))) (*-cong refl (trans (lay-inner a (map ι w)) h))

  -- ⟨b, t⟩ + c = y as ⟨chunks b, chunks t⟩ = y − c.
  flat : Vec Carrier τ → Vec Carrier (n₂ N.* suc s₂)
  flat = P.subst (Vec Carrier) fits

  stmt₂ : Q₂ ip → L₂.Matrix (suc s₂) × Carrier
  stmt₂ ((b , c) , y) = chunks n₂ (suc s₂) (flat b) , y - c

  cp₂ : CommitProve (Vec Carrier τ) (L₂.Rand at₂ decs₂ meaning₂) (List (Q₂ ip)) ℓ
  cp₂ = reindex (λ t → chunks n₂ (suc s₂) (flat t)) (List.map stmt₂) (L₂.lcs at₂ decs₂ meaning₂)

  rel₂ : ∀ {qs t} → Holds₂ ip qs t → CommitProve.Rel cp₂ qs t
  rel₂ {t = t} hs = AllP.map⁺ (All.map (λ {q} h → one q h) hs)
    where
    one : ∀ q → dot (proj₁ (proj₁ q)) t + proj₂ (proj₁ q) ≈ proj₂ q → inner (proj₁ (stmt₂ q)) (chunks n₂ (suc s₂) (flat t)) ≈ proj₂ (stmt₂ q)
    one ((b , c) , y) h = begin
      I                ≈⟨ sym (trans (+-assoc I c (- c)) (trans (+-cong refl (-‿inverseʳ c)) (+-identityʳ I))) ⟩
      (I + c) - c      ≈⟨ +-cong (+-cong (trans (inner-chunks n₂ (suc s₂) (flat b) (flat t)) (reflexive (dot-subst fits b t))) refl) refl ⟩
      (dot b t + c) - c ≈⟨ +-cong h refl ⟩
      y - c ∎
      where I = inner (chunks n₂ (suc s₂) (flat b)) (chunks n₂ (suc s₂) (flat t))

  open On ip Pw ranked {m′} linearize linearize-complete {M.Rand at₁ decs₁ meaning₁} {L₂.Rand at₂ decs₂ meaning₂} {ℓ} {ℓ} cp₁ cp₂ rel₁ rel₂ public
    using () renaming (compiler2-on to compiler2-smallwood; compiler2-on-complete to compiler2-smallwood-complete)
