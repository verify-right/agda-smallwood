{-# OPTIONS --safe --without-K #-}
-- Compiler 1 with SmallWood-LCS (ePrint 2026/2880, Fig. 6 with Fig. 8).
--
-- The LCS commits to a matrix. The witness (w, t) is laid out as the n
-- rows of length s of the vector ι(w) ++ t (`layout`), which needs
-- ω + τ = n·s (`fits`). An affine constraint ⟨a, ι(w)⟩ + ⟨b, t⟩ + c = v
-- becomes the LCS constraint ⟨A, W⟩ = v − c with A the layout of a ++ b
-- (`statement`, `holds`). `compiler1-lcs-complete` is Compiler 1's
-- completeness for this LCS over any DECS that answers point queries with
-- evaluations. Remaining assumptions: the SC-IP's completeness, a complete
-- linearization stage (`SmallWood.LinearizationStage` for m ≥ 1,
-- `linear-only` for m = 0), and the DECS laws.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Vec.Base using (Vec; _++_)
open import Relation.Binary.Definitions using (Decidable)
import Polynomial.Newton
module SmallWood.Compiler1LCS {ℓ} (K : CommutativeRing 0ℓ ℓ) (_≟_ : Decidable (CommutativeRing._≈_ K))
  {A : Set} (ι : A → CommutativeRing.Carrier K) (ω ρ : ℕ)
  (n s₀ s′ : ℕ) (Ω : Vec (CommutativeRing.Carrier K) (suc s₀)) (Ω′ : Vec (CommutativeRing.Carrier K) s′)
  (units : Polynomial.Newton.Units K (Ω ++ Ω′)) (units-Ω : Polynomial.Newton.Units K Ω) where

import Data.Nat.Base as N
open import Data.Bool.Base using (Bool; true)
open import Data.Unit.Base using (⊤)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using ([]; _∷_; lookup; map; take; drop)
import Data.Vec.Properties as VecP
open import Data.List.Base as List using (List)
open import Data.List.Relation.Unary.All as All using (All)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import SmallWood.Interaction
open import SmallWood.Commitment using (Scheme; CommitProve; reindex)
open import SmallWood.SVCS K ι
open import SmallWood.CBIP K ι ω ρ using (Shape; SCIP; total)
open import SmallWood.Compiler1 K _≟_ ι ω ρ using (compiler1-cp; compiler1-cp-complete)
open import SmallWood.LCS K _≟_ n s₀ s′ Ω Ω′ units units-Ω using (s; Matrix; inner; Stmt; Rel; DecsData; Evaluations; evaluations; Rand; lcs)

open CommutativeRing K
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum)

------------------------------------------------------------------------
-- Laying a vector out as rows.

chunks : ∀ k → Vec Carrier (k N.* s) → Vec (Vec Carrier s) k
chunks N.zero _ = []
chunks (suc k) v = take s v ∷ chunks k (drop s v)

private
  dot-sum : ∀ {m} (u v : Vec Carrier m) → sum (λ j → lookup u j * lookup v j) ≈ dot u v
  dot-sum [] [] = refl
  dot-sum (a ∷ u) (b ∷ v) = +-cong refl (dot-sum u v)

-- ⟨chunks a, chunks x⟩ = ⟨a, x⟩.
inner-chunks : ∀ k (a x : Vec Carrier (k N.* s)) →
  sum (λ r → sum (λ j → lookup (lookup (chunks k a) r) j * lookup (lookup (chunks k x) r) j)) ≈ dot a x
inner-chunks N.zero [] [] = refl
inner-chunks (suc k) a x = begin
  sum (λ j → lookup (take s a) j * lookup (take s x) j) + _
    ≈⟨ +-cong (dot-sum (take s a) (take s x)) (inner-chunks k (drop s a) (drop s x)) ⟩
  dot (take s a) (take s x) + dot (drop s a) (drop s x)
    ≈⟨ sym (dot-++ (take s a) (drop s a) (take s x) (drop s x)) ⟩
  dot (take s a ++ drop s a) (take s x ++ drop s x)
    ≡⟨ P.cong₂ dot (VecP.take++drop≡id s a) (VecP.take++drop≡id s x) ⟩
  dot a x ∎

private
  dot-subst : ∀ {p q} (e : p ≡ q) (a x : Vec Carrier p) → dot (P.subst (Vec Carrier) e a) (P.subst (Vec Carrier) e x) ≡ dot a x
  dot-subst P.refl a x = P.refl

------------------------------------------------------------------------
-- The witness layout and the constraint translation.

module _ (τ : ℕ) (fits : ω N.+ τ ≡ n N.* s) where

  flat : Vec Carrier (ω N.+ τ) → Vec Carrier (n N.* s)
  flat = P.subst (Vec Carrier) fits

  layout : Witness ω τ → Matrix s
  layout (w , t) = chunks n (flat (map ι w ++ t))

  form-matrix : Form ω τ → Matrix s
  form-matrix (form a b c) = chunks n (flat (a ++ b))

  -- ⟨A_f, W⟩ + c = f(w, t).
  form-inner : ∀ f z → inner (form-matrix f) (layout z) + Form.const f ≈ apply ω τ f z
  form-inner (form a b c) (w , t) = +-cong (begin
    inner (chunks n (flat (a ++ b))) (chunks n (flat (map ι w ++ t)))
      ≈⟨ inner-chunks n (flat (a ++ b)) (flat (map ι w ++ t)) ⟩
    dot (flat (a ++ b)) (flat (map ι w ++ t))
      ≡⟨ dot-subst fits (a ++ b) (map ι w ++ t) ⟩
    dot (a ++ b) (map ι w ++ t)
      ≈⟨ dot-++ a b (map ι w) t ⟩
    dot a (map ι w) + dot b t ∎) refl

  statement : ∀ {m′} → Instance ω τ m′ → Stmt
  statement i = List.map (λ fv → form-matrix (proj₁ fv) , proj₂ fv - Form.const (proj₁ fv)) (Instance.linear i)

  holds : ∀ {m′} {i : Instance ω τ m′} {z} → LinearHolds ω τ i z → Rel (statement i) (layout z)
  holds {z = z} h = AllP.map⁺ (All.map (λ {fv} e → one (proj₁ fv) (proj₂ fv) e) h)
    where
    one : ∀ f v → apply ω τ f z ≈ v → inner (form-matrix f) (layout z) ≈ v - Form.const f
    one f v e = begin
      I                       ≈⟨ sym (trans (+-assoc I c (- c)) (trans (+-cong refl (-‿inverseʳ c)) (+-identityʳ I))) ⟩
      (I + c) - c             ≈⟨ +-cong (trans (form-inner f z) e) refl ⟩
      v - c ∎
      where
      I = inner (form-matrix f) (layout z)
      c = Form.const f

------------------------------------------------------------------------
-- Compiler 1 with SmallWood-LCS.

module _ {X : Set} {R : X → Vec A ω → Set ℓ} {sh : Shape} {m : ℕ} (ip : SCIP X R sh m)
  (fits : ω N.+ (total sh N.+ ρ) ≡ n N.* s)
  {RandD : Set} (decs : Scheme DecsData RandD Carrier Evaluations)
  (decs-meaning : ∀ d e → Scheme.answer decs d e ≡ evaluations d e)
  {m′ : ℕ} (linearize : Stage (Instance ω (total sh N.+ ρ) m) (Witness ω (total sh N.+ ρ)) (Instance ω (total sh N.+ ρ) m′))
  (linearize-complete : StageComplete (Satisfies ω (total sh N.+ ρ)) (LinearHolds ω (total sh N.+ ρ) {m′}) linearize) where

  private τ = total sh N.+ ρ

  lcs-on-witness : CommitProve (Witness ω τ) (Rand decs decs-meaning) (Instance ω τ m′) ℓ
  lcs-on-witness = reindex (layout τ fits) (statement τ fits) (lcs decs decs-meaning)

  compiler1-lcs : Reduction X (Witness ω τ × Rand decs decs-meaning) Bool ⊤
  compiler1-lcs = compiler1-cp ip linearize linearize-complete lcs-on-witness (λ {i} {z} → holds τ fits {m′} {i} {z})

  compiler1-lcs-complete : Complete (λ x zρ → R x (proj₁ (proj₁ zρ))) (λ b _ → b ≡ true) compiler1-lcs
  compiler1-lcs-complete = compiler1-cp-complete ip linearize linearize-complete lcs-on-witness (λ {i} {z} → holds τ fits {m′} {i} {z})
