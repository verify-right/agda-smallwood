{-# OPTIONS --safe --without-K #-}
-- The degree-bad event of DECS extraction and the extraction it permits
-- (ePrint 2026/2880, Appendix D.1).
--
-- Fix, before the challenge, a table of k columns y_c and η masks m_r on
-- the N points (`y`, `mk`). After the rows Γ and the degree-≤ d
-- polynomials R, the fitting set O' is the set of indices j at which
-- R_r(𝔼[j]) = m_r(j) + Σ_c Γ_rc·y_c(j) for every row r (`Fit`).
--   * `badV O' v`: v names a (d + 2)-subset T ⊆ O' on which some column
--     has top_T(y_c) ≠ 0. `degree-bad O'` holds if some v is bad.
--   * `passV v Γ`: v names a T on which some column has a nonzero top
--     and all rows of Γ cancel the tops. It depends only on the table
--     and Γ, so `DegreeRowsUniform.pass-bound` bounds it by |K|^(−η).
--   * `bad-pass`: under `Fit`, badV O' v implies passV v Γ
--     (`DegreeTest.Top.fits-top-lincomb`).
--   * `extract-fits`: if degree-bad O' is false, the extracted
--     polynomial `ext O' c` (degree ≤ d) agrees with y_c on all of O'.
--     With |O'| ≥ d + 1 it interpolates y_c on the first d + 1 indices
--     of O' (`DegreeExtraction.Anchor.anchor-fits` on anchor ∪ {j});
--     otherwise it interpolates on O' and pads with zero coefficients.
--   * `Union.pass-union`: for Γ uniform,
--       Pr_Γ[some (d + 2)-subset passes] ≤ C(N, d + 2)/|K|^η,
--     a union bound over the weight-(d + 2) vectors
--     (`Probability.FixedWeight.fixed-weight-count`).
-- Assumptions: K a commutative ring with decidable equality, finite (for
-- the rows); points pairwise apart.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec)
open import Data.Product.Base using (Σ)
open import Data.Sum.Base using (_⊎_)
open import Probability.Finite using (Finite)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_)
module SmallWood.DegreeExtractionEvent {ℓ} (K : CommutativeRing 0ℓ ℓ) (FK : Finite (CommutativeRing.setoid K))
  (no-zero-divisors : let open CommutativeRing K in ∀ u w → u * w ≈ 0# → u ≈ 0# ⊎ w ≈ 0#)
  (inv : CommutativeRing.Carrier K → CommutativeRing.Carrier K)
  (inverse : ∀ x → ¬ CommutativeRing._≈_ K x (CommutativeRing.0# K) → CommutativeRing._≈_ K (CommutativeRing._*_ K x (inv x)) (CommutativeRing.1# K))
  {N : ℕ} (𝔼 : Vec (CommutativeRing.Carrier K) N)
  (apart : let open CommutativeRing K in ∀ i j → ¬ i ≡ j →
    Σ Carrier (λ u → (Data.Vec.Base.lookup 𝔼 i - Data.Vec.Base.lookup 𝔼 j) * u ≈ 1#))
  (d k η : ℕ) where

open import Data.Nat.Base using (zero; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
import Data.Bool.Properties as BP
open import Data.Fin.Base using (zero; suc)
import Data.Fin.Properties as FinP
open import Data.Vec.Base using ([]; _∷_; lookup; map; replicate)
import Data.Vec.Properties as VecP
open import Data.List.Base as List using (List)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.Propositional.Properties as ∈P
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
open import Relation.Nullary.Decidable using (Dec; yes; no; does; dec-true; dec-false)
open import Relation.Binary.PropositionalEquality as P using ()

open CommutativeRing K hiding (zero)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum)
open import Polynomial.Newton K using (interpolate; at-nodes)
open import Polynomial.Vector semiring using (eval)
open import Probability.FixedWeight using (Vector; weight; vectors; cons; tail)
open import SmallWood.Support
open import SmallWood.DegreeExtraction K no-zero-divisors 𝔼 apart d using (Injective; nodes; nodes-units; Fits; top; module Anchor)
open import SmallWood.DegreeTest K no-zero-divisors using (module Top)
open import SmallWood.DegreeRowsUniform K FK inv inverse using (all-rows; pass; rows; pass-bound)
open import SmallWood.Transition using () renaming (inv to inv′)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ) renaming (_≤_ to _≤ℚ_)
import Data.Rational.Properties as QP
open import Probability.Rational using (uniform; weights; Pr; E; E-+; E-mono; E-cong; ofℕ; indicator; nonneg)
import Probability.FixedWeight as FW
open import SmallWood.Probability using (ofℕ-+)
open import SmallWood.Statistical using (E-const)

private
  module FK = Finite FK

  all-rows-intro : ∀ {m} (b : Fin m → Bool) → (∀ r → b r ≡ true) → all-rows b ≡ true
  all-rows-intro {zero} b h = P.refl
  all-rows-intro {suc m} b h rewrite h zero = all-rows-intro (λ r → b (suc r)) (λ r → h (suc r))

  all-rows-elim : ∀ {m} (b : Fin m → Bool) → all-rows b ≡ true → ∀ r → b r ≡ true
  all-rows-elim {suc m} b h r with b zero in eq
  all-rows-elim {suc m} b h zero | true = eq
  all-rows-elim {suc m} b h (suc r) | true = all-rows-elim (λ r → b (suc r)) h r

  ∧-false-right : ∀ x y → x ∧ y ≡ false → x ≡ true → y ≡ false
  ∧-false-right true y h _ = h

  -- Every 0/1 vector occurs in `vectors n`, up to pointwise equality.
  listed : ∀ {n} (v : Vector n) → Σ (Vector n) (λ v′ → v′ ∈ vectors n × (∀ i → v′ i ≡ v i))
  listed {zero} v = (λ ()) , here P.refl , λ ()
  listed {suc n} v with listed (tail v)
  ... | w , w∈ , ew with v zero in eq
  ...   | false = cons false w , ∈P.∈-++⁺ˡ (∈P.∈-map⁺ (cons false) w∈) , λ { zero → P.sym eq ; (suc i) → ew i }
  ...   | true = cons true w , ∈P.∈-++⁺ʳ (List.map (cons false) (vectors n)) (∈P.∈-map⁺ (cons true) w∈) , λ { zero → P.sym eq ; (suc i) → ew i }

  ∨-false : ∀ a b → a ∨ b ≡ false → a ≡ false × b ≡ false
  ∨-false false false _ = P.refl , P.refl

  any-false : ∀ {A : Set} (f : A → Bool) {xs x} → List.any f xs ≡ false → x ∈ xs → f x ≡ false
  any-false f {x′ List.∷ xs} h (here P.refl) = proj₁ (∨-false (f x′) (List.any f xs) h)
  any-false f {x′ List.∷ xs} h (there m) = any-false f (proj₂ (∨-false (f x′) (List.any f xs) h)) m

  -- `x ∈ insert j a` means x = j or x ∈ a.
  insert-cases : ∀ {n} (j : Fin n) a x → insert j a x ≡ true → x ≡ j ⊎ a x ≡ true
  insert-cases j a x h with x FinP.≟ j
  ... | yes e = Data.Sum.Base.inj₁ e
  ... | no _ = Data.Sum.Base.inj₂ h

  -- Zero-padding a coefficient vector keeps its values.
  pad : ∀ {w m} → w ≤ m → Vec Carrier w → Vec Carrier m
  pad z≤n [] = replicate _ 0#
  pad (s≤s le) (x ∷ xs) = x ∷ pad le xs

  eval-zeros : ∀ m x → eval (replicate m 0#) x ≈ 0#
  eval-zeros zero x = refl
  eval-zeros (suc m) x = trans (+-cong refl (trans (*-cong refl (eval-zeros m x)) (zeroʳ x))) (+-identityʳ 0#)

  eval-pad : ∀ {w m} (le : w ≤ m) xs x → eval (pad le xs) x ≈ eval xs x
  eval-pad {m = m} z≤n [] x = eval-zeros m x
  eval-pad (s≤s le) (a ∷ xs) x = +-cong refl (*-cong refl (eval-pad le xs x))

  ∧-split : ∀ a b → a ∧ b ≡ true → a ≡ true × b ≡ true
  ∧-split true true _ = P.refl , P.refl

  ∧-intro : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
  ∧-intro P.refl P.refl = P.refl

  not-false : ∀ b → not b ≡ false → b ≡ true
  not-false true _ = P.refl

  does-true : ∀ {p} {A : Set p} (a? : Dec A) → does a? ≡ true → A
  does-true (yes a) _ = a

------------------------------------------------------------------------
-- (d + 2)-subsets named by weight vectors.

-- f applied to the (d + 2)-subset named by v; false for other weights.
atV : Vector N → ((T : Vec (Fin N) (suc (suc d))) → Injective T → Bool) → Bool
atV v f = at (weight v NP.≟ suc (suc d))
  where
  at : Dec (weight v ≡ suc (suc d)) → Bool
  at (yes e) = f (fix e (support v)) (fix-injective e (support v) (support-injective v))
  at (no _) = false

private
  atV-true : ∀ v f → atV v f ≡ true →
    Σ (weight v ≡ suc (suc d)) (λ e → f (fix e (support v)) (fix-injective e (support v) (support-injective v)) ≡ true)
  atV-true v f h with weight v NP.≟ suc (suc d)
  ... | yes e = e , h

  atV-false : ∀ v f → atV v f ≡ false → weight v ≡ suc (suc d) →
    Σ (weight v ≡ suc (suc d)) (λ e → f (fix e (support v)) (fix-injective e (support v) (support-injective v)) ≡ false)
  atV-false v f h w with weight v NP.≟ suc (suc d)
  ... | yes e = e , h
  ... | no ne with () ← ne w

  atV-map : ∀ v f g → (∀ T inj → f T inj ≡ true → g T inj ≡ true) → atV v f ≡ true → atV v g ≡ true
  atV-map v f g fg h with weight v NP.≟ suc (suc d)
  ... | yes e = fg _ _ h

module Table (y : Fin k → Fin N → Carrier) (mk : Fin η → Fin N → Carrier) where

  -- Some column has a nonzero top on T.
  nonzero : (T : Vec (Fin N) (suc (suc d))) → Injective T → Bool
  nonzero T inj = not (all-rows (λ c → does (top T inj (y c) FK.≟ 0#)))

  -- Some top is nonzero on T and every row of Γ cancels the tops.
  passV : Vector N → Vec (Fin k → Carrier) η → Bool
  passV v Γ = atV v (λ T inj → nonzero T inj ∧ pass (λ c → top T inj (y c)) (λ r → top T inj (mk r)) Γ)

  -- passV depends on the entries of Γ only.
  passV-cong : ∀ v {Γ Γ′ : Vec (Fin k → Carrier) η} → (∀ r c → lookup Γ r c ≡ lookup Γ′ r c) → passV v Γ ≡ passV v Γ′
  passV-cong v {Γ} {Γ′} e with weight v NP.≟ suc (suc d)
  ... | no _ = P.refl
  ... | yes w = P.cong (nonzero T inj ∧_) (rows-cong (λ r → top T inj (mk r)))
    where
    T = fix w (support v)
    inj = fix-injective w (support v) (support-injective v)
    rows-cong : ∀ (offset : Fin η → Carrier) → pass (λ c → top T inj (y c)) offset Γ ≡ pass (λ c → top T inj (y c)) offset Γ′
    rows-cong offset = all-rows-cong (λ r → Probability.Finite.same-does (λ z → trans (sym (close r)) z) (λ z → trans (close r) z)
      ((offset r + sum (λ c → lookup Γ r c * top T inj (y c))) FK.≟ 0#) ((offset r + sum (λ c → lookup Γ′ r c * top T inj (y c))) FK.≟ 0#))
      where
      import Probability.Finite
      close : ∀ r → offset r + sum (λ c → lookup Γ r c * top T inj (y c)) ≈ offset r + sum (λ c → lookup Γ′ r c * top T inj (y c))
      close r = +-cong refl (Algebra.Properties.CommutativeMonoid.Sum.sum-cong-≋ +-commutativeMonoid (λ c → *-cong (reflexive (e r c)) refl))
        where import Algebra.Properties.CommutativeMonoid.Sum
      all-rows-cong : ∀ {m} {b b′ : Fin m → Bool} → (∀ r → b r ≡ b′ r) → all-rows b ≡ all-rows b′
      all-rows-cong {zero} h = P.refl
      all-rows-cong {suc m} h = P.cong₂ _∧_ (h zero) (all-rows-cong (λ r → h (suc r)))

  -- v names a subset of O' with a nonzero top.
  badV : Vector N → Vector N → Bool
  badV O′ v = atV v (λ T inj → all-rows (λ i → O′ (lookup T i)) ∧ nonzero T inj)

  degree-bad : Vector N → Bool
  degree-bad O′ = List.any (badV O′) (vectors N)

  -- R fits the masked combinations on O'.
  Fit : Vec (Fin k → Carrier) η → Vec (Vec Carrier (suc d)) η → Vector N → Set ℓ
  Fit Γ R O′ = ∀ j → O′ j ≡ true → ∀ r → mk r j + sum (λ c → lookup Γ r c * y c j) ≈ eval (lookup R r) (lookup 𝔼 j)

  bad-pass : ∀ Γ R O′ → Fit Γ R O′ → ∀ v → badV O′ v ≡ true → passV v Γ ≡ true
  bad-pass Γ R O′ fit v = atV-map v _ _ step
    where
    step : ∀ T inj → all-rows (λ i → O′ (lookup T i)) ∧ nonzero T inj ≡ true →
      nonzero T inj ∧ pass (λ c → top T inj (y c)) (λ r → top T inj (mk r)) Γ ≡ true
    step T inj h with ∧-split _ _ h
    ... | inO , nz = ∧-intro nz (all-rows-intro _ (λ r → dec-true (_ FK.≟ 0#) (row r)))
      where
      row : ∀ r → top T inj (mk r) + sum (λ c → lookup Γ r c * top T inj (y c)) ≈ 0#
      row r = Top.fits-top-lincomb (nodes T) (nodes-units T inj) (λ i → mk r (lookup T i)) (λ c i → y c (lookup T i))
        (lookup Γ r) (lookup R r)
        (λ i → trans (fit (lookup T i) (all-rows-elim (λ i → O′ (lookup T i)) inO i) r)
          (reflexive (P.cong (eval (lookup R r)) (P.sym (VecP.lookup-map i (lookup 𝔼) T)))))

  ----------------------------------------------------------------------
  -- Extraction.

  private
    small : ∀ {w} → ¬ suc d ≤ w → w ≤ suc d
    small {w} gt = NP.≤-trans (NP.≤-pred (NP.≰⇒> gt)) (NP.n≤1+n d)

  -- The extracted polynomial of column c.
  ext : Vector N → Fin k → Vec Carrier (suc d)
  ext O′ c = choose (suc d NP.≤? weight O′)
    where
    choose : Dec (suc d ≤ weight O′) → Vec Carrier (suc d)
    choose (yes le) = Anchor.I (fix (weight-prefix (suc d) O′ le) (support (prefix (suc d) O′)))
      (fix-injective (weight-prefix (suc d) O′ le) _ (support-injective (prefix (suc d) O′))) (y c)
    choose (no gt) = pad (small gt) (interpolate (nodes (support O′)) (nodes-units (support O′) (support-injective O′))
      (λ i → y c (lookup (support O′) i)))

  extract-fits : ∀ O′ → degree-bad O′ ≡ false → ∀ c j → O′ j ≡ true → eval (ext O′ c) (lookup 𝔼 j) ≈ y c j
  extract-fits O′ good c j jO with suc d NP.≤? weight O′
  ... | no gt with support-complete O′ j jO
  ...   | i , P.refl = trans (eval-pad (small gt) _ _)
    (trans (reflexive (P.cong (eval (interpolate (nodes S) units yS)) (P.sym (VecP.lookup-map i (lookup 𝔼) S))))
      (at-nodes (nodes S) units yS i))
    where
    S = support O′
    units = nodes-units S (support-injective O′)
    yS = λ i → y c (lookup S i)
  extract-fits O′ good c j jO | yes le with a j in aj
    where a = prefix (suc d) O′
  ... | true with support-complete a j aj
    where a = prefix (suc d) O′
  ...   | i₀ , e₀ with fix-to eA (support a) i₀
    where
    a = prefix (suc d) O′
    eA = weight-prefix (suc d) O′ le
  ...     | i′ , e′ = sym (trans (reflexive (P.cong (y c) (P.sym (P.trans e′ e₀))))
    (trans (A.fits-anchor (y c) i′) (reflexive (P.cong (λ x → eval (A.I (y c)) (lookup 𝔼 x)) (P.trans e′ e₀)))))
    where
    a = prefix (suc d) O′
    eA = weight-prefix (suc d) O′ le
    module A = Anchor (fix eA (support a)) (fix-injective eA _ (support-injective a))
  extract-fits O′ good c j jO | yes le | false = A.anchor-fits T injT covers j cj (y c) zero-top
    where
    a = prefix (suc d) O′
    eA = weight-prefix (suc d) O′ le
    A = fix eA (support a)
    module A = Anchor A (fix-injective eA _ (support-injective a))
    v = insert j a
    wv : weight v ≡ suc (suc d)
    wv = P.trans (weight-insert j a aj) (P.cong suc eA)
    listed-v = listed v
    v′ = proj₁ listed-v
    ev = proj₂ (proj₂ listed-v)
    bad′ = atV-false v′ _ (any-false (badV O′) good (proj₁ (proj₂ listed-v))) (P.trans (weight-cong ev) wv)
    e = proj₁ bad′
    T = fix e (support v′)
    injT = fix-injective e (support v′) (support-injective v′)
    in-v′ : ∀ x → v x ≡ true → Σ (Fin (suc (suc d))) (λ l → lookup T l ≡ x)
    in-v′ x vx with support-complete v′ x (P.trans (ev x) vx)
    ... | i₁ , e₁ with fix-to e (support v′) i₁
    ...   | l , el = l , P.trans el e₁
    T-in-v : ∀ i → v (lookup T i) ≡ true
    T-in-v i with fix-from e (support v′) i
    ... | i₀ , e₀ = P.trans (P.sym (ev (lookup T i))) (P.subst (λ x → v′ x ≡ true) e₀ (support-true v′ i₀))
    T-in-O : ∀ i → O′ (lookup T i) ≡ true
    T-in-O i with insert-cases j a (lookup T i) (T-in-v i)
    ... | Data.Sum.Base.inj₁ eq = P.subst (λ x → O′ x ≡ true) (P.sym eq) jO
    ... | Data.Sum.Base.inj₂ ai = prefix-⊆ (suc d) O′ (lookup T i) ai
    zero-top : top T injT (y c) ≈ 0#
    zero-top = does-true (_ FK.≟ 0#) (all-rows-elim (λ c → does (top T injT (y c) FK.≟ 0#))
      (not-false _ (∧-false-right _ _ (proj₂ bad′) (all-rows-intro (λ i → O′ (lookup T i)) T-in-O))) c)
    covers : ∀ i → Σ (Fin (suc (suc d))) (λ l → lookup T l ≡ lookup A i)
    covers i with fix-from eA (support a) i
    ... | i₀ , e₀ = in-v′ (lookup A i) (insert-keeps j a (lookup A i) (P.subst (λ x → a x ≡ true) e₀ (support-true a i₀)))
    cj = in-v′ j (insert-at j a)

  ----------------------------------------------------------------------
  -- Union over the (d + 2)-subsets.

  module Union (c₀ : Vec (Fin k → Carrier) η) (cs : List (Vec (Fin k → Carrier) η)) (all : c₀ List.∷ cs ≡ rows k η)
    (qη : ℕ) (pos : Finite.size FK Data.Nat.Base.^ η ≡ suc qη) where
    private
      w = weights (uniform (List.length cs))
      Γ : Fin (suc (List.length cs)) → Vec (Fin k → Carrier) η
      Γ i = List.lookup (c₀ List.∷ cs) i
      ε = inv′ qη
      0≤ε : 0ℚ ≤ℚ ε
      0≤ε = SmallWood.Transition.inv-nonneg qη
      is : Vector N → Bool
      is v = weight v Data.Nat.Base.≡ᵇ suc (suc d)

      ind-∨ : ∀ a b → indicator (a ∨ b) ≤ℚ indicator a ℚ.+ indicator b
      ind-∨ true true = QP.≤-trans (QP.≤-reflexive (P.sym (QP.+-identityʳ 1ℚ))) (QP.+-monoʳ-≤ 1ℚ (QP.nonNegative⁻¹ 1ℚ))
      ind-∨ true false = QP.≤-reflexive (P.sym (QP.+-identityʳ 1ℚ))
      ind-∨ false b = QP.≤-reflexive (P.sym (QP.+-identityˡ (indicator b)))

      zero-E : E w (λ _ → indicator false) ≡ 0ℚ
      zero-E = E-const (uniform (List.length cs)) 0ℚ

      all-rows-false : ∀ {m} (b : Fin m → Bool) → all-rows b ≡ false → Σ (Fin m) (λ r → b r ≡ false)
      all-rows-false {suc m} b h with b zero in eq
      ... | false = zero , eq
      ... | true with all-rows-false (λ r → b (suc r)) h
      ...   | r , e = suc r , e

      does-false : ∀ {p} {A : Set p} (a? : Dec A) → does a? ≡ false → ¬ A
      does-false (no ¬a) _ = ¬a

      scaled : ∀ a → 0ℚ ≤ℚ ofℕ a ℚ.* ε
      scaled a = QP.≤-trans (QP.≤-reflexive (P.sym (QP.*-zeroˡ ε)))
        (QP.*-monoʳ-≤-nonNeg ε {{ℚ.nonNegative 0≤ε}} (Probability.Rational.ofℕ-nonneg a))
        where import Probability.Rational

      T→≡ : ∀ b → Data.Bool.Base.T b → b ≡ true
      T→≡ true _ = P.refl

      core : ∀ T inj → Pr w (λ i → nonzero T inj ∧ pass (λ c → top T inj (y c)) (λ r → top T inj (mk r)) (Γ i)) ≤ℚ ofℕ 1 ℚ.* ε
      core T inj with nonzero T inj in nz
      ... | false = QP.≤-trans (QP.≤-reflexive zero-E) (scaled 1)
      ... | true with all-rows-false (λ c → does (top T inj (y c) FK.≟ 0#)) (not-true _ nz)
        where
        not-true : ∀ b → not b ≡ true → b ≡ false
        not-true false _ = P.refl
      ...   | j , dz = QP.≤-trans
        (pass-bound (λ c → top T inj (y c)) (λ r → top T inj (mk r)) c₀ cs all j (does-false (_ FK.≟ 0#) dz) qη pos)
        (QP.≤-reflexive (P.sym (QP.*-identityˡ ε)))

      -- One subset.
      one : ∀ v → Pr w (λ i → passV v (Γ i)) ≤ℚ ofℕ (if is v then 1 else 0) ℚ.* ε
      one v with weight v NP.≟ suc (suc d)
      ... | no ne = QP.≤-trans (QP.≤-reflexive zero-E) (scaled (if is v then 1 else 0))
      ... | yes e = QP.≤-trans (core (fix e (support v)) (fix-injective e (support v) (support-injective v)))
        (QP.≤-reflexive (P.cong (λ b → ofℕ (if b then 1 else 0) ℚ.* ε) (P.sym (T→≡ _ (NP.≡⇒≡ᵇ (weight v) (suc (suc d)) e)))))

    -- Pr_Γ[some subset passes] ≤ (number of weight-(d + 2) vectors)·|K|^(−η).
    union : ∀ vs → Pr w (λ i → List.any (λ v → passV v (Γ i)) vs) ≤ℚ ofℕ (FW.count is vs) ℚ.* ε
    union List.[] = QP.≤-trans (QP.≤-reflexive zero-E) (QP.≤-reflexive (P.sym (QP.*-zeroˡ ε)))
    union (v List.∷ vs) = QP.≤-trans (E-mono (nonneg (uniform (List.length cs))) (λ i → ind-∨ (passV v (Γ i)) (List.any (λ v → passV v (Γ i)) vs)))
      (QP.≤-trans (QP.≤-reflexive (E-+ w (λ i → indicator (passV v (Γ i))) (λ i → indicator (List.any (λ v → passV v (Γ i)) vs)))) (QP.≤-trans (QP.+-mono-≤ (one v) (union vs))
        (QP.≤-reflexive (P.trans (P.sym (QP.*-distribʳ-+ ε (ofℕ (if is v then 1 else 0)) (ofℕ (FW.count is vs))))
          (P.cong (ℚ._* ε) (P.sym (ofℕ-+ (if is v then 1 else 0) (FW.count is vs))))))))

    -- Pr_Γ[some (d + 2)-subset passes] ≤ C(N, d + 2)/|K|^η.
    pass-union : Pr w (λ i → List.any (λ v → passV v (Γ i)) (vectors N)) ≤ℚ ofℕ (FW.choose N (suc (suc d))) ℚ.* ε
    pass-union = QP.≤-trans (union (vectors N)) (QP.≤-reflexive (P.cong (λ n → ofℕ n ℚ.* ε) (FW.fixed-weight-count N (suc (suc d)))))
