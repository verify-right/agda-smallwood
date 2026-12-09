{-# OPTIONS --safe --without-K #-}
-- Statistical hiding of one masked multilinear evaluation in SmallWood+
-- (Feneuil, Provin, Rivain, ePrint 2026/2880, §5.1, Definition 12,
-- equation (7), Lemma 1).
--
-- F ⊆ K are finite commutative rings; F embeds in K through ι, which
-- preserves + and ·. A witness table W on {0,1}^ℓ (with K entries) is
-- masked by k independent uniform values m ∈ F^k placed at Boolean
-- positions b₁, …, b_k:
--   T(W, m) = W + Σⱼ [bⱼ ↦ ι(mⱼ)]                       (`masked`).
-- At a point r ∈ K^ℓ,
--   MLE(T(W, m))(r) = MLE(W)(r) + L_r(m),  L_r(m) = Σⱼ ι(mⱼ)·χ_{bⱼ}(r)
-- (`masked-eval`), and L_r is a group homomorphism F^k → K that is
-- F-linear (`L-hom`, `L-scale`).
--
-- Surjectivity is constructive. Basis evidence: e₁, …, e_η ∈ K and
-- coordinates with y = Σᵢ ι(coordᵢ(y))·eᵢ (`Basis`). Spanning evidence:
-- eᵢ = Σⱼ ι(Aᵢⱼ)·cⱼ for the columns cⱼ = χ_{bⱼ}(r) (`Spans`). Then
-- sⱼ(y) = Σᵢ coordᵢ(y)·Aᵢⱼ is a section: L(s(y)) = y (`section`).
--
-- Results, with `Probability.AffineUniform`:
--   * `uniform`: Σ_m g(MLE(T(W, m))(r)) = |ker L|·Σ_{y∈K} g(y), i.e. the
--     masked evaluation is uniform on K;
--   * `witness-independent`: its law is the same for every W;
--   * `kernel-size`: |ker L|·|K| = |F|^k; with a basis that also has
--     unique coordinates (`Independent`), |K| = |F|^η (`field-size`),
--     so |ker L|·|F|^η = |F|^k (`fibre-size`) and k ≥ η when |F| ≥ 2
--     (`masks-needed`, the counting form of Lemma 1).
-- `spans-cong` and `spans-scale` transfer a spanning certificate to
-- pointwise equal columns and to columns scaled by a unit.
-- This is uniformity of a single evaluation on all of K. If the columns
-- only span a proper F-subspace, the evaluation is uniform on a proper
-- affine image, which is weaker than Definition 12. Hiding of a full,
-- adaptive transcript with several evaluations is not proved here.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Finite using (Finite)
module SmallWood.Hiding {ℓf ℓk} (F : CommutativeRing 0ℓ ℓf) (K : CommutativeRing 0ℓ ℓk)
  (FF : Finite (CommutativeRing.setoid F)) (FK : Finite (CommutativeRing.setoid K))
  (ι : CommutativeRing.Carrier F → CommutativeRing.Carrier K)
  (ι-cong : ∀ {a b} → CommutativeRing._≈_ F a b → CommutativeRing._≈_ K (ι a) (ι b))
  (ι-+ : ∀ a b → CommutativeRing._≈_ K (ι (CommutativeRing._+_ F a b)) (CommutativeRing._+_ K (ι a) (ι b)))
  (ι-* : ∀ a b → CommutativeRing._≈_ K (ι (CommutativeRing._*_ F a b)) (CommutativeRing._*_ K (ι a) (ι b)))
  where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _^_; _∸_)
import Data.Nat.Base as N
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Bool.Base using (Bool)
open import Data.Vec.Base using (Vec; lookup; tabulate)
import Data.Vec.Properties as VecP
import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
open import Data.Product.Base using (Σ; _,_)
open import Data.List.Base using (length)
import Data.List.Properties as ListP
open import Function.Base using (_∘_)
open import Relation.Nullary.Decidable using (Dec; map′)
import Level
open import Relation.Binary.PropositionalEquality as P using (_≡_)
import Algebra.Construct.Pointwise
import Algebra.Properties.Group
import Algebra.Properties.CommutativeMonoid.Sum as CommutativeMonoidSum
import Algebra.Properties.Semiring.Sum as SemiringSum
open import Probability.Finite using (transport; vectors; vectors-size; module Map)
import Probability.AffineUniform

private
  module F = CommutativeRing F
  module K = CommutativeRing K
  module FF = Finite FF
  module FK = Finite FK
  module ΣF = CommutativeMonoidSum F.+-commutativeMonoid
  module ΣK = CommutativeMonoidSum K.+-commutativeMonoid
  module ΣK* = SemiringSum K.semiring
  module KG = Algebra.Properties.Group K.+-group
  open import Relation.Binary.Reasoning.Setoid K.setoid

  ι-0 : ι F.0# K.≈ K.0#
  ι-0 = KG.identityʳ-unique (ι F.0#) (ι F.0#) (K.trans (K.sym (ι-+ F.0# F.0#)) (ι-cong (F.+-identityʳ F.0#)))

  ι-sum : ∀ {n} (a : Fin n → F.Carrier) → ι (ΣF.sum a) K.≈ ΣK.sum (ι ∘ a)
  ι-sum {zero} a = ι-0
  ι-sum {suc n} a = K.trans (ι-+ _ _) (K.+-cong K.refl (ι-sum (a ∘ Fin.suc)))

------------------------------------------------------------------------
-- Masks: the group F^k under pointwise addition, finite.

module Masks (k : ℕ) where
  group = Algebra.Construct.Pointwise.group (Fin k) F.+-group
  open import Algebra.Bundles using (Group)
  module G = Group group

  finite : Finite G.setoid
  finite = transport (vectors FF k) decide lookup tabulate to from
    where
    decide : ∀ m m′ → Dec (∀ j → m j F.≈ m′ j)
    decide m m′ = map′ PW.tabulate⁻ PW.tabulate⁺ (PW.decidable FF._≟_ (tabulate m) (tabulate m′))

    to : ∀ {v m} → (∀ j → m j F.≈ lookup v j) → PW.Pointwise F._≈_ (tabulate m) v
    to {v} e = P.subst (PW.Pointwise F._≈_ _) (VecP.tabulate∘lookup v) (PW.tabulate⁺ e)

    from : ∀ {v m} → PW.Pointwise F._≈_ (tabulate m) v → ∀ j → m j F.≈ lookup v j
    from {v} e = PW.tabulate⁻ (P.subst (PW.Pointwise F._≈_ _) (P.sym (VecP.tabulate∘lookup v)) e)

  size : Finite.size finite ≡ FF.size ^ k
  size = P.trans (ListP.length-map lookup (Finite.elements (vectors FF k))) (vectors-size FF k)

------------------------------------------------------------------------
-- Bases of K over F.

-- An F-basis of K, given by its coordinates.
record Basis (η : ℕ) : Set (ℓf Level.⊔ ℓk) where
  field
    e : Fin η → K.Carrier
    coord : K.Carrier → Fin η → F.Carrier
    expand : ∀ y → y K.≈ ΣK.sum (λ i → ι (coord y i) K.* e i)

-- Unique coordinates: Σᵢ ι(aᵢ)·eᵢ has coordinates a.
record Independent {η} (basis : Basis η) : Set (ℓf Level.⊔ ℓk) where
  open Basis basis
  field
    coord-cong : ∀ {y y′} → y K.≈ y′ → ∀ i → coord y i F.≈ coord y′ i
    unique : ∀ (a : Fin η → F.Carrier) i → coord (ΣK.sum (λ i′ → ι (a i′) K.* e i′)) i F.≈ a i

-- Coordinates as a bijection F^η → K: decode(a) = Σᵢ ι(aᵢ)·eᵢ.
module Coordinates {η} (basis : Basis η) (independent : Independent basis) where
  open Basis basis
  open Independent independent

  decode : (Fin η → F.Carrier) → K.Carrier
  decode a = ΣK.sum (λ i → ι (a i) K.* e i)

  decode-cong : ∀ {a a′} → (∀ i → a i F.≈ a′ i) → decode a K.≈ decode a′
  decode-cong h = ΣK.sum-cong-≋ (λ i → K.*-cong (ι-cong (h i)) K.refl)

  decode-injective : ∀ {a a′} → decode a K.≈ decode a′ → ∀ i → a i F.≈ a′ i
  decode-injective {a} {a′} h i = F.trans (F.sym (unique a i)) (F.trans (coord-cong h i) (unique a′ i))

  private
    module D = Map (Masks.finite η) FK decode
    module DI = D.Injective decode-cong decode-injective

    every : ∀ y → D.fibre y ≡ 1
    every y = DI.fibre-at (coord y) y (K.sym (expand y))

  -- Sums over K are sums over coordinate vectors.
  sum-decode : ∀ g → FK.Respects g → Finite.sum (Masks.finite η) (λ a → g (decode a)) ≡ FK.sum g
  sum-decode g resp = P.trans (D.uniform 1 every g resp) (NP.*-identityˡ _)

-- |K| = |F|^η.
field-size : ∀ {η} (basis : Basis η) → Independent basis → FK.size ≡ FF.size ^ η
field-size {η} basis independent = P.sym (P.trans (P.sym (Masks.size η))
  (P.trans (P.sym (Finite.sum-one (Masks.finite η)))
    (P.trans (Coordinates.sum-decode basis independent (λ _ → 1) (λ _ → P.refl)) FK.sum-one)))

------------------------------------------------------------------------
-- The masking map L(m) = Σⱼ ι(mⱼ)·cⱼ for columns c ∈ K^k.

module Linear {k} (c : Fin k → K.Carrier) where
  open Masks k public

  L : (Fin k → F.Carrier) → K.Carrier
  L m = ΣK.sum (λ j → ι (m j) K.* c j)

  L-cong : ∀ {m m′} → (∀ j → m j F.≈ m′ j) → L m K.≈ L m′
  L-cong e = ΣK.sum-cong-≋ (λ j → K.*-cong (ι-cong (e j)) K.refl)

  L-hom : ∀ m m′ → L (λ j → m j F.+ m′ j) K.≈ L m K.+ L m′
  L-hom m m′ = K.trans (ΣK.sum-cong-≋ (λ j → K.trans (K.*-cong (ι-+ (m j) (m′ j)) K.refl) (K.distribʳ (c j) _ _)))
    (ΣK.∑-distrib-+ (λ j → ι (m j) K.* c j) (λ j → ι (m′ j) K.* c j))

  L-scale : ∀ a m → L (λ j → a F.* m j) K.≈ ι a K.* L m
  L-scale a m = K.trans (ΣK.sum-cong-≋ (λ j → K.trans (K.*-cong (ι-* a (m j)) K.refl) (K.*-assoc _ _ _)))
    (K.sym (ΣK*.*-distribˡ-sum (ι a) (λ j → ι (m j) K.* c j)))

  -- The columns span the basis: eᵢ = Σⱼ ι(Aᵢⱼ)·cⱼ.
  record Spans {η} (basis : Basis η) : Set (ℓf Level.⊔ ℓk) where
    field
      A : Fin η → Fin k → F.Carrier
      span : ∀ i → Basis.e basis i K.≈ L (A i)

  module Surjective {η} (basis : Basis η) (spans : Spans basis) where
    open Basis basis
    open Spans spans

    -- sⱼ(y) = Σᵢ coordᵢ(y)·Aᵢⱼ.
    section : K.Carrier → Fin k → F.Carrier
    section y j = ΣF.sum (λ i → coord y i F.* A i j)

    section-correct : ∀ y → L (section y) K.≈ y
    section-correct y = begin
      ΣK.sum (λ j → ι (ΣF.sum (λ i → coord y i F.* A i j)) K.* c j)
        ≈⟨ ΣK.sum-cong-≋ (λ j → K.trans (K.*-cong (K.trans (ι-sum (λ i → coord y i F.* A i j))
                                                              (ΣK.sum-cong-≋ (λ i → ι-* (coord y i) (A i j)))) K.refl)
                                         (ΣK*.*-distribʳ-sum (c j) (λ i → ι (coord y i) K.* ι (A i j)))) ⟩
      ΣK.sum (λ j → ΣK.sum (λ i → (ι (coord y i) K.* ι (A i j)) K.* c j))
        ≈⟨ ΣK.∑-comm (λ j i → (ι (coord y i) K.* ι (A i j)) K.* c j) ⟩
      ΣK.sum (λ i → ΣK.sum (λ j → (ι (coord y i) K.* ι (A i j)) K.* c j))
        ≈⟨ ΣK.sum-cong-≋ (λ i → K.trans (ΣK.sum-cong-≋ (λ j → K.*-assoc (ι (coord y i)) (ι (A i j)) (c j)))
                                         (K.sym (ΣK*.*-distribˡ-sum (ι (coord y i)) (λ j → ι (A i j) K.* c j)))) ⟩
      ΣK.sum (λ i → ι (coord y i) K.* L (A i))
        ≈⟨ ΣK.sum-cong-≋ (λ i → K.*-cong K.refl (K.sym (span i))) ⟩
      ΣK.sum (λ i → ι (coord y i) K.* e i)
        ≈⟨ K.sym (expand y) ⟩
      y ∎

    onto : ∀ y → Σ (Fin k → F.Carrier) (λ m → L m K.≈ y)
    onto y = section y , section-correct y

    open Probability.AffineUniform group K.+-group finite FK
    open Affine L L-cong L-hom onto public using (affine-uniform; translation-invariant; kernel-size; kernel-nonempty; size-bound)
      renaming (module F to Fibres)

  -- With unique coordinates: |ker L|·|F|^η = |F|^k, and k ≥ η when |F| ≥ 2.
  module Sizes {η} (basis : Basis η) (spans : Spans basis) (independent : Independent basis) where
    open Surjective basis spans
    fibre-size : Fibres.fibre K.0# N.* FF.size ^ η ≡ FF.size ^ k
    fibre-size = P.trans (P.cong (Fibres.fibre K.0# N.*_) (P.sym (field-size basis independent)))
      (P.trans kernel-size size)

    masks-needed : 2 ≤ FF.size → η ≤ k
    masks-needed two = NP.≮⇒≥ λ k<η → NP.<⇒≱ (NP.^-monoʳ-< FF.size two k<η)
      (P.subst₂ _≤_ (field-size basis independent) size size-bound)

------------------------------------------------------------------------
-- Masked multilinear evaluations.

module Evaluation {n k} (positions : Fin k → Vec Bool n) (r : Vec K.Carrier n) where
  open import Polynomial.Multilinear K using (Table; mle; χ; indicator; mle-+; mle-zero; mle-cong; mle-indicator)
  open Linear (λ j → χ (positions j) r) public

  -- W with the masks added at their positions.
  masked : Table n → (Fin k → F.Carrier) → Table n
  masked W m b = W b K.+ ΣK.sum (λ j → indicator (positions j) (ι (m j)) b)

  private
    mle-sum : ∀ {k′} (t : Fin k′ → Table n) → mle (λ b → ΣK.sum (λ j → t j b)) r K.≈ ΣK.sum (λ j → mle (t j) r)
    mle-sum {zero} t = mle-zero r
    mle-sum {suc k′} t = K.trans (mle-+ (t Fin.zero) (λ b → ΣK.sum (λ j → t (Fin.suc j) b)) r)
      (K.+-cong K.refl (mle-sum (t ∘ Fin.suc)))

  -- MLE(T(W, m))(r) = MLE(W)(r) + L_r(m).
  masked-eval : ∀ W m → mle (masked W m) r K.≈ mle W r K.+ L m
  masked-eval W m = K.trans (mle-+ W _ r) (K.+-cong K.refl
    (K.trans (mle-sum (λ j → indicator (positions j) (ι (m j))))
      (ΣK.sum-cong-≋ (λ j → mle-indicator (positions j) (ι (m j)) r))))

  module Hidden {η} (basis : Basis η) (spans : Spans basis) where
    open Surjective basis spans public

    -- The masked evaluation is uniform on K.
    uniform : ∀ W g → FK.Respects g →
      Finite.sum finite (λ m → g (mle (masked W m) r)) ≡ Fibres.fibre K.0# N.* FK.sum g
    uniform W g resp = P.trans (Finite.sum-cong finite (λ m → resp (masked-eval W m)))
      (affine-uniform (mle W r) g resp)

    -- Its law does not depend on the witness table.
    witness-independent : ∀ W W′ g → FK.Respects g →
      Finite.sum finite (λ m → g (mle (masked W m) r)) ≡ Finite.sum finite (λ m → g (mle (masked W′ m) r))
    witness-independent W W′ g resp = P.trans (uniform W g resp) (P.sym (uniform W′ g resp))

------------------------------------------------------------------------
-- Spanning certificates under changes of columns.

-- Pointwise equal columns span the same basis.
spans-cong : ∀ {k} {c c′ : Fin k → K.Carrier} → (∀ j → c j K.≈ c′ j) → ∀ {η} {basis : Basis η} →
  Linear.Spans c basis → Linear.Spans c′ basis
spans-cong {c = c} {c′} e sp = record
  { A = Linear.Spans.A sp
  ; span = λ i → K.trans (Linear.Spans.span sp i) (ΣK.sum-cong-≋ (λ j → K.*-cong K.refl (e j))) }

-- If s has an inverse t, the columns s·c span whenever c does: the new
-- coefficients of eᵢ are the old section of t·eᵢ.
spans-scale : ∀ {k} (c : Fin k → K.Carrier) s t → s K.* t K.≈ K.1# → ∀ {η} (basis : Basis η) →
  Linear.Spans c basis → Linear.Spans (λ j → s K.* c j) basis
spans-scale c s t st basis sp = record
  { A = λ i → section (t K.* e i)
  ; span = λ i → begin
      e i                                  ≈⟨ K.sym (K.trans (K.sym (K.*-assoc s t (e i))) (K.trans (K.*-cong st K.refl) (K.*-identityˡ (e i)))) ⟩
      s K.* (t K.* e i)                    ≈⟨ K.*-cong K.refl (K.sym (section-correct (t K.* e i))) ⟩
      s K.* Old.L (section (t K.* e i))    ≈⟨ ΣK*.*-distribˡ-sum s (λ j → ι (section (t K.* e i) j) K.* c j) ⟩
      ΣK.sum (λ j → s K.* (ι (section (t K.* e i) j) K.* c j))
        ≈⟨ ΣK.sum-cong-≋ (λ j → K.trans (K.sym (K.*-assoc s (ι (section (t K.* e i) j)) (c j)))
                                 (K.trans (K.*-cong (K.*-comm s (ι (section (t K.* e i) j))) K.refl) (K.*-assoc (ι (section (t K.* e i) j)) s (c j)))) ⟩
      ΣK.sum (λ j → ι (section (t K.* e i) j) K.* (s K.* c j)) ∎ }
  where
  module Old = Linear c
  open Basis basis
  open Old.Surjective basis sp using (section; section-correct)
