{-# OPTIONS --safe --without-K #-}
-- Direct bound for star-placement hiding in SmallWood+ (ePrint 2026/2880,
-- §5.1, Lemma 2).
--
-- Masks sit at the all-ones vertex and at its single-coordinate flips
-- (k = a + 1 masks), on the first a of ℓ = a + b coordinates. At a point r
-- with every rᵢ ≠ 0, put c = Πᵢ rᵢ and θᵢ = rᵢ⁻¹ − 1. Then the mask columns
-- are c·(1, θ₁, …, θ_a) (`Polynomial.Multilinear.χ-flip`), and c is a
-- unit, so they span K whenever 1, θ₁, …, θ_a do (`star-spans`, via
-- `SmallWood.Hiding.spans-scale`).
--
-- Spanning is supplied as a certificate. A list Φ of maps K → F and
-- `cover`: if every φ ∈ Φ is nonzero at some θᵢ, then 1, θ₁, …, θ_a span
-- K. For an F-basis of K starting with 1, the normalized nonzero linear
-- functionals vanishing at 1 form such a list, with
-- |Φ| = (q^(η−1) − 1)/(q − 1); constructing it is linear algebra not done
-- here. With r uniform on K^ℓ, the bad points are counted directly
-- (`bad-count`, no statistical distance):
--   #bad + n₀^ℓ ≤ N^ℓ + Σ_{φ∈Φ} c_φ^a · N^b,
-- where N = |K|, n₀ = #{x ≠ 0}, c_φ = #{x ≠ 0 : φ(x⁻¹ − 1) = 0}.
-- Every good point hides: the masked evaluation is uniform on K
-- (`good-witness-independent`). `View.real-bound` and
-- `View.simulated-bound` compare the joint view (r, masked evaluation)
-- with (r, uniform y) for any 0/1 test: the scaled counts differ by at
-- most N·q^(a+1)·#bad, the counting form of
-- `Probability.Distance.good-view-bound`. This covers one masked
-- evaluation, not the whole transcript. Dividing by N^ℓ, the failure probability is at most
-- 1 − (1 − 1/N)^ℓ + Σ_φ (c_φ/N)^a, at most ℓ/N + |Φ|·((N/q − 1)/N)^a when
-- c_φ = N/q − 1 (the kernel of a surjective φ, without −1). The published
-- Lemma 2 has 4ℓ/N + 2q^(−(k−η+1)).
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Finite using (Finite)
open import Relation.Nullary.Negation using (¬_)
module SmallWood.StarHiding {ℓf ℓk} (F : CommutativeRing 0ℓ ℓf) (K : CommutativeRing 0ℓ ℓk)
  (FF : Finite (CommutativeRing.setoid F)) (FK : Finite (CommutativeRing.setoid K))
  (ι : CommutativeRing.Carrier F → CommutativeRing.Carrier K)
  (ι-cong : ∀ {a b} → CommutativeRing._≈_ F a b → CommutativeRing._≈_ K (ι a) (ι b))
  (ι-+ : ∀ a b → CommutativeRing._≈_ K (ι (CommutativeRing._+_ F a b)) (CommutativeRing._+_ K (ι a) (ι b)))
  (ι-* : ∀ a b → CommutativeRing._≈_ K (ι (CommutativeRing._*_ F a b)) (CommutativeRing._*_ K (ι a) (ι b)))
  (inv : CommutativeRing.Carrier K → CommutativeRing.Carrier K)
  (inverse : ∀ x → ¬ CommutativeRing._≈_ K x (CommutativeRing.0# K) → CommutativeRing._≈_ K (CommutativeRing._*_ K x (inv x)) (CommutativeRing.1# K))
  where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Fin.Base using (Fin; splitAt; _↑ˡ_; _↑ʳ_)
import Data.Fin.Base as Fin
import Data.Fin.Properties as FinP
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
import Data.Vec.Base
open import Data.List.Base using (List; []; _∷_)
import Data.List.Base as List
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_])
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (Dec; yes; no; does; ¬?; _×-dec_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl)
open import Probability.Finite using (vectors; vectors-size; sum-product; product)
import Polynomial.Multilinear
import SmallWood.Hiding
import Level
import Data.Sum.Base
import Data.List.Relation.Unary.All
import Data.List.Properties
import Probability.FixedWeight
import Probability.Finite
import Probability.ListTotals
import Algebra.Properties.Ring
import Algebra.Properties.Group
import Algebra.Properties.CommutativeSemigroup

private
  module F = CommutativeRing F
  module K = CommutativeRing K
  module FF = Finite FF
  module FK = Finite FK
  open Polynomial.Multilinear K using (χ; ones; flip; χ-ones; χ-flip)
  module H = SmallWood.Hiding F K FF FK ι ι-cong ι-+ ι-*
  open H using (Basis; spans-cong; spans-scale)

  -- 0/1 indicator of a decision.
  ind : ∀ {p} {X : Set p} → Dec X → ℕ
  ind d = if does d then 1 else 0

  ind-≤ : ∀ {p} {X : Set p} (d : Dec X) → ind d ≤ 1
  ind-≤ (yes _) = s≤s z≤n
  ind-≤ (no _) = z≤n

module Star (a b : ℕ) where
  ℓ = a + b
  N = FK.size

  -- Masks: the all-ones vertex, then the flips of the first a coordinates.
  positions : Fin (suc a) → Vec Bool ℓ
  positions Fin.zero = ones
  positions (Fin.suc i) = flip (i ↑ˡ b)

  Nonzero : Vec K.Carrier ℓ → Set ℓk
  Nonzero r = ∀ j → ¬ lookup r j K.≈ K.0#

  -- θᵢ = rᵢ⁻¹ − 1 and the normalized columns (1, θ₁, …, θ_a).
  θ : Vec K.Carrier ℓ → Fin a → K.Carrier
  θ r i = inv (lookup r (i ↑ˡ b)) K.- K.1#

  normalized : (Fin a → K.Carrier) → Fin (suc a) → K.Carrier
  normalized t Fin.zero = K.1#
  normalized t (Fin.suc i) = t i

  module At (r : Vec K.Carrier ℓ) where
    open H.Evaluation positions r public

  private
    inverses : ∀ {n} (rs : Vec K.Carrier n) → (∀ j → ¬ lookup rs j K.≈ K.0#) →
      Polynomial.Multilinear.product K rs K.* Polynomial.Multilinear.product K (Data.Vec.Base.map inv rs) K.≈ K.1#
    inverses [] _ = K.*-identityʳ K.1#
    inverses (x ∷ rs) nz = K.trans (Mul.interchange x _ (inv x) _)
      (K.trans (K.*-cong (inverse x (nz Fin.zero)) (inverses rs (λ j → nz (Fin.suc j)))) (K.*-identityʳ K.1#))
      where module Mul = Algebra.Properties.CommutativeSemigroup K.*-commutativeSemigroup

  -- At a nonzero point, the star columns span K when (1, θ) does.
  star-spans : ∀ r → Nonzero r → ∀ {η} (basis : Basis η) →
    H.Linear.Spans (normalized (θ r)) basis → H.Linear.Spans (λ j → χ (positions j) r) basis
  star-spans r nz basis sp = spans-cong columns-eq
    (spans-scale (normalized (θ r)) (χ ones r) _ unit basis sp)
    where
    unit = K.trans (K.*-cong (χ-ones r) K.refl) (inverses r nz)
    columns-eq : ∀ j → χ ones r K.* normalized (θ r) j K.≈ χ (positions j) r
    columns-eq Fin.zero = K.*-identityʳ (χ ones r)
    columns-eq (Fin.suc i) = K.sym (χ-flip (i ↑ˡ b) r (inv (lookup r (i ↑ˡ b))) (inverse _ (nz (i ↑ˡ b))))

  ----------------------------------------------------------------------
  -- Counting bad points.

  private
    prod = product FK

    product-ones : ∀ {n} (h : Fin n → ℕ) → (∀ j → h j ≡ 1) → prod h ≡ 1
    product-ones {zero} h e = refl
    product-ones {suc n} h e = P.cong₂ _*_ (e Fin.zero) (product-ones (λ j → h (Fin.suc j)) (λ j → e (Fin.suc j)))

    product-zero : ∀ {n} (h : Fin n → ℕ) (j : Fin n) → h j ≡ 0 → prod h ≡ 0
    product-zero h Fin.zero e = P.cong (_* prod (λ i → h (Fin.suc i))) e
    product-zero h (Fin.suc j) e = P.trans (P.cong (h Fin.zero *_) (product-zero (λ i → h (Fin.suc i)) j e)) (NP.*-zeroʳ (h Fin.zero))

    product-≤1 : ∀ {n} (h : Fin n → ℕ) → (∀ j → h j ≤ 1) → prod h ≤ 1
    product-≤1 {zero} h le = s≤s z≤n
    product-≤1 {suc n} h le = NP.*-mono-≤ (le Fin.zero) (product-≤1 (λ j → h (Fin.suc j)) (λ j → le (Fin.suc j)))

    product-const : ∀ n c → prod {n} (λ _ → c) ≡ c ^ n
    product-const zero c = refl
    product-const (suc n) c = P.cong (c *_) (product-const n c)

    product-cong : ∀ {n} {h h′ : Fin n → ℕ} → (∀ j → h j ≡ h′ j) → prod h ≡ prod h′
    product-cong {zero} e = refl
    product-cong {suc n} e = P.cong₂ _*_ (e Fin.zero) (product-cong (λ j → e (Fin.suc j)))

    product-split : ∀ m {n} (h : Fin (m + n) → ℕ) → prod h ≡ prod (λ i → h (i ↑ˡ n)) * prod (λ i → h (m ↑ʳ i))
    product-split zero h = P.sym (NP.+-identityʳ _)
    product-split (suc m) h = P.trans (P.cong (h Fin.zero *_) (product-split m (λ j → h (Fin.suc j))))
      (P.sym (NP.*-assoc (h Fin.zero) _ _))

  -- Factors of the product indicators.
  nonzero : K.Carrier → ℕ
  nonzero x = ind (¬? (x FK.≟ K.0#))

  module Count (Φ : List (K.Carrier → F.Carrier)) where
    -- φ is nonzero at some θᵢ.
    Hit : (K.Carrier → F.Carrier) → Vec K.Carrier ℓ → Set ℓf
    Hit φ r = Σ (Fin a) (λ i → ¬ φ (θ r i) F.≈ F.0#)

    hit? : ∀ φ r → Dec (Hit φ r)
    hit? φ r = FinP.any? (λ i → ¬? (φ (θ r i) FF.≟ F.0#))

    Good : Vec K.Carrier ℓ → Set (ℓf Level.⊔ ℓk)
    Good r = Nonzero r × All (λ φ → Hit φ r) Φ

    nonzero? : ∀ r → Dec (Nonzero r)
    nonzero? r = FinP.all? (λ j → ¬? (lookup r j FK.≟ K.0#))

    good? : ∀ r → Dec (Good r)
    good? r = nonzero? r ×-dec Data.List.Relation.Unary.All.all? (λ φ → hit? φ r) Φ

    bad-of : ∀ {r} → Dec (Good r) → ℕ
    bad-of (yes _) = 0
    bad-of (no _) = 1

    bad : Vec K.Carrier ℓ → ℕ
    bad r = bad-of {r} (good? r)

    -- x ≠ 0 and φ(x⁻¹ − 1) = 0.
    arm : (K.Carrier → F.Carrier) → K.Carrier → ℕ
    arm φ x = ind (¬? (x FK.≟ K.0#) ×-dec (φ (inv x K.- K.1#) FF.≟ F.0#))

    factor : (K.Carrier → F.Carrier) → Fin ℓ → K.Carrier → ℕ
    factor φ j x = [ (λ _ → arm φ x) , (λ _ → 1) ] (splitAt a j)

    NZ : Vec K.Carrier ℓ → ℕ
    NZ r = prod (λ j → nonzero (lookup r j))

    -- All arm coordinates are nonzero and annihilated by φ.
    Annihilated : (K.Carrier → F.Carrier) → Vec K.Carrier ℓ → ℕ
    Annihilated φ r = prod (λ j → factor φ j (lookup r j))

    total : Vec K.Carrier ℓ → ℕ
    total r = List.sum (List.map (λ φ → Annihilated φ r) Φ)

    private
      annihilated : ∀ φ r → Nonzero r → ¬ Hit φ r → Annihilated φ r ≡ 1
      annihilated φ r nz miss = product-ones _ at
        where
        at : ∀ j → factor φ j (lookup r j) ≡ 1
        at j with splitAt a j in eq
        ... | inj₂ _ = refl
        ... | inj₁ i with lookup r j FK.≟ K.0# | φ (inv (lookup r j) K.- K.1#) FF.≟ F.0#
        ...   | yes z | _ = ⊥-elim (nz j z)
        ...   | no _ | yes _ = refl
        ...   | no _ | no fail = ⊥-elim (fail zero-at)
          where
          same : j ≡ i ↑ˡ b
          same = P.trans (P.sym (FinP.join-splitAt a b j)) (P.cong (Data.Sum.Base.[ _↑ˡ b , a ↑ʳ_ ]) eq)
          zero-at : φ (inv (lookup r j) K.- K.1#) F.≈ F.0#
          zero-at with φ (θ r i) FF.≟ F.0#
          ... | yes z = P.subst (λ j′ → φ (inv (lookup r j′) K.- K.1#) F.≈ F.0#) (P.sym same) z
          ... | no nz′ = ⊥-elim (miss (i , nz′))

      some-annihilated : ∀ r → Nonzero r → ∀ Ψ → ¬ All (λ φ → Hit φ r) Ψ →
        1 ≤ List.sum (List.map (λ φ → Annihilated φ r) Ψ)
      some-annihilated r nz [] fail = ⊥-elim (fail [])
      some-annihilated r nz (φ ∷ Ψ) fail with hit? φ r
      ... | yes h = NP.≤-trans (some-annihilated r nz Ψ (λ all → fail (h ∷ all))) (NP.m≤n+m _ (Annihilated φ r))
      ... | no miss = P.subst (λ v → 1 ≤ v + _) (P.sym (annihilated φ r nz miss)) (s≤s z≤n)

      nonzero-zero : ∀ x → x K.≈ K.0# → nonzero x ≡ 0
      nonzero-zero x z with x FK.≟ K.0#
      ... | yes _ = refl
      ... | no nz = ⊥-elim (nz z)

      nonzero-one : ∀ x → ¬ x K.≈ K.0# → nonzero x ≡ 1
      nonzero-one x nz with x FK.≟ K.0#
      ... | yes z = ⊥-elim (nz z)
      ... | no _ = refl

    -- [bad] + [all rᵢ ≠ 0] ≤ 1 + Σ_φ [φ annihilates every arm].
    pointwise : ∀ r → bad r + NZ r ≤ 1 + total r
    pointwise r = go (good? r) (nonzero? r)
      where
      go : (g : Dec (Good r)) → Dec (Nonzero r) → bad-of {r} g + NZ r ≤ 1 + total r
      go (yes _) _ = NP.≤-trans (product-≤1 {ℓ} (λ j → nonzero (lookup r j)) (λ j → ind-≤ (¬? (lookup r j FK.≟ K.0#))))
        (NP.m≤m+n 1 (total r))
      go (no not-good) (yes nz) = P.subst (λ v → 1 + v ≤ 1 + total r)
        (P.sym (product-ones {ℓ} (λ j → nonzero (lookup r j)) (λ j → nonzero-one _ (nz j))))
        (s≤s (some-annihilated r nz Φ (λ all → not-good (nz , all))))
      go (no not-good) (no some-zero) = P.subst (λ v → 1 + v ≤ 1 + total r)
        (P.sym (product-zero {ℓ} (λ i → nonzero (lookup r i)) j (nonzero-zero _ zero-j))) (NP.+-monoʳ-≤ 1 z≤n)
        where
        found : Σ (Fin ℓ) (λ i → ¬ ¬ lookup r i K.≈ K.0#)
        found = FinP.¬∀⇒∃¬ ℓ (λ i → ¬ lookup r i K.≈ K.0#) (λ i → ¬? (lookup r i FK.≟ K.0#)) some-zero
        j : Fin ℓ
        j = proj₁ found
        zero-j : lookup r j K.≈ K.0#
        zero-j with lookup r j FK.≟ K.0#
        ... | yes z = z
        ... | no nz = ⊥-elim (proj₂ found nz)

    -- Column sums.
    private
      Σv = Finite.sum (vectors FK ℓ)

      sum-NZ : Σv NZ ≡ FK.sum nonzero ^ ℓ
      sum-NZ = P.trans (sum-product FK ℓ (λ _ → nonzero)) (product-const ℓ (FK.sum nonzero))

      sum-annihilated : ∀ φ → Σv (Annihilated φ) ≡ FK.sum (arm φ) ^ a * N ^ b
      sum-annihilated φ = P.trans (sum-product FK ℓ (factor φ))
        (P.trans (product-split a (λ j → FK.sum (factor φ j)))
          (P.cong₂ _*_ (P.trans (product-cong (λ i → FK.sum-cong (λ x → P.cong [ (λ _ → arm φ x) , (λ _ → 1) ] (FinP.splitAt-inject+ a b i))))
                                (product-const a _))
                       (P.trans (product-cong (λ i → P.trans (FK.sum-cong (λ x → P.cong [ (λ _ → arm φ x) , (λ _ → 1) ] (FinP.splitAt-raise a b i))) FK.sum-one))
                                (product-const b N))))

      sum-total : ∀ Ψ → Σv (λ r → List.sum (List.map (λ φ → Annihilated φ r) Ψ)) ≡
                        List.sum (List.map (λ φ → Σv (Annihilated φ)) Ψ)
      sum-total [] = Probability.Finite.total-zero (Finite.elements (vectors FK ℓ))
      sum-total (φ ∷ Ψ) = P.trans (Probability.FixedWeight.total-+ (Annihilated φ) _ (Finite.elements (vectors FK ℓ)))
        (P.cong (Σv (Annihilated φ) +_) (sum-total Ψ))

    -- #bad + n₀^ℓ ≤ N^ℓ + Σ_φ c_φ^a·N^b.
    bad-count : Σv bad + FK.sum nonzero ^ ℓ ≤ N ^ ℓ + List.sum (List.map (λ φ → FK.sum (arm φ) ^ a * N ^ b) Φ)
    bad-count = begin
      Σv bad + FK.sum nonzero ^ ℓ
        ≡⟨ P.cong (Σv bad +_) (P.sym sum-NZ) ⟩
      Σv bad + Σv NZ
        ≡⟨ P.sym (Probability.FixedWeight.total-+ bad NZ (Finite.elements (vectors FK ℓ))) ⟩
      Σv (λ r → bad r + NZ r)
        ≤⟨ Probability.Finite.total-mono pointwise (Finite.elements (vectors FK ℓ)) ⟩
      Σv (λ r → 1 + total r)
        ≡⟨ Probability.FixedWeight.total-+ (λ _ → 1) total (Finite.elements (vectors FK ℓ)) ⟩
      Σv (λ _ → 1) + Σv total
        ≡⟨ P.cong₂ _+_ (P.trans (Finite.sum-one (vectors FK ℓ)) (vectors-size FK ℓ))
                       (P.trans (sum-total Φ) (P.cong List.sum (Data.List.Properties.map-cong sum-annihilated Φ))) ⟩
      N ^ ℓ + List.sum (List.map (λ φ → FK.sum (arm φ) ^ a * N ^ b) Φ) ∎
      where open NP.≤-Reasoning

    -- Good points hide, given the covering certificate.
    module Hides {η} (basis : Basis η)
      (cover : ∀ t → All (λ φ → Σ (Fin a) (λ i → ¬ φ (t i) F.≈ F.0#)) Φ → H.Linear.Spans (normalized t) basis) where

      good-spans : ∀ r → Good r → H.Linear.Spans (λ j → χ (positions j) r) basis
      good-spans r (nz , hits) = star-spans r nz basis (cover (θ r) hits)

      -- At a good point the masked evaluation has the same law for every witness.
      good-witness-independent : ∀ r → Good r → ∀ W W′ g → FK.Respects g →
        Finite.sum (H.Masks.finite (suc a)) (λ m → g (Polynomial.Multilinear.mle K (At.masked r W m) r)) ≡
        Finite.sum (H.Masks.finite (suc a)) (λ m → g (Polynomial.Multilinear.mle K (At.masked r W′ m) r))
      good-witness-independent r good = At.Hidden.witness-independent r basis (good-spans r good)

      ------------------------------------------------------------------
      -- Joint view (r, masked evaluation) against (r, uniform y ∈ K).
      -- Counts are scaled to the common denominator N·q^(a+1): the real
      -- experiment weighs each (r, m) by N, the simulator each (r, y) by
      -- q^(a+1). A test T(r, y) ∈ {0, 1} respects ≈ in y.

      private
        Q = FF.size ^ suc a
        Mk = H.Masks.finite (suc a)
        evaluation : Vec K.Carrier ℓ → _ → _ → K.Carrier
        evaluation r W m = Polynomial.Multilinear.mle K (At.masked r W m) r

      real : ∀ W (T : Vec K.Carrier ℓ → K.Carrier → ℕ) → Vec K.Carrier ℓ → ℕ
      real W T r = N * Finite.sum Mk (λ m → T r (evaluation r W m))

      simulated : (T : Vec K.Carrier ℓ → K.Carrier → ℕ) → Vec K.Carrier ℓ → ℕ
      simulated T r = Q * FK.sum (T r)

      module View W (T : Vec K.Carrier ℓ → K.Carrier → ℕ) (T-≤ : ∀ r y → T r y ≤ 1)
        (T-resp : ∀ r → FK.Respects (T r)) where

        private
          sum-≤ : ∀ {s} {S} (FS : Finite {s} S) (g : _ → ℕ) → (∀ x → g x ≤ 1) → Finite.sum FS g ≤ Finite.size FS
          sum-≤ FS g le = P.subst (Finite.sum FS g ≤_) (Finite.sum-one FS)
            (Probability.Finite.total-mono le (Finite.elements FS))

          good-equal : ∀ r → Good r → real W T r ≡ simulated T r
          good-equal r g = begin-equality
            N * Finite.sum Mk (λ m → T r (evaluation r W m))  ≡⟨ P.cong (N *_) (Hd.uniform W (T r) (T-resp r)) ⟩
            N * (Hd.Fibres.fibre K.0# * FK.sum (T r))          ≡⟨ P.sym (NP.*-assoc N _ _) ⟩
            N * Hd.Fibres.fibre K.0# * FK.sum (T r)            ≡⟨ P.cong (_* FK.sum (T r)) (P.trans (NP.*-comm N _) (P.trans Hd.kernel-size (H.Masks.size (suc a)))) ⟩
            Q * FK.sum (T r) ∎
            where
            open NP.≤-Reasoning
            module Hd = At.Hidden r basis (good-spans r g)

          real-≤ : ∀ r → real W T r ≤ N * Q
          real-≤ r = NP.*-monoʳ-≤ N (P.subst (Finite.sum Mk (λ m → T r (evaluation r W m)) ≤_) (H.Masks.size (suc a))
            (sum-≤ Mk (λ m → T r (evaluation r W m)) (λ m → T-≤ r (evaluation r W m))))

          simulated-≤ : ∀ r → simulated T r ≤ N * Q
          simulated-≤ r = P.subst (simulated T r ≤_) (NP.*-comm Q N) (NP.*-monoʳ-≤ Q (sum-≤ FK (T r) (T-≤ r)))

        -- Pointwise: equal at good r, both in [0, N·Q] at bad r.
        real-point : ∀ r → real W T r ≤ simulated T r + N * Q * bad r
        real-point r with good? r
        ... | yes g = NP.≤-trans (NP.≤-reflexive (good-equal r g)) (NP.m≤m+n _ _)
        ... | no _ = NP.≤-trans (NP.≤-trans (real-≤ r) (NP.≤-reflexive (P.sym (NP.*-identityʳ (N * Q))))) (NP.m≤n+m _ _)

        simulated-point : ∀ r → simulated T r ≤ real W T r + N * Q * bad r
        simulated-point r with good? r
        ... | yes g = NP.≤-trans (NP.≤-reflexive (P.sym (good-equal r g))) (NP.m≤m+n _ _)
        ... | no _ = NP.≤-trans (NP.≤-trans (simulated-≤ r) (NP.≤-reflexive (P.sym (NP.*-identityʳ (N * Q))))) (NP.m≤n+m _ _)

        private
          lift : ∀ {u v} → (∀ r → u r ≤ v r + N * Q * bad r) → Σv u ≤ Σv v + N * Q * Σv bad
          lift {u} {v} le = NP.≤-trans (Probability.Finite.total-mono le (Finite.elements (vectors FK ℓ)))
            (NP.≤-reflexive (P.trans (Probability.FixedWeight.total-+ v (λ r → N * Q * bad r) (Finite.elements (vectors FK ℓ)))
              (P.cong (Σv v +_) (Probability.ListTotals.total-scale (N * Q) bad (Finite.elements (vectors FK ℓ))))))

        -- Two-sided bound: the scaled acceptance counts of the real and
        -- simulated joint views differ by at most N·Q·#bad, i.e. the
        -- normalized test error is at most #bad/N^ℓ.
        real-bound : Σv (real W T) ≤ Σv (simulated T) + N * Q * Σv bad
        real-bound = lift real-point

        simulated-bound : Σv (simulated T) ≤ Σv (real W T) + N * Q * Σv bad
        simulated-bound = lift simulated-point

------------------------------------------------------------------------
-- c_φ + 1 = #{θ : φ(θ) = 0}: the arm ratios x ↦ x⁻¹ − 1 biject K ∖ {0}
-- with K ∖ {−1}.

module Ratios (φ : K.Carrier → F.Carrier) (φ-cong : ∀ {x y} → x K.≈ y → φ x F.≈ φ y)
  (φ-minus-one : φ (K.- K.1#) F.≈ F.0#) where

  private
    module KR = Algebra.Properties.Ring K.ring

    -- x = y·(x·y⁻¹) when y ≠ 0, so equal inverses give equal elements.
    cancel : ∀ x y → ¬ y K.≈ K.0# → inv x K.≈ inv y → ¬ x K.≈ K.0# → x K.≈ y
    cancel x y y≠0 same x≠0 = begin
      x                         ≈⟨ K.sym (K.*-identityʳ x) ⟩
      x K.* K.1#                ≈⟨ K.*-cong K.refl (K.sym (inverse y y≠0)) ⟩
      x K.* (y K.* inv y)       ≈⟨ Mul.x∙yz≈y∙xz x y (inv y) ⟩
      y K.* (x K.* inv y)       ≈⟨ K.*-cong K.refl (K.*-cong K.refl (K.sym same)) ⟩
      y K.* (x K.* inv x)       ≈⟨ K.*-cong K.refl (inverse x x≠0) ⟩
      y K.* K.1#                ≈⟨ K.*-identityʳ y ⟩
      y ∎
      where
      open import Relation.Binary.Reasoning.Setoid K.setoid
      module Mul = Algebra.Properties.CommutativeSemigroup K.*-commutativeSemigroup

    inv-cong : ∀ {x y} → x K.≈ y → ¬ x K.≈ K.0# → inv x K.≈ inv y
    inv-cong {x} {y} e x≠0 = begin
      inv x                        ≈⟨ K.sym (K.*-identityʳ (inv x)) ⟩
      inv x K.* K.1#               ≈⟨ K.*-cong K.refl (K.sym (inverse y y≠0)) ⟩
      inv x K.* (y K.* inv y)      ≈⟨ K.sym (K.*-assoc (inv x) y (inv y)) ⟩
      (inv x K.* y) K.* inv y      ≈⟨ K.*-cong (K.trans (K.*-cong K.refl (K.sym e)) (K.trans (K.*-comm (inv x) x) (inverse x x≠0))) K.refl ⟩
      K.1# K.* inv y               ≈⟨ K.*-identityˡ (inv y) ⟩
      inv y ∎
      where
      open import Relation.Binary.Reasoning.Setoid K.setoid
      y≠0 : ¬ y K.≈ K.0#
      y≠0 z = x≠0 (K.trans e z)

    -- An inverse is never 0, unless the ring is trivial and x = 0.
    inv-nonzero : ∀ x → ¬ x K.≈ K.0# → ¬ inv x K.≈ K.0#
    inv-nonzero x x≠0 z = x≠0 (K.trans (K.sym (K.*-identityʳ x))
      (K.trans (K.*-cong K.refl (K.trans (K.sym (inverse x x≠0)) (K.trans (K.*-cong K.refl z) (K.zeroʳ x)))) (K.zeroʳ x)))

    minus-one : ∀ u → u K.- K.1# K.≈ K.- K.1# → u K.≈ K.0#
    minus-one u e = KG.∙-cancelʳ (K.- K.1#) u K.0# (K.trans e (K.sym (K.+-identityˡ (K.- K.1#))))
      where
      module KG = Algebra.Properties.Group K.+-group

  τ : K.Carrier → K.Carrier
  τ x with x FK.≟ K.0#
  ... | yes _ = K.- K.1#
  ... | no _ = inv x K.- K.1#

  private
    τ-cong : ∀ {x y} → x K.≈ y → τ x K.≈ τ y
    τ-cong {x} {y} e with x FK.≟ K.0# | y FK.≟ K.0#
    ... | yes _ | yes _ = K.refl
    ... | yes x0 | no y≠0 = ⊥-elim (y≠0 (K.trans (K.sym e) x0))
    ... | no x≠0 | yes y0 = ⊥-elim (x≠0 (K.trans e y0))
    ... | no x≠0 | no _ = K.+-cong (inv-cong e x≠0) K.refl

    τ-injective : ∀ {x y} → τ x K.≈ τ y → x K.≈ y
    τ-injective {x} {y} e with x FK.≟ K.0# | y FK.≟ K.0#
    ... | yes x0 | yes y0 = K.trans x0 (K.sym y0)
    ... | yes _ | no y≠0 = ⊥-elim (inv-nonzero y y≠0 (minus-one (inv y) (K.sym e)))
    ... | no x≠0 | yes _ = ⊥-elim (inv-nonzero x x≠0 (minus-one (inv x) e))
    ... | no x≠0 | no y≠0 = cancel x y y≠0 (KG.∙-cancelʳ (K.- K.1#) (inv x) (inv y) e) x≠0
      where module KG = Algebra.Properties.Group K.+-group

    module T = Probability.Finite.Map.Injective FK FK τ τ-cong τ-injective

    -- θ ≠ −1 and φ(θ) = 0.
    ratio : K.Carrier → ℕ
    ratio θ = ind (¬? (θ FK.≟ (K.- K.1#)) ×-dec (φ θ FF.≟ F.0#))

    ratio-respects : FK.Respects ratio
    ratio-respects {θ} {θ′} e with θ FK.≟ (K.- K.1#) | θ′ FK.≟ (K.- K.1#) | φ θ FF.≟ F.0# | φ θ′ FF.≟ F.0#
    ... | yes _ | yes _ | _ | _ = refl
    ... | yes m | no m′ | _ | _ = ⊥-elim (m′ (K.trans (K.sym e) m))
    ... | no m | yes m′ | _ | _ = ⊥-elim (m (K.trans e m′))
    ... | no _ | no _ | yes _ | yes _ = refl
    ... | no _ | no _ | yes z | no z′ = ⊥-elim (z′ (F.trans (F.sym (φ-cong e)) z))
    ... | no _ | no _ | no z | yes z′ = ⊥-elim (z (F.trans (φ-cong e) z′))
    ... | no _ | no _ | no _ | no _ = refl

    arm-ratio : ∀ x → ind (¬? (x FK.≟ K.0#) ×-dec (φ (inv x K.- K.1#) FF.≟ F.0#)) ≡ ratio (τ x)
    arm-ratio x with x FK.≟ K.0#
    ... | yes _ with (K.- K.1#) FK.≟ (K.- K.1#)
    ...   | yes _ = refl
    ...   | no m = ⊥-elim (m K.refl)
    arm-ratio x | no x≠0 with (inv x K.- K.1#) FK.≟ (K.- K.1#)
    ...   | yes m = ⊥-elim (inv-nonzero x x≠0 (minus-one (inv x) m))
    ...   | no _ = refl

    -- [θ ≠ −1 ∧ φθ = 0] + [θ = −1] = [φθ = 0].
    split : ∀ θ → ratio θ + ind (θ FK.≟ (K.- K.1#)) ≡ ind (φ θ FF.≟ F.0#)
    split θ with θ FK.≟ (K.- K.1#) | φ θ FF.≟ F.0#
    ... | yes _ | yes _ = refl
    ... | yes m | no z = ⊥-elim (z (F.trans (φ-cong m) φ-minus-one))
    ... | no _ | yes _ = refl
    ... | no _ | no _ = refl

  -- c_φ + 1 = #{θ : φ(θ) = 0}.
  arm-count : FK.sum (λ x → ind (¬? (x FK.≟ K.0#) ×-dec (φ (inv x K.- K.1#) FF.≟ F.0#))) + 1 ≡
              FK.sum (λ θ → ind (φ θ FF.≟ F.0#))
  arm-count = P.trans (P.cong₂ _+_ (P.trans (FK.sum-cong arm-ratio) (T.preserves refl ratio ratio-respects))
                                   (P.sym (P.trans (P.sym (Probability.FixedWeight.count-total (λ y → does (y FK.≟ (K.- K.1#))) FK.elements))
                                     (P.trans (Probability.FixedWeight.count-cong (λ y → FK.does-sym y (K.- K.1#)) FK.elements)
                                              (FK.once (K.- K.1#))))))
    (P.trans (P.sym (Probability.FixedWeight.total-+ ratio _ FK.elements)) (FK.sum-cong split))
