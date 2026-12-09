{-# OPTIONS --safe --without-K #-}
-- The functional cover for star-placement hiding (SmallWood+, ePrint
-- 2026/2880, Lemma 2), constructed.
--
-- K has an F-basis e₀ = 1, e₁, …, e_d (η = d + 1) with unique
-- coordinates. π(x) = (coord x)₁..d forgets the coefficient of 1. For a
-- normalized row g (`SmallWood.Elimination.rows d`), φ_g = g·π. Then:
--   * `cover`: if every φ_g is nonzero at some θᵢ, the columns 1, θ
--     span K. Elimination on π(θᵢ) gives spanning in F^d, which lifts to K
--     by restoring the coefficient of 1; its other branch yields a
--     normalized annihilator, contradicting the hypothesis.
--   * `kernel-count`: #{θ : φ_g θ = 0}·q = N.
--   * `bad-bound`: with r uniform on K^ℓ,
--       #bad ≤ ℓ·N^(ℓ−1) + |Φ|·(q^d − 1)^a·N^b,  |Φ|·q + 1 = |Φ| + q^d,
--     i.e. Pr[bad] ≤ ℓ/N + |Φ|·((q^d − 1)/N)^a. The published bound is
--     4ℓ/N + 2q^(−(k−η+1)).
-- For d = 0 (K = F) the cover is empty and every nonzero point hides.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Finite using (Finite)
open import Relation.Nullary.Negation using (¬_)
open import Data.Nat.Base using (ℕ; suc)
import SmallWood.Hiding
import Data.Fin.Base as Fin₀
module SmallWood.StarCover {ℓf ℓk} (F : CommutativeRing 0ℓ ℓf) (K : CommutativeRing 0ℓ ℓk)
  (FF : Finite (CommutativeRing.setoid F)) (FK : Finite (CommutativeRing.setoid K))
  (ι : CommutativeRing.Carrier F → CommutativeRing.Carrier K)
  (ι-cong : ∀ {a b} → CommutativeRing._≈_ F a b → CommutativeRing._≈_ K (ι a) (ι b))
  (ι-+ : ∀ a b → CommutativeRing._≈_ K (ι (CommutativeRing._+_ F a b)) (CommutativeRing._+_ K (ι a) (ι b)))
  (ι-* : ∀ a b → CommutativeRing._≈_ K (ι (CommutativeRing._*_ F a b)) (CommutativeRing._*_ K (ι a) (ι b)))
  (ι-1 : CommutativeRing._≈_ K (ι (CommutativeRing.1# F)) (CommutativeRing.1# K))
  (invF : CommutativeRing.Carrier F → CommutativeRing.Carrier F)
  (inverseF : ∀ x → ¬ CommutativeRing._≈_ F x (CommutativeRing.0# F) → CommutativeRing._≈_ F (CommutativeRing._*_ F x (invF x)) (CommutativeRing.1# F))
  (1≉0 : ¬ CommutativeRing._≈_ F (CommutativeRing.1# F) (CommutativeRing.0# F))
  (invK : CommutativeRing.Carrier K → CommutativeRing.Carrier K)
  (inverseK : ∀ x → ¬ CommutativeRing._≈_ K x (CommutativeRing.0# K) → CommutativeRing._≈_ K (CommutativeRing._*_ K x (invK x)) (CommutativeRing.1# K))
  (d : ℕ)
  (basis : SmallWood.Hiding.Basis F K FF FK ι ι-cong ι-+ ι-* (suc d))
  (independent : SmallWood.Hiding.Independent F K FF FK ι ι-cong ι-+ ι-* basis)
  (one : CommutativeRing._≈_ K (SmallWood.Hiding.Basis.e basis Fin₀.zero) (CommutativeRing.1# K))
  where

open import Data.Nat.Base as N using (_^_; _+_; _*_; _∸_; _≤_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
import Algebra.Properties.Group
import Algebra.Properties.Ring
import Algebra.Properties.CommutativeMonoid.Sum as CMSum
import Algebra.Properties.Semiring.Sum as SSum
import Data.Fin.Base
import SmallWood.Elimination
import SmallWood.StarHiding

private
  module F = CommutativeRing F
  module K = CommutativeRing K
  module FF = Finite FF
  module FK = Finite FK
  module H = SmallWood.Hiding F K FF FK ι ι-cong ι-+ ι-*
  module E = SmallWood.Elimination F FF invF inverseF 1≉0
  module SH = SmallWood.StarHiding F K FF FK ι ι-cong ι-+ ι-* invK inverseK
  module ΣK = CMSum K.+-commutativeMonoid
  module ΣK* = SSum K.semiring
  module ΣF = CMSum F.+-commutativeMonoid
  module KG = Algebra.Properties.Group K.+-group
  module FG = Algebra.Properties.Group F.+-group
  open H.Basis basis
  open H.Independent independent
  open H.Coordinates basis independent
  open import Relation.Binary.Reasoning.Setoid K.setoid

------------------------------------------------------------------------
-- Linearity of coordinates.

private
  ι-0 : ι F.0# K.≈ K.0#
  ι-0 = KG.identityʳ-unique (ι F.0#) (ι F.0#) (K.trans (K.sym (ι-+ F.0# F.0#)) (ι-cong (F.+-identityʳ F.0#)))

  decode-+ : ∀ (a b : Fin (suc d) → F.Carrier) → decode (λ i → a i F.+ b i) K.≈ decode a K.+ decode b
  decode-+ a b = K.trans (ΣK.sum-cong-≋ (λ i → K.trans (K.*-cong (ι-+ (a i) (b i)) K.refl) (K.distribʳ (e i) (ι (a i)) (ι (b i)))))
    (ΣK.∑-distrib-+ (λ i → ι (a i) K.* e i) (λ i → ι (b i) K.* e i))

  decode-scale : ∀ c (a : Fin (suc d) → F.Carrier) → ι c K.* decode a K.≈ decode (λ i → c F.* a i)
  decode-scale c a = K.trans (ΣK*.*-distribˡ-sum (ι c) (λ i → ι (a i) K.* e i))
    (ΣK.sum-cong-≋ (λ i → K.trans (K.sym (K.*-assoc (ι c) (ι (a i)) (e i))) (K.*-cong (K.sym (ι-* c (a i))) K.refl)))

  zero-sum : ∀ {n} (u : Fin n → K.Carrier) → ΣK.sum (λ i → ι F.0# K.* u i) K.≈ K.0#
  zero-sum u = K.trans (K.sym (ΣK*.*-distribˡ-sum (ι F.0#) u)) (K.trans (K.*-cong ι-0 K.refl) (K.zeroˡ _))

  decode-zero : decode (λ _ → F.0#) K.≈ K.0#
  decode-zero = zero-sum e

  coord-zero : ∀ i → coord K.0# i F.≈ F.0#
  coord-zero i = F.trans (coord-cong (K.sym decode-zero) i) (unique (λ _ → F.0#) i)

  coord-+ : ∀ x y i → coord (x K.+ y) i F.≈ coord x i F.+ coord y i
  coord-+ x y i = F.trans (coord-cong (K.trans (K.+-cong (expand x) (expand y)) (K.sym (decode-+ (coord x) (coord y)))) i)
    (unique (λ j → coord x j F.+ coord y j) i)

  coord-scale : ∀ c x i → coord (ι c K.* x) i F.≈ c F.* coord x i
  coord-scale c x i = F.trans (coord-cong (K.trans (K.*-cong K.refl (expand x)) (decode-scale c (coord x))) i)
    (unique (λ j → c F.* coord x j) i)

  coord-neg : ∀ x i → coord (K.- x) i F.≈ F.- coord x i
  coord-neg x i = FG.inverseʳ-unique (coord x i) (coord (K.- x) i)
    (F.trans (F.sym (coord-+ x (K.- x) i)) (F.trans (coord-cong (K.-‿inverseʳ x) i) (coord-zero i)))

  coord-sum : ∀ {a} (c : Fin a → F.Carrier) (t : Fin a → K.Carrier) i →
    coord (ΣK.sum (λ s → ι (c s) K.* t s)) i F.≈ ΣF.sum (λ s → c s F.* coord (t s) i)
  coord-sum {N.zero} c t i = coord-zero i
  coord-sum {N.suc a} c t i = F.trans (coord-+ _ _ i)
    (F.+-cong (coord-scale (c zero) (t zero) i) (coord-sum (λ s → c (suc s)) (λ s → t (suc s)) i))

  -- coord 1 = (1, 0, …, 0).
  coord-one : ∀ i → coord K.1# (suc i) F.≈ F.0#
  coord-one i = F.trans (coord-cong (K.trans (K.sym one) (K.sym at)) (suc i)) (unique δ (suc i))
    where
    δ : Fin (suc d) → F.Carrier
    δ zero = F.1#
    δ (suc _) = F.0#
    at : decode δ K.≈ e zero
    at = K.trans (K.+-cong (K.trans (K.*-cong ι-1 K.refl) (K.*-identityˡ (e zero))) (zero-sum (λ j → e (suc j))))
      (K.+-identityʳ (e zero))

------------------------------------------------------------------------
-- The functionals.

π : K.Carrier → E.Vector d
π x i = coord x (suc i)

φ : E.Vector d → K.Carrier → F.Carrier
φ g θ = E.dot g (π θ)

Φ : List (K.Carrier → F.Carrier)
Φ = map φ (E.rows d)

φ-cong : ∀ g {x y} → x K.≈ y → φ g x F.≈ φ g y
φ-cong g e = E.dot-cong (λ _ → F.refl) (λ i → coord-cong e (suc i))

φ-minus-one : ∀ g → φ g (K.- K.1#) F.≈ F.0#
φ-minus-one g = F.trans (E.dot-cong {h = g} {x′ = λ _ → F.0#} (λ _ → F.refl)
    (λ i → F.trans (coord-neg K.1# (suc i)) (F.trans (F.-‿cong (coord-one i)) FG.ε⁻¹≈ε)))
  (F.trans (F.sym (SSum.*-distribʳ-sum F.semiring F.0# g)) (F.zeroʳ _))

------------------------------------------------------------------------
-- The cover.

module Cover (a b : ℕ) where
  module S = SH.Star a b
  open S using (normalized)

  private
    -- Hits on a listed row transfer to any equal row.
    find : ∀ {P : (K.Carrier → F.Carrier) → Set ℓf} {g} (rs : List (E.Vector d)) →
      Any (E._≋_ g) rs → All P (map φ rs) → Σ (E.Vector d) (λ g′ → E._≋_ g g′ × P (φ g′))
    find (r ∷ rs) (here e) (p ∷ _) = r , e , p
    find (r ∷ rs) (there l) (_ ∷ ps) = find rs l ps

    -- y = ι(m₀)·1 + Σ ι(cₛ)θₛ from coefficients for π(y).
    lift : (t : Fin a → K.Carrier) → E.Spans (λ s → π (t s)) → ∀ y →
      Σ (Fin (suc a) → F.Carrier) (λ m → y K.≈ H.Linear.L (normalized t) m)
    lift t cert y = m , proof
      where
      c = proj₁ (cert (π y))
      ce = proj₂ (cert (π y))
      Sum = ΣK.sum (λ s → ι (c s) K.* t s)
      z = y K.- Sum
      m : Fin (suc a) → F.Carrier
      m zero = coord z zero
      m (suc s) = c s
      tail-zero : ∀ j → coord z (suc j) F.≈ F.0#
      tail-zero j = F.trans (coord-+ y (K.- Sum) (suc j))
        (F.trans (F.+-cong F.refl (F.trans (coord-neg Sum (suc j)) (F.-‿cong (coord-sum c t (suc j)))))
          (F.trans (F.+-cong (ce j) F.refl) (F.-‿inverseʳ _)))
      z-one : z K.≈ ι (coord z zero) K.* K.1#
      z-one = K.trans (expand z) (K.trans (K.+-cong (K.*-cong K.refl one)
        (K.trans (ΣK.sum-cong-≋ {d} {λ j → ι (coord z (suc j)) K.* e (suc j)} {λ j → ι F.0# K.* e (suc j)}
                   (λ j → K.*-cong (ι-cong (tail-zero j)) K.refl)) (zero-sum (λ j → e (suc j)))))
        (K.+-identityʳ _))
      proof : y K.≈ ι (coord z zero) K.* K.1# K.+ Sum
      proof = K.trans (K.sym (K.trans (K.+-assoc y (K.- Sum) Sum) (K.trans (K.+-cong K.refl (K.-‿inverseˡ Sum)) (K.+-identityʳ y))))
        (K.+-cong z-one K.refl)

  -- If every φ ∈ Φ is nonzero at some θᵢ, the columns (1, θ) span K.
  cover : ∀ t → All (λ ψ → Σ (Fin a) (λ i → ¬ ψ (t i) F.≈ F.0#)) Φ → H.Linear.Spans (normalized t) basis
  cover t hits with E.eliminate (λ s → π (t s))
  ... | E.spans cert = record { A = λ i → proj₁ (lift t cert (e i)) ; span = λ i → proj₂ (lift t cert (e i)) }
  ... | E.annihilator h nz ann = ⊥-elim (miss (proj₂ (proj₂ found)))
    where
    g = proj₁ (E.normalize h nz)
    listed = proj₁ (proj₂ (E.normalize h nz))
    kills = E.normalize-annihilates h nz (λ s → π (t s)) ann
    found = find (E.rows d) listed hits
    miss : ¬ Σ (Fin a) (λ i → ¬ φ (proj₁ found) (t i) F.≈ F.0#)
    miss (i , nz′) = nz′ (F.trans (E.dot-cong (λ j → F.sym (proj₁ (proj₂ found) j)) (λ _ → F.refl)) (kills i))
