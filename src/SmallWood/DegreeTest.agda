{-# OPTIONS --safe --without-K #-}
-- The algebraic core of the degree-enforcing commitment test (DECS).
--
-- For d + 2 nodes T with invertible differences, top_T(y) is the
-- coefficient of X^(d+1) in the interpolant of the table y on T
-- (`Polynomial.Newton.interpolate`). It is the divided difference
-- λ_T(y) = Σ_{x∈T} y(x)/Π_{z≠x}(x − z).
--   * `top-low`: tables of polynomials of degree ≤ d have top 0;
--   * `top-combine`: top is linear;
--   * `fits-of-top`: conversely, top_T(y) = 0 gives a polynomial of
--     degree ≤ d fitting y on T; so "top = 0" does not depend on the
--     order of T;
--   * `extension`: if top_{B∪x}(y) = 0, the interpolant on the anchor B
--     (d + 1 nodes) already fits y at x. Hence a table that does not fit
--     I_B has a (d + 2)-point obstruction B ∪ {x} with nonzero top
--     (`obstruction`), found by checking one point at a time;
--   * `at-most-one-challenge`: if top_T(p) ≠ 0 and some R of degree ≤ d
--     fits m + γ·p on T, then top_T(m) + γ·top_T(p) = 0, so at most one
--     γ ∈ F passes. With η independent uniform rows the pass probability
--     is q^(−η).
-- The values p, m must be fixed before γ. Commitment binding, extraction
-- and the union over T are separate obligations.
--
-- Source: Feneuil–Rivain, ePrint 2025/1085, §3, Theorem 1 (DECS
-- soundness); reused by Feneuil–Provin–Rivain, ePrint 2026/2880.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Sum.Base using (_⊎_)
module SmallWood.DegreeTest {ℓf} (F : CommutativeRing 0ℓ ℓf)
  (no-zero-divisors : ∀ a b → CommutativeRing._≈_ F (CommutativeRing._*_ F a b) (CommutativeRing.0# F) →
    CommutativeRing._≈_ F a (CommutativeRing.0# F) ⊎ CommutativeRing._≈_ F b (CommutativeRing.0# F))
  where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; fromℕ; inject₁)
import Data.Fin.Base as Fin
open import Data.Vec.Base using (Vec; []; _∷_; _++_; lookup; zipWith; _∷ʳ_; init; last)
import Data.Vec.Properties as VecP
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (Σ; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Polynomial.Newton F using (Units; interpolate; at-nodes; recover)
open import Polynomial.Vector (CommutativeRing.semiring F) using (eval; _≈ᵖ_; eval-cong; eval-append; _^_)
open import Polynomial.LinearCombination (CommutativeRing.commutativeSemiring F) using (combine; eval-combine) renaming (module Finite to LC)
open LC using (lincomb; eval-lincomb)
import Algebra.Properties.CommutativeMonoid.Sum
import Algebra.Properties.Ring
import Algebra.Properties.Group

open CommutativeRing F
open import Relation.Binary.Reasoning.Setoid setoid
private
  module R = Algebra.Properties.Ring ring
  module G = Algebra.Properties.Group +-group
module Combination = Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid renaming (sum to Σ)

------------------------------------------------------------------------
-- Coefficient vectors.

-- The last coefficient.
top-of : ∀ {d} → Vec Carrier (suc (suc d)) → Carrier
top-of p = lookup p (fromℕ _)

private
  lookup-last : ∀ {n} (p : Vec Carrier n) a → lookup (p ∷ʳ a) (fromℕ n) ≡ a
  lookup-last [] a = P.refl
  lookup-last (x ∷ p) a = lookup-last p a

  lookup-init : ∀ {n} (p : Vec Carrier n) a i → lookup (p ∷ʳ a) (inject₁ i) ≡ lookup p i
  lookup-init (x ∷ p) a Fin.zero = P.refl
  lookup-init (x ∷ p) a (Fin.suc i) = lookup-init p a i

  -- A coefficient vector with last entry c evaluates as init + X^(n)·c.
  eval-snoc : ∀ {n} (p : Vec Carrier n) c x → eval (p ∷ʳ c) x ≈ eval p x + (x ^ n) * c
  eval-snoc [] c x = trans (+-cong refl (zeroʳ x)) (trans (+-identityʳ c) (sym (trans (+-identityˡ _) (*-identityˡ c))))
  eval-snoc {suc n} (a ∷ p) c x = begin
    a + x * eval (p ∷ʳ c) x                ≈⟨ +-cong refl (*-cong refl (eval-snoc p c x)) ⟩
    a + x * (eval p x + (x ^ n) * c)        ≈⟨ +-cong refl (distribˡ x _ _) ⟩
    a + (x * eval p x + x * ((x ^ n) * c))  ≈⟨ sym (+-assoc a _ _) ⟩
    (a + x * eval p x) + x * ((x ^ n) * c)  ≈⟨ +-cong refl (sym (*-assoc x (x ^ n) c)) ⟩
    eval (a ∷ p) x + (x ^ suc n) * c ∎

------------------------------------------------------------------------
-- The top coefficient on d + 2 nodes.

module Top {d} (T : Vec Carrier (suc (suc d))) (units : Units T) where

  I : (Fin (suc (suc d)) → Carrier) → Vec Carrier (suc (suc d))
  I y = interpolate T units y

  top : (Fin (suc (suc d)) → Carrier) → Carrier
  top y = top-of (I y)

  -- Tables of degree-≤ d polynomials have top 0.
  top-low : ∀ y (p : Vec Carrier (suc d)) → (∀ i → y i ≈ eval p (lookup T i)) → top y ≈ 0#
  top-low y p fits = trans (recover T units y (p ∷ʳ 0#) values (fromℕ _)) (reflexive (lookup-last p 0#))
    where
    values : ∀ i → y i ≈ eval (p ∷ʳ 0#) (lookup T i)
    values i = trans (fits i) (sym (trans (eval-snoc p 0# (lookup T i)) (trans (+-cong refl (zeroʳ _)) (+-identityʳ _))))

  -- top(a + t·b) = top a + t·top b.
  top-combine : ∀ a b t → top (λ i → a i + t * b i) ≈ top a + t * top b
  top-combine a b t = trans (recover T units _ (combine t (I a) (I b)) values (fromℕ _))
    (reflexive (VecP.lookup-zipWith _ (fromℕ _) (I a) (I b)))
    where
    values : ∀ i → a i + t * b i ≈ eval (combine t (I a) (I b)) (lookup T i)
    values i = sym (trans (eval-combine t (I a) (I b) (lookup T i)) (+-cong (at-nodes T units a i) (*-cong refl (at-nodes T units b i))))

  -- If some R of degree ≤ d fits m + γ·p on T, then top m + γ·top p = 0.
  fits-top : ∀ m p γ (R : Vec Carrier (suc d)) → (∀ i → m i + γ * p i ≈ eval R (lookup T i)) → top m + γ * top p ≈ 0#
  fits-top m p γ R fits = trans (sym (top-combine m p γ)) (top-low _ R fits)

  -- top(m + Σ_c γ_c·p_c) = top m + Σ_c γ_c·top p_c.
  top-lincomb : ∀ {n} m (p : Fin n → Fin (suc (suc d)) → Carrier) (γ : Fin n → Carrier) →
    top (λ i → m i + Combination.Σ (λ c → γ c * p c i)) ≈ top m + Combination.Σ (λ c → γ c * top (p c))
  top-lincomb {n} m p γ = trans (recover T units (λ i → m i + Combination.Σ (λ c → γ c * p c i)) V values (fromℕ _))
    (trans (reflexive (P.trans (VecP.lookup-zipWith _ (fromℕ _) (I m) (lincomb γ (λ c → I (p c))))
      (P.cong (λ v → top m + 1# * v) (VecP.lookup∘tabulate (λ l → Combination.Σ (λ c → γ c * lookup (I (p c)) l)) (fromℕ (suc d))))))
      (+-cong refl (*-identityˡ _)))
    where
    V = combine 1# (I m) (lincomb γ (λ c → I (p c)))
    values : ∀ i → m i + Combination.Σ (λ c → γ c * p c i) ≈ eval V (lookup T i)
    values i = sym (trans (eval-combine 1# (I m) _ (lookup T i))
      (+-cong (at-nodes T units m i) (trans (*-identityˡ _) (trans (eval-lincomb γ (λ c → I (p c)) (lookup T i))
        (Combination.sum-cong-≋ (λ c → *-cong refl (at-nodes T units (p c) i)))))))

  -- If R of degree ≤ d fits m + Σ_c γ_c·p_c on T, then
  -- top m + Σ_c γ_c·top p_c = 0.
  fits-top-lincomb : ∀ {n} m (p : Fin n → Fin (suc (suc d)) → Carrier) γ (R : Vec Carrier (suc d)) →
    (∀ i → m i + Combination.Σ (λ c → γ c * p c i) ≈ eval R (lookup T i)) →
    top m + Combination.Σ (λ c → γ c * top (p c)) ≈ 0#
  fits-top-lincomb m p γ R fits = trans (sym (top-lincomb m p γ)) (top-low _ R fits)

  -- At most one challenge passes when top p ≠ 0.
  at-most-one-challenge : ∀ m p → ¬ top p ≈ 0# → ∀ γ γ′ (R R′ : Vec Carrier (suc d)) →
    (∀ i → m i + γ * p i ≈ eval R (lookup T i)) → (∀ i → m i + γ′ * p i ≈ eval R′ (lookup T i)) → γ ≈ γ′
  at-most-one-challenge m p nz γ γ′ R R′ fits fits′ with no-zero-divisors (γ - γ′) (top p) difference
    where
    difference : (γ - γ′) * top p ≈ 0#
    difference = begin
      (γ - γ′) * top p                               ≈⟨ trans (distribʳ (top p) γ (- γ′)) (+-cong refl (sym (R.-‿distribˡ-* γ′ (top p)))) ⟩
      γ * top p - γ′ * top p                         ≈⟨ sym (cancel (top m) (γ * top p) (γ′ * top p)) ⟩
      (top m + γ * top p) - (top m + γ′ * top p)     ≈⟨ +-cong (fits-top m p γ R fits) (-‿cong (fits-top m p γ′ R′ fits′)) ⟩
      0# - 0#                                        ≈⟨ -‿inverseʳ 0# ⟩
      0# ∎
      where
      cancel : ∀ a u v → (a + u) - (a + v) ≈ u - v
      cancel a u v = begin
        (a + u) - (a + v)        ≈⟨ +-cong refl (sym (R.-‿+-comm a v)) ⟩
        (a + u) + (- a + - v)    ≈⟨ +-assoc a u _ ⟩
        a + (u + (- a + - v))    ≈⟨ +-cong refl (trans (sym (+-assoc u (- a) (- v))) (trans (+-cong (+-comm u (- a)) refl) (+-assoc (- a) u (- v)))) ⟩
        a + (- a + (u - v))      ≈⟨ sym (+-assoc a (- a) _) ⟩
        (a - a) + (u - v)        ≈⟨ trans (+-cong (-‿inverseʳ a) refl) (+-identityˡ _) ⟩
        u - v ∎
  ... | inj₁ z = G.∙-cancelʳ (- γ′) γ γ′ (trans z (sym (-‿inverseʳ γ′)))
  ... | inj₂ z = ⊥-elim (nz z)

------------------------------------------------------------------------
-- Anchored obstructions.

private
  snoc-view : ∀ {n} (v : Vec Carrier (suc n)) → Σ (Vec Carrier n) (λ q → Σ Carrier (λ c → v ≡ q ∷ʳ c))
  snoc-view (a ∷ []) = [] , a , P.refl
  snoc-view (a ∷ b ∷ v) with snoc-view (b ∷ v)
  ... | q , c , e = a ∷ q , c , P.cong (a ∷_) e

-- The converse of `top-low`: a table with top 0 fits a polynomial of
-- degree ≤ d on T (the interpolant without its top coefficient).
module _ {d} (T : Vec Carrier (suc (suc d))) (units : Units T) where
  open Top T units

  fits-of-top : ∀ y → top y ≈ 0# → Σ (Vec Carrier (suc d)) (λ p → ∀ i → y i ≈ eval p (lookup T i))
  fits-of-top y zero-top with snoc-view (I y)
  ... | q , c , e = q , λ i → trans (sym (at-nodes T units y i)) (drop (lookup T i))
    where
    c≈0 : c ≈ 0#
    c≈0 = trans (reflexive (P.trans (P.sym (lookup-last q c)) (P.cong (λ v → lookup v (fromℕ (suc d))) (P.sym e)))) zero-top
    drop : ∀ z → eval (I y) z ≈ eval q z
    drop z = trans (reflexive (P.cong (λ v → eval v z) e))
      (trans (eval-snoc q c z) (trans (+-cong refl (trans (*-cong refl c≈0) (zeroʳ _))) (+-identityʳ _)))

module Anchor {d} (B : Vec Carrier (suc d)) (unitsB : Units B) (x : Carrier) (unitsT : Units (B ∷ʳ x)) where
  open Top (B ∷ʳ x) unitsT public

  private
    last-node : lookup (B ∷ʳ x) (fromℕ (suc d)) ≡ x
    last-node = lookup-last B x

  -- If top vanishes on B ∪ {x}, the interpolant on B fits y at x.
  extension : ∀ y → top y ≈ 0# → eval (interpolate B unitsB (λ i → y (inject₁ i))) x ≈ y (fromℕ (suc d))
  extension y zero-top with fits-of-top (B ∷ʳ x) unitsT y zero-top
  ... | p , fits = begin
    eval (interpolate B unitsB yB) x     ≈⟨ eval-cong (interpolate B unitsB yB) p (recover B unitsB yB p on-B) x ⟩
    eval p x                             ≈⟨ sym (trans (fits (fromℕ (suc d))) (reflexive (P.cong (eval p) last-node))) ⟩
    y (fromℕ (suc d)) ∎
    where
    yB = λ i → y (inject₁ i)
    on-B : ∀ i → yB i ≈ eval p (lookup B i)
    on-B i = trans (fits (inject₁ i)) (reflexive (P.cong (eval p) (lookup-init B x i)))

  -- A point that does not fit the anchor interpolant is a (d + 2)-point
  -- obstruction.
  obstruction : ∀ y → ¬ eval (interpolate B unitsB (λ i → y (inject₁ i))) x ≈ y (fromℕ (suc d)) → ¬ top y ≈ 0#
  obstruction y misfit zero-top = misfit (extension y zero-top)
