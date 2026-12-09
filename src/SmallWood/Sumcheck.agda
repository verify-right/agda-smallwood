{-# OPTIONS --safe --without-K #-}
-- The multilinear sum-check protocol as an SC-IP (ePrint 2026/2880,
-- Definition 11 and Fig. 5), and its completeness.
--
-- Relation: w ∈ K^(2ⁿ) is the table of a multilinear polynomial w̃ on
-- {0,1}ⁿ and Σ_y w(y) = x. Round i: the prover sends the half sums
-- (y₀, y₁) of the current table T; the verifier sends r; the table becomes
-- (1 − r)·T₀ + r·T₁ (`fold`). The residual checks of Definition 11 are
--   * claimᵢ = y₀ + y₁, with claim₁ = x and claimᵢ₊₁ = (1 − r)y₀ + r·y₁
--     (affine in the messages);
--   * the final evaluation constraint ⟨χ(r), w⟩ = claimₙ₊₁, where
--     χ(r) = ⊗ᵢ (1 − rᵢ, rᵢ) gives w̃(r) = ⟨χ(r), w⟩ (linear in w).
-- `complete`: the honest prover satisfies all checks for every challenge.
-- The round update (1 − r)y₀ + r·y₁ is `Ring.Verifier.lagrange` of
-- agda-sumcheck with the identity normalization; the correspondence with
-- its verifier is `SmallWood.SumcheckVerifier`.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc)
module SmallWood.Sumcheck {ℓ} (K : CommutativeRing 0ℓ ℓ) (ρ : ℕ) where

import Data.Nat.Base as N
open import Function.Base using (id; _∘_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base as Vec using (Vec; []; _∷_; _++_; map; replicate; zipWith; lookup)
import Data.Vec.Properties as VecP
open import Data.List.Base as List using (List)
open import Data.List.Relation.Unary.All as All using (All)
import Data.List.Relation.Unary.All.Properties as AllP
import Data.Vec.Relation.Unary.All as VAll
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import SmallWood.Interaction using (Strategy; Run; Transcript)

open CommutativeRing K
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Ring ring using (-‿distribˡ-*)

-- The table size 2ⁿ, as halves.
size : ℕ → ℕ
size zero = 1
size (suc n) = size n N.+ size n

module Protocol (n : ℕ) where
  open import SmallWood.SVCS K {Carrier} id
  open import SmallWood.CBIP K {Carrier} id (size n) ρ

  shape : ℕ → Shape
  shape zero = List.[]
  shape (suc k) = (2 , Carrier) List.∷ shape k

  private
    Τ = total (shape n)

  -- Σ T.
  vsum : ∀ {m} → Vec Carrier m → Carrier
  vsum [] = 0#
  vsum (a ∷ as) = a + vsum as

  Sum : Carrier → Vec Carrier (size n) → Set ℓ
  Sum x w = vsum w ≈ x

  -- One folding step: (1 − r)·a + r·b coordinatewise.
  fold : ∀ {m} → Carrier → Vec Carrier m → Vec Carrier m → Vec Carrier m
  fold r = zipWith (λ a b → (1# - r) * a + r * b)

  -- χ(r₁, …, r_k) = (1 − r₁)·χ(r₂, …) ++ r₁·χ(r₂, …).
  χ : ∀ k → Coins (shape k) → Vec Carrier (size k)
  χ zero tt = 1# ∷ []
  χ (suc k) (r , cs) = map ((1# - r) *_) (χ k cs) ++ map (r *_) (χ k cs)

  -- The k-th unit vector.
  unit : ∀ {m} → Fin m → Vec Carrier m
  unit F.zero = 1# ∷ replicate _ 0#
  unit (F.suc i) = 0# ∷ unit i

  ------------------------------------------------------------------------
  -- The honest prover.

  honest : ∀ k → Vec Carrier (size k) → Strategy (rounds (shape k)) ⊤
  honest zero T = tt
  honest (suc k) T = (vsum (take (size k) T) ∷ vsum (drop (size k) T) ∷ []) ,
                     λ r → honest k (fold r (take (size k) T) (drop (size k) T))

  ------------------------------------------------------------------------
  -- The residual checks. Positions of the round messages in the global
  -- message vector are given by `at`.

  -- claim = y₀ + y₁, as 0 + c₀ = ⟨e₀ + e₁ − φ, m⟩ + 0 for claim = ⟨φ, m⟩ + c₀.
  round-check : Affine Τ → Vec Carrier Τ → Vec Carrier Τ → Vec Carrier (size n) × Carrier × Affine Τ
  round-check (φ , c₀) e₀ e₁ = replicate _ 0# , c₀ , zipWith _+_ (zipWith _+_ e₀ e₁) (map -_ φ) , 0#

  next-claim : Carrier → Vec Carrier Τ → Vec Carrier Τ → Affine Τ
  next-claim r e₀ e₁ = zipWith _+_ (map ((1# - r) *_) e₀) (map (r *_) e₁) , 0#

  rounds-checks : ∀ k → (Fin (total (shape k)) → Fin Τ) → Affine Τ → Coins (shape k) →
    List (Vec Carrier (size n) × Carrier × Affine Τ) × Affine Τ
  rounds-checks zero at c tt = List.[] , c
  rounds-checks (suc k) at c (r , cs) =
    let e₀ = unit (at F.zero) ; e₁ = unit (at (F.suc F.zero))
        rest = rounds-checks k (at ∘ F.suc ∘ F.suc) (next-claim r e₀ e₁) cs
    in round-check c e₀ e₁ List.∷ proj₁ rest , proj₂ rest

  checks : Carrier → Coins (shape n) → Checks Τ 0
  checks x cs = record
    { evals = proj₁ g List.++ (χ n cs , 0# , proj₂ g) List.∷ List.[]
    ; mults = [] }
    where g = rounds-checks n id (replicate _ 0# , x) cs

  ------------------------------------------------------------------------
  -- Algebra of sums, folds and χ.

  private
    medial : ∀ p q r s → (p + q) + (r + s) ≈ (p + r) + (q + s)
    medial p q r s = begin
      (p + q) + (r + s)  ≈⟨ +-assoc p q (r + s) ⟩
      p + (q + (r + s))  ≈⟨ +-cong refl (trans (sym (+-assoc q r s)) (trans (+-cong (+-comm q r) refl) (+-assoc r q s))) ⟩
      p + (r + (q + s))  ≈⟨ sym (+-assoc p r (q + s)) ⟩
      (p + r) + (q + s) ∎

    swap : ∀ c u a → c * (u * a) ≈ u * (c * a)
    swap c u a = trans (sym (*-assoc c u a)) (trans (*-cong (*-comm c u) refl) (*-assoc u c a))

    -- (p + c) − p = c.
    cancel : ∀ p c → (p + c) - p ≈ c
    cancel p c = trans (+-cong (+-comm p c) refl) (trans (+-assoc c p (- p)) (trans (+-cong refl (-‿inverseʳ p)) (+-identityʳ c)))

  dot-unit : ∀ {m} (i : Fin m) M → dot (unit i) M ≈ lookup M i
  dot-unit F.zero (a ∷ M) = trans (+-cong (*-identityˡ a) (dot-zeros M)) (+-identityʳ a)
  dot-unit (F.suc i) (a ∷ M) = trans (+-cong (zeroˡ a) (dot-unit i M)) (+-identityˡ _)

  vsum-++ : ∀ {a b} (u : Vec Carrier a) (v : Vec Carrier b) → vsum (u ++ v) ≈ vsum u + vsum v
  vsum-++ [] v = sym (+-identityˡ _)
  vsum-++ (x ∷ u) v = trans (+-cong refl (vsum-++ u v)) (sym (+-assoc _ _ _))

  vsum-fold : ∀ {m} r (a b : Vec Carrier m) → vsum (fold r a b) ≈ (1# - r) * vsum a + r * vsum b
  vsum-fold r [] [] = sym (trans (+-cong (zeroʳ _) (zeroʳ r)) (+-identityˡ 0#))
  vsum-fold r (a ∷ as) (b ∷ bs) = begin
    ((1# - r) * a + r * b) + vsum (fold r as bs)
      ≈⟨ +-cong refl (vsum-fold r as bs) ⟩
    ((1# - r) * a + r * b) + ((1# - r) * vsum as + r * vsum bs)
      ≈⟨ medial _ _ _ _ ⟩
    ((1# - r) * a + (1# - r) * vsum as) + (r * b + r * vsum bs)
      ≈⟨ +-cong (sym (distribˡ _ a _)) (sym (distribˡ r b _)) ⟩
    (1# - r) * (a + vsum as) + r * (b + vsum bs) ∎

  dot-fold : ∀ {m} r (c a b : Vec Carrier m) → dot c (fold r a b) ≈ (1# - r) * dot c a + r * dot c b
  dot-fold r [] [] [] = sym (trans (+-cong (zeroʳ _) (zeroʳ r)) (+-identityˡ 0#))
  dot-fold r (c ∷ cs) (a ∷ as) (b ∷ bs) = begin
    c * ((1# - r) * a + r * b) + dot cs (fold r as bs)
      ≈⟨ +-cong (trans (distribˡ c _ _) (+-cong (swap c _ a) (swap c r b))) (dot-fold r cs as bs) ⟩
    ((1# - r) * (c * a) + r * (c * b)) + ((1# - r) * dot cs as + r * dot cs bs)
      ≈⟨ medial _ _ _ _ ⟩
    ((1# - r) * (c * a) + (1# - r) * dot cs as) + (r * (c * b) + r * dot cs bs)
      ≈⟨ +-cong (sym (distribˡ _ _ _)) (sym (distribˡ r _ _)) ⟩
    (1# - r) * (c * a + dot cs as) + r * (c * b + dot cs bs) ∎

  -- Folding with r₁ commutes with χ: ⟨χ(r₁, r⃗), T⟩ = ⟨χ(r⃗), fold r₁ T₀ T₁⟩.
  dot-χ : ∀ k r cs (T : Vec Carrier (size (suc k))) →
    dot (χ (suc k) (r , cs)) T ≈ dot (χ k cs) (fold r (take (size k) T) (drop (size k) T))
  dot-χ k r cs T = begin
    dot (χ (suc k) (r , cs)) T
      ≈⟨ reflexive (P.cong (dot (χ (suc k) (r , cs))) (P.sym (take-drop (size k) T))) ⟩
    dot (map ((1# - r) *_) X ++ map (r *_) X) (T₀ ++ T₁)
      ≈⟨ dot-++ (map ((1# - r) *_) X) (map (r *_) X) T₀ T₁ ⟩
    dot (map ((1# - r) *_) X) T₀ + dot (map (r *_) X) T₁
      ≈⟨ +-cong (dot-scale (1# - r) X T₀) (dot-scale r X T₁) ⟩
    (1# - r) * dot X T₀ + r * dot X T₁
      ≈⟨ sym (dot-fold r X T₀ T₁) ⟩
    dot X (fold r T₀ T₁) ∎
    where
    X = χ k cs
    T₀ = take (size k) T
    T₁ = drop (size k) T

  ------------------------------------------------------------------------
  -- Completeness.

  -- An evaluation check holds for (w, m).
  Check : Vec Carrier (size n) → Vec Carrier Τ → Vec Carrier (size n) × Carrier × Affine Τ → Set ℓ
  Check w M e = dot (proj₁ e) (map id w) + proj₁ (proj₂ e) ≈ affine (proj₂ (proj₂ e)) M

  rounds-hold : ∀ k (at : Fin (total (shape k)) → Fin Τ) M c (T : Vec Carrier (size k)) t →
    Run (rounds (shape k)) (honest k T) t tt →
    (∀ j → lookup M (at j) ≡ lookup (messages (shape k) t) j) →
    affine c M ≈ vsum T → ∀ w →
    All (Check w M) (proj₁ (rounds-checks k at c (coins (shape k) t)))
      × affine (proj₂ (rounds-checks k at c (coins (shape k) t))) M ≈ dot (χ k (coins (shape k) t)) T
  rounds-hold zero at M c (a ∷ []) tt r pos h w = All.[] , trans h (+-cong (sym (*-identityˡ a)) refl)
  rounds-hold (suc k) at M (φ , c₀) T (.(vsum (take (size k) T) ∷ vsum (drop (size k) T) ∷ []) , r , t) (P.refl , run) pos h w =
    here All.∷ proj₁ ih , trans (proj₂ ih) (sym (dot-χ k r (coins (shape k) t) T))
    where
    T₀ = take (size k) T
    T₁ = drop (size k) T
    y₀ = vsum T₀
    y₁ = vsum T₁
    e₀ = unit (at F.zero)
    e₁ = unit (at (F.suc F.zero))
    Y₀ : dot e₀ M ≈ y₀
    Y₀ = trans (dot-unit (at F.zero) M) (reflexive (pos F.zero))
    Y₁ : dot e₁ M ≈ y₁
    Y₁ = trans (dot-unit (at (F.suc F.zero)) M) (reflexive (pos (F.suc F.zero)))

    -- dot φ M + c₀ = y₀ + y₁.
    split : dot φ M + c₀ ≈ y₀ + y₁
    split = trans h (trans (reflexive (P.cong vsum (P.sym (take-drop (size k) T)))) (vsum-++ T₀ T₁))

    here : Check w M (round-check (φ , c₀) e₀ e₁)
    here = begin
      dot (replicate _ 0#) (map id w) + c₀            ≈⟨ trans (+-cong (dot-zeros (map id w)) refl) (+-identityˡ c₀) ⟩
      c₀                                             ≈⟨ sym (cancel (dot φ M) c₀) ⟩
      (dot φ M + c₀) - dot φ M                       ≈⟨ +-cong split refl ⟩
      (y₀ + y₁) - dot φ M                            ≈⟨ +-cong (sym (+-cong Y₀ Y₁)) (sym (dot-neg φ M)) ⟩
      (dot e₀ M + dot e₁ M) + dot (map -_ φ) M        ≈⟨ +-cong (sym (dot-+ˡ e₀ e₁ M)) refl ⟩
      dot (zipWith _+_ e₀ e₁) M + dot (map -_ φ) M    ≈⟨ sym (dot-+ˡ (zipWith _+_ e₀ e₁) (map -_ φ) M) ⟩
      dot (zipWith _+_ (zipWith _+_ e₀ e₁) (map -_ φ)) M ≈⟨ sym (+-identityʳ _) ⟩
      dot (zipWith _+_ (zipWith _+_ e₀ e₁) (map -_ φ)) M + 0# ∎

    next : affine (next-claim r e₀ e₁) M ≈ vsum (fold r T₀ T₁)
    next = begin
      dot (zipWith _+_ (map ((1# - r) *_) e₀) (map (r *_) e₁)) M + 0#
        ≈⟨ +-identityʳ _ ⟩
      dot (zipWith _+_ (map ((1# - r) *_) e₀) (map (r *_) e₁)) M
        ≈⟨ dot-+ˡ (map ((1# - r) *_) e₀) (map (r *_) e₁) M ⟩
      dot (map ((1# - r) *_) e₀) M + dot (map (r *_) e₁) M
        ≈⟨ +-cong (trans (dot-scale (1# - r) e₀ M) (*-cong refl Y₀)) (trans (dot-scale r e₁ M) (*-cong refl Y₁)) ⟩
      (1# - r) * y₀ + r * y₁
        ≈⟨ sym (vsum-fold r T₀ T₁) ⟩
      vsum (fold r T₀ T₁) ∎

    ih = rounds-hold k (at ∘ F.suc ∘ F.suc) M (next-claim r e₀ e₁) (fold r T₀ T₁) t run (λ j → pos (F.suc (F.suc j))) next w

  complete : ∀ x w → Sum x w → ∀ t → Run (rounds (shape n)) (honest n w) t tt →
    Holds (checks x (coins (shape n) t)) w (messages (shape n) t)
  complete x w sum t run =
    AllP.++⁺ (proj₁ hold) (final All.∷ All.[]) , VAll.[]
    where
    M = messages (shape n) t
    initial : affine (replicate Τ 0# , x) M ≈ vsum w
    initial = trans (+-cong (dot-zeros M) refl) (trans (+-identityˡ x) (sym sum))
    hold = rounds-hold n id M (replicate Τ 0# , x) w t run (λ j → P.refl) initial w
    final : Check w M (χ n (coins (shape n) t) , 0# , proj₂ (rounds-checks n id (replicate Τ 0# , x) (coins (shape n) t)))
    final = trans (+-identityʳ _) (trans (reflexive (P.cong (dot (χ n (coins (shape n) t))) (VecP.map-id w))) (sym (proj₂ hold)))

  sumcheck : SCIP Carrier Sum (shape n) 0
  sumcheck = record { prover = λ x w → honest n w ; checks = checks ; complete = complete }
