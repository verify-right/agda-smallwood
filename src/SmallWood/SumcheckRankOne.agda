{-# OPTIONS --safe --without-K #-}
-- The evaluation constraints of the multilinear sum-check have rank-one
-- w-parts.
--
-- Split the n = a + b variables into the first a and the last b. A table
-- of size 2^(a+b) is laid out as 2^a rows of length 2^b (`rows`, first
-- variables select the row). Then
--   rows (χ(r₁, …, r_{a+b})) ≋ χ(r₁, …, r_a) ⊗ χ(r_{a+1}, …, r_{a+b})
-- (`rows-χ`), so the final check ⟨χ(r), w⟩ has a rank-one w-part; the
-- round checks have w-part 0. `ranked` is the hypothesis of
-- `SmallWood.Compiler2SmallWood` for `Sumcheck.Protocol.sumcheck`, and
-- `rows-inner` is its `lay-inner`.
-- This is the tensor structure of the multilinear Lagrange basis
-- (eq(r, x) = Πᵢ eq(rᵢ, xᵢ)); see Thaler, Proofs, Arguments, and
-- Zero-Knowledge, Lemma 3.8 and §3.5.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc)
module SmallWood.SumcheckRankOne {ℓ} (K : CommutativeRing 0ℓ ℓ) (ρ : ℕ) (a₀ b₀ : ℕ) where

import Data.Nat.Base as N
open import Function.Base using (id)
open import Data.Unit.Base using (⊤; tt)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; map; replicate; take; drop; lookup)
import Data.Vec.Properties as VecP
open import Data.Vec.Relation.Binary.Pointwise.Inductive as PW using (Pointwise; []; _∷_)
open import Data.List.Base as List using (List)
open import Data.List.Relation.Unary.All as All using (All)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_)

open CommutativeRing K
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum)
open import SmallWood.SVCS K {Carrier} id using (dot; dot-++)
open import SmallWood.RankOne K using (Matrix; entry; inner; RankLeOne; tensor; tensor-rank)
open import SmallWood.Sumcheck K ρ using (size; module Protocol)
open import SmallWood.CBIP K {Carrier} id (size (a₀ N.+ b₀)) ρ using (Coins; Checks)
open Protocol (a₀ N.+ b₀) using (shape; χ; sumcheck; rounds-checks; checks)

------------------------------------------------------------------------
-- Vectors and matrices.

private
  take-++ : ∀ {m k} (xs : Vec Carrier m) (ys : Vec Carrier k) → take m (xs ++ ys) ≡ xs
  take-++ [] ys = P.refl
  take-++ (x ∷ xs) ys = P.cong (x ∷_) (take-++ xs ys)

  drop-++ : ∀ {m k} (xs : Vec Carrier m) (ys : Vec Carrier k) → drop m (xs ++ ys) ≡ ys
  drop-++ [] ys = P.refl
  drop-++ (x ∷ xs) ys = drop-++ xs ys

  take-replicate : ∀ m {k} (x : Carrier) → take m (replicate (m N.+ k) x) ≡ replicate m x
  take-replicate zero x = P.refl
  take-replicate (suc m) x = P.cong (x ∷_) (take-replicate m x)

  drop-replicate : ∀ m {k} (x : Carrier) → drop m (replicate (m N.+ k) x) ≡ replicate k x
  drop-replicate zero x = P.refl
  drop-replicate (suc m) x = drop-replicate m x

_≋_ : ∀ {n s} → Matrix n s → Matrix n s → Set ℓ
_≋_ = Pointwise (Pointwise _≈_)

entry-≋ : ∀ {n s} {A B : Matrix n s} → A ≋ B → ∀ r j → entry A r j ≈ entry B r j
entry-≋ e r j = PW.lookup (PW.lookup e r) j

rank-≋ : ∀ {n s} {A B : Matrix n s} → A ≋ B → RankLeOne B → RankLeOne A
rank-≋ e rk r j r′ j′ = trans (*-cong (entry-≋ e r j) (entry-≋ e r′ j′))
  (trans (rk r j r′ j′) (sym (*-cong (entry-≋ e r j′) (entry-≋ e r′ j))))

------------------------------------------------------------------------
-- The layout.

rows : ∀ a b → Vec Carrier (size (a N.+ b)) → Matrix (size a) (size b)
rows zero b v = v ∷ []
rows (suc a) b v = rows a b (take (size (a N.+ b)) v) ++ rows a b (drop (size (a N.+ b)) v)

private
  dot-sum : ∀ {m} (u v : Vec Carrier m) → sum (λ j → lookup u j * lookup v j) ≈ dot u v
  dot-sum [] [] = refl
  dot-sum (x ∷ u) (y ∷ v) = +-cong refl (dot-sum u v)

  inner-++ : ∀ {p q s} (A : Matrix p s) (B : Matrix q s) C D → inner (A ++ B) (C ++ D) ≈ inner A C + inner B D
  inner-++ [] B [] D = sym (+-identityˡ _)
  inner-++ (x ∷ A) B (y ∷ C) D = trans (+-cong refl (inner-++ A B C D)) (sym (+-assoc _ _ _))

rows-inner : ∀ a b (u x : Vec Carrier (size (a N.+ b))) → inner (rows a b u) (rows a b x) ≈ dot u x
rows-inner zero b u x = trans (+-identityʳ _) (dot-sum u x)
rows-inner (suc a) b u x = begin
  inner (rows a b (take k u) ++ rows a b (drop k u)) (rows a b (take k x) ++ rows a b (drop k x))
    ≈⟨ inner-++ (rows a b (take k u)) _ (rows a b (take k x)) _ ⟩
  inner (rows a b (take k u)) (rows a b (take k x)) + inner (rows a b (drop k u)) (rows a b (drop k x))
    ≈⟨ +-cong (rows-inner a b (take k u) (take k x)) (rows-inner a b (drop k u) (drop k x)) ⟩
  dot (take k u) (take k x) + dot (drop k u) (drop k x)
    ≈⟨ sym (dot-++ (take k u) (drop k u) (take k x) (drop k x)) ⟩
  dot (take k u ++ drop k u) (take k x ++ drop k x)
    ≡⟨ P.cong₂ dot (VecP.take++drop≡id k u) (VecP.take++drop≡id k x) ⟩
  dot u x ∎
  where k = size (a N.+ b)

------------------------------------------------------------------------
-- χ is a tensor.

hi : ∀ a {b} → Coins (shape (a N.+ b)) → Coins (shape a)
hi zero _ = tt
hi (suc a) (r , cs) = r , hi a cs

lo : ∀ a {b} → Coins (shape (a N.+ b)) → Coins (shape b)
lo zero cs = cs
lo (suc a) (r , cs) = lo a cs

private
  scale-rows : ∀ a b c v → rows a b (map (c *_) v) ≡ map (map (c *_)) (rows a b v)
  scale-rows zero b c v = P.refl
  scale-rows (suc a) b c v = P.trans
    (P.cong₂ (λ u w → rows a b u ++ rows a b w) (VecP.take-map (c *_) k v) (VecP.drop-map (c *_) k v))
    (P.trans (P.cong₂ _++_ (scale-rows a b c (take k v)) (scale-rows a b c (drop k v)))
             (P.sym (VecP.map-++ (map (c *_)) (rows a b (take k v)) (rows a b (drop k v)))))
    where k = size (a N.+ b)

  scale-tensor : ∀ {p q} c (u : Vec Carrier p) (v : Vec Carrier q) → map (map (c *_)) (tensor u v) ≋ tensor (map (c *_) u) v
  scale-tensor c [] v = []
  scale-tensor c (x ∷ u) v = row v ∷ scale-tensor c u v
    where
    row : ∀ {q} (v : Vec Carrier q) → Pointwise _≈_ (map (c *_) (map (x *_) v)) (map ((c * x) *_) v)
    row [] = []
    row (y ∷ v) = sym (*-assoc c x y) ∷ row v

  ≋-refl : ∀ {n s} (A : Matrix n s) → A ≋ A
  ≋-refl A = PW.refl (PW.refl refl)

  ≋-++ : ∀ {p q s} {A B : Matrix p s} {C D : Matrix q s} → A ≋ B → C ≋ D → (A ++ C) ≋ (B ++ D)
  ≋-++ = PW.++⁺

  map-≋ : ∀ {n s} c {A B : Matrix n s} → A ≋ B → map (map (c *_)) A ≋ map (map (c *_)) B
  map-≋ c = PW.map⁺ (PW.map⁺ (*-cong refl))

  ≋-trans : ∀ {n s} {A B C : Matrix n s} → A ≋ B → B ≋ C → A ≋ C
  ≋-trans = PW.trans (PW.trans trans)

  ≋-reflexive : ∀ {n s} {A B : Matrix n s} → A ≡ B → A ≋ B
  ≋-reflexive P.refl = ≋-refl _

rows-χ : ∀ a b (cs : Coins (shape (a N.+ b))) →
  rows a b (χ (a N.+ b) cs) ≋ tensor (χ a (hi a cs)) (χ b (lo a cs))
rows-χ zero b cs = row (χ b cs) ∷ []
  where
  row : ∀ {q} (v : Vec Carrier q) → Pointwise _≈_ v (map (1# *_) v)
  row [] = []
  row (y ∷ v) = sym (*-identityˡ y) ∷ row v
rows-χ (suc a) b (r , cs) = ≋-trans (≋-reflexive split) (≋-trans (≋-++ (half (1# - r)) (half r)) (≋-reflexive (P.sym (VecP.map-++ (λ x → map (x *_) (χ b (lo a cs))) (map ((1# - r) *_) (χ a (hi a cs))) (map (r *_) (χ a (hi a cs)))))))
  where
  k = size (a N.+ b)
  X = χ (a N.+ b) cs
  split : rows (suc a) b (map ((1# - r) *_) X ++ map (r *_) X) ≡ rows a b (map ((1# - r) *_) X) ++ rows a b (map (r *_) X)
  split = P.cong₂ (λ u w → rows a b u ++ rows a b w) (take-++ (map ((1# - r) *_) X) _) (drop-++ (map ((1# - r) *_) X) _)
  half : ∀ c → rows a b (map (c *_) X) ≋ tensor (map (c *_) (χ a (hi a cs))) (χ b (lo a cs))
  half c = ≋-trans (≋-reflexive (scale-rows a b c X)) (≋-trans (map-≋ c (rows-χ a b cs)) (scale-tensor c _ _))

------------------------------------------------------------------------
-- The w-parts of all sum-check checks have rank ≤ 1.

private
  replicate-++ : ∀ {A : Set} m {k} (x : A) → replicate m x ++ replicate k x ≡ replicate (m N.+ k) x
  replicate-++ zero x = P.refl
  replicate-++ (suc m) x = P.cong (x ∷_) (replicate-++ m x)

  rows-zero : ∀ a b → rows a b (replicate _ 0#) ≡ replicate (size a) (replicate (size b) 0#)
  rows-zero zero b = P.refl
  rows-zero (suc a) b = P.trans
    (P.cong₂ (λ u w → rows a b u ++ rows a b w) (take-replicate (size (a N.+ b)) 0#) (drop-replicate (size (a N.+ b)) 0#))
    (P.trans (P.cong₂ _++_ (rows-zero a b) (rows-zero a b)) (replicate-++ (size a) _))

  zero-rank : RankLeOne (rows a₀ b₀ (replicate _ 0#))
  zero-rank r j r′ j′ = reflexive (P.cong₂ _*_ (P.trans (e r j) (P.sym (e r j′))) (P.trans (e r′ j′) (P.sym (e r′ j))))
    where
    e : ∀ r j → entry (rows a₀ b₀ (replicate _ 0#)) r j ≡ 0#
    e r j rewrite rows-zero a₀ b₀ | VecP.lookup-replicate r (replicate (size b₀) 0#) = VecP.lookup-replicate j 0#

  rounds-ranked : ∀ k at c cs → All (λ e → RankLeOne (rows a₀ b₀ (proj₁ e))) (proj₁ (rounds-checks k at c cs))
  rounds-ranked zero at c tt = All.[]
  rounds-ranked (suc k) at c (r , cs) = zero-rank All.∷ rounds-ranked k _ _ cs

χ-rank : ∀ cs → RankLeOne (rows a₀ b₀ (χ (a₀ N.+ b₀) cs))
χ-rank cs = rank-≋ (rows-χ a₀ b₀ cs) (tensor-rank (χ a₀ (hi a₀ cs)) (χ b₀ (lo a₀ cs)))

ranked : ∀ x cs → All (λ e → RankLeOne (rows a₀ b₀ (proj₁ e))) (Checks.evals (checks x cs))
ranked x cs = AllP.++⁺ (rounds-ranked (a₀ N.+ b₀) _ _ cs) (χ-rank cs All.∷ All.[])
