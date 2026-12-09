{-# OPTIONS --safe --without-K #-}
-- Probabilistic semantics of interactions with dependent challenge spaces.
--
-- Each challenge node carries a finite probability distribution
-- (`Probability.Rational.Distribution`) on Fin n with a map into the
-- challenge set (`Law`); the distribution may depend on the earlier
-- transcript. `expect s p l g` is the expected value of g over the
-- challenges, for the strategy p.
--
--   * `expect-⊕`: the bind law for `compose`.
--   * `uniformLaw`: uniform sampling from nonempty challenge lists.
--   * `expect-weigh`: on regular trees (all children of a challenge node
--     meet the same number of challenge sequences) the normalized
--     semantics is the counting semantics of `SmallWood.Semantics`
--     divided by the number of sequences:
--       E[g] · M = Σ g        (M = `mass`).
--     On irregular trees the two differ: see `Examples.Probability`,
--     where the leaves have probabilities 1/2, 1/4, 1/4.
module SmallWood.Probability where

open import Data.Nat.Base as N using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Data.Unit.Base using (⊤; tt)
open import Data.List.Base as List using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Probability.Rational using (Distribution; weights; uniform; ofℕ; ofℕ-suc-positive; E; E-cong; sum; E-constant)
open import Probability.FixedWeight using (total)
open import SmallWood.Interaction
open import SmallWood.Semantics using (Enum; weigh; mass)

-- A finite distribution on a set C: a law on Fin n and a labelling.
Sampler : Set → Set
Sampler C = Σ ℕ (λ n → Distribution n × (Fin n → C))

Law : Spec → Set
Law done = ⊤
Law (send M k) = (m : M) → Law (k m)
Law (challenge C k) = Sampler C × ((c : C) → Law (k c))

expect : ∀ s {A} → Strategy s A → Law s → (Transcript s → A → ℚ) → ℚ
expect done a _ g = g tt a
expect (send M k) (m , p) l g = expect (k m) p (l m) (λ t → g (m , t))
expect (challenge C k) p ((n , d , pick) , l) g =
  E (Distribution.weights d) (λ i → expect (k (pick i)) (p (pick i)) (l (pick i)) (λ t → g (pick i , t)))

law-⊕ : ∀ s f → Law s → ((t : Transcript s) → Law (f t)) → Law (s ⊕ f)
law-⊕ done f l l′ = l′ tt
law-⊕ (send M k) f l l′ = λ m → law-⊕ (k m) (λ t → f (m , t)) (l m) (λ t → l′ (m , t))
law-⊕ (challenge C k) f (σ , l) l′ = σ , λ c → law-⊕ (k c) (λ t → f (c , t)) (l c) (λ t → l′ (c , t))

-- The bind law.
expect-⊕ : ∀ s f {A B} (p : Strategy s A) (q : (t : Transcript s) → A → Strategy (f t) B) l l′ (g : Transcript (s ⊕ f) → B → ℚ) →
  expect (s ⊕ f) (compose s f p q) (law-⊕ s f l l′) g ≡
  expect s p l (λ t a → expect (f t) (q t a) (l′ t) (λ u b → g (join s f t u) b))
expect-⊕ done f a q l l′ g = P.refl
expect-⊕ (send M k) f (m , p) q l l′ g = expect-⊕ (k m) (λ t → f (m , t)) p (λ t → q (m , t)) (l m) (λ t → l′ (m , t)) (λ t → g (m , t))
expect-⊕ (challenge C k) f p q ((n , d , pick) , l) l′ g =
  E-cong {n} {Distribution.weights d} {Distribution.weights d} (λ _ → P.refl)
    (λ i → expect-⊕ (k (pick i)) (λ t → f (pick i , t)) (p (pick i)) (λ t → q (pick i , t)) (l (pick i)) (λ t → l′ (pick i , t)) (λ t → g (pick i , t)))

------------------------------------------------------------------------
-- Uniform sampling from nonempty lists.

-- Challenge lists given as a head and a tail.
Enum⁺ : Spec → Set
Enum⁺ done = ⊤
Enum⁺ (send M k) = (m : M) → Enum⁺ (k m)
Enum⁺ (challenge C k) = (C × List C) × ((c : C) → Enum⁺ (k c))

forget : ∀ s → Enum⁺ s → Enum s
forget done e = tt
forget (send M k) e = λ m → forget (k m) (e m)
forget (challenge C k) ((c , cs) , e) = (c ∷ cs) , λ x → forget (k x) (e x)

uniformLaw : ∀ s → Enum⁺ s → Law s
uniformLaw done e = tt
uniformLaw (send M k) e = λ m → uniformLaw (k m) (e m)
uniformLaw (challenge C k) ((c , cs) , e) = (suc (length cs) , uniform (length cs) , List.lookup (c ∷ cs)) , λ x → uniformLaw (k x) (e x)

------------------------------------------------------------------------
-- Agreement with the counting semantics on regular trees.

-- Every challenge node meets the same number M′ of sequences below each
-- of its challenges; M counts the sequences of the whole tree.
Regular : ∀ s {A} → Strategy s A → Enum⁺ s → ℕ → Set
Regular done a e M = M ≡ 1
Regular (send X k) (m , p) e M = Regular (k m) p (e m) M
Regular (challenge C k) p ((c , cs) , e) M =
  Σ ℕ (λ M′ → M ≡ suc (length cs) N.* M′ × All (λ x → Regular (k x) (p x) (e x) M′) (c ∷ cs))
ofℕ-+ : ∀ a b → ofℕ (a N.+ b) ≡ ofℕ a ℚ.+ ofℕ b
ofℕ-+ zero b = P.sym (QP.+-identityˡ (ofℕ b))
ofℕ-+ (suc a) b = P.trans (P.cong (1ℚ ℚ.+_) (ofℕ-+ a b)) (P.sym (QP.+-assoc 1ℚ (ofℕ a) (ofℕ b)))

ofℕ-* : ∀ a b → ofℕ (a N.* b) ≡ ofℕ a ℚ.* ofℕ b
ofℕ-* zero b = P.sym (QP.*-zeroˡ (ofℕ b))
ofℕ-* (suc a) b = P.trans (ofℕ-+ b (a N.* b)) (P.trans (P.cong (ofℕ b ℚ.+_) (ofℕ-* a b)) (step (ofℕ a) (ofℕ b)))
  where
  step : ∀ x y → y ℚ.+ x ℚ.* y ≡ (1ℚ ℚ.+ x) ℚ.* y
  step = solve-∀

private
  sumList : ∀ {C : Set} → (C → ℚ) → List C → ℚ
  sumList f [] = 0ℚ
  sumList f (x ∷ xs) = f x ℚ.+ sumList f xs

  sum-lookup : ∀ {C : Set} (L : List C) (f : C → ℚ) → sum (λ i → 1ℚ ℚ.* f (List.lookup L i)) ≡ sumList f L
  sum-lookup [] f = P.refl
  sum-lookup (x ∷ L) f = P.cong₂ ℚ._+_ (QP.*-identityˡ (f x)) (sum-lookup L f)

  sumList-scale : ∀ {C : Set} (f : C → ℚ) c L → sumList f L ℚ.* c ≡ sumList (λ x → f x ℚ.* c) L
  sumList-scale f c [] = QP.*-zeroˡ c
  sumList-scale f c (x ∷ L) = P.trans (QP.*-distribʳ-+ c (f x) (sumList f L)) (P.cong (f x ℚ.* c ℚ.+_) (sumList-scale f c L))

  sumList-ofℕ : ∀ {C : Set} (w : C → ℕ) L → sumList (λ x → ofℕ (w x)) L ≡ ofℕ (total w L)
  sumList-ofℕ w [] = P.refl
  sumList-ofℕ w (x ∷ L) = P.trans (P.cong (ofℕ (w x) ℚ.+_) (sumList-ofℕ w L)) (P.sym (ofℕ-+ (w x) (total w L)))

  sumList-All : ∀ {C : Set} {P′ : C → Set} {f h : C → ℚ} → (∀ {x} → P′ x → f x ≡ h x) → ∀ {L} → All P′ L → sumList f L ≡ sumList h L
  sumList-All eq [] = P.refl
  sumList-All eq (px ∷ ps) = P.cong₂ ℚ._+_ (eq px) (sumList-All eq ps)

  regroup : ∀ u S n M → (u ℚ.* S) ℚ.* (n ℚ.* M) ≡ (u ℚ.* n) ℚ.* (S ℚ.* M)
  regroup = solve-∀

-- Uniform sampling from c ∷ cs: E[w]·(|cs| + 1) = Σ_{x ∈ c ∷ cs} w(x).
uniform-total : ∀ {C : Set} (w : C → ℕ) c cs →
  E (weights (uniform (length cs))) (λ i → ofℕ (w (List.lookup (c ∷ cs) i))) ℚ.* ofℕ (suc (length cs)) ≡ ofℕ (total w (c ∷ cs))
uniform-total w c cs = begin
  E (λ _ → u) (λ i → Y (List.lookup L i)) ℚ.* ofℕ (suc n)
    ≡⟨ P.cong (ℚ._* ofℕ (suc n)) (P.trans (E-constant u (λ i → Y (List.lookup L i))) (P.cong (u ℚ.*_) (sum-lookup L Y))) ⟩
  (u ℚ.* sumList Y L) ℚ.* ofℕ (suc n)
    ≡⟨ re u (sumList Y L) (ofℕ (suc n)) ⟩
  (u ℚ.* ofℕ (suc n)) ℚ.* sumList Y L
    ≡⟨ P.cong (ℚ._* sumList Y L) (QP.*-inverseˡ (ofℕ (suc n)) {{nz}}) ⟩
  1ℚ ℚ.* sumList Y L
    ≡⟨ P.trans (QP.*-identityˡ _) (sumList-ofℕ w L) ⟩
  ofℕ (total w L) ∎
  where
  open P.≡-Reasoning
  n = length cs
  L = c ∷ cs
  Y = λ x → ofℕ (w x)
  nz = QP.pos⇒nonZero (ofℕ (suc n)) {{ofℕ-suc-positive n}}
  u = ℚ.1/_ (ofℕ (suc n)) {{nz}}
  re : ∀ a b c → (a ℚ.* b) ℚ.* c ≡ (a ℚ.* c) ℚ.* b
  re = solve-∀

expect-weigh : ∀ s {A} (p : Strategy s A) e M → Regular s p e M → ∀ (g : Transcript s → A → ℕ) →
  expect s p (uniformLaw s e) (λ t a → ofℕ (g t a)) ℚ.* ofℕ M ≡ ofℕ (weigh s p (forget s e) g)
expect-weigh done a e .1 P.refl g = P.trans (P.cong (ofℕ (g tt a) ℚ.*_) (QP.+-identityʳ 1ℚ)) (QP.*-identityʳ (ofℕ (g tt a)))
expect-weigh (send X k) (m , p) e M r g = expect-weigh (k m) p (e m) M r (λ t → g (m , t))
expect-weigh (challenge C k) p ((c , cs) , e) .(suc (length cs) N.* M′) (M′ , P.refl , rs) g = begin
  E (λ _ → u) (λ i → Y (List.lookup L i)) ℚ.* ofℕ (suc n N.* M′)
    ≡⟨ P.cong₂ ℚ._*_ (P.trans (E-constant u (λ i → Y (List.lookup L i))) (P.cong (u ℚ.*_) (sum-lookup L Y))) (ofℕ-* (suc n) M′) ⟩
  (u ℚ.* sumList Y L) ℚ.* (ofℕ (suc n) ℚ.* ofℕ M′)
    ≡⟨ regroup u (sumList Y L) (ofℕ (suc n)) (ofℕ M′) ⟩
  (u ℚ.* ofℕ (suc n)) ℚ.* (sumList Y L ℚ.* ofℕ M′)
    ≡⟨ P.cong₂ ℚ._*_ (QP.*-inverseˡ (ofℕ (suc n)) {{nz}}) (sumList-scale Y (ofℕ M′) L) ⟩
  1ℚ ℚ.* sumList (λ x → Y x ℚ.* ofℕ M′) L
    ≡⟨ QP.*-identityˡ _ ⟩
  sumList (λ x → Y x ℚ.* ofℕ M′) L
    ≡⟨ sumList-All (λ {x} r → expect-weigh (k x) (p x) (e x) M′ r (λ t → g (x , t))) rs ⟩
  sumList (λ x → ofℕ (weigh (k x) (p x) (forget (k x) (e x)) (λ t → g (x , t)))) L
    ≡⟨ sumList-ofℕ (λ x → weigh (k x) (p x) (forget (k x) (e x)) (λ t → g (x , t))) L ⟩
  ofℕ (total (λ x → weigh (k x) (p x) (forget (k x) (e x)) (λ t → g (x , t))) L) ∎
  where
  open P.≡-Reasoning
  L = c ∷ cs
  n = length cs
  nz = QP.pos⇒nonZero (ofℕ (suc n)) {{ofℕ-suc-positive n}}
  u = ℚ.1/_ (ofℕ (suc n)) {{nz}}
  Y : C → ℚ
  Y x = expect (k x) (p x) (uniformLaw (k x) (e x)) (λ t a → ofℕ (g (x , t) a))
