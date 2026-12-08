# SmallWood+ in Agda

Constructive formalization of the mathematics underlying
[Sum-Checking SmallWood: Smaller Hash-Based Zero-Knowledge Arguments](https://eprint.iacr.org/2026/2880).

## Goals

- Affine masking and statistical hiding.
- Multiplication-constraint linearization.
- Constructive sumcheck and commitment verification.
- Reusable mathematics and executable specifications.

This project does not yet establish the security of SmallWood+.

## Roadmap

```
SmallWood+
├── P0: Statistical hiding (§5.1, Definition 12, Lemma 1)
│   ├── ✓ MLE linearity                   Polynomial.Multilinear
│   ├── ✓ Masking map L_r is a hom        SmallWood.Hiding.Linear
│   ├── ✓ Surjectivity from spanning      Linear.Surjective.section-correct
│   ├── ✓ Uniform affine pushforward      Probability.AffineUniform
│   ├── ✓ Witness independence            Evaluation.Hidden.witness-independent
│   └── ✓ |ker|·|F|^η = |F|^k, k ≥ η      Linear.Sizes
│
├── P1: Multiplication-constraint linearization (§3.2)
│   ├── ✓ Vanishing-polynomial division   Polynomial.Vanishing
│   ├── ✓ Constraint equivalence          Polynomial.QuotientCheck
│   ├── ✓ Honest completeness             QuotientCheck.Constraints.complete
│   └── ✓ ≤ 2m − 1 of |K| − m challenges  SmallWood.Linearization
│
├── P2: Rounding in Theorem 3 (p. 27; Appendix D.4)
│   ├── ✓ (2m−1)/(N−m) ≤ 2m/N ⇔ 2m² ≤ N   SmallWood.Rounding
│   ├── ✓ F₅ local counterexample         SmallWood.Examples.Counterexample
│   └── ✓ 2m/|K| under 2m² ≤ |K|          Linearization.Constraints.rounded
│
├── Further results
│   ├── ✓ Batching error exactly 1/|K|    SmallWood.Batching
│   └── ✓ CBIP masking is invertible      SmallWood.Transcript
│
└── Later
    ├── RBR soundness transport (Lemma 3)
    ├── Optimized sumcheck
    ├── Rank-growth hiding bounds (Lemma 2, Theorem 6)
    ├── Ring-switching
    ├── Commitment security
    └── Full protocol security composition
```

The hiding results concern one masked evaluation: it is uniform on K when
the mask columns span K. They do not prove hiding of a full adaptive
transcript. The linearization results bound one challenge for a quotient
fixed before the challenge; they are not a proof of knowledge soundness.

## Checking

The library depends on `agda-number-theory`, `agda-polynomial-algebra` and
`agda-probability`. With a library file listing them and the standard
library 2.4:

```sh
agda --library-file=LIBRARIES src/SmallWood/Everything.agda
```
