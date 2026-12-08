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
├── P0: Statistical hiding
│   ├── ✓ Generic finite-group equal-fibre theorem
│   ├── ✓ Uniform pushforward theorem
│   ├── OPEN: MLE masking-map linearity
│   ├── OPEN: Surjectivity from spanning columns
│   ├── OPEN: Affine masking uniformity
│   └── OPEN: §5.1 hiding theorem
│
├── P1: Multiplication-constraint linearization
│   ├── ✓ Polynomial interpolation foundations
│   ├── ✓ Distinct-root bound
│   ├── OPEN: Vanishing polynomial divisibility
│   ├── OPEN: Constraint equivalence
│   ├── OPEN: Honest completeness
│   └── OPEN: Local soundness bound
│
├── P2: Publication correction
│   ├── ✓ Mathematical arithmetic repair
│   ├── ✓ Executable F₅ counterexample
│   ├── OPEN: Agda counterexample
│   └── OPEN: Corrected soundness theorem
│
└── Later
    ├── CBIP transcript equivalence
    ├── Optimized sumcheck
    ├── Evaluation-constraint batching
    ├── Rank-growth hiding bounds
    ├── Ring-switching
    ├── Commitment security
    └── Full protocol security composition
```
