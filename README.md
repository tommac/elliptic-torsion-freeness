# Mordell–Weil groups over the compositum of all elliptic torsion fields

**[Published in certXiv.org](https://certxiv.org/abs/certxiv:2612.00120v1)** · certxiv:2612.00120v1 · 2026-12-17

Tom Maciejewski · [Linked PDF](article.pdf) · [LaTeX source](article.tex) · [Original verification snapshot](https://github.com/tommac/elliptic-torsion-freeness/tree/8615b8c55cbb3d1fe961e327ee8df524591456a3)

certXiv reports TCB-2 for the article. The Python replay passed at TCB-2 and the separate Lean kernel replay passed at TCB-0. The edition lists 15 verified declarations. The Lean proofs cover supporting results. The main theorems also rely on written arguments.

Adjoining the torsion points of every elliptic curve creates an infinite field where torsion itself can be infinite. Under the stated residue conditions the remaining group of points of an abelian variety is free abelian after quotienting by torsion.

## What was verified

The Lean project contains 52 supporting theorems. Its local build, axiom report and kernel replay are recorded in [verified.log](lean/verified.log). The main theorems use additional written arguments. The finite checks below cover selected computations. See the article for current journal checks and the scope of individual claims.

Run with Python 3.9 or later using only the standard library.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -I -B grades.py
~~~

To reproduce the Lean checks, install elan and use the pinned Lean 4.35.0 toolchain and mathlib revision. The initial dependency download needs a network connection.

~~~sh
cd lean
lake exe cache get
./verify.sh
~~~

## Proof map and checks

| Part | Written argument | Lean coverage |
| --- | --- | --- |
| §2 | Generation in the compact two-generator algebra | PairAlgebra, PairOdd and PairGrade check identities and algebraic grade arguments. PairLift checks lifting under explicit hypotheses |
| §3 | Linearization and obstruction to affine images | Separation checks algebraic and fixed-point steps. Analytic linearization is written |
| §§4–5 | Other primes, a common Frobenius lift and separation of weights | Separation checks abstract restriction arguments. The arithmetic input is written |
| §§6–7 | Saturation, adelic Kummer image, products and finitely generated fields | Separation checks selected division, equivariance and denominator steps |

[Larsen](https://arxiv.org/abs/math/0503378) deals with a fixed abelian variety, hence also a finite product. Passing to an infinite compositum requires a separate argument. The rank formula concerns an infinite algebraic field. The paper does not prove unbounded elliptic ranks over the rational numbers. The open Kummer image result for a Zariski-dense cyclic group is stated in the number-field setting. Key review points are the characteristic-two grade, the passage from a product of images to a block in Proposition 3.2, and the applications of Faltings and [Im–Larsen](https://arxiv.org/abs/2510.00750).

The Python script computes in the truncated pair algebra for five primes including 2. It tests associativity, the adjoint cubic and the first eight coefficients on each of three axes in the fourth grade, for 15 parameter pairs. It cannot establish the infinite generation argument.

## Suggested citation

Tom Maciejewski. “[Mordell–Weil groups over the compositum of all elliptic torsion fields](https://certxiv.org/abs/certxiv:2612.00120v1).” *certXiv*, 2026, certxiv:2612.00120v1. [BibTeX](citation.bib)

The distribution PDF adds a clickable edition link on page one. The archived edition at certXiv preserves the original submission. The mathematical text is identical.
