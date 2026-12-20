# Fourier zeros and the restricted sparse ruler constant

[Adrián Castro Puertas](https://orcid.org/0009-0002-2789-4772) · Mathematics / Combinatorics · Restricted sparse rulers

[Hexagon v2, revised 20 December 2026](https://hexagonmath.org/2612.03517v2) · [Numbered PDF](https://hexagonmath.org/pdf/2612.03517v2) · [Published ZIP](https://hexagonmath.org/src/2612.03517v2) · [Hexagon BibTeX](https://hexagonmath.org/api/bibtex/2612.03517v2)

[Second-edition PDF](v2/restricted-sparse-rulers-v2.pdf) · [Source and checks](v2/) · [Changes since v1](v2/CHANGELOG.md) · [BibTeX](v2/CITATION.bib)

## How many marks must a ruler have?

Five marks at **0, 1, 3, 7 and 8** measure every whole distance from 1 through 8. For example, 4 is the gap from 3 to 7, and 5 is the gap from 3 to 8. For a ruler of length $N$, write $F(N)$ for the smallest number of integer marks with this property. All marks must lie between 0 and $N$.

The second edition proves that every such ruler of positive integer length satisfies

$$800F(N)^2\ge 1949N+1.$$

A separate argument rules out even a sequence of ratios $F(N)^2/N$ tending to $1949/800$. For the limiting ratio $c$ of $F(N)$ to $\sqrt N$, this gives

$$2.43625<c^2<2.436776637802093.$$

The upper comparison is unchanged and relies on a published construction in the first edition and a separate transfer theorem. The exact value of $c$ remains open.

The lower bound in the first edition was 2.4361. Simply increasing the number in that proof breaks a bound on the motion of a Fourier zero. The new argument tracks the same distribution of repeated distances in two places, when predicting the movements of zeros and when choosing how to combine their consequences. The finite calculation checks every choice of factors across 182 closed regions.

## Reproduce the results

From the repository root, use CPython 3.11 in a clean copy. The primary numerical computation runs offline with the standard library.

```sh
cd mathematics/combinatorics/restricted-sparse-rulers/v2
python3.11 -IBS anc/quick.py
python3.11 -IBS anc/verify.py
```

The first command after changing directories runs short checks only. The last must finish successfully with `PASS complete integer R = 1949/800 182`. [Full instructions](v2/README.md) include expected totals, a three-part alternative, tests of the most sensitive cases and the optional second numerical implementation.

The [Lean 4 supplement](v2/formal/) checks conditional implications. Its numerical premise is discharged by the mathematical argument and the integer calculation outside Lean. Convergence is also a premise of the limiting implication. See the [scope report](v2/anc/lean-report.json).

## First edition

[Hexagon v1, 17 December 2026](https://hexagonmath.org/2612.03517v1) · [PDF](restricted-sparse-rulers-v1.pdf) · [BibTeX](https://hexagonmath.org/api/bibtex/2612.03517v1) · [Published ZIP](https://hexagonmath.org/src/2612.03517v1) · [Source](v1/main.tex) · [Verification files](v1/anc/)

The [first edition](v1/) retains its original 23 source files and its own [reader guide](v1/anc/guide.json). From `v1/`, run `python3.11 -IBS anc/verify.py` for short checks and `python3.11 -IBS anc/verify.py --full` for all 217 rectangles. These commands apply only to that edition.

## Contributions and status

Adrián Castro Puertas set the research question and validation criteria and directed the revision. OpenAI Codex developed the argument, generated and checked the witnesses, wrote the numerical programs and formalization, and drafted the manuscript. ChatGPT Pro assessed an earlier draft of the second edition and its evidence. The review was not fully blind. It did not cover subsequent editorial changes. Independent human mathematical review is pending.
