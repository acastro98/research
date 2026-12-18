# Covering all small divisors in short intervals

Adrián Castro Puertas · [ORCID 0009-0002-2789-4772](https://orcid.org/0009-0002-2789-4772) · Mathematics / Number theory

[Hexagon preprint v1](https://hexagonmath.org/2612.03859v1) · [PDF](small-divisors-v1.pdf) · [BibTeX](https://hexagonmath.org/api/bibtex/2612.03859v1) · [Citation file](citation.bib) · [Published ZIP](https://hexagonmath.org/src/2612.03859v1) · [Manuscript source](v1/main.tex) · [Lean proofs](v1/evidence/lean/) · [Examples](v1/evidence/checks/examples.py) · [Checksums](SHA256SUMS)

Published as a preprint on Hexagon on 18 December 2026 (hexagon:2612.03859v1). This author PDF was built from the same sources. The PDF contains the full mathematical argument.

## How much harder is it to cover composites?

The numbers **8, 9 and 10** cover every prime power up to six. Their product is $6!=720$. Yet six divides none of the three. We require each divisor to divide a single member of the interval. Different divisors may use different members.

Consider three consecutive integers. Across the 360,360 possible starts in one full period, **5,832** cover every prime up to 15. Of these, **45** cover every integer up to 15. How does this fraction change as the numbers grow?

For intervals of length $H$ and divisors through $y$, Theorem 1 gives the conditional frequency on the logarithmic scale, uniformly up to $H\le(1-\eta)y/\log y$ for each fixed $0<\eta<1$. For growing $H$ the negative logarithm of this fraction is

$$
\frac{y}{\log y}\bigl(\log\log H-\gamma+o(1)\bigr).
$$

For fixed lengths the paper gives the coefficient by a series. Theorem 2 bounds the range any such interval can cover. Theorem 3 uses spaced samples to count early successes. A probability over a whole period does not locate the first example. The prime-only problem [Erdős 457](https://www.erdosproblems.com/457) was solved earlier. The paper does not settle [663](https://www.erdosproblems.com/663) or [1181](https://www.erdosproblems.com/1181).

## Reproduce the results

From the repository root, use Python 3.9 or later with the standard library. For the full formal check use the installed Lean 4.8.0 binary with its core libraries.

```sh
cd mathematics/number-theory/small-divisors/v1
python3 -IBS verify.py --pdf ../small-divisors-v1.pdf --lean /path/to/lean-4.8.0/bin/lean
```

Replace the example binary path with your local path. For a shorter run without Lean, replace the `--lean` option and its argument with `--examples-only`. The [reader guide](v1/README.md) lists the expected output, the correspondence between formal statements and the proof, and the pdfLaTeX build commands.

The full check verifies the PDF and eleven file digests, runs the finite examples and checks six Lean modules with **32 named dependency reports**. The estimates as the parameters tend to infinity and the grid interpretation are proved in the paper. They are outside the formal checks.

## Contributions and status

Adrián Castro Puertas set the scope of the investigation and requested the verification. OpenAI Codex reconstructed the arguments, developed the conditional frequency estimate, examined earlier work and prepared the manuscript, formal proofs and numerical checks. A separate ChatGPT Pro session reviewed an earlier draft and its supporting files. Independent human mathematical review is pending.
