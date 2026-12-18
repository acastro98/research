# Fourier zeros and the restricted sparse ruler constant

Adrián Castro Puertas · Mathematics / Combinatorics · Restricted sparse rulers

[Hexagon preprint v1](https://hexagonmath.org/2612.03517v1) · [PDF](restricted-sparse-rulers-v1.pdf) · [BibTeX](https://hexagonmath.org/api/bibtex/2612.03517v1) · [Published ZIP](https://hexagonmath.org/src/2612.03517v1) · [Manuscript source](v1/main.tex) · [Verification files](v1/anc/)

Published as a preprint on Hexagon on 17 December 2026 (`hexagon:2612.03517v1`). The PDF here was built from the same sources.

## How many marks must a ruler have?

Five marks at **0, 1, 3, 7 and 8** are enough to measure every whole distance from 1 through 8. For example, 4 is the gap from 3 to 7, and 5 is the gap from 3 to 8. The marks must lie inside the ruler.

Write *F(N)* for the smallest number of integer marks that measure every distance through *N*. The paper proves a lower bound for every positive integer *N*.

$$F(N)^2 > 2.4361N.$$

It also proves that the limiting ratio of *F(N)* to the square root of *N* is strictly greater than the square root of 2.4361. The exact limiting constant remains open. The proof combines a mathematical argument about the zeros of a transform with a finite calculation covering 217 regions.

## Reproduce the results

The [v1 directory](v1/) preserves all 23 submitted files. Run these commands from the repository root with CPython 3.11. The main verifier uses the standard library and runs offline.

```sh
cd mathematics/combinatorics/restricted-sparse-rulers/v1
python3.11 -IBS anc/verify.py
```

Expect `PASS short checks`. To verify the numerical step in the main proof, run the full calculation in the same directory. Allow tens of minutes on one CPU core.

```sh
python3.11 -IBS anc/verify.py --full
```

A successful full run checks the 217 rectangles in order and ends with the following line.

```text
PASS R=2.4361, boxes, roots, leaves, coupled rows 217 3323 4509 598223
```

The [reader guide](v1/anc/guide.json) describes a second implementation, its extra dependencies, and the separate upper-bound comparison. To build the PDF, run `pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex` three times in a clean copy of the source directory.

[Verification entry point](v1/anc/verify.py) · [Integer calculation](v1/anc/check.py) · [Alternative verifier](v1/anc/audit/review.py) · [Formal checks and assumptions](v1/anc/lean-report.json)

## Contributions and status

I set the research question and validation criteria. OpenAI Codex developed the argument, generated and checked the witnesses, wrote both numerical implementations and the formalization, and drafted the manuscript. ChatGPT Pro reviewed an earlier draft and its computational evidence. The Lean results rely on an explicit numerical premise. Independent human mathematical review is pending.
