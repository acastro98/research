# Adaptive two-band inspection with one correction

Adrián Castro Puertas · Mathematics / Statistics · Two-band inspection

[Hexagon preprint v1](https://hexagonmath.org/2612.03518v1) · [PDF](two-band-inspection-v1.pdf) · [BibTeX](https://hexagonmath.org/api/bibtex/2612.03518v1) · [Published ZIP](https://hexagonmath.org/src/2612.03518v1) · [Manuscript source](v1/main.tex) · [Verification files](v1/anc/)

Published as a preprint on Hexagon on 18 December 2026 (`hexagon:2612.03518v1`). The PDF here was built from the same sources.

## What should change after the first error?

An inspector checks documents from two groups with different nominal values. A batch must be released if the inspector finds at most one error and corrects it. The risk is that the batch passes while too many errors, or too much nominal value associated with them, remain.

In the paper's constructed batch of 20,000 documents, three rules meet the same 5% limit on that joint risk. Each number is the smallest initial inspection cap for the stated rule.

| When can the inspector redirect the checks? | Initial cap |
|---|---:|
| The entire allocation is fixed in advance | 730 |
| Once, at a predetermined point | 628 |
| As findings arrive | 617 |

In the limit model, the optimal rule shifts part of the remaining budget toward the group where the first error was found. The table comes from separate exact calculations for a finite batch. Both analyses assume perfect inspections. A held batch may require extensive follow-up, so the table alone cannot establish total labor savings.

## Reproduce the results

The [v1 directory](v1/) preserves all 12 submitted files. From the repository root, use CPython 3.11 or 3.12 with assertions enabled. The checks use the standard library and require no network access.

```sh
cd mathematics/statistics/two-band-inspection/v1
python3 -E -B anc/verify.py
```

A successful run ends with `PASS all checks`. The programs check the finite certificates, including the obstructions at smaller budgets. The limiting argument is a mathematical proof in the paper. To build the PDF, run `pdflatex -no-shell-escape -halt-on-error main.tex` in a clean copy of this directory until the references settle.

[Reader guide](v1/anc/index.json) · [Verification entry point](v1/anc/verify.py) · [Finite calculations](v1/anc/finite.py) · [Separate checks](v1/anc/independent.py)

## Contributions and status

I posed the question and authorized the study. OpenAI Codex developed the model, proofs, example, figure and programs, searched the literature and drafted the manuscript. A separate ChatGPT Pro session reviewed earlier drafts and their supporting files. Codex revised the paper and repeated the checks. Independent human mathematical review is pending.
