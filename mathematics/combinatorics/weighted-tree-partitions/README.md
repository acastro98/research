# Weighted tree partitions with one edge restored

Adrián Castro Puertas · Mathematics / Combinatorics · Tree partitions

[Hexagon preprint v1](https://hexagonmath.org/2612.03515v1) · [PDF](weighted-tree-partitions-v1.pdf) · [BibTeX](https://hexagonmath.org/api/bibtex/2612.03515v1) · [Published ZIP](https://hexagonmath.org/src/2612.03515v1) · [Manuscript source](v1/main.tex) · [Verification files](v1/anc/)

Published as a preprint on Hexagon on 17 December 2026 (`hexagon:2612.03515v1`). The PDF here was built from the same sources.

## How much does a missing reading cost?

On a tree, a meter reading tells us on which side of an edge to look. Working meters partition the tree into search zones. If we know which reading is missing, two adjacent zones merge. The paper gives a polynomial-time algorithm for deciding whether both the normal and the merged zones can stay below specified weight limits.

In the Balerma example, the model keeps only branches that a single meter can distinguish reliably. The table shows two optimal trade-offs for the 442 demand points. Each number is the maximum that might need inspection.

| Ten-meter design | All readings available | At most one reading missing |
|---|---:|---:|
| Prioritize normal operation | 249 | 313 |
| Better protection against a missing reading | 261 | 278 |

A simple swap already reaches the second row. The certificate shows that nine meters cannot meet those limits, and with ten meters neither limit can be improved while preserving the other. The model assumes a tree and reliable branch information. The example measures search size, with no field test or estimate of water savings.

## Reproduce the results

The [v1 directory](v1/) preserves all 38 submitted files. From the repository root, use CPython 3.11, its standard library, assertions enabled and a writable temporary directory. Keep the original line endings.

```sh
cd mathematics/combinatorics/weighted-tree-partitions/v1
python3 -E -B anc/verify.py --quick
python3 -E -B anc/verify.py
```

The first command ends with `PASS quick only`. The second adds synthetic trees and comparison tests and ends with `PASS aggregate and synthetic checks`. Both work offline without the original network.

To check the network example, obtain [Balerma.inp from KIOS Research](https://github.com/KIOS-Research/EPANET-Benchmarks/blob/master/asce-tf-wdst/Balerma/Balerma.inp) separately. Its expected SHA-256 is `f18248aa7b1deff7646018a1081fcb98554e634dd9135259c86518f4eac99743`. From the same directory, supply the path to your copy.

```sh
python3 -E -B anc/verify.py --input /path/to/Balerma.inp
```

Expect `PASS all eleven checks`. The [reader guide](v1/anc/index.json) also describes how to print the actual placements. The academic network file is excluded from this archive. To build the PDF without it, run `pdflatex -no-shell-escape -halt-on-error main.tex` three times in a clean copy of the source directory.

[Verification entry point](v1/anc/verify.py) · [Algorithm](v1/algorithm.tex) · [Example](v1/example.tex) · [Checks and scope](v1/checks.tex)

## Contributions and status

I specified the application, loss criterion and comparison. OpenAI Codex developed the proofs, searched the literature, drafted the paper and programs, and ran numerical and partial Lean checks. ChatGPT Pro reviewed two earlier drafts and ran checks without the network file. Section 6 explains what the separate Lean work covers. Independent human mathematical review is pending.
