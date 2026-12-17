# Covering designs with half-size blocks from binary affine spaces

Adrián Castro Puertas · Mathematics / Combinatorics · 15 December 2026

[Hexagon preprint v1](https://hexagonmath.org/2612.02329v1) · [Published ZIP](https://hexagonmath.org/src/2612.02329v1) · [Manuscript source](v1/main.tex) · [Verification files](v1/anc/)

## A scheduling question

A test bench runs 12 of 24 modules at once. How many runs suffice for every group of seven modules to run together at least once?

The paper constructs a schedule of **812 runs**. Its verification checks all 346,104 groups. Two changes to the first run illustrate why checking the schedule matters.

| Schedule from the paper | Runs | Groups missed |
|---|---:|---:|
| Original | 812 | 0 |
| Delete the first run | 811 | 224 |
| Replace module 12 with 13 in the first run | 812 | 168 |

**Could another schedule use fewer runs?** Divide the 24 modules into three groups of eight. If each run takes 4 + 4 + 4, 8 + 2 + 2 or 8 + 4 + 0 modules from these groups in any order, the paper proves that 812 is optimal. Without that restriction, the bounds in this version are 612 to 812. The exact minimum remains open in the paper.

The table checks coverage for one construction. The optimality argument is separate. This scheduling example illustrates the mathematics. It reports no physical trials.

## Reproduce the results

The [v1 directory](v1/) contains the 34 files from the Hexagon source archive, unchanged. From the root of this repository, use Python 3.9 or later.

```sh
cd mathematics/combinatorics/binary-coverings/v1
python3 -E -B anc/verify.py --quick
```

This checks file digests, reconstructs the eleven block lists and runs smaller tests, including the two changes above. It skips the expensive enumerations.

For the full calculations, run the following command from the same `v1` directory. You also need Clang or GCC with C++17, 128-bit integer and bit-count support. Set `CXX` to the compiler executable if needed.

```sh
python3 -E -B anc/verify.py
```

The commands run offline. To inspect the calculation files without running the calculations, use `python3 -E -B anc/verify.py --unpack calculations` with a new output directory.

- [Verification entry point](v1/anc/verify.py) and [original run log](v1/anc/verification.log)
- [Block lists](v1/anc/inputs.json), [Python sources](v1/anc/src/) and [C++ source text](v1/anc/cpp_sources.py)
- [Calculation guide, file digests and attribution](v1/anc/index.json) and [prior constructions](v1/anc/prior/)

## Contributions and status

I initiated and directed this project. OpenAI Codex developed the mathematical arguments, generated the constructions and code, ran the calculations and drafted the manuscript. Astra 6 Pro and ChatGPT 6 Pro reviewed earlier versions. This is a preprint. Independent human review is pending.

The [paper](https://hexagonmath.org/2612.02329v1) and [source index](v1/anc/index.json) credit earlier work, including [C-149](https://cairn-commons.com/claims/C-149) by gabrielmartinezwp. The earlier recipes retain their [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) terms.
