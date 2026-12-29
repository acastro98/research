# Prime-order automorphisms of 53-vertex tournaments with no dominating four-set

[Adrián Castro Puertas](https://orcid.org/0009-0002-2789-4772) · Preprint · Computer-assisted proof · Independent human review pending

[Hexagon 2612.11368v1](https://hexagonmath.org/2612.11368v1) · [Author PDF](v1/tournaments-53-symmetry-v1.pdf) · [BibTeX](v1/CITATION.bib) · [Source](v1/main.tex) · [Proof files](v1/native/) · [Checksums](v1/SHA256SUMS)

Published on Hexagon on 29 December 2026 under [HEX 1.0](https://hexagonmath.org/licenses/nonexclusive-distrib/1.0/). The [source archive](https://hexagonmath.org/src/2612.11368v1) contains the same 24 source and ancillary files. The [repository PDF](https://hexagonmath.org/pdf/2612.11368v1) adds a margin identifier to the printed paper. For copying formulas, use the author PDF or the TeX source. The five commands and fingerprint on page 12 match in both PDFs.

## What symmetry would be possible?

Imagine 53 players in a round robin without draws. Suppose that for every four players there is a fifth who beat all four. Could we permute the players in four cycles of length 13, fixing the last player, without changing any result? The answer is no. The same holds for three cycles of length 17 with two fixed players.

More generally, if a tournament on 53 vertices has property *S*₄, every prime divisor of the order of its automorphism group belongs to **{3, 5, 7, 11}**. This permits the trivial group. It leaves open whether such a tournament exists, including the cases with smaller prime symmetries.

The known exclusion of a single 53-cycle is reproduced as a check. The argument for several moving cycles uses pair and triple counts, then tests whether the relative positions of the cyclic blocks can agree. The [order-52 paper](https://hexagonmath.org/2612.06504v1) concerns a different question. Its computation is not required here. The reported interval from 53 through 67 for Schütte’s *f*(4) is unchanged. See [Erdős Problem 902](https://www.erdosproblems.com/902).

## Reproduce the results

Use a fresh writable copy of [v1](v1/) on a system that preserves LF endings and permits executing local builds. The checks use Python 3.9 or later with the standard library and a C++17 compiler with Clang or GCC population-count builtins. Use 32-bit `int` and 64-bit `unsigned long long`. Set `CXX` to the compiler executable if needed. Leave assertions enabled. Once the files are available, no network access or external data are required.

From `v1/` the following reads the templates and data without compiling or creating the proof directory. It verifies the twenty prepared file contents against the fingerprint in §10.1. Compare the printed digest with the paper.

```sh
python3 -B anc/reproduce.py
python3 -B anc/reproduce.py verify native
```

To reproduce the three checks from those files in one step, use the following command. It builds in a temporary working directory.

```sh
python3 -B anc/reproduce.py replay
```

To examine each step, work from `v1/` with no pre-existing `proof/` directory. Use the commands in §10.1.

```sh
python3 -B anc/reproduce.py prepare proof
cd proof
python3 -B check/run.py
python3 -B relabel.py
python3 -B audit/run.py
```

The same last three commands work in [native](v1/native/), the already expanded copy. For an optional primary run with undefined-behaviour checks, use `python3 -B check/run.py --sanitize` in either directory on a supported compiler.

* The primary command generates all inputs, compiles the checks and compares the complete output bytes with [small.log](v1/native/check/small.log), [seventeen.log](v1/native/check/seventeen.log) and [cyclic.log](v1/native/check/cyclic.log). Expect three `PASS` lines and `All computations and byte comparisons passed.`
* [Relabelling](v1/native/relabel.py) changes the representatives and moves all 46 words to new positions. The results match by full key, and the distributions at 17 agree. This test reuses the main code.
* [The separate checks](v1/native/audit/run.py) recover the 4, 26 and 16 words by value, check all 16 ordered fixed choices at 17 and repeat the two mixed joins with the opposite anchoring. Rows 1.22 and 1.26 cover 417,376,596 and 16,983,824 placements respectively. Neither has a survivor at the required triple threshold. The last line is `Additional checks passed`.

The table on p. 7 uses the order AB, AC, AD, BC, BD, CD. Section 7 explains the offset test. Section 8 restores both relative shifts before testing the mixed triples. Section 9 uses the same labelled predecessor set for both extensions. These are counts of partial assignments. The computer checks rely on the mathematical coverage argument in the paper.

## Identify the files

The SHA-256 printed on p. 12 is the digest of [PROOF.sha256](v1/PROOF.sha256).

```text
812013d00cdad6c55c4b2b21c54da856793699f83486ed74be4bb728b92bf77a
```

To reconstruct it without the build script, order the twenty file paths relative to `native/` by ASCII byte value. For each file write its lowercase hexadecimal SHA-256, two spaces, its path with forward slashes and one LF. Include [check/SHA256SUMS](v1/native/check/SHA256SUMS), which covers twelve primary inputs. The paper, this guide, the transport script and the outer manifests are outside this calculation. With `shasum` available, run the following from `v1/`.

```sh
shasum -a 256 -c SHA256SUMS
shasum -a 256 PROOF.sha256
(cd native && shasum -a 256 -c ../PROOF.sha256)
```

The 14 TeX files and [anc](v1/anc/) form the stand-alone source distribution. Its Python driver contains the ten C++17 source and header templates in plain text. Six Python inputs and three reference logs sit alongside it. The generated mathematical files are byte-identical to [native](v1/native/). `SHA256SUMS` covers every file in `v1/` except itself.

## Build the paper

Run pdfLaTeX on `main.tex` from the source root until references stabilise. The source does not execute the checks. The local build used pdfTeX 1.40.29 from TeX Live 2026 with a fixed timestamp and four passes. To repeat that build in a working copy on a POSIX system, run

```sh
export SOURCE_DATE_EPOCH=1798549200 FORCE_SOURCE_DATE=1 TZ=UTC LC_ALL=C
for i in 1 2 3 4
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex || exit 1
done
```

Different TeX installations can change PDF bytes. The proof-file fingerprint is independent of the TeX installation.

## Contributions and review

Adrián Castro Puertas selected the question and authorised the investigation. He checked and understood the question and scope only. He did not verify the full proof or computations. OpenAI Codex developed the mathematical argument, implemented the computations, compared prior results and drafted the manuscript. Separate AI agents checked parts of the reasoning and wrote alternative enumerations. ChatGPT Pro reviewed an earlier draft and the same twenty proof files. The current text adds the file identity and corrects the copyable optional command. Automated replays and AI assessment have different roles. Independent human mathematical verification is pending.
