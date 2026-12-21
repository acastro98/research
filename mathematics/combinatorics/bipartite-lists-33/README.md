# Four-choosability of bipartite graphs on at most 33 vertices

**Adrián Castro Puertas** · [ORCID 0009-0002-2789-4772](https://orcid.org/0009-0002-2789-4772) · Combinatorics

[Hexagon v1](https://hexagonmath.org/2612.05304v1) · 21 December 2026 · Preprint · [Verification release](https://github.com/acastro98/research/releases/tag/ep0629-checks-v1)

[PDF](v1/bipartite-lists-33-v1.pdf) · [TeX source](v1/main.tex) · [Style file](v1/estilo.tex) · [Checks and data](https://github.com/acastro98/research/releases/download/ep0629-checks-v1/EP0629-checks-v01.zip) · [Local file hashes](v1/SHA256SUMS)

The PDF here is the signed local build. [Hexagon’s PDF](https://hexagonmath.org/pdf/2612.05304v1) uses the same TeX sources. Its only visible addition is the version stamp in the margin of the first page.

## The question

Split the vertices into two groups, with every edge running from one group to the other. Give each vertex its own list of four colours. Can each vertex pick a colour so that adjacent vertices always choose different colours?

The paper proves that the answer is yes for every bipartite graph on **at most 33 vertices in total**, with no bound on the number of colours used across the lists. The smallest graph for which four choices can fail therefore has **34 to 40 vertices**. The exact minimum and the general function in [Erdős problem 629](https://www.erdosproblems.com/629) remain open.

The closest earlier [unrestricted bound](https://doi.org/10.5281/zenodo.25176576) covers orders through 32. A [further result on the number of colours](https://doi.org/10.5281/zenodo.25210874) still permits 14–19 colours in a reduced obstruction of order 33. The upper bound of 40 is due to [Hanson, MacGillivray and Toft](https://combinatorialpress.com/article/ars/Volume%20044/volume-44-paper-14.pdf).

## Reproduce the results

Download [EP0629-checks-v01.zip](https://github.com/acastro98/research/releases/download/ep0629-checks-v1/EP0629-checks-v01.zip), **126,774,869 bytes**, from the GitHub Release tagged `ep0629-checks-v1`. GitHub also offers automatic source snapshots of the repository. They omit the separate release asset. The ZIP retains the labels “Private v01” and “private v01” in two original instructions. They identify the first draft for which the files were assembled. Section numbers and all verification inputs are unchanged.

Use a Unix-like system with Python 3.9 or later, the standard `lzma` module, assertions enabled, and a C++17 compiler with GCC or Clang bit operations. The default compiler is `c++`. Set `CXX` to an executable name if needed. The commands below use `shasum` and `unzip`. Keep the original line endings and use a writable directory with room for an extraction, a working copy and compiler files. Inspect the sources before running them. No network service, solver or floating-point optimisation is required.

From the directory containing the downloaded file, in a shell with no existing `ep0629-checks` subdirectory, run

```sh
set -e
printf '%s  %s\n' '645bc20f32a4342aee8d81b384a15bf2a7a1381aaea38687987f3ca271bf89be' 'EP0629-checks-v01.zip' | shasum -a 256 -c -
mkdir ep0629-checks
unzip -q 'EP0629-checks-v01.zip' -d ep0629-checks
cd ep0629-checks
shasum -a 256 -c SHA256SUMS
python3 -B check_all.py
```

A successful run ends with `PASS complete finite replay and auxiliary checks`. It checks 159,242 integer laws over 359,473,268 signed event masses. The degree calculation tests 531 signed profiles. Its maximum is 147, below the required 148. All 15 deliberately damaged inputs must be rejected. The SHA-256 of the event summary is `277bffb0c816e12052228e0593121b0d78ddb788aaeaedae4f910e9f351d8752`.

The two primary sums compare every event and share an expansion of the weights. A separate cell calculation checks totals and maxima. The manuscript supplies the reductions from graphs to the finite inequalities. A successful replay alone does not establish those reductions.

The shorter command `python3 -B v39/verify.py` from the extracted root runs the primary calculation. Use `check_all.py` for the additional checks and `README.md` in the archive for formats and instructions. The internal names such as `v39` distinguish parts of the computation.

## Rebuild the paper

The [v1 directory](v1/) contains the 16-page paper, its two source files and their checksums. From a writable copy of that directory, verify the files, then use a clean subdirectory to protect the reference PDF.

```sh
set -e
shasum -a 256 -c SHA256SUMS
mkdir build
cp main.tex estilo.tex build/
cd build
export TZ=UTC SOURCE_DATE_EPOCH=1797792840 FORCE_SOURCE_DATE=1
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error -recorder main.tex
done
cmp main.pdf ../bipartite-lists-33-v1.pdf
```

The reference build used pdfTeX 1.40.29 from TeX Live 2026. Other engines, package versions or timestamps may change the PDF bytes. The arithmetic checks are independent of TeX.

## Contributions and status

Adrián Castro Puertas chose the question and authorised preparation of the manuscript. OpenAI Codex developed the argument, generated the certificates, wrote and ran the checks and drafted the paper. A single ChatGPT Pro conversation reviewed two successive drafts with the same archive. The reviewer reported prior context about related research. The signed version preserves the proof and both clarifications. Independent human review and formal verification remain pending.
