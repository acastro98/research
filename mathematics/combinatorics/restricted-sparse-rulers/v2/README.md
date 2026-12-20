# Reproducing the second edition

**Fourier zeros and the restricted sparse ruler constant**  
[Adrián Castro Puertas](https://orcid.org/0009-0002-2789-4772)

[PDF](restricted-sparse-rulers-v2.pdf) · [TeX](main.tex) · [Changes since v1](CHANGELOG.md) · [BibTeX](CITATION.bib) · [Reader guide](anc/guide.json) · [Inventory](SHA256SUMS)

Let $F(N)$ be the minimum number of integer marks in $[0,N]$ whose pairwise distances include every integer from 0 to $N$. The paper proves $800F(N)^2\ge 1949N+1$ for every positive integer $N$. The stronger uniform conclusion $\inf_{N\ge1}F(N)^2/N>1949/800$ uses a compactness argument. The exact limiting constant in [Erdős Problem 170](https://www.erdosproblems.com/170) remains open.

The proof has two parts. Sections 2–4 reduce the problem to inequalities that must hold throughout closed regions. Section 5 explains the reduction of those inequalities to finite integer comparisons. The data and programs below perform that calculation. Section 6 applies the result to measures and rulers. The separate comparison in Section 7 uses a cited transfer theorem.

## Verify the numerical proof

Run from the directory containing this file, in a clean copy. Inspect the sources first. The primary check uses CPython 3.11 and its standard library, offline. The checksum list covers all files here except itself. For example, on macOS use `shasum -c SHA256SUMS`. On Linux use `sha256sum -c SHA256SUMS`. Matching hashes establish consistency of the copy. They do not prove the inequalities.

```sh
python3.11 -IBS anc/quick.py
python3.11 -IBS anc/verify.py
```

The first command ends with `PASS short checks only.` followed by instructions. It checks the input, global coverage, deliberate corruptions and the comparison examples. The second runs the **full** certificate. Allow one to two hours on one core, depending on hardware. Check the exit status and the data digest printed at the start.

```text
6b306a958003e399eb33fd11f933c1a1d476145b262b5e15ff76d4dd41f87257
```

Require 182 `CASE` lines with indices 0 through 181, a successful exit and the following two final lines.

```text
SUM integer 182 3737 4684 1755389 2062005 6887537 3285660672 1531
PASS complete integer R = 1949/800 182
```

The [reader guide](anc/guide.json) defines the counts and gives a three-part alternative. All three parts must pass on identical sources and data. A partial run proves no global bound. The 3,285,660,672 words count choices over rectangles after reflection. The smallest certified score, 1531 in units of a billionth, belongs to one separating inequality. It is not a gap above 1949/800 in the theorem.

## Probe the calculation

```sh
python3.11 -IBS anc/verify.py --part 125 182
python3.11 -IBS anc/spot.py
python3.11 -IBS anc/least.py
python3.11 -IBS anc/challenge.py --full
python3.11 -IBS anc/reuse.py
python3.11 -IBS anc/supported.py
```

- The first command checks the whole rectangle with index 125 and label 02800. The second compares all 2,447 lag columns at control 573 of its aligned prefix using fractions. The third checks three low-margin prefixes, with 10,098,769 scalar lag comparisons in the affine cases. These tests reuse the integer enclosures and slopes.
- The fourth tests rejection of 25 corruptions and checks signed arithmetic. The fifth uses the calibration in rectangle 52, disk 7 of the [earlier data](../v1/anc/data.json). Their failure after direct substitution concerns the relaxation. It supplies no ruler.
- The last command checks a rational, unit-supported upper comparison. The profile was recomputed for the first edition in the family credited in Section 7. The result is a squared cost strictly below 2.436776637802093. The conclusion about the limit additionally uses the cited transfer theorem.

A second numerical implementation uses different interpolation, directions and arithmetic. Use an isolated CPython 3.11 environment with python-flint 0.9.0, NumPy 2.4.6 and SciPy 1.17.1 available. The `-S` flag is omitted here so the environment can supply these libraries. The programs do not install them.

```sh
python3.11 -IB anc/verify.py --mode other
```

Require a successful exit and `PASS complete other R = 1949/800 182`. Both implementations share the witnesses, parser and underlying analysis. An error in that analysis could affect both.

## Optional Lean supplement

[Scope and assumptions](anc/lean-report.json) · [Definition of the minimum](formal/src/Ruler.lean) · [Ruler predicate](formal/src/Global.lean) · [Cover](formal/src/Cover.lean) · [Implications](formal/range/src/BandCases.lean)

To compare the cuts and sign trees with the actual Lean source, use these two inverse checks.

```sh
python3.11 -IBS formal/layout.py anc/data.json formal/src/Layout.lean
python3.11 -IBS formal/read_layout.py
```

For the optional build place Lean 4.8.0 on `PATH` and set `MATHLIB` to the absolute path of an already built Mathlib v4.8.0 checkout with its dependencies. Use fresh output directories. The scripts check the digest of the original Mathlib package manifest. Lean, Mathlib and third-party packages are not bundled.

```sh
python3.11 -IBS formal/check.py "$MATHLIB" core
python3.11 -IBS formal/range/check.py "$MATHLIB" core band
python3.11 -IBS formal/extra/check.py "$MATHLIB" core auxiliary
```

Expect successful exits for the 49 core, 2 range and 5 auxiliary modules. The 143 axiom reports cover 142 distinct names and use only `propext`, `Classical.choice` and `Quot.sound`. A premise in a theorem type is different from an axiom. The principal implications require `ER01.Cert.Band.LocalChecks`. The proof that the data and computations establish these continuous local inequalities is in the paper and the numerical verification above. The limit implication also assumes convergence. No Lean theorem here certifies the numerical file, the transfer theorem or the upper profile.

### Matching the article to the code

| Where to look | What to check |
|---|---|
| Sections 2–3, [window calculation](anc/integer/rules.py), [Lean settings](formal/src/Reduced.lean) | The Lean field `W.J` represents the paper's curvature bound $M$. The expression `W.J/(1-W.ρ)` is the paper's $J$. The fields `W.z`, `W.R` and `W.rate` give $h_0$, $R_2$ and $b_2$. The overall squared threshold is a separate constant. |
| Section 4, [prefixes](formal/src/Prefixes.lean) and [reflection](formal/src/Reflection.lean) | A mark varies after selecting a law and its coefficients. A true first bit chooses the negative argument of the transform. Reversing all marks flips all bits at once. Unused coefficients vanish on every completion of a prefix. |
| Section 5, [controls](anc/integer/control.py), [arithmetic](anc/integer/balls.py) and [support tests](anc/integer/dual.py) | Use the same weights across all lag columns for a law. For bit 0 reverse both mark cell and control. Predictor index $l>0$ uses programming index $l-1$. Index 0 is the slack. |
| Section 6, [short spans](formal/src/Small.lean), [implications](formal/src/Conclusion.lean) and [band](formal/range/src/BandCases.lean) | A natural-number pair satisfying $i+k=j$ measures $k$. The finite conclusion applies to each ruler. A strict infimum requires an additional argument. The limiting implication alone takes convergence as an extra hypothesis. |
| Section 8.1, [row tests](formal/src/Positive.lean) and [mark controls](formal/src/MarkGrid.lean) | The leaf hypotheses range over every pair of coordinates in each closed rectangle and every slack value in $[0,1]$. A supporting linear correction is allowed at each control. Its average vanishes for a law with the specified coordinates. A bound on a mean cannot be applied directly to an individual column. |

## Build the paper

Use pdfLaTeX with the packages listed in [the style file](estilo.tex). Run the following in a fresh directory containing the two TeX files. The ancillary programs are separate and do not run during typesetting.

```sh
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex
done
```

The reference build used pdfTeX 1.40.28 (TeX Live 2025) with `SOURCE_DATE_EPOCH=1797552000` and `FORCE_SOURCE_DATE=1`. Changes in TeX distributions or fonts can change the PDF bytes.

[Return to the article and contribution statement](../README.md)
