# Dominating four-sets in tournaments of order 52

**Adrián Castro Puertas** · [ORCID 0009-0002-2789-4772](https://orcid.org/0009-0002-2789-4772)

[Hexagon 2612.06504v1](https://hexagonmath.org/2612.06504v1) · [Author PDF](v1/tournaments-52-v1.pdf) · [TeX source](v1/main.tex) · [Verification guide](v1/VERIFY.md) · [Proof files](v1/core/) · [Checksums](v1/SHA256SUMS) · [BibTeX](v1/citation.bib) · [Download the checks](https://github.com/acastro98/research/releases/download/tournaments-52-checks-v1/Tournaments52-v03-checks.zip)

In a round robin, every pair plays once and there are no draws. Can you pick four players so that every other player lost to at least one of them? **With 52 players you always can.** This holds without any assumption about the score sequence or symmetry of the tournament.

## What changes at 52

Schütte's function *f*(4) is the smallest number of players, at least four, for which some tournament has a common winner against every selection of four. The winner may depend on the selection. A smaller example could be enlarged by adding players who lose to all the original players. Excluding 52 therefore gives **53 ≤ *f*(4) ≤ 67**. The upper bound is the construction of [Graham and Spencer](https://doi.org/10.4153/CMB-1971-007-1). The case of 53, the exact minimum and the general growth question in [Erdős Problem 902](https://www.erdosproblems.com/902) remain open here.

[Mukunda](https://github.com/Vittal-Mukunda/erdos-902-schutte/blob/schutte-paper-v1/paper/schutte_lower_bounds.tex#L88-L105) raised the reported lower bound to 52. [Patel](https://zeel-patel-math.vercel.app/eleven.pdf) forced a pair with precisely eleven common winners in any counterexample at 52. The sum of those eleven players' losses is at least 281 in both [Mukunda's working note](https://github.com/Vittal-Mukunda/erdos-902-schutte/blob/1eed1fd1454d2174bf79e482df0078008db5bcc4/research/N52_TIGHT_J_GE_6.md) and [Patel's analysis](https://zeel-patel-math.vercel.app/six.pdf). The paper proves that the sum must reach 285 and must reach 293 after adding the number of these players with more than 25 losses. Counting how such groups overlap gives a contradiction.

## Reproduce the results

Use [the complete inputs](v1/core/) with the [verification guide](v1/VERIFY.md), or download [Tournaments52-v03-checks.zip](https://github.com/acastro98/research/releases/download/tournaments-52-checks-v1/Tournaments52-v03-checks.zip) from the [tagged release](https://github.com/acastro98/research/releases/tag/tournaments-52-checks-v1). Verify the ZIP against SHA-256 `a195661f4ac5a3052c765e023bace59a104a56766cdafb0f93c3bedfc5543104` before extracting it. Its guide records the earlier v03 PDF. The only manuscript change since then is the access paragraph on page 18. Both copies contain the same 149 proof inputs. The Hexagon sources include the scalar check from §8.

Start in a clean copy of [v1/](v1/). Check the files before running them. The commands below give a first check with Python 3.11 and its standard library.

```sh
set -e
shasum -a 256 -c SHA256SUMS
cd core
python3.11 -I -S -B check.py inputs
python3.11 -I -S -B check.py list inventory
python3.11 -I -S -B check.py quick basic
```

Expect 149 inputs, 128 commands, 25,401,651 root boxes and successful signed and orbit checks. Use a fresh copy for the [complete sequence](v1/VERIFY.md). It also needs Lean 4.21.0 and a C++17 compiler. The arithmetic replay regenerates the trees and requires every root to close. The original runs took about ten hours summed across calls. The small test in [anc/](v1/anc/reproduction.json) checks only the scalar part.

The [Lean conclusions](v1/core/lean/Index52.lean) depend on two computational premises. The Lean interpreter evaluates the data tests. A separate integer checker verifies the arithmetic trees proposed by a numerical guide. The kernel proves the implications and leaves both concrete checks external. The implementation and its agreement with the mathematical rules remain part of the trust required.

## Rebuild the paper

In a fresh copy of `v1/` with pdfLaTeX and the packages in [estilo.tex](v1/estilo.tex) installed, run the following in a POSIX shell.

```sh
set -e
export SOURCE_DATE_EPOCH=1797971135 FORCE_SOURCE_DATE=1 TZ=UTC LC_ALL=C
for pass in 1 2 3 4
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex
done
```

The reference build has 19 pages. Compare `main.pdf` with [the author PDF](v1/tournaments-52-v1.pdf). Different TeX installations can produce different bytes. The [source inventory](v1/anc/reproduction.json) identifies the files in the scientific source package. The [core manifest](v1/core/MANIFEST.sha256) identifies the proof inputs separately.

## Version and verification status

[Hexagon v1](https://hexagonmath.org/2612.06504v1) · 23 December 2026 · [HEX 1.0](https://hexagonmath.org/licenses/nonexclusive-distrib/1.0/) · Preprint

The [Hexagon PDF](https://hexagonmath.org/pdf/2612.06504v1) adds the identifier in the margin. The printed mathematics matches the author PDF. Some large mathematical symbols may copy incorrectly from the repository PDF. For formulas, use the [TeX files](v1/) or the author PDF. The [source ZIP](https://hexagonmath.org/src/2612.06504v1) contains the same 17 source and ancillary files as this edition.

The directory [v1/](v1/) contains the 19-page author copy, its sources and the verification files. The author PDF has SHA-256 `0b1ec07cf8a92b4745131246c4638782eeed39aa606814c00fb47772227a82a5`. The [reproduction record](v1/anc/reproduction.json) identifies this version as manuscript v04 and explains why the standalone proof archive refers to v03. The Hexagon PDF has SHA-256 `73f6c66518ab5c911267f2943b9054f5c887d45d02b36c65224bd42d183db290`.

A human set the question and scope. Human checking and understanding were limited to those two aspects. OpenAI Codex developed the mathematical argument, wrote the paper and produced and ran the checks. The project verified the full domain with the supplied C++ reader and again with a separate Go reader using the same proposal program. The latter was an additional cross-check and is outside this distribution.

The ChatGPT Pro assessment applies to the earlier signed v02. It relied on a reported full replay with the supplied arithmetic code on the same inputs and separate checks of 624,734 roots. The reviewer did not run Lean. The editorial changes in v03 and v04 have had no new independent AI review. Independent human verification and peer review remain pending.
