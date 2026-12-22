# The minimum order of a bipartite graph that is not 4-choosable

**Adrián Castro Puertas** · [ORCID 0009-0002-2789-4772](https://orcid.org/0009-0002-2789-4772)  
Preprint · Hexagon v1 · 22 December 2026 · Computer-assisted proof · Independent human review pending

[Hexagon v1](https://hexagonmath.org/2612.06139v1) · [Paper PDF](v1/four-list-minimum-v1.pdf) · [TeX source](v1/) · [Citation](v1/citation.bib) · [File checksums](v1/SHA256SUMS) · [Verification package](https://github.com/acastro98/research/releases/download/ep0629-n4-checks-v1/Four-list-checks-v1.zip)

## The result

Each vertex receives its own list of four distinct colours. Can we choose one colour per vertex so that neighbours receive different colours?

For a bipartite graph on **39 vertices or fewer**, the answer is always yes. At 40 vertices it can fail. The number of vertices is counted across both parts, and the total number of available colour names is unrestricted. In the notation of [Erdős Problem 629](https://www.erdosproblems.com/629), **n(4) = 40**. The classification at 40 and the general problem for other list sizes lie outside this paper.

[Hanson, MacGillivray and Toft](https://combinatorialpress.com/article/ars/Volume%20044/volume-44-paper-14.pdf) proved the upper bound in 1996. [Kadalge](https://doi.org/10.5281/zenodo.25176576) established colourability through 32 and [analysed the palette restrictions](https://doi.org/10.5281/zenodo.25210874), including both examples on 40 in Section 6.4. The [earlier paper through 33](https://hexagonmath.org/2612.05304v1) provided a lower bound of 34. This separate paper proves the lower bound of 40 from scratch. Neither earlier computation is required.

For comparison, fixing the size of one part gives a different threshold question. [Allagan and coauthors](https://arxiv.org/abs/2612.00371v1) determine the threshold at six vertices on one side. [Shankar](https://doi.org/10.5281/zenodo.25500145) gives an obstruction with 7 and 91 vertices. Our minimum is over all choices of the two part sizes.

## How the proof works

Complete the graph between the two parts. A solution amounts to splitting the colour names between the parts so every vertex can use a colour allocated to its own part. A putative failure can be studied together with shorter lists that arise when colours are fixed. The proof counts incidences on small sets of colours and tests how these counts can extend to a larger set. Different colours may have identical counts. The argument keeps that possibility throughout.

| Paper | What to check |
| --- | --- |
| Sections 2–3 | Two classical examples at 40, reduction to at most 22 colours, induction and the 42-row base. |
| Sections 4–6 | Necessary extension sums and 2,693,153 direct tests in the general computation. |
| Section 7 | All 88 grid cells, with 44 at order 38 and 44 at order 39. |
| Section 8, especially Table 3 | Source map, data formats, execution, failure controls and trust assumptions. |

## Reproduce the results

The [versioned release](https://github.com/acastro98/research/releases/tag/ep0629-n4-checks-v1) has one proof asset, [Four-list-checks-v1.zip](https://github.com/acastro98/research/releases/download/ep0629-n4-checks-v1/Four-list-checks-v1.zip) (61,811,583 bytes). GitHub's automatic source archives describe the repository at the tag. Choose the named asset above for the verification files. It contains two drivers, 16 source files, four inputs, 89 direction streams and three documentation or integrity files.

| SHA-256 of | Digest |
| --- | --- |
| Complete ZIP | `1d4853ff52357d1e4ddc51ebc7cd440c4b9c2fa5eedeed1a29e812f6926818c4` |
| `payload.sha256` for the 111 computational files | `fa1efcf2d7c84d163bc273c0217d49915b0e084484367560c2970e9958fee602` |

Use an empty working directory and a 64-bit POSIX environment. The requirements are Python 3.9 or later with its standard library and a C++17 compiler supporting GCC or Clang bit-count builtins. Keep assertions enabled. Set `CXX` to the compiler executable if needed. Stop at any failure. On GNU systems `sha256sum` can replace `shasum -a 256`.

```sh
umask 077
curl -fL -o Four-list-checks-v1.zip 'https://github.com/acastro98/research/releases/download/ep0629-n4-checks-v1/Four-list-checks-v1.zip' &&
echo '1d4853ff52357d1e4ddc51ebc7cd440c4b9c2fa5eedeed1a29e812f6926818c4  Four-list-checks-v1.zip' | shasum -a 256 -c - &&
unzip -q Four-list-checks-v1.zip &&
cd four-list-checks &&
echo 'fa1efcf2d7c84d163bc273c0217d49915b0e084484367560c2970e9958fee602  payload.sha256' | shasum -a 256 -c - &&
shasum -a 256 -c payload.sha256 &&
shasum -a 256 -c SHA256SUMS
```

Read the included README and inspect the source. From `four-list-checks/`, using a fresh output directory, run

```sh
python3 -BS verify.py ../my-check &&
python3 -BS gather.py ../my-check
```

Allow an hour or more for a full serial run. Look for both final lines

```text
PASS 5-point base, mixed induction, 88 roots and both 40-vertex constructions
PASS receipt coverage, 42-row base, mixed induction, 88 closed uniform roots and two upper controls
```

The reference run had 16,238,090 nonempty calls, 9,410,374 selected calls and 6,626,359 extra directions. Counts alone cannot establish closure. For a short test, `python3 -BS verify.py ../one-check --cases n38q12a16` must report `PARTIAL 1 of 89`. Gathering just this directory must fail. The included instructions also describe the truncated-input control. Keep damaged copies away from any full run.

### Build the article

In a clean copy of [v1/](v1/) with pdfLaTeX, Latin Modern and the standard LaTeX packages imported by [estilo.tex](v1/estilo.tex), run

```sh
shasum -a 256 -c SHA256SUMS &&
export SOURCE_DATE_EPOCH=1797926400 TZ=UTC &&
pdflatex -no-shell-escape -halt-on-error main.tex &&
pdflatex -no-shell-escape -halt-on-error main.tex &&
pdflatex -no-shell-escape -halt-on-error main.tex
```

The file [four-list-minimum-v1.pdf](v1/four-list-minimum-v1.pdf) is the author's local build of [main.tex](v1/main.tex) using pdfTeX 1.40.29, TeX Live 2026. Other installations can produce different PDF bytes. Verify the article text, tables, links and author information as well as file integrity.

## Contributions and limits

Adrián Castro Puertas chose the question and its scope and authorized the research and drafting. OpenAI Codex developed the mathematical argument, wrote the programs, ran the computations and drafted the manuscript. A separate ChatGPT Pro session reviewed an earlier version, ran the checks and examined two subsequent clarifications. The AI review may have shared prior context. The proof relies on the mathematical reductions, the implementation, the compiler and complete execution. Independent human proof review remains pending. There is no proof-assistant formalization.
