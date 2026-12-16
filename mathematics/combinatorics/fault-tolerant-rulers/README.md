# A missing aperture for 22 sensors with one failure

Adrián Castro Puertas · Mathematics / Combinatorics · Fault-tolerant rulers

[Read the paper (PDF)](missing-aperture-v1.pdf) · [Manuscript source](v1/main.tex) · [Verification files](v1/anc/)

Submitted to Hexagon on 16 December 2026. The submission was awaiting moderation when this copy was archived. Hexagon reserved the identifier `hexagon:2612.02988v1`. The PDF here was built from the submitted sources.

## Why can a wider layout work?

Place 22 sensors at distinct integer positions along a line. Each pair measures the distance between its two positions. If any one sensor fails, including an endpoint, can the remaining pairs still measure **every whole distance shorter than the original span**?

| Exact distance between endpoints | Distances required after any one failure | Best uninterrupted coverage from 1 | Possible? |
|---:|---|---|---|
| 86 | 1 through 85 | 1 through 85 | Yes |
| 87 | 1 through 86 | 1 through 85 | No |
| 88 | 1 through 87 | 1 through 87 | Yes |

Stopping at the first impossible span would miss the solution at 88. If 87 is just an upper limit on space, the layout of span 86 still fits.

At span 87, an exhaustive search finds **15 layouts** up to reflection with at least two pairs for every required distance. All 15 have a weak point. In one layout the only pairs measuring 36 are (2, 38) and (38, 74). Losing sensor 38 removes both measurements. At span 88, exactly one layout up to translation and reflection survives every single failure.

## Reproduce the results

The [v1 directory](v1/) preserves all 30 submitted files byte for byte. Run the following from the repository root with Python 3.11 or later and assertions enabled. The quick check uses only the standard library and needs no external data.

```sh
cd mathematics/combinatorics/fault-tolerant-rulers/v1
python3 -E -B anc/verify.py --quick
```

Expect `QUICK PASS` after checks of the stored data, deletion tests and small enumerations. Establishing the exclusion at 87 requires the complete search. To repeat it, run the following in the same directory.

```sh
python3 -E -B -u anc/verify.py --full --checkpoint ../my-run.jsonl
```

Use a new checkpoint path. The full run translates the search routines locally and needs GCC or Clang with C++17, unsigned 128-bit integers, bit builtins, the undefined-behaviour sanitizer and a temporary directory that permits execution. Set `CXX` to select the compiler. Expect `FULL PASS` after both searches at 87, the two restricted searches and the 108 upper-bound cases agree with the recorded results.

After an interruption, replace `--checkpoint` with `--resume` using your own checkpoint and the same inputs. For a slower run without a compiler use `python3 -E -B anc/verify.py --full --python`.

[Verification entry point](v1/anc/verify.py) · [File index](v1/anc/index.json) · [Layouts](v1/anc/layouts.json) · [Deletion results](v1/anc/deletions.csv)

## Contributions and status

I posed the question, supplied a seven-sensor example and directed the investigation. OpenAI Codex developed the mathematical arguments, implemented and ran the searches and checks, and prepared the manuscript. A separate ChatGPT session reviewed earlier drafts with prior knowledge of the expected results and suggested additional checks. Codex repeated the exhaustive computations from the combined archive.

The manuscript is signed Adrián Castro. Independent human mathematical review is pending. The paper describes two gaps in access to earlier work and makes no claim of worldwide priority.
