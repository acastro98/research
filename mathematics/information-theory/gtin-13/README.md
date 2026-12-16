# Single-deletion tags under periodic checksums

Adrián Castro Puertas · Mathematics / Information theory · GTIN-13

[Read the paper (PDF)](single-deletion-tags-v1.pdf) · [Manuscript source](v1/main.tex) · [Verification files](v1/anc/)

Submitted to Hexagon on 16 December 2026. The submission was awaiting moderation when this copy was archived. Hexagon reserved the identifier `hexagon:2612.02969v1`. The PDF here was built from the submitted sources.

## Which digit went missing?

Suppose a system receives `123123123123`. **13 different GTIN-13 numbers** satisfy the check equation and can produce this same sequence after losing one digit. How much extra information would let us recover the right one?

The paper gives a rule for saving a separate **tag with 20 possible values** before an error occurs. The identifier itself stays unchanged. In the example, tag `12` singles out `1231232123123`. The same rule handles one extra digit.

| Received digits | Stored tag | Recovered identifier |
|---|---:|---|
| `123123123123` | 12 | `1231232123123` |
| `12312392123123` | 12 | `1231232123123` |

The tag must be reliable and linked to the right record. An incorrect tag can select another valid identifier. The inputs are synthetic and the paper makes no claim about scanner performance.

**Are 20 values necessary?** The paper proves this for a restricted family of rules based on differences between adjacent digits. With arbitrary rules, the minimum remains between **13 and 20**. The paper also studies how the required number of values grows for longer identifiers with repeating checksum weights.

## Reproduce the results

The [v1 directory](v1/) preserves all 26 files submitted to Hexagon, byte for byte. Run these commands from the repository root with Python 3.9 or later. The example uses only the standard library.

```sh
cd mathematics/information-theory/gtin-13/v1
python3 -E -B anc/verify.py --example
```

The example lists all 13 candidates, recovers the original from both rows above and shows what happens with an incorrect tag. To inspect the 109 calculation files, including eight C++17 sources, run `python3 -E -B anc/verify.py --unpack calculations` in the same directory. Choose a new output directory.

The following checks also need a 64-bit Unix-like system, GCC or Clang with C++17 support and a writable temporary directory that allows execution. Set `CXX` to select the compiler if needed. No network connection or external dataset is required.

```sh
python3 -E -B anc/verify.py
```

This checks the stored results for all 17 group types, repeats the initial search for one type and reruns the final steps. The full command below also recomputes the 75 longer outputs and checks their digests. Start with a new checkpoint directory and repeat the same command to resume an interrupted run.

```sh
python3 -E -B anc/verify.py --full --checkpoint replay
```

[Verification entry point](v1/anc/verify.py) · [File index](v1/anc/index.json) · [Search batches](v1/anc/batches.json) · [Tables](v1/anc/tables.json)

## Contributions and status

I set the question and constraints, supplied the example with 13 candidates and a preliminary 65-value scheme, and directed the investigation. OpenAI Codex developed the mathematical arguments, prepared and ran the code, checked sources and drafted the manuscript. A separate ChatGPT Pro session reviewed an earlier draft, ran computational checks and suggested arguments that were checked before inclusion.

The manuscript is signed Adrián Castro. Independent human mathematical review is pending.
