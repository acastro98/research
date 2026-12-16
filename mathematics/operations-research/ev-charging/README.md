# Power reserves for electric vehicle charging

Adrián Castro Puertas · Mathematics / Operations research · Electric vehicle charging

[Read the paper (PDF)](power-reserves-v1.pdf) · [Manuscript source](v1/main.tex) · [Verification files](v1/anc/)

Submitted to Hexagon on 16 December 2026. The submission was awaiting moderation when this copy was archived. Hexagon reserved the identifier `hexagon:2612.02993v1`. The PDF here was built from the submitted sources.

## How much power should a charging station hold in reserve?

A car needs exactly **1.9 kWh** over four one-hour slots. During each slot it can stay off or charge at a constant rate between 1 and 2 kW. Spreading the demand evenly gives 0.475 kW per slot, below the minimum charging rate. Charging in two slots would already deliver at least 2 kWh. The car must draw 1.9 kW in one slot.

| Plan | Hour 1 | Hour 2 | Hour 3 | Hour 4 | Peak |
|---|---:|---:|---:|---:|---:|
| Average of four feasible schedules | 0.475 | 0.475 | 0.475 | 0.475 | 0.475 kW |
| One feasible schedule | 1.9 | 0 | 0 | 0 | 1.9 kW |

The difference is **1.425 kW**. The paper asks how large that gap can be for a whole fleet. It gives a method for turning averages of complete vehicle schedules into a schedule that delivers the exact energy to every vehicle.

With `T` equal slots and every minimum charging rate at most `m`, the smallest uniform reserve that works across all fleets and planning limits in the model is **2m(1 − 1/T)**. If the averages fit below the limit after setting aside this reserve, the resulting schedule fits the original limit. A particular site may need less. Failing this test leaves the question open.

The model assumes known availability and a continuous band of positive rates whenever charging is on. In a retrospective comparison over 40 modeled workplace days, the reserve tests avoided **0 of the 49** optimization calls left by simple scheduling rules. Operational savings remain unproved.

## Reproduce the results

The [v1 directory](v1/) preserves all 31 submitted files byte for byte. Start at the repository root. The mathematical checks use Python 3.9 or later with assertions enabled and only the standard library. The reference run used CPython 3.9.6.

```sh
cd mathematics/operations-research/ev-charging/v1
shasum -a 256 -c anc/sha256.log
cd anc
python3 -E -B check.py short
python3 -E -B check.py all
```

On systems with GNU coreutils, `sha256sum -c anc/sha256.log` is equivalent to the first check. The short run compares four synthetic results. The full run compares all eight, including the three-slot enumeration, then checks two further mathematical arguments. Expect `PASS all` and exit status 0.

The workplace comparison requires separate access to the original datasets and reconstruction of the modeled cases. The [data-source manifest](v1/anc/sources.json) gives the provider credits, terms, procedure and aggregate results. Individual workplace records are excluded.

[Verification entry point](v1/anc/check.py) · [File index](v1/anc/index.json) · [Synthetic reference results](v1/anc/expected/) · [Integrity checks](v1/anc/sha256.log)

## Contributions and status

I commissioned the study and directed its scope and review. Preliminary work supplied the question, conjecture, proposed approach and pilot. OpenAI Codex developed the proofs, searched the literature, wrote and ran the code, analyzed the results and drafted the manuscript. A separate ChatGPT session reviewed earlier drafts and synthetic checks, identified related work and suggested a step in Lemma 4. It received no workplace records.

The manuscript is signed Adrián Castro. Independent human mathematical review is pending.
