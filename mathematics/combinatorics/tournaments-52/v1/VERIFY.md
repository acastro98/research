# Reproducing the proof at order 52

**Dominating four-sets in tournaments of order 52**  
Adrián Castro Puertas · [ORCID 0009-0002-2789-4772](https://orcid.org/0009-0002-2789-4772)

These files accompany the author copy (manuscript v04) of the first public edition (Hexagon 2612.06504v1). The result is that every tournament on 52 vertices has a dominating set of four. It leaves order 53 open. See §§6–9 of the paper for the reduction, the search and the two computational premises.

| Object | SHA-256 |
| --- | --- |
| Reference PDF, 19 pages | `0b1ec07cf8a92b4745131246c4638782eeed39aa606814c00fb47772227a82a5` |
| [Manifest of the 149 proof inputs](core/MANIFEST.sha256) | `aaa492cc0e0d8892426bbf4210403a490942543e30a2a599989005f6ef047ea4` |

The [standalone proof archive](https://github.com/acastro98/research/releases/download/tournaments-52-checks-v1/Tournaments52-v03-checks.zip) is the named asset on the [release page](https://github.com/acastro98/research/releases/tag/tournaments-52-checks-v1). Its SHA-256 is `a195661f4ac5a3052c765e023bace59a104a56766cdafb0f93c3bedfc5543104`. The archive contains its own guide, `core/` and an outer checksum file. That guide names the v03 PDF. The present paper adds a direct link on p. 18. All 149 proof inputs and their manifest are byte-identical. Use the checksum file supplied with the copy you downloaded. The commands below work from the repository's `v1/` folder or the root of the extracted proof archive. The scripts need no network access. Use a fresh writable directory on a Unix-like system. Use Python 3.11 with the standard library, Lean 4.21.0 and a C++17 compiler with population count builtins. The original runs used Python 3.11.14 and Apple Clang 17 on arm64. Set `LEAN` and `CXX` to executable paths if `lean` and `c++` are unavailable on the search path. Keep the supplied flags and assertions.

## From the directory containing this guide

```sh
set -e
shasum -a 256 -c SHA256SUMS
shasum -a 256 core/MANIFEST.sha256
cd core
shasum -a 256 -c MANIFEST.sha256
python3.11 -I -S -B check.py inputs
python3.11 -I -S -B check.py list inventory
python3.11 -I -S -B check.py quick basic
python3.11 -I -S -B check.py formal kernel
python3.11 -I -S -B check.py pilot examples
```

On systems with GNU `sha256sum`, substitute it for `shasum -a 256`. All later commands start inside `core/`. Each stage creates its own directory below `work/` except for the initial input check. Use a fresh extraction for a repeat. Require a zero exit status at every stage.

| Stage | What to look for |
| --- | --- |
| `inputs` and `list` | 149 matching inputs and 128 commands, covering 25,401,651 root boxes |
| `quick` | Both signed checks on all 456 types of order seven, and the orbit check of 1,223 regular types of order eleven. Of these, 551 survive. The exact coefficient lists are [cap.json](core/data/cap.json) and [special.json](core/data/special.json). |
| `formal` | 126 modules checked. The interpreter evaluates the concrete Boolean tests. The 551 rows, 128 commands and 46,101 mask placements per row agree. Eleven damaged inventories are rejected. |
| `pilot` | Five selected command–type pairs pass and 38 corrupted streams are rejected. This stage covers only a sample. |

## Full arithmetic replay

```sh
set -e
python3.11 -I -S -B check.py run sweep
python3.11 -I -S -B check.py read sweep
```

Require `FULL LOCAL INVENTORY ACCEPTED` from the first command. All 128 unrestricted calls must close all 551 × 46,101 roots with none unresolved. The second command reads the receipts left by the first. A readback alone cannot establish the result. The original calculation took about ten hours summed over the individual calls. It streamed 37,977,257,841 signed 32-bit words through pipes. The archive supplies the means to regenerate the proofs. No saved stream or precomputed receipt is required. Different numerical proposals can change the number of nodes. Any missed case, invalid inference or unexplained mismatch needs investigation. A timeout alone is inconclusive.

## What to audit

Read [Index52.lean](core/lean/Index52.lean) for `EP.Audit.Mask.verifiedFour` and `verifiedLower`. The Lean kernel checks an implication with **two premises about the same record**. The first, `checks x = true`, is evaluated externally by the Lean interpreter using [CheckData.lean](core/lean/CheckData.lean). The second, `indexedProofs x.catalogue`, requires a derivation for every indexed task. The external arithmetic replay supplies that evidence. The kernel does not certify the C++ implementation, its execution or the actual result of the interpreter. Compare [ReasonTree.lean](core/lean/ReasonTree.lean) with [integer.cpp](core/src/integer.cpp) and §7. Consult §9 for the other source correspondences.

Some comments in the frozen code retain early descriptions and refer to development notes. The following describes the corresponding checks in this distribution. Those notes are unnecessary for execution.

- **Stream protocol** (`STREAM.md` in comments). [pipe.py](core/src/pipe.py) checks the schedule and process results. The arithmetic reader derives the root order, then reads the matching type rank and support mask before each tree. A zero must follow a certified contradiction. A one supplies 231 weights and two lists of seven prices. A two branches on an integer coordinate and split point with both children required in order. A three requires a fixed box failing an original equation. Each complete call ends with −902 and end of file.
- **Guide and controls** (`CHECK.md` and `TEST.md` in comments). [instrument.py](core/src/instrument.py) instruments [check.cpp](core/src/check.cpp) to propose the stream. Numerical guesses cannot close a branch on their own. The separate integer reader checks every deduction. See [break.py](core/src/break.py) for the pilot's damaged inputs. The command schedule is in [Schedule.lean](core/lean/Schedule.lean).

A human set the question and scope. OpenAI Codex developed the argument, programs, certificates and manuscript. The supplied checks belong to that project. Independent human verification remains pending.
