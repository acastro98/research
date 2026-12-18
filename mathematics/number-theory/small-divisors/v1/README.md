# Reproducing the small-divisors results

**[Covering all small divisors in short intervals](../small-divisors-v1.pdf)**  
Adrián Castro Puertas · [ORCID 0009-0002-2789-4772](https://orcid.org/0009-0002-2789-4772)

The [mathematical proof](main.tex) is complete in the paper. The [Lean files](evidence/lean/) verify finite steps. The [Python script](evidence/checks/examples.py) checks examples. The [manifest](SHA256SUMS) covers the eleven files here, including this guide and the [verifier](verify.py). It excludes itself. The [outer manifest](../SHA256SUMS) also covers this manifest, the paper PDF, citation and overview.

## Run the checks

Work in this directory in a fresh copy. Use CPython 3.9 or later and the standard library. The documented run used Python 3.11 and the actual Lean 4.8.0 binary with the bundled core libraries, without Mathlib. Point `--lean` to that binary if your default command is a toolchain manager or a different version. The checks run offline with these prerequisites already installed.

```sh
python3 -IBS verify.py --pdf ../small-divisors-v1.pdf --lean /path/to/lean-4.8.0/bin/lean
```

With Lean 4.8.0 directly on the path, omit the `--lean` option. For the manifest, PDF and example checks only, use the following command.

```sh
python3 -IBS verify.py --pdf ../small-divisors-v1.pdf --examples-only
```

The expected PDF SHA-256 is `6f1cb79531e3de873736263688a0ef902b122bdfc601777bad8026cf38228b7c`. Omitting `--pdf` skips this check. On a full run look for `PASS SHA-256 for 11 listed inputs.`, `PASS manuscript SHA-256`, `PASS exact examples.` and `PASS 6 Lean modules and 32 named axiom checks.` The verifier runs the example script with assertions enabled and elaborates all six Lean modules in dependency order in a fresh temporary directory. The accepted core principles in the printed dependencies are `propext`, `Classical.choice` and `Quot.sound`. No compiled proof files are supplied.

For direct elaboration, copy the six files from `evidence/lean` into an empty working directory. With Lean 4.8.0 on the path, run this loop there and inspect the printed dependencies.

```sh
export LEAN_PATH="$PWD"
for name in Blocks Counting Factors Boxes Exceptions PrimePowers
do
  lean --trust=0 -j1 -o "$name.olean" "$name.lean" || exit 1
done
```

## Map of statements

The namespace is `Blocks`. The formal variables `R, k, s, Q` correspond to the paper's y, k, H−1 and lcm function. A zero start denotes one residue class, represented by a positive multiple of the period when required. Sums `sumN n` use the half-open range from zero to n. Counts for early intervals use k = x+1. The formal bound counts indices before applying the strictly increasing map to x.

| File | Mathematical content |
|---|---|
| `evidence/lean/Blocks.lean` | Definitions, endpoint criterion, grouped divisibility, Lemma 4, exceptional offsets and the existence of two consecutive d-hits. |
| `evidence/lean/Counting.lean` | Residue classes for one group, multiplication of counts over coprime factors, positions, conditional upper and lower counts. |
| `evidence/lean/Factors.lean` | Minimal nondivisors, group decomposition, period, `finite_formula` in (7), `frequency_bounds` and `frequency_with_divisor` underlying Corollary 8. |
| `evidence/lean/Boxes.lean` | Distinct positive differences and `witnesses` for any T, using the first T times the box count in §6. `ordered_starts` checks distinct positive x. Taking T to be the floor in (11) gives the finite application. |
| `evidence/lean/Exceptions.lean` | Union over possible starts and members, signed offsets encoded by addition of s, coprime assignments and the count behind (5). |
| `evidence/lean/PrimePowers.lean` | `first_power` for a positive cutoff, `maximal_powers` and `prime_exception_count` with Q(J) and the count of primes through J. |

The formal files prove finite implications under their displayed hypotheses. In particular J, r, h and the base divisor are parameters. The paper chooses them and proves the asymptotic statements. No claim is made of a Lean proof of the prime number theorem, the limiting constants, the asymptotic error terms or the grid argument.

`evidence/checks/examples.py` checks the three-member product example, the obstruction at s = 5, the repeated factor at y = 16, one complete period at y = 15, the count from (7) at y = 102 and the 2158-site path calculation. The y = 102 calculation uses the formula without enumerating its period. Reading the code, running one finite example and checking a universally quantified statement are distinct tasks.

## Build the paper

Copy [main.tex](main.tex) and [estilo.tex](estilo.tex) to an empty directory. From that directory run the following command three times. References should resolve by the final pass. The bibliography is part of the main file.

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex
```

The reference build used pdfTeX 1.40.29 from TeX Live 2026 with Latin Modern, `SOURCE_DATE_EPOCH=1797552000`, `FORCE_SOURCE_DATE=1` and `TZ=UTC`. It gives nine pages. Another installation or package revision may produce a different byte stream. Check the digest of the supplied PDF separately. The TeX build uses no program output, external graphics, network connection or precompiled Lean files.
