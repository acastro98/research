# How to check the 410-site example

Work in this version directory. Use a copy if you want to keep the extracted source tree unchanged. The paper gives the entire coordinate recipe, local recurrence, geometric comparisons and limit argument. The checks here have different roles.

## Integrity and the numerical checks

Compare the files with `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS`. The inventory excludes itself. A matching digest verifies file identity only.

The exact calculations run offline with Python 3.9 or later and the standard library. Run without optimisation so that assertions stay enabled.

```sh
python3 -I -B anc/verify.py
python3 -I -B anc/audit.py anc/cell.json --strict --verbose
```

The first command reconstructs the table without the discovery search, compares every integer and calls the verifier. It also checks arithmetic, four small arrays and six intentionally corrupted inputs. Lines beginning with `Rejected` are expected. The last line should be `PASS 64/205 < 69/221`. The second command reads the given table without loading the placement program. Both should report 410 representatives, 392 interiors, 18 joins, 966 contacts, 128 marks and a local sum of 128. The nonzero contact counts are 952 for the origin, 6 across V and 8 across U. The two diagonal tests give zero. Signs are established by integer arithmetic with outward bounds for irrational quantities.

Each row of `anc/cell.json` is an integer list. Read `rows` as follows.

1. Site count, denominator, block count.
2. U, V, then the 410 site coordinates. Eight integers give the coefficients of the two components of a point x + i√3 y, multiplied by 2808. Each component uses the ordered basis 1, √33, √321, √10593.
3. For each block, its interior count, port count and cap form one row. The next row gives its interior indices. Each following port row is (h, m, n, l). From the block at z use the h representative at z + mU + nV and interior l at z. Table 3 gives the second block's position as seen from the shared site. The offset in that block's port row therefore has the opposite sign.

All labels start at zero. The separate `marks` list contains the selected global interior indices. Local indices for the two turned three-port blocks differ from those of the corresponding unturned blocks.

## Lean

[ExactCoin.lean](formal/ExactCoin.lean) is a single source file. It imports 13 Mathlib modules. Use Lean 4.8.0 and a built [Mathlib v4.8.0](https://github.com/leanprover-community/mathlib4/tree/v4.8.0) checkout with matching dependencies. No generated project modules are needed. Set `MATHLIB` to that checkout's absolute path and put the matching `lean` on your PATH. With the standard Lake directory layout for that release, run the following in a POSIX shell from this version directory.

```sh
(
  set -e
  cd formal
  lean --version
  export LEAN_PATH="${MATHLIB:?Set MATHLIB to a built mathlib4 v4.8.0 checkout}/.lake/build/lib"
  for dir in "$MATHLIB"/.lake/packages/*/.lake/build/lib
  do
    if test -d "$dir"; then export LEAN_PATH="$LEAN_PATH:$dir"; fi
  done
  lean --trust=0 -j1 -R . ExactCoin.lean
)
```

Look for successful exit, no errors and 14 axiom reports. The reported dependencies are `propext`, `Quot.sound` and `Classical.choice`. The local toolchain was Lean commit `df668f00e6c0` on Apple silicon. The reference Mathlib lake-manifest.json SHA-256 is `645ef136c11ffe9cabdaec95f40b79eb0bfed6654506af3717ce649011812813`. No toolchain or third-party library is bundled.

| Entry point | Scope |
|---|---|
| `Coin.Data.separated`, `Coin.Data.rank_two` | All distinct labelled sites over all translates have distance at least one. Marked pairs have distance strictly greater than one. The periods are independent. |
| `Coin.Data.contacts`, `Coin.Data.sharp_blocks` | Opposed interior sites at the 18 joins have unit distance. The twelve augmented local graphs have the stated maxima. |
| `Coin.Data.sharp`, `Coin.Data.exact_square` | Upper and lower witnesses for the retained patches, with the exact square size and separation for every side length. |
| `Coin.exact_family`, `Coin.finite_witness` | The results relabelled as finite configurations in the real Euclidean plane, including the side-139 example. |
| `Coin.g_definition`, `Coin.improved_upper`, `Coin.public_form` | The guarantee for arbitrary planar packings, existence of its limiting ratio and the improved upper bound. The middle declaration includes the exact difference. |

The formal argument checks its own explicit coordinates. It uses a checked hierarchy of boxes for separation and graph certificates for the upper bounds. The printed recipe, its transcription into that integer table, the full counts of contacts and recursion states, the illustration, the optional 130-site selection without trimming and the comparison with the older blocks are separate checks. No proof of the exact limiting value is claimed.

## Rebuild the paper

The diagram is already included as TeX. To compare it to a new drawing, run `python3 -I -B anc/draw.py | cmp - cell.tex`. Only display coordinates are rounded. The program determines the edges exactly first. Bitmap rendering software is unnecessary.

Use pdfLaTeX with the standard packages named in [estilo.tex](estilo.tex), including Latin Modern. This build used pdfTeX 1.40.28 from TeX Live 2025. With that installation, the following environment fixes the timestamp for a byte comparison. Different TeX installations can yield different PDF bytes.

```sh
export SOURCE_DATE_EPOCH=1797597100 FORCE_SOURCE_DATE=1
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
cmp main.pdf penny-graphs-410-v1.pdf
```

No external images, bibliography database, web access or shell escape are required. The bibliographic references are in [main.tex](main.tex).
