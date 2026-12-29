# Binary coverings with a one-dimensional label kernel

**[Adrián Castro Puertas](https://orcid.org/0009-0002-2789-4772)** · ORCID 0009-0002-2789-4772

[Paper](v1/shared-label-binary-coverings-v1.pdf) · [Source and checks](v1/) · [Elementary blocking argument](v1/blocking-proof.md) · [BibTeX](v1/citation.bib) · [SHA-256](v1/SHA256SUMS)

**[Hexagon 2612.11334v1](https://hexagonmath.org/2612.11334v1) · 29 December 2026 · Preprint · HEX 1.0.** Independent human review is pending.

## How many blocks are necessary?

Take 96 points in three groups of 32. Each block contains 48 points. Every set of seven points must occur together in at least one block. Adam Morello gave a construction with **332 blocks**. Can a different choice of words in the same model use fewer?

The answer is no. Each group has fixed binary coordinates. Only complete words are allowed. Each contains the blocks from all independent choices of cosets of the specified subspaces. The three half-block normals in a triple must have the same label under a projection with a one-dimensional kernel. Changing the rules can change the answer.

| Points per group | Total points | Block size | Target size | Minimum in this model |
| ---: | ---: | ---: | ---: | ---: |
| 32 | 96 | 48 | 7 | 332 |
| 64 | 192 | 96 | 8 | 636 |

In the second row, Morello gives a **633-block** construction outside this model. The theorem gives no unrestricted minimum.

## What the proof adds

For $q=2^m$, $m\ge 5$, the case $j=m-2$ has minimum $8(q-1)+6T_m$. Take $u+v=m+1$ with $u$ and $v$ as equal as possible and put $T_m=2^u+2^v-2$. Adding $E$ triples costs $8E$ blocks. On each pair of groups the number of half words can fall by at most $E$, so all three savings together amount to at most $6E$ blocks.

The key estimate allows **any bijection** of the nonzero binary points. A bijection can send the three points of a projective line to three noncollinear points. The proof uses a different matching for each pair of groups. It bounds the total saving even when those matchings are incompatible.

With the diagonal family fixed and one omission prescribed, the minimum is $T_m$ completing words for three groups and $q>6$. The values six at $q=8$ and ten at $q=16$ were already known. The new range begins at $q=32$.

[Morello's three-group paper](https://hexagonmath.org/2612.08981v1) supplies the constructions, earlier optimality results, excess accounting and the 633-block comparison. His [completion paper](https://hexagonmath.org/2612.09545v1) gives the second problem. The [earlier affine paper](https://hexagonmath.org/2612.02329v1) has a different target size. Other parameters, unrestricted designs and uniqueness are outside the present result.

## Reproduce the results

Use the [v1 directory](v1/) as the working directory. Python 3.9 or later and its standard library suffice. Keep assertions enabled. No downloads or external data are required.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -I -B anc/verify.py --quick
python3 -I -B anc/verify.py
python3 -I -B anc/verify.py --quick --proof | cmp - blocking-proof.md
~~~

On systems with GNU coreutils, use `sha256sum -c SHA256SUMS`. Expect one OK per file. The quick check verifies the input digests, the text of the supplementary proof and both rows of the table. The full command also runs [the finite checks](v1/anc/check.py) and compares all 15 lines with [the reference output](v1/anc/expected.log). The last command prints nothing on a match.

The program examines 193 triple supports, 1,488 representative choices and 23,808 side tests. It checks numerical bounds for $5\le m\le20$ and recovers the small completion minima. The general proof is in the paper. These tests do not search all bijections or verify the external 633-block construction. The alternative blocking argument supplies the weaker estimate sufficient for Section 3.

To rebuild the paper, use pdfLaTeX with Latin Modern, AMS fonts and the packages listed in [estilo.tex](v1/estilo.tex). Run in a working copy.

~~~sh
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
~~~

The reference build used pdfTeX 1.40.28 from TeX Live 2025. Different installations may produce different PDF bytes.

## Contributions and review

Adrián Castro Puertas directed the investigation. He checked and understood the question and its scope. He did not verify the full proof. OpenAI models developed and checked the proofs, wrote and ran the code and drafted the text. One ChatGPT reviewer assessed an earlier unsigned manuscript in two phases, first the paper alone and then the supporting evidence. The signed version includes editorial clarifications and references. No independent human mathematical review is claimed.
