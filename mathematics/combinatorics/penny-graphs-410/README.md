# A 410-site packing for independent sets in penny graphs

[Adrián Castro Puertas](https://orcid.org/0009-0002-2789-4772) · Mathematics / Combinatorics · Hexagon preprint v1 · 18 December 2026

[Read the preprint](https://hexagonmath.org/2612.03921v1) · [Author PDF](v1/penny-graphs-410-v1.pdf) · [Manuscript source](v1/main.tex) · [Verification guide](v1/VERIFY.md) · [Hexagon BibTeX](https://hexagonmath.org/api/bibtex/2612.03921v1) · [Published ZIP](https://hexagonmath.org/src/2612.03921v1) · [Local citation](v1/CITATION.bib) · [File hashes](v1/SHA256SUMS)

The [numbered PDF](https://hexagonmath.org/pdf/2612.03921v1) carries the Hexagon identifier. All eight published source files match this copy. GitHub also hosts the Lean proof.

## How many coins can we keep?

If three equal coins touch in pairs, we can keep just one without a contact. Repeating this triangle in separate groups leaves one third of the coins available. Joining groups together can force the fraction lower.

Let *g(n)* be the largest independent-set size guaranteed in every packing of *n* equal coins with disjoint interiors. For the 410-site periodic arrangement in this paper, a trimmed square of *M* by *M* cells contains exactly **410M² − 4M** coins and permits exactly **128M²** non-touching coins. The upper argument allows every choice, including choices that vary across cells. At *M* = 139 this gives 7,921,054 coins and at most 2,473,088 selected coins.

The 410 sites in Figure 1 describe one period. Taken alone, they admit at least 130 independent sites. The proof keeps shared sites only when both incident blocks are present. That leaves 406 sites and a maximum of 128 for a single trimmed cell.

Taking larger squares gives

$$
\lim_{n\to\infty} g(n)/n \le 64/205 = 69/221 - 1/45305.
$$

[Tom de Groot](https://hexagonmath.org/2612.02197v1) obtained the previous bound with a 442-site cell. The paper uses his shared-site assignment, diamond chains, fitting rule, three local block types and strategy for checking periodic packings. A different arrangement of twelve blocks gives the gain. The augmented graphs of the new block Y and de Groot's A become isomorphic when we ignore which vertices serve as ports. The exact maxima apply to the constructed patches. [Erdős problem 1066](https://www.erdosproblems.com/1066) remains open.

## Reproduce the results

Use Python 3.9 or later with its standard library. From the repository root run

```sh
cd mathematics/combinatorics/penny-graphs-410/v1
python3 -I -B anc/verify.py
```

Expect 966 unit contacts, no overlaps, 128 marks and `PASS 64/205 < 69/221`. Six negative controls are deliberately rejected. The [constructor](v1/anc/construct.py) builds the coordinates and the [standalone checker](v1/anc/audit.py) works from the [exact table](v1/anc/cell.json). The [figure](v1/cell.tex) can be rebuilt with [draw.py](v1/anc/draw.py).

The [Lean proof](v1/formal/ExactCoin.lean) uses Lean 4.8.0 and Mathlib v4.8.0. It covers the explicit encoded instance, the finite patches and the upper bound on the limiting guarantee. The [guide](v1/VERIFY.md) gives the checked commands, proof statements and separate checks for the transcription and the PDF. [Optional replay of the compiled module with lean4checker](LEAN4CHECKER.md).

## Contributions and status

Adrián Castro Puertas selected the question and directed a geometry-first assessment of the earlier construction. OpenAI Codex (GPT-6) developed the placement, proof, code, formalisation, drawing and text. A ChatGPT Pro review of an earlier draft identified the isomorphism and the 130-site selection. Independent human review is pending. The exact solution of the extremal problem and further improvements are outside this version.
