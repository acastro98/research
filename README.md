# Research · Adrián Castro Puertas

I'm exploring how AI can help investigate a scientific question, test a proposed answer and make the evidence available for others to check. This repository collects the original proofs, code and data that accompany my public papers.

## Mathematics

### Combinatorics

**[Covering designs with half-size blocks from binary affine spaces](mathematics/combinatorics/binary-coverings/)**

A test bench runs 12 of 24 modules at a time. Can you schedule the tests so that every group of seven runs together at least once? The paper gives a schedule of **812 runs** covering all **346,104 groups** and proves when that number is optimal.

[Read the preprint](https://hexagonmath.org/2612.02329v1) · [Reproduce the results](mathematics/combinatorics/binary-coverings/#reproduce-the-results) · [Browse the source](mathematics/combinatorics/binary-coverings/v1/)

*Hexagon v1 · 15 December 2026 · Preprint · Independent human review pending*

**[A missing aperture for 22 sensors with one failure](mathematics/combinatorics/fault-tolerant-rulers/)**

Can 22 sensors still measure every shorter integer distance after any one fails? With the endpoints **86 units** apart, they can. At **87** they cannot. At **88** they can again. A search that stops at the first failure misses the wider layout.

[Read the preprint](https://hexagonmath.org/2612.02988v1) · [PDF](mathematics/combinatorics/fault-tolerant-rulers/missing-aperture-v1.pdf) · [Reproduce the results](mathematics/combinatorics/fault-tolerant-rulers/#reproduce-the-results) · [Browse the source](mathematics/combinatorics/fault-tolerant-rulers/v1/)

*Hexagon v1 · 16 December 2026 · Preprint · Independent human review pending*

**[Fourier zeros and the restricted sparse ruler constant](mathematics/combinatorics/restricted-sparse-rulers/)**

Five marks at 0, 1, 3, 7 and 8 measure every whole distance from 1 to 8. How few marks can do the same for a ruler of length *N*? The second edition proves that the square of the number of marks must exceed **2.43625 times the length** for every positive integer length.

[Hexagon v2](https://hexagonmath.org/2612.03517v2) · [Second-edition PDF](mathematics/combinatorics/restricted-sparse-rulers/v2/restricted-sparse-rulers-v2.pdf) · [Reproduce the results](mathematics/combinatorics/restricted-sparse-rulers/#reproduce-the-results) · [Browse the source](mathematics/combinatorics/restricted-sparse-rulers/v2/) · [First edition on Hexagon](https://hexagonmath.org/2612.03517v1)

*Hexagon v2 · Revised 20 December 2026 · Preprint · Independent human review pending*

**[Weighted tree partitions with one edge restored](mathematics/combinatorics/weighted-tree-partitions/)**

Where should ten meters go if one reading might go missing? In a model of an irrigation network, accepting **12 more points** to inspect in normal operation reduces the worst case after one lost reading from **313 to 278**. The paper proves when that trade-off is optimal.

[Read the preprint](https://hexagonmath.org/2612.03515v1) · [PDF](mathematics/combinatorics/weighted-tree-partitions/weighted-tree-partitions-v1.pdf) · [Reproduce the results](mathematics/combinatorics/weighted-tree-partitions/#reproduce-the-results) · [Browse the source](mathematics/combinatorics/weighted-tree-partitions/v1/)

*Hexagon v1 · 17 December 2026 · Preprint · Independent human review pending*

**[A 410-site packing for independent sets in penny graphs](mathematics/combinatorics/penny-graphs-410/)**

How many equal coins can you keep if no two kept coins may touch? In one packing of **7,921,054** coins, the most you can keep is **2,473,088**. Larger arrays give an asymptotic upper bound of **64/205** on the guaranteed fraction. The exact limit is unknown.

[Read the preprint](https://hexagonmath.org/2612.03921v1) · [PDF](mathematics/combinatorics/penny-graphs-410/v1/penny-graphs-410-v1.pdf) · [Reproduce the results](mathematics/combinatorics/penny-graphs-410/#reproduce-the-results) · [Browse the source](mathematics/combinatorics/penny-graphs-410/v1/)

*Hexagon v1 · 18 December 2026 · Preprint · Independent human review pending*

**[Four-choosability of bipartite graphs on at most 33 vertices](mathematics/combinatorics/bipartite-lists-33/)**

Each vertex has its own list of four colours. Can neighbours always choose different colours? For bipartite graphs with **at most 33 vertices in total**, the answer is yes. The smallest possible counterexample has **34 to 40 vertices**.

[Read the preprint](https://hexagonmath.org/2612.05304v1) · [PDF](mathematics/combinatorics/bipartite-lists-33/v1/bipartite-lists-33-v1.pdf) · [Reproduce the results](mathematics/combinatorics/bipartite-lists-33/#reproduce-the-results) · [Browse the source](mathematics/combinatorics/bipartite-lists-33/v1/) · [Download the checks](https://github.com/acastro98/research/releases/download/ep0629-checks-v1/EP0629-checks-v01.zip)

*Hexagon v1 · 21 December 2026 · Preprint · Computer-assisted proof · Independent human review pending*

**[The minimum order of a bipartite graph that is not 4-choosable](mathematics/combinatorics/four-list-minimum/)**

How small can a bipartite graph be if four colours per list do not always suffice? A classical example has 40 vertices. This paper proves that **every bipartite graph on at most 39 vertices** can be coloured from any four-element lists. This fixes the minimum at **40**, closing the interval in the [earlier paper](mathematics/combinatorics/bipartite-lists-33/).

[Read the preprint](https://hexagonmath.org/2612.06139v1) · [PDF](mathematics/combinatorics/four-list-minimum/v1/four-list-minimum-v1.pdf) · [Reproduce the results](mathematics/combinatorics/four-list-minimum/#reproduce-the-results) · [Browse the source](mathematics/combinatorics/four-list-minimum/v1/) · [Download the checks](https://github.com/acastro98/research/releases/download/ep0629-n4-checks-v1/Four-list-checks-v1.zip)

*Hexagon v1 · 22 December 2026 · Preprint · Computer-assisted proof · Independent human review pending*

**[Dominating four-sets in tournaments of order 52](mathematics/combinatorics/tournaments-52/)**

In a round robin with **52 players** and no draws, can you choose four players so that everyone else lost to at least one of them? You always can. This raises the reported lower bound for Schütte's number *f*(4) from **52 to 53**. The case of 53 players remains open.

[Read the preprint](https://hexagonmath.org/2612.06504v1) · [PDF](mathematics/combinatorics/tournaments-52/v1/tournaments-52-v1.pdf) · [Reproduce the results](mathematics/combinatorics/tournaments-52/#reproduce-the-results) · [Browse the source](mathematics/combinatorics/tournaments-52/v1/) · [Download the checks](https://github.com/acastro98/research/releases/download/tournaments-52-checks-v1/Tournaments52-v03-checks.zip)

*Hexagon v1 · 23 December 2026 · Preprint · Computer-assisted proof · Independent human review pending*

**[Binary coverings with a one-dimensional label kernel](mathematics/combinatorics/shared-label-binary-coverings/)**

Morello covered every seven-point set on 96 points with **332 blocks** of size 48. The paper proves that no smaller covering works under his shared-label rules with fixed group coordinates and complete words. For eight-point sets on 192 points, the restricted minimum is **636 blocks** of size 96. Morello uses **633** when other blocks are allowed.

[Read the preprint](https://hexagonmath.org/2612.11334v1) · [Reproduce the results](mathematics/combinatorics/shared-label-binary-coverings/#reproduce-the-results) · [Browse the source](mathematics/combinatorics/shared-label-binary-coverings/v1/)

*Hexagon v1 · 29 December 2026 · Preprint · Independent human review pending*

**[Prime-order automorphisms of 53-vertex tournaments with no dominating four-set](mathematics/combinatorics/tournaments-53-symmetry/)**

Imagine a round robin with **53 players** in which every four have lost to a common opponent. Could all results be preserved by rotating four groups of 13 players and fixing the last player? No. In fact, the only possible prime divisors of the number of symmetries are **3, 5, 7 and 11**. Whether such a round robin exists remains open.

[Read the preprint](https://hexagonmath.org/2612.11368v1) · [PDF](mathematics/combinatorics/tournaments-53-symmetry/v1/tournaments-53-symmetry-v1.pdf) · [Reproduce the results](mathematics/combinatorics/tournaments-53-symmetry/#reproduce-the-results) · [Browse the source](mathematics/combinatorics/tournaments-53-symmetry/v1/) · [Proof files](mathematics/combinatorics/tournaments-53-symmetry/v1/native/)

*Hexagon v1 · 29 December 2026 · Preprint · Computer-assisted proof · Independent human review pending*

### Information theory

**[Single-deletion tags under periodic checksums](mathematics/information-theory/gtin-13/)**

A digit is missing from a barcode number. In one example, **13 different originals** pass the GTIN-13 check. A separate tag with **20 possible values** lets us recover the original after one missing or extra digit. The exact minimum for unrestricted rules remains open.

[Read the preprint](https://hexagonmath.org/2612.02969v1) · [PDF](mathematics/information-theory/gtin-13/single-deletion-tags-v1.pdf) · [Reproduce the results](mathematics/information-theory/gtin-13/#reproduce-the-results) · [Browse the source](mathematics/information-theory/gtin-13/v1/)

*Hexagon v1 · 16 December 2026 · Preprint · Independent human review pending*

### Number theory

**[Covering all small divisors in short intervals](mathematics/number-theory/small-divisors/)**

Three consecutive integers can contain a multiple of every prime up to 15. How often do they also contain a multiple of every integer up to 15? Among **5,832** starting positions that cover the primes in one period, only **45** cover all the integers. The paper estimates how this fraction changes as the interval and the divisor range grow.

[Read the preprint](https://hexagonmath.org/2612.03859v1) · [PDF](mathematics/number-theory/small-divisors/small-divisors-v1.pdf) · [Reproduce the results](mathematics/number-theory/small-divisors/#reproduce-the-results) · [Browse the source](mathematics/number-theory/small-divisors/v1/)

*Hexagon v1 · 18 December 2026 · Preprint · Independent human review pending*

### Operations research

**[Power reserves for electric vehicle charging](mathematics/operations-research/ev-charging/)**

A car that averages **0.475 kW** over four hours may have to draw **1.9 kW** in a single hour. The paper determines how much power to hold in reserve for a fleet under this model. In 40 modeled workplace days, the reserve tests saved no optimization calls.

[Read the preprint](https://hexagonmath.org/2612.02993v1) · [PDF](mathematics/operations-research/ev-charging/power-reserves-v1.pdf) · [Reproduce the results](mathematics/operations-research/ev-charging/#reproduce-the-results) · [Browse the source](mathematics/operations-research/ev-charging/v1/)

*Hexagon v1 · 16 December 2026 · Preprint · Independent human review pending*

### Statistics

**[Adaptive two-band inspection with one correction](mathematics/statistics/two-band-inspection/)**

In a batch of **20,000 documents**, how many checks do we need before deciding whether to release it? In a constructed example, using the first error to redirect the checks cuts the initial inspection cap from **730 to 617** at the same 5% risk limit. Work on held batches comes later.

[Read the preprint](https://hexagonmath.org/2612.03518v1) · [PDF](mathematics/statistics/two-band-inspection/two-band-inspection-v1.pdf) · [Reproduce the results](mathematics/statistics/two-band-inspection/#reproduce-the-results) · [Browse the source](mathematics/statistics/two-band-inspection/v1/)

*Hexagon v1 · 18 December 2026 · Preprint · Independent human review pending*

## Reading the archive

Each paper has its own directory within a field and topic. Versioned folders preserve the published files. The accompanying notes identify the scope of the results, the verification steps and the contributions of people and AI.

[GitHub profile](https://github.com/acastro98) · [LinkedIn](https://www.linkedin.com/in/adrian-castro-puertas/)
