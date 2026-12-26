# Minor Conjectures

A collection of small, self-contained mathematical problems resolved in Lean 4. Each entry pairs a precise statement and its original source with a readable proof and the checked Lean theorem.

[Browse by topic or source](problems/README.md) · [Verify the collection](CONTRIBUTING.md#verification) · [Add a result](CONTRIBUTING.md#adding-a-result)

## Catalog

<!-- catalog:start -->
| ID | Problem and result | Topics and keywords | Source |
| --- | --- | --- | --- |
| MC-0003 | [A329369 with one missing binary digit](problems/0003-missing-binary-digit/)<br>The proposed closed form holds over the full stated range and admits a division-free evaluation. | Integer sequences, Enumerative combinatorics, Stirling numbers, finite differences, A007814 | [MathOverflow · #434911](<https://mathoverflow.net/questions/434911/closed-form-for-a2m2n-2p-1>) |
| MC-0005 | [ABC spectral radius at √2](problems/0005-abc-spectral-radius/)<br>Paths lie below √2. Cycles and the four short claws attain it. All other connected graphs lie above it. | Graph theory, Spectral graph theory, atom-bond connectivity, Lin et al., subdivided claw | [arXiv · 2008.00689 · Conjecture 4.1](<https://arxiv.org/pdf/2008.00689#page=15>) |
| MC-0002 | [Distance-four greedy avoidance](problems/0002-distance-four/)<br>Sharp discrepancy bounds give density 2/3. Index 7 is the sole exception in four residue classes. | Integer sequences, Additive combinatorics, forbidden sums, density, modulo 8 | [OEIS · A399049](<https://oeis.org/A399049>) |
| MC-0001 | [Friedman’s nine-cell sum-product polyomino](problems/0001-friedman-nine/)<br>One filling attains both global minima, 546 and 65,520. Infinitely many fillings exist. | Diophantine equations, Recreational mathematics, row sums, column products, Sicherman | [Math Magic · October 2018](<https://erich-friedman.github.io/mathmagic/1018.html>) |
| MC-0004 | [Mizzi’s odd cycles in graphs with a common canonical double cover](problems/0004-mizzi-odd-cycles/)<br>Two nonisomorphic bases force cycles of lengths k and 2k for odd k. An asymmetric unstable graph contains both vertex-disjointly. | Graph theory, TF-cousins, graph stability, vertex-disjoint cycles | [arXiv · 2603.27559v4 §7](<https://arxiv.org/html/2603.27559v4#S7>) |
<!-- catalog:end -->

## Finding a result

Use **Ctrl+F** or **⌘F** on this page to find a title, keyword, catalog ID or source reference. The [index](problems/README.md) groups related entries and links directly to each proof.

For a local search, run `python scripts/catalog.py search "your terms"`. Terms can appear in any order. The search includes theorem names and result summaries.

## Scope

*Minor* describes the scope of the problems. Every entry must state exactly what was proved, distinguish it from any larger open question, and pass the same Lean checks. A formal proof alone does not establish priority.

Maintained by [badge1729](https://github.com/badge1729) · [MIT license](LICENSE)
