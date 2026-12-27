# Minor Conjectures

A collection of small mathematical problems with self-contained papers and Lean 4 proofs. Select a **PDF** to open it via jsDelivr, or **Download** for the GitHub copy. **Text proof** opens the argument without a PDF viewer.

[Browse by topic or source](problems/README.md) · [Verify the collection](CONTRIBUTING.md#verification) · [Add a result](CONTRIBUTING.md#adding-a-result)

## Catalog

<!-- catalog:start -->
| Paper | Problem and result | Topics and keywords | Source |
| --- | --- | --- | --- |
| **[MC-0001.pdf](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0001-friedman-nine/MC-0001.pdf)**<br>[Download](https://raw.githubusercontent.com/badge1729/minor-conjectures/main/problems/0001-friedman-nine/MC-0001.pdf) | [Friedman’s nine-cell sum-product polyomino](problems/0001-friedman-nine/)<br>One filling attains both global minima, 546 and 65,520. Infinitely many fillings exist.<br>[Text proof](problems/0001-friedman-nine/PROOF.md) · [LaTeX](problems/0001-friedman-nine/MC-0001.tex) · [Lean](problems/0001-friedman-nine/Proof.lean) | Diophantine equations, Recreational mathematics, row sums, column products, Sicherman | [Math Magic · October 2018](<https://erich-friedman.github.io/mathmagic/1018.html>) |
| **[MC-0002.pdf](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0002-distance-four/MC-0002.pdf)**<br>[Download](https://raw.githubusercontent.com/badge1729/minor-conjectures/main/problems/0002-distance-four/MC-0002.pdf) | [Distance-four greedy avoidance](problems/0002-distance-four/)<br>Sharp discrepancy bounds give density 2/3. Index 7 is the sole exception in four residue classes.<br>[Text proof](problems/0002-distance-four/PROOF.md) · [LaTeX](problems/0002-distance-four/MC-0002.tex) · [Lean](problems/0002-distance-four/Proof.lean) | Integer sequences, Additive combinatorics, forbidden sums, density, modulo 8 | [OEIS · A399049](<https://oeis.org/A399049>) |
| **[MC-0003.pdf](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0003-missing-binary-digit/MC-0003.pdf)**<br>[Download](https://raw.githubusercontent.com/badge1729/minor-conjectures/main/problems/0003-missing-binary-digit/MC-0003.pdf) | [A329369 with one missing binary digit](problems/0003-missing-binary-digit/)<br>The proposed closed form holds over the full stated range and admits a division-free evaluation.<br>[Text proof](problems/0003-missing-binary-digit/PROOF.md) · [LaTeX](problems/0003-missing-binary-digit/MC-0003.tex) · [Lean](problems/0003-missing-binary-digit/Proof.lean) | Integer sequences, Enumerative combinatorics, Stirling numbers, finite differences, A007814 | [MathOverflow · #434911](<https://mathoverflow.net/questions/434911/closed-form-for-a2m2n-2p-1>) |
| **[MC-0004.pdf](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0004-mizzi-odd-cycles/MC-0004.pdf)**<br>[Download](https://raw.githubusercontent.com/badge1729/minor-conjectures/main/problems/0004-mizzi-odd-cycles/MC-0004.pdf) | [Mizzi’s odd cycles in graphs with a common canonical double cover](problems/0004-mizzi-odd-cycles/)<br>Two nonisomorphic bases force cycles of lengths k and 2k for odd k. An asymmetric unstable graph contains both vertex-disjointly.<br>[Text proof](problems/0004-mizzi-odd-cycles/PROOF.md) · [LaTeX](problems/0004-mizzi-odd-cycles/MC-0004.tex) · [Lean](problems/0004-mizzi-odd-cycles/Proof.lean) | Graph theory, TF-cousins, graph stability, vertex-disjoint cycles | [arXiv · 2603.27559v4 §7](<https://arxiv.org/html/2603.27559v4#S7>) |
| **[MC-0005.pdf](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0005-abc-spectral-radius/MC-0005.pdf)**<br>[Download](https://raw.githubusercontent.com/badge1729/minor-conjectures/main/problems/0005-abc-spectral-radius/MC-0005.pdf) | [ABC spectral radius at √2](problems/0005-abc-spectral-radius/)<br>Among connected simple graphs on at least four vertices, paths lie below √2, cycles and four short claws attain it, and all others lie above it.<br>[Text proof](problems/0005-abc-spectral-radius/PROOF.md) · [LaTeX](problems/0005-abc-spectral-radius/MC-0005.tex) · [Lean](problems/0005-abc-spectral-radius/Proof.lean) | Graph theory, Spectral graph theory, atom-bond connectivity, Lin et al., subdivided claw | [arXiv · 2008.00689 · Conjecture 4.1](<https://arxiv.org/pdf/2008.00689#page=15>) |
| **[MC-0006.pdf](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0006-rogers-ramanujan-signs/MC-0006.pdf)**<br>[Download](https://raw.githubusercontent.com/badge1729/minor-conjectures/main/problems/0006-rogers-ramanujan-signs/MC-0006.pdf) | [Sign patterns in two Rogers–Ramanujan quotients](problems/0006-rogers-ramanujan-signs/)<br>Both sequences alternate in sign. The only zeros occur at indices 1 and 2 of A403837.<br>[Text proof](problems/0006-rogers-ramanujan-signs/PROOF.md) · [LaTeX](problems/0006-rogers-ramanujan-signs/MC-0006.tex) · [Lean](problems/0006-rogers-ramanujan-signs/Proof.lean) | Integer sequences, Enumerative combinatorics, Rogers-Ramanujan, partitions, generating functions, Karan Sharma | [OEIS · A403837](<https://oeis.org/A403837>) · [A403838](<https://oeis.org/A403838>) |
<!-- catalog:end -->

## Finding a result

Use **Ctrl+F** or **⌘F** on this page to find a title, keyword, catalog ID or source reference. The [index](problems/README.md) groups related entries and links directly to each proof.

For a local search, run `python scripts/catalog.py search "your terms"`. Terms can appear in any order. The search includes theorem names and result summaries.

## Scope

*Minor* describes the scope of the problems. Every entry must state exactly what was proved, distinguish it from any larger open question, and pass the same Lean checks. A formal proof alone does not establish priority.

Maintained by [badge1729](https://github.com/badge1729) · [MIT license](LICENSE)
