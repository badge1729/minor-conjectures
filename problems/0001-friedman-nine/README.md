# Friedman’s nine-cell sum-product polyomino

**[Read the paper (PDF)](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0001-friedman-nine/MC-0001.pdf)** · [Download PDF](https://raw.githubusercontent.com/badge1729/minor-conjectures/main/problems/0001-friedman-nine/MC-0001.pdf) · [LaTeX](MC-0001.tex) · [Text proof](PROOF.md) · [Lean](Proof.lean)

[MC-0001](../../README.md#catalog) · [Math Magic October 2018](https://erich-friedman.github.io/mathmagic/1018.html)

Erich Friedman asks which shapes can be filled with distinct positive integers so that every row has the same sum and every column has the same product. For the first nine-cell diagram under *Unknown Cases*, the least row sum is **546** and the least column product is **65,520**. This filling attains both.

| Column 1 | Column 2 | Column 3 | Column 4 |
| ---: | ---: | ---: | ---: |
| 520 | 26 | | |
| 126 | 420 | | |
| | 6 | 360 | 180 |
| | | 182 | 364 |

The two middle columns illustrate the constraint. The products $26\cdot420\cdot6$ and $360\cdot182$ agree even though the columns have different lengths.

The proof also constructs infinitely many fillings with unbounded row sums. It leaves the eight-cell diagram and the other nine-cell shape unresolved.

## Earlier example

Friedman credits George Sicherman for an equivalent shape elsewhere on the page. The displayed product of 52,920 is below the proved minimum. The example above gives a corrected filling. We make no priority claim for the construction or bounds.

## Verification

From the repository root, run `lean problems/0001-friedman-nine/Proof.lean`. The main theorem is `friedmanNine`.
