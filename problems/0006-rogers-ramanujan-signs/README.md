# Sign patterns in two Rogers–Ramanujan quotients

**[Read the paper (PDF)](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0006-rogers-ramanujan-signs/MC-0006.pdf)** · [Download PDF](https://raw.githubusercontent.com/badge1729/minor-conjectures/main/problems/0006-rogers-ramanujan-signs/MC-0006.pdf) · [LaTeX](MC-0006.tex) · [Text proof](PROOF.md) · [Lean](Proof.lean)

[MC-0006](../../README.md#catalog) · [OEIS A403837](https://oeis.org/A403837) · [OEIS A403838](https://oeis.org/A403838)

Karan Sharma recorded two sign patterns through degree 10,000 on 19 December 2026. Do they persist at every degree? Both do. The product formulas in the OEIS entries explain why a single partition argument works for both sequences.

## Result

Let $G$ and $H$ be the Rogers–Ramanujan generating functions for partitions with parts congruent to $\pm1$ and $\pm2$ modulo five, respectively. Put $D(x)=\prod_{k\ge1}(1+x^k)$.

| Sequence | Generating function | Conclusion for every $n\ge0$ |
| --- | --- | --- |
| [A403837](https://oeis.org/A403837) | $G(x)/D(x)$ | $(-1)^n a_n\ge0$, with equality exactly at $n=1,2$. |
| [A403838](https://oeis.org/A403838) | $H(x)/D(x)$ | $(-1)^n b_n>0$. |

Replacing $x$ by $-x$ turns each quotient into a generating function for restricted partitions. In the first case the smallest allowed part is 3. In the second, copies of 2 and at most one 1 suffice for every size.

## Verification

Run `lean problems/0006-rogers-ramanujan-signs/Proof.lean` from the repository root. The file uses only Lean 4.34.1 and `Init`. The theorem `RogersRamanujan.quotientSigns` combines both sign laws with existence and uniqueness of the sequences.

For an independent calculation through degree 10,000, run `node problems/0006-rogers-ramanujan-signs/Check.mjs`. The [script](Check.mjs) divides by the original factors using exact integers.
