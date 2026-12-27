# Why the coefficients alternate

**[Read PDF](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0006-rogers-ramanujan-signs/MC-0006.pdf)** · [LaTeX](MC-0006.tex) · [Statement and sources](README.md) · [Lean proof](Proof.lean)

For $r=1,2$, write $S_r$ for the positive integers congruent to $\pm r$ modulo 5. Set

$$
F_r(x)=\prod_{k\ge1}\frac{1}{1+x^k}\prod_{k\in S_r}\frac{1}{1-x^k}.
$$

The coefficients of $F_1$ and $F_2$ are respectively $a_n$ from [A403837](https://oeis.org/A403837) and $b_n$ from [A403838](https://oeis.org/A403838). Substitution of $-x$ for $x$ multiplies the coefficient of degree $n$ by $(-1)^n$.

## Cancellation

Work with formal power series. For a fixed degree $n$, all factors with exponent greater than $n$ can be ignored. Since $(1-x^k)(1+x^k)=1-x^{2k}$,

$$
\prod_{k\ge1}\frac{1}{1+x^k}
=\frac{\prod_{k\ge1}(1-x^k)}{\prod_{k\ge1}(1-x^{2k})}
=\prod_{j\ge1}(1-x^{2j-1}).
$$

The odd factors indexed by $S_r$ cancel in $F_r$. Replacing $x$ by $-x$ now gives

$$
F_r(-x)=
\prod_{\substack{k\ge1,\ k\text{ odd}\\ k\notin S_r}}(1+x^k)
\prod_{\substack{k\in S_r\\ k\text{ even}}}\frac{1}{1-x^k}.
$$

The first product lets us take each allowed odd part at most once. Expanding the second in geometric series lets us repeat each allowed even part. The residue classes modulo 10 are

| Series | Distinct odd parts | Repeatable even parts |
| --- | --- | --- |
| $F_1(-x)$ | 3, 5, 7 | 4, 6 |
| $F_2(-x)$ | 1, 5, 9 | 2, 8 |

Each coefficient counts partitions of its degree under these rules, hence is nonnegative. The empty partition contributes 1 to both constant terms.

## Strict positivity

**A403837.** No allowed part is smaller than 3. For $n\ge3$, write $n=6q+t$ with $3\le t\le8$ by dividing $n-3$ by 6. The six choices for $t$ have partitions $3$, $4$, $5$, $6$, $3+4$ and $4+4$, respectively. Add $q$ copies of 6. Thus $(-1)^na_n$ vanishes precisely at 1 and 2.

**A403838.** Write $n=2q+s$ with $s=0$ or $1$. Use $q$ copies of 2 and $s$ copies of 1. Thus $(-1)^nb_n>0$ for every $n\ge0$.

## Formalization

In the Lean namespace `RogersRamanujan`, `RROriginal r f` requires that multiplying the series for `f` by the original denominator gives 1 in every degree. The denominator has constant term 1, so each degree determines its coefficient uniquely from previous ones. The proof constructs the reduced products, proves stabilization and cancellation, and transfers the sign laws `sharmaG` and `sharmaH` to the original formulation. The catalog checks both together as `quotientSigns`.
