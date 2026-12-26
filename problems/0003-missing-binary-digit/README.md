# A329369 with one missing binary digit

**[Read the paper (PDF)](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0003-missing-binary-digit/MC-0003.pdf)** · [Download PDF](https://raw.githubusercontent.com/badge1729/minor-conjectures/main/problems/0003-missing-binary-digit/MC-0003.pdf) · [LaTeX](MC-0003.tex) · [Text proof](PROOF.md) · [Lean](Proof.lean)

[MC-0003](../../README.md#catalog) · [MathOverflow #434911](https://mathoverflow.net/questions/434911/closed-form-for-a2m2n-2p-1)

In 2022, MathOverflow user231922 asked for a proof and a simplification of a formula for [OEIS A329369](https://oeis.org/A329369) at $2^m(2^n-2^p-1)$. The binary expansion consists of ones with one internal zero, followed by $m$ trailing zeros.

## Sequence

Let $q(t)$ count the trailing binary zeros of $t>0$ ([A007814](https://oeis.org/A007814)). Set $a(0)=1$ and $a(2t+1)=a(t)$ for $t\ge0$. For $t>0$ put

$$
a(2t)=a(t)+a(t-2^{q(t)})+a(2t-2^{q(t)}).
$$

## Result

For integers $n>2$, $m\ge0$ and $0<p<n-1$, put $r=n-p$. Write $S(r,i)$ for a Stirling number of the second kind. Initialize $f_0(i)=iS(r,i)$ and perform $p$ updates

$$
f_{t+1}(i)=f_t(i-1)+i f_t(i),\qquad i\ge1,\quad f_t(0)=0.
$$

Then the shorter formula is

$$
a(2^m(2^n-2^p-1))=\sum_{i=1}^n(-1)^{n-i}i!\,i^m f_p(i).
$$

The [proof](PROOF.md) expands this formula into the exact sum proposed in the question. The original post credits Ehrenborg and Steingrímsson for the related all-ones case. The formalization derives both the row update and the missing-digit formula from the sequence recurrence.

## Verification

From the repository root, run `lean problems/0003-missing-binary-digit/Proof.lean`. The main theorem is `MissingDigit.mo434911`.
