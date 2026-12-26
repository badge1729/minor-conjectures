# Distance-four greedy avoidance

**[Read PDF](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0002-distance-four/MC-0002.pdf)** · [LaTeX](MC-0002.tex) · [Statement and sources](README.md) · [Lean proof](Proof.lean)

## The two neighboring gaps

A finite prefix forbids only finitely many sums, so the least free extension always exists. Put $b_i=a_i+a_{i+4}$. Consecutive sums differ by at least two. For $n\ge7$ there is an $i\ge1$ such that

$$
a_n=n+i,\qquad i+5<n,\qquad b_i<a_n<b_{i+1}.
$$

At $n=7$ we have $6<8<9$ with $i=1$. If $a_n+1=b_{i+1}$, both summands are available. Skip that number, accept $a_n+2$ and increase $i$ by one. Otherwise accept $a_n+1$ and keep $i$. The spacing of the sums proves the induction.

## Sharp bounds

Write $r_n=3n-2a_n$. The first six values are $1,2,3,4,5,4$. Substitution into the strict inequalities gives

$$
r_n=n-2i,\quad
14\le2r_n+r_i+r_{i+4},\quad
2r_n+r_{i+1}+r_{i+5}\le16.
$$

Prove $2\le r_n\le5$ for $n\ge2$ by strong induction with two extra conditions.

* If $r_n=2$, then $n=2$ or $n\equiv4\pmod8$.
* If $r_n=5$, then $n\ne11$, and $n\equiv7\pmod8$ is possible only at $n=7$.

The initial values suffice through index six. All four auxiliary indices are smaller than $n$, and $r_j$ has the parity of $j$.

**Lower bound.** Since $r_i,r_{i+4}\le5$, we get $r_n\ge2$. Equality forces both earlier values to be $5$, so $i$ is odd. If $i\equiv3\pmod4$, one index is $7$ modulo $8$ and must equal $7$. Then $i=3$ or $7$, excluded by $r_3=3$ or $r_{11}\ne5$ respectively. Thus $i\equiv1\pmod4$ and $n=2i+2\equiv4\pmod8$.

**Upper bound.** The values $r_{i+1},r_{i+5}$ have equal parity and cannot both equal $2$ by the first condition. Their sum is at least $6$, so $r_n\le5$. Equality requires their sum to be $6$. At $n=11$ this would give $i=3$, impossible since $r_4=4$ and $r_8\ne2$. For $n\equiv7\pmod8$ we have $i\equiv1\pmod4$. Both indices are $2$ modulo $4$, and one must carry the value $2$. Only index $2$ can do so, forcing $i=1$ and $n=7$.

## Consequences

If $a_n\le x<a_{n+1}$ then $N(x)=n$. The upper bound gives $3n\le2x+5$, also true at $n=1$. The lower bound at $n+1$ gives $2x\le2a_{n+1}-2\le3n-1$. Lean proves the counting inequality. Dividing by $3x$ and taking the limit gives density $2/3$.

The offset is $\lfloor(r_n-1)/2\rfloor$. The induction conditions force $r_n=4$ in the stated even classes above index two, and $r_n=3$ in class seven beyond index seven. At index seven we have $r_7=5$.
