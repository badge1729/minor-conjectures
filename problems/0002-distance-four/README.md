# Distance-four greedy avoidance

**[Read the paper (PDF)](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0002-distance-four/MC-0002.pdf)** · [Download PDF](https://raw.githubusercontent.com/badge1729/minor-conjectures/main/problems/0002-distance-four/MC-0002.pdf) · [LaTeX](MC-0002.tex) · [Text proof](PROOF.md) · [Lean](Proof.lean)

[MC-0002](../../README.md#catalog) · [OEIS A399049](https://oeis.org/A399049)

Start at $a_1=1$. At step $n$ choose the least integer above $a_{n-1}$ that is not a sum $a_j+a_{j+4}$ with $1\le j$ and $j+4<n$. The first terms are $1,2,3,4,5,7,8$. The first skip is $6=1+5$.

## Result

For $n\ge2$ we have the sharp bounds $2\le3n-2a_n\le5$. For every integer $x\ge1$, the count $N(x)$ of accepted terms up to $x$ satisfies $2x\le3N(x)\le2x+5$. Hence the sequence has **density 2/3**.

The offset $\lfloor(3n-1)/2\rfloor-a_n$ takes the values $0,1,2$ at indices $1,3,5$ respectively. For $n>2$ congruent to $0,2,6,7$ modulo $8$, the offset is $1$ except at $n=7$, where it equals $2$.

See [Hoang Xuan Thanh’s discussion, section 5](https://diendantoanhoc.org/topic/197710-d%C3%A3y-s%E1%BB%91-greedy-tr%C3%A1nh-bi%E1%BB%83u-th%E1%BB%A9c-tuy%E1%BA%BFn-t%C3%ADnh-c%C3%A1c-s%E1%BB%91-h%E1%BA%A1ng/) and OEIS A399049. We prove the bounds directly from the greedy rule. We make no priority claim and do not verify the [full automaton](https://oeis.org/A399049/a399049.py.txt).

## Verification

From the repository root, run `lean problems/0002-distance-four/Proof.lean`. The main theorem is `greedyFour`.
