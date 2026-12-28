# Weakly sum-free sets in finite abelian groups of type II

**[Read the paper (PDF)](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0009-bajnok-weak-sum-free/MC-0009.pdf?v=26776fdc9b74)** · [Download PDF](https://raw.githubusercontent.com/badge1729/minor-conjectures/main/problems/0009-bajnok-weak-sum-free/MC-0009.pdf?v=26776fdc9b74) · [LaTeX](MC-0009.tex) · [Text proof](PROOF.md) · [Lean](Proof.lean)

[MC-0009](../../README.md#catalog) · [Francis’s type II question](https://peterefrancis.com/pdf/Maximal%20Sizes%20of%20Weak%20%282%2C%201%29-Sum-Free%20Sets%20in%20Finite%20Abelian%20Groups.pdf#page=8) · [Rank-two counterexamples](#rank-two-counterexamples) · [Verification](#verification)

A set is *weakly sum-free* if the sum of any two distinct members lies outside it. Ordinary sum-freeness also forbids doubles. When can allowing doubles increase the maximum size?

## Classification

Let $G$ be a finite abelian group of **type II**. Its order is $3m$ and no prime divisor of its order is $2$ modulo $3$. Write $C_n$ for the cyclic group of order $n$.

The ordinary maximum is $m$. The weak maximum is **$m+1$** exactly when $G$ is cyclic or $G\cong C_3\times C_{3w}$ for some $w\ge1$. In every other type II group the two maxima coincide. Equivalently, the extra point is possible exactly when $|G|\le 3\exp(G)$.

| Group | Ordinary maximum | Weak maximum |
| --- | ---: | ---: |
| $C_{27}$ | 9 | 10 |
| $C_3\times C_9$ | 9 | 10 |
| $C_3^3$ | 9 | 9 |
| $C_9^2$ | 27 | 27 |
| $C_7\times C_{21}$ | 49 | 49 |

[Francis (2020)](https://peterefrancis.com/pdf/Maximal%20Sizes%20of%20Weak%20%282%2C%201%29-Sum-Free%20Sets%20in%20Finite%20Abelian%20Groups.pdf#page=7) proved the upper bound and the product construction, and asked for the full type II criterion on [page 8](https://peterefrancis.com/pdf/Maximal%20Sizes%20of%20Weak%20%282%2C%201%29-Sum-Free%20Sets%20in%20Finite%20Abelian%20Groups.pdf#page=8) and [page 11](https://peterefrancis.com/pdf/Maximal%20Sizes%20of%20Weak%20%282%2C%201%29-Sum-Free%20Sets%20in%20Finite%20Abelian%20Groups.pdf#page=11). [Terkel’s Theorem 1.8](https://jacobterkel.github.io/Threesumfree.pdf#page=2) covers elementary abelian 3-groups of rank at least three. The paper gives a short proof using the two obstructions $C_3^3$ and $C_9^2$. The separate type III question is outside its scope.

## Rank-two counterexamples

For $C_r\times C_s$ of type II, the gap is one exactly when $\gcd(r,s)\le3$. [Bajnok’s Conjecture 12 in Francis (2019)](https://peterefrancis.com/pdf/The%20Maximum%20Size%20of%20Weak%20%28k%2C%20l%29-Sum-Free%20Sets.pdf#page=7) predicted a gap of one throughout type II. In particular $C_7\times C_{21}$ has weak maximum **49** instead of 50.

The original MC-0009 proof treats $C_n\times C_{3n}$ for $n>1$ with every prime factor of $n$ congruent to 1 modulo 3. It gives an independent proof of infinitely many counterexamples and a direct count for $n=7$, using only Lean’s core library.

**[Original paper (PDF)](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0009-bajnok-weak-sum-free/original/MC-0009.pdf)** · [Download](https://raw.githubusercontent.com/badge1729/minor-conjectures/main/problems/0009-bajnok-weak-sum-free/original/MC-0009.pdf) · [LaTeX](original/MC-0009.tex) · [Text proof](original/PROOF.md) · [Standalone Lean proof](original/Proof.lean)

## Verification

[Proof.lean](Proof.lean) proves both attained maxima in `WeakSum.typeII_classification` and the gcd criterion in `WeakSum.typeII_rank_two`. The main formal proof bounds the index of the exponent using a cyclic character. [Obstructions.lean](WeakSum/Obstructions.lean) separately proves the subgroup count and both small obstructions. [Audit.lean](Audit.lean) lists the 17 axiom checks.

With Lean and Mathlib v4.34.1, run the following in this directory.

```sh
lake exe cache get Mathlib.Algebra.Group.Pointwise.Finset.Basic Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic Mathlib.GroupTheory.SpecificGroups.Cyclic Mathlib.GroupTheory.Perm.Cycle.Type Mathlib.GroupTheory.Exponent Mathlib.GroupTheory.Coset.Card Mathlib.Data.Nat.Find Mathlib.Tactic.Abel Mathlib.Tactic.FinCases Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring
lake build Proof
lake env lean Audit.lean
lean original/Proof.lean
```

After fetching the pinned dependencies, `python verify.py --jobs 2` rebuilds every local classification module in a fresh directory, checks the dependency revisions and audits the theorems. The only axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`. Run `python check.py` for independent finite tests of the constructions and obstructions. Neither Lean proof relies on the Python tests.
