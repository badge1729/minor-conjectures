# Weakly sum-free sets in finite abelian groups of type III

**[Read the paper (PDF)](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0010-francis-type-iii/MC-0010.pdf)** · [Download PDF](https://raw.githubusercontent.com/badge1729/minor-conjectures/main/problems/0010-francis-type-iii/MC-0010.pdf) · [LaTeX](MC-0010.tex) · [Text proof](PROOF.md) · [Lean](Proof.lean)

[MC-0010](../../README.md#catalog) · [Francis’s question](https://peterefrancis.com/pdf/Maximal%20Sizes%20of%20Weak%20%282%2C%201%29-Sum-Free%20Sets%20in%20Finite%20Abelian%20Groups.pdf#page=11) · [All three types](ALL-GROUPS.md) · [Verification](#verification)

A weakly sum-free set forbids sums of distinct members from lying in the set. An ordinary sum-free set also forbids doubles.

## Result

Let $G$ be a finite abelian group of order $n$ and exponent $m$. Suppose every prime divisor of $n$ is $1$ modulo $3$ (type III). Then

$$
\widehat\mu(G)=\mu(G)+1=\frac{n}{m}\left\lfloor\frac{m}{3}\right\rfloor+1.
$$

[Francis, Theorem 14](https://peterefrancis.com/pdf/Maximal%20Sizes%20of%20Weak%20%282%2C%201%29-Sum-Free%20Sets%20in%20Finite%20Abelian%20Groups.pdf#page=10) established the lower bound. The upper bound follows by counting three disjoint translates in each coset and using the [ordinary maximum of Green and Ruzsa](https://arxiv.org/abs/math/0307142).

If $A$ attains the weak maximum and $x,2x\in A$, then $x$ has order $m$. Deleting $2x$ leaves exactly $\lfloor m/3\rfloor$ members in every coset of $\langle x\rangle$.

| Group | Order | Exponent | Ordinary maximum | Weak maximum |
| --- | ---: | ---: | ---: | ---: |
| $C_7^3$ | 343 | 7 | 98 | 99 |
| $C_7\times C_{49}$ | 343 | 49 | 112 | 113 |

[MC-0009](../0009-bajnok-weak-sum-free/) covers type II. The [comparison](ALL-GROUPS.md) combines both results with type I and gives the precise failure criterion for Bajnok’s rank-two prediction.

## Verification

[Proof.lean](Proof.lean) proves the gap with attainment in `FrancisTypeIII`, the numerical maxima in `WeakSum.francis_typeIII` and the equality case in `WeakSum.extremal_cosets`. It proves the ordinary bound internally. The file also includes the type II argument so that `WeakSum.classification` can treat all finite abelian groups in one project.

With Lean and Mathlib v4.34.1, run in this directory

```sh
lake exe cache get Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic Mathlib.GroupTheory.Exponent Mathlib.GroupTheory.Coset.Card Mathlib.Tactic.Abel Mathlib.Tactic.FinCases Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring Mathlib.Data.Nat.Find Mathlib.GroupTheory.SpecificGroups.Cyclic Mathlib.GroupTheory.Perm.Cycle.Type Mathlib.Algebra.Group.Pointwise.Finset.Basic Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Analysis.Complex.Exponential Mathlib.RingTheory.RootsOfUnity.Complex Mathlib.Tactic.FieldSimp Mathlib.Algebra.Order.BigOperators.Ring.Finset
lake build Proof
lake env lean Audit.lean
python Examples.py
```

After fetching dependencies, `python verify.py` checks the pinned revisions, recompiles the proof in a fresh directory and checks all 14 axiom reports from [Audit.lean](Audit.lean). The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The [finite examples](Examples.py) are independent of the proof.
