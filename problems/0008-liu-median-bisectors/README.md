# Liu’s inequality for a median and two angle bisectors

**[Read the paper (PDF)](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0008-liu-median-bisectors/MC-0008.pdf)** · [Download PDF](https://raw.githubusercontent.com/badge1729/minor-conjectures/main/problems/0008-liu-median-bisectors/MC-0008.pdf) · [LaTeX](MC-0008.tex) · [Text proof](PROOF.md) · [Lean](Proof.lean)

[MC-0008](../../README.md#catalog) · [Jian Liu, Conjecture 1 and Remark 2](https://files.ele-math.com/articles/jmi-15-92.pdf#page=13) · [Verification](#verification)

For a nondegenerate triangle $ABC$ with opposite sides $a,b,c$, let $m_a$ be the length of the median from $A$ and $w_b,w_c$ the lengths of the internal angle bisectors from $B,C$. Then

$$
m_a+w_b+w_c\le\frac32\sqrt{bc+ca+ab}.
$$

**Equality holds if and only if the triangle is equilateral.** In particular, the constant $3/2$ is sharp.

Jian Liu posed this as equation (71) in [*Proof of a double inequality in triangles*](https://doi.org/10.7153/jmi-2021-15-92), J. Math. Inequal. 15 (2021), 1361–1374, p. 1373. We use weighted Cauchy–Schwarz and give an explicit polynomial identity whose nonnegative terms also determine equality.

## Four consequences

[The written proof](PROOF.md#four-consequences) derives all four inequalities in Liu’s Remark 2. The equation numbers below refer to his paper.

| Equation | Quantity involved | Lean coverage |
| --- | --- | --- |
| (72) | Circumradii of the three triangles formed by an interior point | `liu_72` deduces the bound from (6), also proved in the text. |
| (73) | Semiperimeter | `liu_73` uses the side lengths alone. |
| (74) | Circumradius and inradius | `liu_74` uses the side lengths and Heron’s formula, with a direct algebraic proof of the radius bound. |
| (75) | Exradii and the remaining bisector | `liu_75` uses the upper bound in Liu’s theorem (10). |

## Verification

[Proof.lean](Proof.lean) proves `liu_conjecture_real` for positive real sides satisfying the three strict triangle inequalities. It includes both directions of the equality characterization. [Liu.lean](Liu.lean) checks the algebraic argument over ordered fields using only Lean’s core library. The text derives the length formulas from Euclidean geometry. Lean takes the side-length formulas as definitions.

Run these commands in this directory with Lean and Mathlib v4.34.1.

```sh
lake exe cache get Mathlib.Analysis.Real.Sqrt Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Tactic.FieldSimp
lake build Proof
```

For the ordered-field argument alone, run `lean Liu.lean`. The expected axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`.
