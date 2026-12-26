# ABC spectral radius at √2

**[Read the paper (PDF)](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0005-abc-spectral-radius/MC-0005.pdf)** · [Download PDF](https://raw.githubusercontent.com/badge1729/minor-conjectures/main/problems/0005-abc-spectral-radius/MC-0005.pdf) · [LaTeX](MC-0005.tex) · [Text proof](PROOF.md) · [Lean](Proof.lean)

[MC-0005](../../README.md#catalog) · [Lin et al., Conjecture 4.1](https://arxiv.org/pdf/2008.00689#page=15) · [Verification](#verification)

## Classification

Let $G$ be a finite simple connected graph on $n\ge4$ vertices. The atom-bond connectivity (ABC) matrix has entry $\sqrt{(d_u+d_v-2)/(d_ud_v)}$ on each edge $uv$ and zero elsewhere. Write $\rho_{\mathrm{ABC}}(G)$ for its spectral radius.

| Value | Exactly these graphs |
| --- | --- |
| $\rho_{\mathrm{ABC}}(G)<\sqrt{2}$ | The path $P_n$ |
| $\rho_{\mathrm{ABC}}(G)=\sqrt{2}$ | The cycle $C_n$ or one of the four trees below |
| $\rho_{\mathrm{ABC}}(G)>\sqrt{2}$ | Every other connected graph |

Start with a claw $K_{1,3}$. Choose any subset of its three edges and subdivide each chosen edge once. Up to isomorphism, the number of subdivided edges determines the tree.

| Order | Arm lengths | Subdivided edges |
| ---: | :---: | ---: |
| 4 | $(1,1,1)$ | 0 |
| 5 | $(1,1,2)$ | 1 |
| 6 | $(1,2,2)$ | 2 |
| 7 | $(2,2,2)$ | 3 |

**In particular, from eight vertices onward, only paths and cycles meet the cutoff.** The [proof](PROOF.md) explains why extending a single arm from length one to two preserves the radius, while extending it again crosses the threshold.

## Background

Lin, Yan, Fu and Liu proposed paths, cycles and the unsubdivided claw in [Conjecture 4.1 of *Ordering Trees by Their ABC Spectral Radii*](https://arxiv.org/pdf/2008.00689#page=15). A [counterexample recorded on ProbXiv](https://probxiv.com/problems/ordering-trees-by-their-abc-spectral-radii) gives the tree with arm lengths $(1,1,2)$. The classification above includes that example and determines all remaining possibilities. No priority claim is made here.

## What Lean checks

The formalization uses the supremum of the absolute Rayleigh quotient. The spectral theorem identifies this with the maximum absolute eigenvalue for a real symmetric matrix. Connected paths and cycles are characterized by degrees, as explained in the [proof](PROOF.md#formalization). The proof uses adjacency lists with distinct natural-number labels.

| File | Theorem | Role |
| --- | --- | --- |
| [ABC.lean](ABC.lean) | `ABC.integer_classification` | Integer certificate for the local degree condition, with no Mathlib imports |
| [Rayleigh.lean](Rayleigh.lean) | `ABC.abc_spectral_radius_classification` | Threshold equivalence for finite simple graphs, including disconnected graphs |
| [Proof.lean](Proof.lean) | `ABC.classification` | Strict, equality and above-threshold cases for connected graphs |

## Verification

Run these commands in this directory with [elan](https://github.com/leanprover/elan) and Git installed. The toolchain and dependency manifest pin Lean and Mathlib to v4.34.1. The first command retrieves compiled dependencies for the imports in `Rayleigh.lean`. The second builds all three modules and prints their axiom reports.

```sh
lake exe cache get Mathlib.Analysis.Real.Sqrt Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring Mathlib.Tactic.GCongr Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.Order.BigOperators.Group.Finset
lake build Proof
```

The expected dependencies are `propext`, `Classical.choice` and `Quot.sound`. For just the integer certificate, run `lean ABC.lean` without installing Mathlib.

### Independent numerical check

[Check.mjs](Check.mjs) uses Jacobi rotations to approximate the matrix eigenvalues and compares them to both the degree test and the integer witness. It also checks strictness on paths, equality on cycles and short claws, and the labeled counts of the four trees. This is a diagnostic, independent of the proof.

```sh
node Check.mjs          # All 33,867 labeled simple graphs of orders 1–6
node Check.mjs --seven  # All 2,131,019 of orders 1–7
```
