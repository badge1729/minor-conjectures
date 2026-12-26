# Mizzi’s odd cycles in graphs with a common canonical double cover

[MC-0004](../../README.md#catalog) · [arXiv 2603.27559v4 §7](https://arxiv.org/html/2603.27559v4#S7) · [Written proof](PROOF.md) · [Lean proof](Proof.lean)

[Three-page paper (PDF)](Odd-cycles.pdf) · [LaTeX source](Odd-cycles.tex) · [Standalone repository](https://github.com/badge1729/mizzi-odd-cycles/tree/60a1f6f9f1c4acc0cc857ab7c071662973d880fb)

The canonical double cover of a graph has two layers of vertices. Each edge joins opposite layers and projects to an edge of the base graph. Different base graphs can have the same cover. Russell Mizzi asked which cycles this forces in the bases.

## Two results

Let the graphs be finite, simple, connected and non-bipartite. Write $C_k$ for a simple cycle of length $k$.

1. **Common cover.** If two nonisomorphic graphs have isomorphic canonical double covers, then for some odd $k\ge3$, one contains two vertex-disjoint copies of $C_k$ and the other contains $C_{2k}$.
2. **Asymmetric unstable graph.** Suppose the only automorphism of the base graph is the identity, but the cover admits an automorphism other than the identity and the exchange of its layers. Then the base graph contains vertex-disjoint copies of $C_k$ and $C_{2k}$ for some odd $k\ge3$.

The second conclusion strengthens the conjecture by giving disjoint cycles. Neither proof requires distinct vertices to have distinct open neighborhoods.

## Source versions

The paper and TeX file are preserved from the standalone repository. Their verification instructions refer to the original `Mizzi.lean` on Lean 4.14.0. Here `Proof.lean` uses the collection’s Lean 4.34.1 toolchain, with updated standard-library names and simplification steps.

## Verification

From the repository root, run `lean problems/0004-mizzi-odd-cycles/Proof.lean`. The two main theorems are `Mizzi.common_double_cover` and `Mizzi.unstable_asymmetric_disjoint`.
