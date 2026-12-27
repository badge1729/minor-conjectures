# Persistent liminal burning on the hypercube with up to n choices

**[Read the paper (PDF)](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0007-hypercube-liminal-burning/MC-0007.pdf)** · [Download PDF](https://raw.githubusercontent.com/badge1729/minor-conjectures/main/problems/0007-hypercube-liminal-burning/MC-0007.pdf) · [LaTeX](MC-0007.tex) · [Text proof](PROOF.md) · [Lean](Proof.lean)

[MC-0007](../../README.md#catalog) · [Bonato et al., Section 6](https://arxiv.org/pdf/2505.10727#page=26) · [Standalone repository](https://github.com/badge1729/hypercube-liminal-burning)

For every dimension $n\ge160$ and every capacity $2\le k\le n$, optimal play on the hypercube $Q_n$ takes **exactly $n-1$ rounds**.

## What persistence means

Fire spreads one edge at the start of each round. The Saboteur reveals $k$ previously unseen unburned vertices, or all remaining fresh vertices if fewer are available. The Arsonist ignites any revealed vertex that is still unburned. **An unused choice remains eligible in later rounds until it burns.**

For example, in dimension 160 the answer is 159 rounds whether the Saboteur offers two choices or 160. The same proof covers every intermediate capacity.

## Why the bounds meet

* **Survival through round $n-2$.** The Saboteur constructs $n$ distinct choices at every middle rank. No earlier choice is a subset of a later one. This keeps the next offers outside every spreading fire, whichever choices the Arsonist made.
* **Completion by round $n-1$.** Adding one auxiliary coordinate turns the possible final survivors into missing coordinates. Keeping the game alive would require two distinct penultimate replies, but the sources from rounds two through four allow at most one.

## Relation to prior work

Bonato, Marbach, Marcoux and Mishura asked about fixed capacities in [Section 6 of *Between burning and cooling*](https://arxiv.org/pdf/2505.10727#page=26). The [Omega Institute formalization](https://the-omega-institute.github.io/trureturing-mdbook/Problems/fixed-capacity-liminal-burning-large-hypercubes.html) gives $n-1$ for $k\ge2$ and $n\ge4k+5$ under persistent eligibility.

For $n\ge160$ the additional range here is $(n-5)/4 < k \le n$, including $k=n$. The earlier bound also covers some smaller dimensions. This proof leaves the optimal dimension threshold and capacities above $n$ open. We make no claim of priority.

## Verification

Run `lean problems/0007-hypercube-liminal-burning/Proof.lean` from the repository root. The proof imports only `Init` on Lean 4.34.1. The theorem `LiminalBurning.linear_capacity` combines `delayThrough` and `noDelay` for the two strategy bounds.

This edition adapts the [original AI-assisted paper](https://github.com/badge1729/hypercube-liminal-burning/blob/main/paper/main.pdf) by badge1729. The Lean proof is unchanged.
