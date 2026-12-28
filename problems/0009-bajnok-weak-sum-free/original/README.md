# Counterexamples to Bajnok’s rank-two weak sum-free conjecture

**[Read the paper (PDF)](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0009-bajnok-weak-sum-free/original/MC-0009.pdf)** · [Download PDF](https://raw.githubusercontent.com/badge1729/minor-conjectures/main/problems/0009-bajnok-weak-sum-free/original/MC-0009.pdf) · [LaTeX](MC-0009.tex) · [Text proof](PROOF.md) · [Lean](Proof.lean)

[MC-0009 · Full classification](../README.md) · [Bajnok, Conjecture 12 in Francis (2019)](https://peterefrancis.com/pdf/The%20Maximum%20Size%20of%20Weak%20%28k%2C%20l%29-Sum-Free%20Sets.pdf#page=7) · [Verification](#verification)

A weakly sum-free set forbids $a+b$ from belonging to the set when $a$ and $b$ are distinct members. Ordinary sum-freeness also forbids $a+a$. Bajnok predicted that in a product of two finite cyclic groups, the weak maximum would exceed the ordinary maximum by one whenever the group order has no prime factor congruent to 2 modulo 3.

**For every integer $n>1$ whose prime factors are all 1 modulo 3, the two maxima coincide.** On $G_n=\mathbb Z_n\times\mathbb Z_{3n}$ they satisfy

$$
\widehat\mu(G_n)=\mu(G_n)=n^2.
$$

This includes every prime $p\equiv1\pmod3$ and every power $7^r$ for $r\ge1$. The group $\mathbb Z_7\times\mathbb Z_{21}$ singled out by [Francis on page 11](https://peterefrancis.com/pdf/The%20Maximum%20Size%20of%20Weak%20%28k%2C%20l%29-Sum-Free%20Sets.pdf#page=11) has weak maximum **49**, one below the predicted 50.

## Why the extra element is impossible

[Francis’s three translates](https://peterefrancis.com/pdf/Maximal%20Sizes%20of%20Weak%20%282%2C%201%29-Sum-Free%20Sets%20in%20Finite%20Abelian%20Groups.pdf#page=7) leave no room to spare above density one third. A weakly sum-free set containing $x$ and $2x$ would force a strict order on part of the index-three subgroup. Subtracting its least element shows that the subgroup must be cyclic. Here it is $\mathbb Z_n^2$.

The [written proof](PROOF.md) also treats every finite abelian group of order $3h$ where all prime factors of $h$ are 1 modulo 3. In this class the weak maximum exceeds the ordinary one by one exactly for cyclic groups. Groups of order divisible by 9 fall outside this criterion.

## Verification

[Proof.lean](Proof.lean) uses only Lean 4.34.1 and its core library. Run `lean Proof.lean` from this folder. The catalog audits `Bajnok.mc0009`.

| Lean theorem | What it proves |
| --- | --- |
| `Bajnok.Family.Large.strong` | For $n>1$ coprime to 6, every weakly sum-free subset of $G_n$ larger than $n^2$ is sum-free. |
| `Bajnok.family` | Both maxima are attained and equal for the stated family, contradicting the predicted gap. |
| `Bajnok.infinite_counterexamples` | Powers of 7 give counterexamples with unbounded first factor. |
| `Bajnok.Family.exact_maxima` | Both maxima for $n=7$ are exactly 49, by a separate counting argument. |

For general $n$, the paper evaluates the common maximum using [Kneser’s theorem](https://arxiv.org/abs/1303.3539). The Lean refutation proves equality independently of this numerical evaluation. The [classification paper](../README.md) extends this result to all type II groups and includes a separate Lean proof of the numerical maxima.
