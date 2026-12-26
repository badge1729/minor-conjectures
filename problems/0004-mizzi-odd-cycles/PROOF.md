# Mizzi’s odd cycles in graphs with a common canonical double cover

**[Read PDF](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0004-mizzi-odd-cycles/MC-0004.pdf)** · [LaTeX](MC-0004.tex) · [Statement and sources](README.md) · [Lean proof](Proof.lean)

## From the cover to two bijections

The canonical double cover is connected. Between any two base vertices a walk can have either parity, since a detour around an odd cycle changes its parity. Thus the two layers are the unique bipartition up to exchange. Composing a cover isomorphism with a layer exchange if necessary gives bijections $a,b$ satisfying

$$
G(x,y)\iff H(ax,by),
$$

where graph symbols denote adjacency. An unexpected cover automorphism similarly gives a pair with $a\ne b$.

## Lifting an odd cycle of orbits

Suppose $p$ is a permutation with $G(px,y)\iff G(x,py)$. Label each orbit cyclically so that $p$ adds one. For orbits of sizes $d,e$, shifting the two labels by $t,-t$ preserves adjacency. By the Chinese remainder theorem, two pairs differ by such a shift precisely when their sums agree modulo $\gcd(d,e)$. In particular, a fixed vertex is adjacent to either all or none of any orbit.

Make a graph $Q$ on orbits of size greater than one. Join distinct orbits whenever there is an edge between them. Suppose $Q$ has a simple odd cycle of length $k$. Begin at a smallest orbit of the cycle, of size $m$. For each successive edge choose an allowed integer sum $s_i$, including the closing edge.

Start a path for every $0\le x<m$. Set $t_0=x$ and $t_{i+1}=s_i-t_i$, reducing each integer label modulo the corresponding orbit size only when selecting its vertex. Distinct paths stay distinct at each step because their label differences change only in sign and have absolute value less than $m$. After $k$ steps the final label is

$$
c-x\pmod m,\qquad c=s_{k-1}-s_{k-2}+\cdots-s_1+s_0.
$$

A fixed point of this reflection closes a simple $k$-cycle. A transposed pair joins two paths into a simple $2k$-cycle. Distinct reflection orbits give vertex-disjoint cycles because the orbits visited before returning are distinct and each step preserves distinct labels.

## Nonisomorphic bases

Use $a$ to put $H$ on the vertices of $G$, writing $B(x,y)=H(ax,ay)=G(x,py)$ for $p=b^{-1}a$. Symmetry gives the permutation identity above. Relabeling both arguments of $B$ by $p^q$ replaces $p$ by $p^{2q+1}$. Choose $2q+1$ equal to the odd part of the order of $p$. All moving orbits now have even size, a power of two.

There are no internal orbit edges. In an orbit of size $d$, loops in $G$ forbid sums $2i$ and loops in $B$ forbid sums $2i+1$, exhausting all residues. Between moving orbits the allowed sums for $B$ are those for $G$ shifted by $-1$. If $Q$ were bipartite, adding one to every label on one side and leaving all other vertices fixed would give an isomorphism from $B$ to $G$. Hence $Q$ contains a simple odd cycle.

Lift that cycle in both graphs using sums $s_i$ and $s_i-1$. The two reflection constants are $c$ and $c-1$. Since $m$ is even, one reflection has exactly two fixed points and the other has none. This yields two disjoint $k$-cycles in one graph and a $2k$-cycle in the other.

## Asymmetric unstable base

Symmetry makes $(b,a)$ a two-fold automorphism whenever $(a,b)$ is one. Composing the first pair $(a,b)$ with the inverse of $(b,a)$ gives $(g,g^{-1})$ with $g=ab^{-1}\ne1$. This gives the permutation identity for $g$. If its order were even, raising this pair to half the order would give a nonidentity ordinary automorphism. Thus every moving orbit has odd size at least three.

Every internal sum is $2i$ modulo the orbit size for some $i$, so looplessness again excludes internal edges. A bipartition of $Q$ would allow acting by $g$ on one side and $g^{-1}$ on the other, fixing singletons. This preserves every adjacency and contradicts asymmetry. Lift a simple odd cycle of $Q$. Now $m$ is odd and at least three, so the reflection has one fixed point and at least one transposed pair. Their cycles are vertex-disjoint, as required.
