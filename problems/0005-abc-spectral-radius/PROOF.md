# Why the threshold is √2

**[Read PDF](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0005-abc-spectral-radius/MC-0005.pdf)** · [LaTeX](MC-0005.tex) · [Statement and sources](README.md) · [Lean classification](Proof.lean)

We give a short eigenvector argument, followed by a guide to the independent quadratic-form proof in Lean. All graphs in the argument are finite, simple and connected with at least four vertices. Let $A$ be the ABC matrix, write $w_{uv}$ for its entry on an edge, and put $\rho=\rho_{\mathrm{ABC}}(G)$.

## 1. No branching

If every vertex has degree at most two, the graph is a path or a cycle. To see this, start at a leaf if there is one and follow the unique unused edge whenever possible. There can be no return to an earlier vertex. In the absence of a leaf, every degree is two and the walk closes to a cycle. In both cases connectedness leaves no vertices outside the walk.

Every edge incident to a degree-two vertex has weight $1/\sqrt{2}$. Thus in this case $A$ is the ordinary adjacency matrix divided by $\sqrt{2}$. The cycle has constant row sum $\sqrt{2}$. On the path the vector with entries $\sin(j\pi/(n+1))$ for $1\le j\le n$ is positive. The sine addition identity gives

$$
\rho_{\mathrm{ABC}}(P_n)=\sqrt{2}\cos\!\left(\frac{\pi}{n+1}\right)<\sqrt{2}.
$$

Here and below a positive eigenvector gives the spectral radius by Perron–Frobenius. The matrix is nonnegative and irreducible because the graph is connected and every edge has positive weight.

## 2. One vertex controls every arm

Assume $\rho\le\sqrt{2}$ and let $x>0$ be a Perron eigenvector. Among all vertices of degree at least three, choose $v$ minimizing $x_v/\sqrt{d_v}$. Write $d=d_v$. We show that **each neighbor contributes at least $\sqrt{2}\,x_v/d$** to the equation at $v$.

**Leaf.** For $d_u=1$, the equation at $u$ gives

$$
w_{vu}x_u=\frac{w_{vu}^2}{\rho}x_v
=\frac{d-1}{d\rho}x_v\ge\frac{\sqrt{2}}d x_v.
$$

This is strict if $d>3$.

**Degree two.** Write $t$ for the other neighbor of $u$. Both edges at $u$ have weight $1/\sqrt{2}$. Hence

$$
2x_u\ge\sqrt{2}\rho x_u=x_v+x_t,\qquad
2x_t\ge\sqrt{2}\rho x_t\ge x_u.
$$

It follows that $x_u\ge 2x_v/3$ and

$$
w_{vu}x_u\ge\frac{\sqrt{2}}3x_v\ge\frac{\sqrt{2}}d x_v.
$$

Equality requires $d=3$ and $2x_t=x_u$. If $t$ had any other neighbor, its positive contribution would make $\sqrt{2}\rho x_t>x_u$. Therefore $t$ is a leaf.

**Another branch.** If $d_u\ge3$, minimality of $x_v/\sqrt d$ gives

$$
w_{vu}x_u\ge
\sqrt{\frac{d+d_u-2}{d d_u}}\sqrt{\frac{d_u}{d}}x_v
=\frac{\sqrt{d+d_u-2}}d x_v
>\frac{\sqrt{2}}d x_v.
$$

Summing the $d$ terms yields $\rho x_v\ge\sqrt{2}\,x_v$. So $\rho=\sqrt{2}$ and every term attains its lower bound. Thus $d=3$, there is no adjacent branch, and every arm ends at a leaf after one or two edges. The arms cannot share a terminal leaf, since a leaf has only one neighbor. All incident edges of these vertices have been accounted for. Connectedness therefore makes this the entire graph.

## 3. Why the four trees tie

Give the center value $1$. The following values solve the eigenvector equation at every vertex away from the center for eigenvalue $\sqrt{2}$.

| Arm | Value next to center | Value at distance two | Contribution at center |
| --- | ---: | ---: | ---: |
| One edge | $1/\sqrt{3}$ | — | $\sqrt{2/3}/\sqrt{3}=\sqrt{2}/3$ |
| Two edges | $2/3$ | $1/3$ | $(2/3)/\sqrt{2}=\sqrt{2}/3$ |

Each arm contributes exactly a third of the required sum. The vector is positive, proving equality for every choice of the three lengths. Together with Sections 1 and 2 this proves all three cases.

## Formalization

The formal proof uses the variational definition

$$
\rho=\sup_{z\ne0}\frac{|z^{\mathsf{T}}Az|}{z^{\mathsf{T}}z}.
$$

To see the equivalence, expand a real unit vector in an orthonormal eigenbasis of the symmetric matrix. Its quadratic form is a convex combination of the eigenvalues, with squared coordinates as weights. Its absolute value is bounded by the largest absolute eigenvalue, which is attained at a corresponding eigenvector. Lean takes the supremum over all vectors, since division by zero there makes the zero vector contribute zero.

### The cutoff

[ABC.lean](ABC.lean) works with integers. For nonnegative integer weights $w_i$ set $z_i=\sqrt{d_i w_i}$. Scaling the Rayleigh inequality by $\sqrt{2}$ and rounding down gives

$$
\sum_i\sum_{j\sim i}
\left\lfloor\sqrt{2(d_i+d_j-2)w_iw_j}\right\rfloor
\le \sum_i 2d_i w_i.
$$

Both sums count contributions at the vertices. Each undirected edge occurs twice on the left. For the necessity proof, assign the first applicable weight in this table.

| Vertex | Weight |
| --- | ---: |
| Branch of degree at least three | 24 |
| Degree-two neighbor of a branch (middle) | 16 |
| Leaf next to a branch | 24 |
| Degree-two neighbor of a middle vertex (rim) | 4 |
| Leaf next to a middle vertex | 8 |
| Remaining neighbor of a rim vertex | 1 |
| Otherwise | 0 |

For this choice each row is at least its right-hand contribution. For example, each edge at a branch gives at least 48. A middle vertex gets at least 48 from a branch and 16 from its other neighbor. A rim vertex gets at least 16 from the middle and strictly more than zero from the other edge. The global inequality forces every row to be tight. The resulting local condition requires a degree-three center at every branch and only short arms.

For the converse, [Rayleigh.lean](Rayleigh.lean) uses the directed rate $c_{ij}=d_j$ if $d_i=2$, and $c_{ij}=2$ otherwise. The local condition gives $\sum_{j\sim i}c_{ij}\le 2d_i$ and $c_{ij}c_{ji}\ge 2(d_i+d_j-2)$. Applying the arithmetic–geometric mean inequality to $c_{ij}z_i^2/d_i$ and $c_{ji}z_j^2/d_j$ and summing proves the real bound for every vector. This equivalence works componentwise, even for disconnected graphs.

### Strictness and equality

[Proof.lean](Proof.lean) uses the integer witness again to obtain the lower bound at a branch, and constant weights for a cycle. On a path, write $E=\sum_i z_i^2$ and consider the deficit $D=4E-2\sqrt{2}\,z^{\mathsf{T}}Az$. It suffices to take $z_i\ge0$, since absolute values can only increase the quadratic form relative to its magnitude.

The deficit splits into vertex terms $(4-2d_i)z_i^2$ and nonnegative directed edge terms at least $(z_i-z_j)^2$. Thus $D$ controls the square at an endpoint and each squared edge difference. The inequality $z_j^2\le 2z_i^2+2(z_i-z_j)^2$ propagates this control along edges. Finiteness gives a constant $C\ge1$ depending only on the graph such that $E\le CD$. This uniform bound gives a strict gap even after taking the supremum.

The connectedness predicate says that a nonempty subset closed under taking neighbors contains every vertex. Paths and cycles use the equivalent degree tests of Section 1. For a short claw, Lean explicitly proves that every vertex is the center, a neighbor of the center or a terminal leaf at distance two. The formal theorem also includes the single vertex and single edge as paths.
