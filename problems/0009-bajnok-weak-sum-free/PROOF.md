# Weakly sum-free sets in finite abelian groups of type II

**[Read the paper (PDF)](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0009-bajnok-weak-sum-free/MC-0009.pdf?v=26776fdc9b74)** · [LaTeX](MC-0009.tex) · [Statement and verification](README.md) · [Lean theorem](Proof.lean) · [Original proof](original/PROOF.md)

## 1. Statement and bounds

Write $C_m=\mathbb Z/m\mathbb Z$. A subset $A$ of a finite abelian group $G$ is *sum-free* if $a+b\notin A$ for all $a,b\in A$. It is *weakly sum-free* if this is required only for $a\ne b$. Denote the two maxima by $\mu(G)$ and $\widehat\mu(G)$, respectively. We say $G$ is of *type II* if $3$ divides its order and no prime divisor is $2$ modulo $3$. In particular, $|G|$ is odd.

**Theorem 1.** Let $G$ be of type II and write $|G|=3m$. Then $\mu(G)=m$ and

$$
\widehat\mu(G)=
\begin{cases}
m+1 & \text{if }G\text{ is cyclic or }G\cong C_3\times C_{3w}\text{ for some }w\ge 1,\\
m   & \text{otherwise.}
\end{cases}
$$

Equivalently, the larger value occurs precisely when $|G|\le3\exp(G)$.

The ordinary value is due to Diananda and Yap [1]. Francis [2, Theorem 11 and Corollary 12] proved the weak upper bound and the product case, and asked which type II groups attain the upper bound [2, pp. 8, 11]. We determine necessity below. The case of type III is separate.

**Ordinary maximum.** A nonzero coset of an index-three subgroup attains $m$. Such a subgroup exists by the structure theorem for finite abelian groups. For nonempty sum-free $B$, take $K$ to be the stabilizer of $B+B$. Then $B+K$ is disjoint from $B+B$. For $t=|B+K|/|K|$ and $q=[G:K]$, Kneser’s theorem [5] gives

$$
q|K|\ge |B+K|+|B+B|\ge (3t-1)|K| .
$$

Every divisor of $|G|$ is $0$ or $1$ modulo $3$, so $3t\le q$ and $|B|\le m$.

**Constructions.** In $C_{3m}$ the residues $m,\ldots,2m$ work, since sums of distinct members lie strictly between $2m$ and $4m$ before reduction. In $C_3\times C_{3w}$ take

$$
\bigl(C_3\times\{w,\ldots,2w\}\bigr)\setminus\{(0,w),(0,2w)\}.
$$

Only two equal second coordinates at an endpoint can sum back into the interval. Distinct summands there have opposite nonzero first coordinates, so their sum lands at a deleted point. This gives $3w+1$ elements.

## 2. A doubled pair and its cosets

Let $A$ be weakly sum-free of size greater than $m$. The ordinary bound gives $x,2x\in A$. Also $0\notin A$, since $0+a=a$ for any nonzero $a\in A$. As in [2, 4], consider

$$
A,\qquad x+(A\setminus\{x\}),\qquad 2x+(A\setminus\{x,2x\}). \tag{1}
$$

These sets are disjoint. The first misses both others by weak sum-freeness. An overlap $x+b=2x+c$ gives $b=x+c\in A$ with $c\ne x$. They have total size $3|A|-3\ge3m$, so they partition $G$ and $|A|=m+1$.

**Order three.** The third part of (1) excludes $4x$ by construction, and the second would require $3x=x+2x\in A$. Thus $4x\in A$. Repeating with $2x$ gives $8x\in A$. If $x\ne4x$, then $5x=x+4x$ and $6x=2x+4x$ are forbidden, since also $2x\ne4x$. Applying (1) to $7x$ gives $7x\in A$. Hence $x+7x=8x\in A$ forces $x=7x$. Oddness gives $3x=0$, as also holds if $x=4x$. This applies to every doubled pair. In particular

$$
a,b\in A,\quad 3a\ne0\quad\Longrightarrow\quad a+b\notin A. \tag{2}
$$

**Symmetry.** If $a\in A$ and $-a\notin A$, then $-a=y+b$ with $y\in\{x,2x\}$ and $b\in A$. Thus $a+b=-y=2y\in A$, so $a=b$. Doubling is injective, whence $a=y$ and $-a=2y\in A$, a contradiction.

**Restriction.** Put $X=\langle x\rangle$. We have $A\cap X=\{x,-x\}$. In every other $X$-coset the three parts of (1) are translates of the same slice. Each therefore contributes one element. Any subgroup $K$ containing $X$ inherits a weakly sum-free set of size

$$
|A\cap K|=2+([K:X]-1)=|K|/3+1. \tag{3}
$$

This holds even if $X$ is not a direct factor of $G$. In particular the proof uses no bound on the power of three dividing $|G|$.

## 3. The elementary abelian obstruction

Francis computed $\widehat\mu(C_3^3)=9$ [2, p. 8]. Terkel [3, Theorem 1.8] treats $C_3^r$ for $r\ge3$. Here is a direct proof for the cube. A ten-element weakly sum-free set in the cube is symmetric by Section 2. Its five opposite pairs represent five points in $\mathrm{PG}(2,3)$, the plane of one-dimensional subspaces of $C_3^3$. Three collinear points would give a dependence with three nonzero coefficients. Absorbing signs produces a forbidden sum of distinct members. Through each selected point there are four lines (the four directions in the two-dimensional quotient), one to each of the other four points. Thus no line contains exactly one selected point. The four lines through an external point now partition the five selected points into parts of size zero or two, an impossibility.

## 4. The obstruction at order 81

**Local assertion.** If $3u=x$ and $9v=0$, then $3v\in X$.

Suppose instead that $3v\notin X$. Choose representatives in $A$ of $v+X$, $v+u+X$ and $v-u+X$. Their triples are the three distinct elements $3v,3v+x,3v-x$, all nonzero. The sum of the representatives belongs to $3v+X$, so it is the triple of exactly one representative, say $a$. The other two then sum to $2a$. We have found

$$
a-d,\ a,\ a+d\in A,\qquad 3d=\pm x,\qquad 9a=9d=0 .
$$

All three elements lie outside $G[3]=\{g:3g=0\}$. By (2), $2a+jd$ is forbidden for $-2\le j\le2$. Since every $X$-coset meets $A$, the cosets of $2a+d$ and $2a-d$ force $2a+4d,2a-4d\in A$. The coset of $2a$ forces one of $2a\pm3d$ into $A$. Replace $d$ by $-d$ if necessary so that $2a+3d\in A$.

Put $z=4a+4d$. Both its neighbours in $z+X$ are forbidden, for

$$
\begin{aligned}
z+3d&=(2a+3d)+(2a+4d),\\
z-3d&=(2a-4d)+(2a-4d).
\end{aligned}
$$

Indeed $3(2a+3d)=6a\ne0$ and $3(2a-4d)=6(a+d)\ne0$. So $z\in A$. Yet $3z\ne0$ and $2z=-(a+d)\in A$, contrary to (2). This proves the assertion. In $C_9^2$ every $x$ of order three is divisible by three, whereas the triples of elements killed by nine form a group of order nine. Thus $C_9^2$ cannot occur in (3). In particular its weak maximum is $27$.

## 5. The prime-to-three part

Write $G=P\times H$ with $P$ the $3$-primary subgroup and $3\nmid |H|$. We have $X\le P$. Following [4], set $C=\{a\in H\setminus\{0\}:x+a\in A\}$. For $0\ne a\in H$, the coset $a+X$ and symmetry give $a\in A$ or $\pm a\in C$ for some sign. In the first case $2a\notin A$ by (2). Consequently

$$
C\cap\{a,-a,2a,-2a\}\ne\varnothing . \tag{4}
$$

For $a,b\in C$ put $a\prec b$ if $b-a\in C$. Opposites $d,-d$ cannot both be in $C$, as $x+d$ and $x-d$ would be distinct with sum $2x$. For $a\ne b$, $b-a\notin A$, since adding it to $x+a$ gives $x+b$ and the summands are in different cosets of $H$. Thus exactly one direction holds. A directed triangle gives $d,e,f\in C$ summing to zero. Then $(x+d)+(x+e)=-(x+f)\in A$, so $d=e$, and cycling gives $d=e=f$, contradicting $3d\ne0$. This is a strict total order.

If $H$ is nontrivial, (4) gives $C\ne\varnothing$. Let $s$ be its least element. For $a\in C$ other than $s$, we have $a-s\in C$ and $a-s\prec a$. Induction gives $C\subseteq\langle s\rangle$. By (4) and oddness, $H=\langle s\rangle$. The trivial $H$ is cyclic as well.

## 6. Completing the classification

If $P$ has at least three cyclic factors, the vector space $P[3]$ contains a copy of $C_3^3$ through $X$. This contradicts (3) and Section 3. If $P$ has two factors of orders at least nine, its subgroup killed by nine is $C_9^2$ and contains $X$, contradicting Section 4. Thus $P$ is cyclic or $P\cong C_3\times C_{3^b}$ with $b\ge1$. Combining its largest cyclic factor with the coprime cyclic group $H$ gives exactly the two families in Theorem 1.

The largest invariant factor is the exponent $e$. The product of the others, $|G|/e$, is odd. It is at most three precisely when there is no other nontrivial factor or just one factor of order three, which then divides $e$.

**Rank-two corollary.** For $C_r\times C_s$ of type II, the exponent is $\mathrm{lcm}(r,s)$, so the gap is one exactly when $\gcd(r,s)\le3$. [Bajnok’s Conjecture 12](https://peterefrancis.com/pdf/The%20Maximum%20Size%20of%20Weak%20%28k%2C%20l%29-Sum-Free%20Sets.pdf#page=7) predicts one throughout type II. For $C_7\times C_{21}$ both maxima equal $49$, giving a counterexample [4].

## 7. Formal verification

The [Lean formalization](Proof.lean) proves both maxima, the group criterion and its rank-two corollary. It verifies the [local obstruction of Section 4 and the subgroup count](WeakSum/Obstructions.lean) separately. Its main argument bounds the exponent index directly.

Select $f(a)\in C_3$ so that $a+f(a)x\in A$. Off $T=G[3]$, (2) rules out $f(a+b)=f(a)+f(b)$ whenever $a\notin T$. For $t\in T$ the three successive increments along $a,a+t,a+2t$ avoid $f(t)$ and sum to zero, so they agree. Their common value is independent of $a\notin T$, since two different increments would let opposite shifts of two arguments cancel any defect. Reset $f(t)$ to this value. If $G=T$, use the zero function instead.

The centered lift $D(a,b)\in\{-1,0,1\}$ of $f(a)+f(b)-f(a+b)$ vanishes exactly when $a,b$ or $a+b$ belongs to $T$. Its cocycle discrepancy is divisible by three and even by this zero pattern. Its magnitude is at most four, so it vanishes. Put $k=e/3$ and $Q(a)=\sum_{i=0}^{k-1}D(ia,a)$. The cocycle identity gives

$$
Q(a)+Q(b)-Q(a+b)=kD(a,b),
$$

since $ka,kb\in T$. Thus $Q\bmod k$ is additive. We have $|Q|<k$ because the first term vanishes. If $Q(a)\equiv0\bmod k$, then $Q(a)=Q(2a)=0$, so $D(a,a)=0$ and $a\in T$ by oddness. Conversely $Q$ vanishes on $T$. The bound $|T|\le9$ from Section 3 now gives $|G|\le9k=3e$.

## References

1. P. H. Diananda and H. P. Yap, [*Maximal sum-free sets of elements of finite groups*](https://doi.org/10.3792/pja/1195520891), Proc. Japan Acad. 45 (1969), 1–5.
2. P. Francis, [*Maximal Sizes of Weak (2,1)-Sum-Free Sets in Finite Abelian Groups*](https://peterefrancis.com/pdf/Maximal%20Sizes%20of%20Weak%20%282%2C%201%29-Sum-Free%20Sets%20in%20Finite%20Abelian%20Groups.pdf#page=8), 2020, Theorem 11, Corollary 12 and pp. 8, 11.
3. J. Terkel, [*Three Proofs For Sum Free Set Problems*](https://jacobterkel.github.io/Threesumfree.pdf#page=2), 2021, Theorem 1.8.
4. badge1729, [*Counterexamples to Bajnok’s rank-two weak sum-free conjecture*](https://github.com/badge1729/minor-conjectures/blob/8c4192ea7403a7b23da3f46256f06e11b1dcf7c2/problems/0009-bajnok-weak-sum-free/PROOF.md), MC-0009, §§2–3, revision 8c4192e.
5. M. DeVos, [*A short proof of Kneser’s addition theorem for abelian groups*](https://arxiv.org/abs/1303.3539), 2013.
