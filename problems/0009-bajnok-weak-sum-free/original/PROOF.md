# Counterexamples to Bajnok’s rank-two weak sum-free conjecture

**[Read the paper (PDF)](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0009-bajnok-weak-sum-free/original/MC-0009.pdf)** · [LaTeX](MC-0009.tex) · [Statement and sources](README.md) · [Lean proof](Proof.lean)

## 1. The conjecture and the result

Write $\mathbb Z_m=\mathbb Z/m\mathbb Z$. In a finite abelian group $G$, a set $A$ is *sum-free* if $a+b\notin A$ for every $a,b\in A$. It is *weakly sum-free* if this holds for distinct $a,b$. Write $\mu(G)$ and $\widehat\mu(G)$ for the respective maximum sizes.

For $G=\mathbb Z_r\times\mathbb Z_s$, Bajnok’s conjecture [1, Conjecture 12] predicts that $\widehat\mu-\mu$ is zero if $rs$ has a prime factor congruent to $2$ modulo $3$, and one otherwise.

**Theorem 1.** If $n>1$ and every prime factor of $n$ is $1$ modulo $3$, then

$$
 G_n=\mathbb Z_n\times\mathbb Z_{3n}
 \qquad\Longrightarrow\qquad
 \widehat\mu(G_n)=\mu(G_n)=n^2 .
$$

In particular $n=7^r$ gives a counterexample for each $r\ge1$.

Francis singled out $\mathbb Z_7\times\mathbb Z_{21}$ in [1, p. 11]. Its weak maximum is $49$, one below the predicted $50$. We prove a more general obstruction, starting with the three translates in Francis’s proof of [2, Theorem 11].

## 2. What a doubled pair forces

Let $G=\mathbb Z_3\times H$, where $h=|H|$ is coprime to $6$. Suppose $A$ is weakly sum-free, $|A|>h$, and $x,2x\in A$. Then $0\notin A$, since $0+a=a$ for any nonzero $a\in A$. In particular $x\ne2x$. The sets

$$
 A,\qquad x+(A\setminus\{x\}),\qquad 2x+(A\setminus\{x,2x\}) \tag{1}
$$

are pairwise disjoint. Weak sum-freeness separates the first from the others. An overlap $x+b=2x+c$ would give $b=x+c\in A$ with $c\ne x$. Their total size is $3|A|-3\ge3h$, so $|A|=h+1$ and (1) partitions $G$.

The last part excludes $4x$ by construction. The middle part could contain $4x$ only if $3x=x+2x\in A$. Thus $4x\in A$, and repeating with $2x$ gives $8x\in A$.

If $x\ne4x$, neither $5x=x+4x$ nor $6x=2x+4x$ belongs to $A$ (also $2x\ne4x$ since $2x\ne0$). Applying (1) to $7x$ gives $7x\in A$. Now $x+7x=8x\in A$ forces $x=7x$. Hence $6x=0$, so $3x=0$ by oddness. This also holds if $x=4x$. Thus *every* doubled pair in $A$ starts with an element of order three.

In fact $A=-A$. Given $a\in A$, if $-a\notin A$ then (1) gives $-a=y+b$ with $y\in\{x,2x\}$ and $b\in A$. Thus $a+b=-y=2y\in A$, forcing $a=b$. Doubling is injective, so $a=y$ and $-a=2y\in A$, a contradiction.

## 3. Ordering the elements in one coset

Identify $H$ with $\{0\}\times H$. Since $3\nmid h$, the element $x$ generates the complementary factor of order three. Define

$$
 C=\{a\in H\setminus\{0\}:x+a\in A\}.
$$

For $0\ne a\in H$, (1) and symmetry give $a\in A$, $a\in C$ or $-a\in C$. Indeed, $a=x+b$ gives $x-a=-b\in A$, and $a=2x+b$ gives $x+a=b\in A$. If $a\in A$, then $2a\notin A$ by the order-three conclusion. Applying the same alternatives to $2a$ gives

$$
           C\cap\{a,-a,2a,-2a\}\ne\varnothing . \tag{2}
$$

**A strict total order.** For $a,b\in C$ put $a\prec b$ if $b-a\in C$. Opposite elements $d,-d$ cannot both belong to $C$, since then $x+d$ and $x-d$ are distinct and sum to $2x\in A$. If $a\ne b$, then $b-a\notin A$, as adding it to $x+a$ gives $x+b$ and the summands lie in different cosets. Exactly one of $b-a,a-b$ therefore lies in $C$.

A directed triangle would give $d,e,f\in C$ with $d+e+f=0$. But

$$
             (x+d)+(x+e)=-(x+f)\in A .
$$

Thus $d=e$, and cycling gives $d=e=f$. This contradicts $3d\ne0$. Since every pair is comparable, the absence of directed triangles gives transitivity.

**Descent.** If $H$ is trivial it is cyclic. Otherwise (2) gives $C\ne\varnothing$. Let $v$ be its least element. For $u\in C$ different from $v$, we have $u-v\in C$ and $u-v\prec u$ since their difference is $v$. Induction in this finite order gives $C\subseteq\langle v\rangle$. By (2), either $a$ or $2a$ belongs to $\langle v\rangle$ for every $a\in H$. In the second case $a=\tfrac{h+1}{2}(2a)$ also belongs to it, since $h$ is odd. Thus $H$ is cyclic.

**Consequence.** If $H$ is noncyclic, every weakly sum-free set of size greater than $h$ is consequently sum-free. A nonzero coset of $H$ is sum-free of size $h$, so the maxima coincide. For $G_n$ we have $H\cong\mathbb Z_n^2$ by the Chinese remainder theorem. It is noncyclic since it has order $n^2$ and exponent $n$. Thus $\widehat\mu(G_n)=\mu(G_n)$ whenever $n>1$ and $\gcd(n,6)=1$. Under the hypotheses of Theorem 1, no prime factor of $3n^2$ is $2$ modulo $3$, so this equality alone refutes the conjecture.

## 4. The maxima

**The ordinary value.** Suppose every prime dividing $h$ is $1$ modulo $3$. For a nonempty sum-free set $B$, let $K$ be the stabilizer of $B+B$, and put $q=[G:K]$ and $t=|B+K|/|K|$. Then $B+K$ is disjoint from $B+B$, since the latter is a union of $K$-cosets. By Kneser’s theorem [3],

$$
  q|K|\ge |B+K|+|B+B|\ge (3t-1)|K| .
$$

As $q$ divides $3h$, it is $0$ or $1$ modulo $3$. Thus $3t\le q$, giving $|B|\le h$. The coset attains $h$, proving Theorem 1 with $h=n^2$.

**The cyclic case.** If $H$ is cyclic, then $G\cong\mathbb Z_{3h}$. The residues $h,h+1,\ldots,2h$ form a weakly sum-free set, since sums of distinct members lie between $2h+1$ and $4h-1$ before reduction. By (1) any weak set that fails ordinary sum-freeness has size at most $h+1$. Hence, under the same prime condition,

$$
  \widehat\mu(G)-\mu(G)=
  \begin{cases}1&\text{if }G\text{ is cyclic},\\0&\text{otherwise}.\end{cases}
$$

Primary decomposition gives $G\cong\mathbb Z_3\times H$ for every abelian group of order $3h$ under this prime condition.

## 5. A direct check for $n=7$

Here is an independent bound for $G_7$. A weakly sum-free set $A$ with $|A|>49$ would be sum-free by Section 3. If $a,-2a\in A$, then $A,a+A,2a+A$ are pairwise disjoint, as each overlap would give two members differing by $a$ or $-2a$. This is impossible by size. Thus $a\in A$ excludes both $2a$ and $-2a$.

Fix $z\in G_7$. At each position $0\le i<6$, count the signs for which $\pm2^i z\in A$. Adjacent positions cannot both contribute, including the last and first since $2^6\equiv1\bmod 21$. At least five hits require three alternating positions, two with both signs present. The three unsigned terms sum to zero since $1+4+16=21$. Adding the two full positions with matching signs excludes both signs at the third. Thus at most four hits occur per $z$. Each of the twelve signed maps permutes $G_7$, giving $12|A|\le4\cdot147$, a contradiction.

## Lean coverage

The [formal proof](Proof.lean) uses lists without repetitions for finite subsets. In the rank-two family it implements the descent in Section 3 by testing the determinant modulo $n$. The map $(a,b)\mapsto(a,b\bmod n)$ identifies $H$ with $(\mathbb Z/n\mathbb Z)^2$. For the least element $v$ of $C$, every $u\in C$ satisfies $\det(v,u)=0$, since subtracting $v$ preserves this determinant. By (2) and cancellation of 2, this holds on both coordinate vectors. Both coordinates of $v$ must therefore vanish. This argument works over a composite modulus as well.

Lean proves the equality of the attained maxima, the failure of the prediction for the full family and the unbounded sequence $n=7^r$. It verifies the direct numerical argument in Section 5. The general evaluation by Kneser’s theorem and the criterion for arbitrary abelian groups of order $3h$ are written proofs.

## References

1. Peter Francis, [*The Maximum Size of Weak (k,l)-Sum-Free Sets*](https://peterefrancis.com/pdf/The%20Maximum%20Size%20of%20Weak%20%28k%2C%20l%29-Sum-Free%20Sets.pdf#page=7) (2019), Conjecture 12 and [p. 11](https://peterefrancis.com/pdf/The%20Maximum%20Size%20of%20Weak%20%28k%2C%20l%29-Sum-Free%20Sets.pdf#page=11).
2. Peter Francis, [*Maximal Sizes of Weak (2,1)-Sum-Free Sets in Finite Abelian Groups*](https://peterefrancis.com/pdf/Maximal%20Sizes%20of%20Weak%20%282%2C%201%29-Sum-Free%20Sets%20in%20Finite%20Abelian%20Groups.pdf#page=7) (2020), Theorem 11.
3. Matt DeVos, [*A short proof of Kneser’s addition theorem for abelian groups*](https://arxiv.org/abs/1303.3539) (2013).
