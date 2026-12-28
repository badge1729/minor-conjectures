# Weakly sum-free sets in finite abelian groups of type III

**[Read the paper (PDF)](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0010-francis-type-iii/MC-0010.pdf)** · [Download PDF](https://raw.githubusercontent.com/badge1729/minor-conjectures/main/problems/0010-francis-type-iii/MC-0010.pdf) · [LaTeX](MC-0010.tex) · [Lean](Proof.lean) · [Verification](README.md#verification)

Let $G$ be a finite abelian group of order $n$ and exponent $m$. Write $\mu(G)$ for the largest size of a set $A\subseteq G$ with no solution to $a+b=c$ in $A$, and $\widehat\mu(G)$ for the largest size when only solutions with $a\ne b$ are forbidden. The output $c$ need not be distinct from the inputs.

**Theorem.** Suppose every divisor of $n$ is $1$ modulo $3$. Then

$$
 \mu(G)=\frac{n}{m}\left\lfloor\frac m3\right\rfloor,\qquad
 \widehat\mu(G)=\frac{n}{m}\left\lfloor\frac m3\right\rfloor+1.
$$

This answers the type III question in [Peter Francis, *Maximal Sizes of Weak (2,1)-Sum-Free Sets in Finite Abelian Groups*, §4 (2020)](https://peterefrancis.com/pdf/Maximal%20Sizes%20of%20Weak%20%282%2C%201%29-Sum-Free%20Sets%20in%20Finite%20Abelian%20Groups.pdf#page=11). Francis already obtained the lower bound in Theorem 14. The ordinary maximum is the type III case of [Green and Ruzsa, *Sum-free sets in abelian groups*, Theorem 1.5](https://arxiv.org/pdf/math/0307142#page=2), expressed as a cardinality. We first give a short argument using that known result. The Lean development includes its own proof of the ordinary bound, described below.

## 1. The upper bound by coset counting

Suppose $A$ is weakly sum-free. If $A$ is ordinary sum-free, its size is at most $\mu(G)$. Otherwise $x,2x\in A$ for some $x$. Let $H=\langle x\rangle$, $d=|H|$ and $B=A\setminus\{2x\}$. In any coset $C$ of $H$ put $S=B\cap C$. The three subsets of $C$

$$
 S,\quad S+x,\quad S+2x
$$

are disjoint. In fact, if $y,y+x\in S$, weak sum-freeness forces $y=x$, so $y+x=2x$ was deleted. The same argument after translation separates the last two sets. If $y,y+2x\in S$, weak sum-freeness forces $y=2x$, again impossible.

Thus $|S|\le\lfloor d/3\rfloor$. **Round in each coset before summing.** For type III both $d$ and $m$ are $1$ modulo $3$, and $d\mid m$. Therefore

$$
 |A|-1\le\frac nd\left\lfloor\frac d3\right\rfloor
 =\frac{n-n/d}{3}\le\frac{n-n/m}{3}=\mu(G).
$$

In particular, equality at $|A|=\mu(G)+1$ forces **every** $x$ with $x,2x\in A$ to have order $m$. After deleting $2x$, every coset of $\langle x\rangle$ must contain exactly $\lfloor m/3\rfloor$ points. The counting step also applies at $d=1$, when $S$ must be empty.

## 2. Attainment

There is a surjective homomorphism $f:G\to\mathbb Z/m\mathbb Z$ by the finite abelian group structure theorem. Our formal proof splits off a cyclic factor directly. Write $m=3s+1$. Take every point above $s+1,\ldots,2s$. These $s$ full fibres form an ordinary sum-free set. Add one point above $s$. A sum of two indices in $[s,2s]$ can return to this interval only as $s+s=2s$. Indeed an unreduced sum is at least $2s$, and a sum that wraps around is at most $s-1$. The only return uses the one added point twice. This proves the desired lower bound and also works at $s=0$.

For example, $C_7^3$ and $C_7\times C_{49}$ each have order 343. Their exponents are 7 and 49, respectively. The maxima are 98 and 99 in the first group, 112 and 113 in the second.

## 3. How the formal proof obtains the ordinary upper bound

The short proof above needs only the ordinary theorem of Green and Ruzsa. The formal argument below derives it without taking that theorem as an axiom. For large exponent the ingredients are a two-moment Fourier inequality and the pairing of middle fibres. A separate plane argument covers prime exponents, including 7 and 13.

### 3.1. A character avoiding a closed arc

Let $A$ be ordinary sum-free in an abelian group of odd order $n$, let $a=|A|$, and suppose $19a\ge 6n$. Translation by any point of $A$ makes a disjoint copy, so $b=n-2a>0$. We show that some nontrivial character $\chi$ satisfies $\operatorname{Re}\chi(x)<1/2$ at every $x\in A$.

Suppose otherwise. For each nontrivial $\chi$ choose $x\in A$ with $t=\operatorname{Re}p\ge1/2$, where $p=\chi(x)$. Put

$$
 z=\sum_{y\in A}\chi(y),\quad w=\sum_{y\in A}\chi(2y),\quad
 X=|z|^2,\quad Y=\operatorname{Re}(w\bar z^{\,2}).
$$

On $C=G\setminus(A\cup(A+x))$, the two character sums are $-(1+p)z$ and $-(1+p^2)w$. Both global sums vanish since doubling is bijective. Set $v=(1+p)z$ and $u=|v|^2=2(1+t)X$. For $r(y)=\operatorname{Re}(\chi(y)\bar v)$ we have

$$
 \sum_C r=-u,\qquad 2\sum_C r^2=bu-4t(1+t)Y .
$$

The second identity uses $2(\operatorname{Re}z')^2=|z'|^2+\operatorname{Re}((z')^2)$ and $(1+p^2)(1+\bar p)^2=4t(1+t)$. Cauchy-Schwarz gives $u^2\le b\sum_C r^2$. Since $r^2\le u$, this gives $3X\le u\le b^2$. Substituting the identity for the second moment yields
$$
 2tbY\le \big(b^2-4(1+t)X\big)X,\qquad
 2bY\le (2b^2-11X)X .
$$
For the last step use $(1-2t)(b^2-3X)+(t-1)X\le0$.

Expanding one square cancels the fourth powers in the bound,
$$
 0\le|bw+5bz+11z^2|^2
 \le b^2|w|^2+47b^2 X+10b^2\operatorname{Re}(w\bar z)+110bX\operatorname{Re}z.
$$
Over all characters, orthogonality gives $\sum X=\sum |w|^2=na$. The two mixed sums vanish, since they count solutions to $2y=z'$ and $y+y'=z'$ in $A$. The Lean proof constructs a symmetric nondegenerate pairing to index the characters. Removing the trivial character leaves a total right side of
$$
 ab(48n^2-154na+6a^2)<0 .
$$
Indeed $361(154na-48n^2-6a^2)=(19a-6n)(2890n-114a)+12n^2>0$. This contradicts nonnegativity and supplies the character.

### 3.2. From the arc to the group bound

If $m\ge19$, the proposed ordinary bound is at least $6n/19$. A counterexample would therefore give the character just constructed. Its image has order $q\mid m$. Index the fibres by $\mathbb Z/q\mathbb Z$ using the roots $e^{2\pi i j/q}$. Since $q=6s+1$, the strict arc condition puts every occupied index in $[s+1,5s]$.

Pair $j$ with $2j\bmod q$ for $j$ in $[s+1,2s]$ or $[4s+1,5s]$. Their doubles run through the even and odd indices of $[2s+1,4s]$. The two fibre counts in each pair sum to at most $n/q$. If the first has an element of $A$, translate its intersection with $A$ by that element into the second fibre, where the translate misses $A$. If it has none the bound is immediate. Consequently
$$
 |A|\le 2s\,n/q=(n-n/q)/3\le(n-n/m)/3 .
$$
The case $m=1$ is immediate. The remaining possibilities $7,13$ are prime.

### 3.3. The prime cases

Let the exponent be a prime $p=3s+1$. In a subgroup of order $p$, three nonempty sets $U,V,W$ with $(U+V)\cap W=\varnothing$ satisfy $|U|+|V|+|W|\le p+1$ by Cauchy-Davenport. The formal proof derives this inequality using a minimal-growth subgroup. In particular each line through zero meets an ordinary sum-free set in at most $s$ points.

First consider a plane of order $p^2$. Assume $a=|A|>sp$. For each of the $p+1$ directions $H$, let $w_i$ count the points in the $i$th coset, with $i=0$ denoting $H$. The deficits $d_H=s-w_0$ are nonnegative and sum to $(p+1)s-a\le s-1$, since the lines partition the nonzero points and $0\notin A$. Hence every $w_0$ is positive.

In the quotient, indices with $w_i>s$ form an ordinary sum-free set by the three-set inequality applied in $H$. There are at most $s$ such indices. Applying the same inequality to $0,i,i$ gives $w_i\le s+1+d_H$ whenever $w_i>0$. Thus
$$
 \sum_i w_i^2\le sa+s(1+d_H)(s+1+d_H)
 \le sa+s(s+1)+s(2s+1)d_H .
$$
Summing over directions counts each ordered pair of distinct points once and each diagonal pair $p+1$ times. Therefore
$$
 a(a+p)\le(p+1)(sa+s(s+1))+s(2s+1)(s-1).
$$
The left side minus $(p+1)sa$ is at least $sp(2s+1)$ since $a\ge sp$. This exceeds the remaining right side by $s^3+s^2$, a contradiction.

In arbitrary dimension, a set of size greater than $ns/p$ must meet some line $H$ through zero in $s$ points, since $(s-1)(n-1)/(p-1)<ns/p$. The planes through $H$ partition the points outside $H$ after the common line is removed. Each contributes at most $sp-s$ additional points by the plane result, among $p^2-p$ available. This gives the bound $ns/p$ overall. The same counting includes dimension one, where there are no such planes.

## 4. Formal scope

[Proof.lean](Proof.lean) treats arbitrary finite abelian groups. The [comparison across all three types](ALL-GROUPS.md) includes [MC-0009](../0009-bajnok-weak-sum-free/). The finite examples are independent checks.
