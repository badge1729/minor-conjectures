# Comparison for every finite abelian group

The [type III argument](PROOF.md) fits into a single formula for all orders $n$ and exponents $m$. Write $C_k=\mathbb Z/k\mathbb Z$, and let $p$ be the least prime divisor of $n$ congruent to $2$ modulo $3$, if any.

| Condition | Ordinary maximum $\mu$ | Weak maximum $\widehat\mu$ |
|---|---:|---:|
| Such a $p$ exists | $(n/p)((p+1)/3)$ | $\mu$ |
| No such $p$, and $3\mid n$ | $n/3$ | $\mu+1$ for $n\le3m$, otherwise $\mu$ |
| No such $p$, and $3\nmid n$ | $(n/m)\lfloor m/3\rfloor$ | $\mu+1$ |

The formal statements are `WeakSum.classification` and `WeakSum.weak_vs_ordinary`. The ordinary formula is the theorem of [Green and Ruzsa](https://arxiv.org/abs/math/0307142). Francis gives the first weak value, bounds the second and constructs the lower bound in the third case. The second case here incorporates [MC-0009](../0009-bajnok-weak-sum-free/). The new focus is the third row.

For $G=C_r\times C_s$ one has $m=\operatorname{lcm}(r,s)$ and $n/m=\gcd(r,s)$. This gives the precise scope of [Bajnok's prediction, Conjecture 12 in Francis (2019)](https://peterefrancis.com/pdf/The%20Maximum%20Size%20of%20Weak%20%28k%2C%20l%29-Sum-Free%20Sets.pdf#page=7). It fails exactly in type II with $\gcd(r,s)>3$.

For example, Francis singles out $C_7\times C_{21}$ on page 11 of the same paper. Its order is 147 and its exponent is 21. It has no prime factor congruent to 2 modulo 3, but its order exceeds three times its exponent. The two maxima are therefore both 49. The separate Lean audit derives both the general failure criterion and this example from the exported theorem.

## The ordinary bound above density one third

Here is the descent used in the formal proof. For nonempty $U,V$ with $U+V\ne G$, minimize $|U+X|-|X|$ among nonempty $X$ with $U+X\ne G$. Let $t$ be the minimum. Choose a smallest minimizer $H$, translating so $0\in H$. Then $H$ is a subgroup.

To see this, $Y=-(G\setminus(U+H))$ is nonempty and $U+Y$ misses $-H$. Thus $|U+Y|-|Y|\le t$ and $|Y|\ge|H|$. Consequently $2|H|+t\le n$. For $h\in H$, the translate $H'=h+H$ meets $H$. The intersection is admissible, and
$$
 |U+(H\cup H')|+|U+(H\cap H')|\le 2(|H|+t).
$$
The second term is at least $|H\cap H'|+t$, so the first is strictly below $n$. Both sets are therefore admissible and both must minimize growth, by the same inequality. Minimal size forces $H'=H$. In particular
$$
 |U+H|+|V|\le|U+V|+|H|.
$$
In prime order this implies the three-set inequality used in the plane proof.

For ordinary sum-free $A$ put $a=|A|$. If $3a>n$, we claim some $d\mid n$ with $d\equiv2\pmod3$ satisfies $3ad\le(d+1)n$. At $3a=n+1$ take $d=n$. Otherwise apply the subgroup lemma with $U=V=A$. Since $|A+A|\le n-a$ we get a nontrivial proper subgroup $H$ for which the union $A+H$ of occupied cosets has fewer than $|H|$ holes.

There is some $x\in A$ outside $H$, since otherwise the disjoint sets $A$ and $x'+A$ for any $x'\in A$ would give $2a\le |H|\le n/2$. The image of $A$ in $G/H$ is ordinary sum-free. In fact, if three occupied cosets $i,j,i+j$ had $i\ne0$, translating coset $j$ by a fixed element of $A$ in coset $i$ gives $|H|$ disjoint pairs across distinct occupied cosets. Each pair must contain a hole. If the zero coset were occupied we could use $i=x+H$ and $j=0$ in the same argument. Both possibilities contradict the hole bound. The quotient has at least the original density, so induction proves the claim.

A divisor congruent to $2$ modulo $3$ has a prime factor in that residue class. Consequently in type II the density is at most $1/3$, and in type I the claim gives the first row since $p\le d$. Pulling back the open middle third from a cyclic quotient of prime order $p$ or 3 attains the respective bounds. For a weak but nonordinary set the three-translate argument gives $3a\le n+3$, sufficient for the type I bound and for $\widehat\mu\le n/3+1$ in type II.

## The type II obstruction

Suppose $|A|=n/3+1$ and $x,2x\in A$. The group has odd order. Neither 0 nor a nonzero element of order 2 can be in $A$. The three disjoint sets
$$
 A,\quad x+(A\setminus\{x\}),\quad 2x+(A\setminus\{x,2x\})
$$
partition the group. The last two cannot cover $4x$, so $4x\in A$, and repeating gives $8x\in A$. Unless $3x=0$, both $5x$ and $6x$ are forbidden. Coverage then forces $7x\in A$, so $x+7x=8x$ forces $6x=0$, hence $3x=0$ in odd order. This argument applies to every doubled pair. Each coset of $\langle x\rangle$ other than this subgroup has one representative in $A$, and $A$ contains $x,-x$ in the subgroup. Representatives in opposite nonzero cosets must sum to zero since the other possibilities are $\pm x\in A$. Hence $A=-A$.

Put $T=G[3]$. There are at most two opposite pairs from $T$ in $A$. Otherwise choose $y,z\in A\cap T$ outside $\{\pm x\}$, distinct up to sign. The elements $y+z$ and $y-z$ cannot lie in $A$. By coverage there are $u=y+z+p$, $v=y-z+q$ in $A$ for $p,q\in\{\pm x\}$. If $q=p$, then $u-v=-z\in A$ forces $u=-v$, hence $y=-p$. If $q=-p$, then $u+v=-y\in A$ forces $u=v$, hence $z=-p$. Both are impossible. Coverage now gives $|T|\le9$ since all its points lie in the span of $x$ and at most one other point.

Choose $f:G\to C_3$ with $a+f(a)x\in A$. For $a\notin T$ one has $f(-a)=-f(a)$ and $f(a+b)\ne f(a)+f(b)$ for every $b$. A sum of the selected representatives could only return to $A$ from a doubled pair, and its summand would lie in $T$.

Fix $t\in T$. The three successive increments of $f$ along $a,a+t,a-t,a$ for $a\notin T$ sum to zero and all avoid $f(t)$. They must be equal. This common increment is independent of $a$ outside $T$. Indeed, for $a,b\notin T$, the nonzero discrepancy $f(a+b)-f(a)-f(b)$ must avoid both signs of the difference of the increments, by using $(a+t,b-t)$ and $(a-t,b+t)$. Thus the increments coincide. Replace $f(t)$ on $T$ by this common increment to obtain $g$. If $T=G$ take $g=0$. Then
$$
 g(a+b)=g(a)+g(b)\quad\Longleftrightarrow\quad a\in T\ \text{or}\ b\in T\ \text{or}\ a+b\in T.
$$
Additivity in a torsion direction follows by telescoping, and the case $a+b\in T$ follows by oddness.

Lift $g(a)+g(b)-g(a+b)$ to $D(a,b)\in\{-1,0,1\}$. Its parity is the sum modulo two of the indicators of $a,b,a+b$ being outside $T$. Hence the cocycle discrepancy
$$
 D(a,b)+D(a+b,c)-D(a,b+c)-D(b,c)
$$
is even. It is divisible by three and has absolute value at most four, so vanishes. Set $k=m/3$ and $V(a)=\sum_{j=0}^{k-1}D(ja,a)$. The cocycle relation, summed over the $k$ additions, gives
$$
 V(a)+V(b)-V(a+b)=kD(a,b)-D(ka,kb)=kD(a,b).
$$
Thus $V\bmod k$ is a homomorphism to $C_k$ with kernel $T$. Indeed $|V|<k$ since the initial summand vanishes. If $V(a)=0\bmod k$, both $V(a)$ and $V(2a)$ are zero as integers. Hence $D(a,a)=0$, forcing $a\in T$ by oddness. Conversely $V$ vanishes on $T$. It follows that $n\le k|T|\le3m$.

Conversely, splitting off $C_m$ leaves a factor of odd order at most three. For $C_{3w}$ take the closed interval $[w,2w]$. For $C_3\times C_{3w}$ take the product of $C_3$ with the same interval and remove $(0,w),(0,2w)$. Only sums of identical endpoint indices can return to the interval. At an endpoint the two available distinct first coordinates sum to zero, which lands at a deleted point. Both constructions attain the extra element.
