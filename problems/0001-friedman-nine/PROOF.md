# Friedman’s nine-cell sum-product polyomino

**[Read PDF](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0001-friedman-nine/MC-0001.pdf)** · [LaTeX](MC-0001.tex) · [Statement and sources](README.md) · [Lean proof](Proof.lean)

## A family attaining the bounds

Read the occupied cells from the statement by rows as $(a,b)$, $(c,d)$, $(e,f,g)$ and $(h,i)$. Thus the column products are $ac,bde,fh,gi$. For each integer $u\ge0$ use the following polynomials.

| Cell | Value |
| --- | --- |
| $a$ | $567u^2+1086u+520$ |
| $b$ | $27u+26$ |
| $c$ | $126u^2+252u+126$ |
| $d$ | $441u^2+861u+420$ |
| $e$ | $6u+6$ |
| $f$ | $378u^2+738u+360$ |
| $g$ | $189u^2+369u+180$ |
| $h$ | $189u^2+371u+182$ |
| $i$ | $378u^2+742u+364$ |

Expansion gives equal products and a common sum $567u^2+1113u+546$. Comparing coefficients gives $e<b<c<g<h<f<i<d<a$. At $u=0$ this recovers the displayed filling. The sum grows without bound.

## Reducing an arbitrary filling

Write $S$ and $P$ for the sum and product. Expanding $(S-b)(S-d)=bde$ and using $Sfg=(h+i)fg=P(f+g)$ gives

$$
S(b+d)+bde=S^2+bd,\qquad Sfg+bde^2=Sbde.
$$

Modulo $S$, the first identity gives $bd\equiv bde$ and the second gives $bde^2\equiv0$. Hence $bd\equiv bde\equiv bde^2\equiv0$. Write $bd=Sv$ with $v>0$. Dividing the first identity by $S$ gives $b+d=S+v-ev$.

Write $h=t\ell$ and $i=tm$ with $\ell,m$ coprime. Since $fh=gi$, we have $f=nm$ and $g=n\ell$ for a positive integer $n$. Put $L=\ell+m$. The row sums give $e=(t-n)L$, so $j=t-n>0$. Cancelling $t$ in $fh=bde$ now gives

$$
n\ell m=L^2jv.
$$

Since $L$ is coprime to $\ell m$, write $n=L^2N$. Then $N\ell m=jv$, $S=(n+j)L$ and $P=(n+j)n\ell m$.

## Exhaustive finite check

Distinctness of $h,i$ forces $\ell\ne m$, hence $L\ge3$. For $n\ge256$ we have $S\ge768$ and $P\ge65536$. Any improvement in either bound therefore lies in the ranges

$$
3\le L\le15,\quad 1\le\ell<L,\quad m=L-\ell,\quad
1\le N\le\lfloor255/L^2\rfloor,\quad j\mid N\ell m,\quad j>0.
$$

For each tuple compute $v=N\ell m/j$ and $T=S+v-jLv$. A genuine filling requires $T=b+d$ and $bd=Sv$, hence $T^2-4Sv=(b-d)^2$. The kernel computation in `nineFinite` checks this necessary square condition over a superset of the ranges above. No tuple improving either bound passes it. The lemma `nineBounds` proves coverage, and `friedmanNine` combines minimality with the witness and unbounded family.
