# A329369 with one missing binary digit

**[Read PDF](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0003-missing-binary-digit/MC-0003.pdf)** · [LaTeX](MC-0003.tex) · [Statement and sources](README.md) · [Lean proof](Proof.lean)

## Reading one binary digit

Use the notation of the [statement](README.md). Each positive input of the sequence recurrence calls only smaller arguments, so recursion gives a unique sequence. For $t=2^m(2z+1)$ the trailing-zero count is $m$.

Write $B_z(m)=a(2^m z)$. Appending a binary zero shifts $m$ up by one. For a one, the original recurrence gives

$$
B_{2z+1}(0)=B_z(0),\qquad
B_{2z+1}(m+1)=B_{2z+1}(m)+B_z(m+1)+B_{4z+1}(m).
$$

If $B_z(m)=\sum_i c_i i^m$, the corresponding coefficients for $B_{2z+1}$ are $i(c_{i-1}-c_i)$ with zero boundary coefficients. Indeed write $D(c)_i=i(c_{i-1}-c_i)$ and $(Ic)_i=ic_i$. For finite rows supported on positive indices, summation gives $\sum_i D(c)_i=\sum_i c_i$. The identity $iD(c)_i=D(c)_i+ic_i+D(Ic)_i$ then proves the recurrence by induction on $m$ simultaneously for all such blocks. The shifted row $Ic$ represents $B_{2z}$. Writing $c_i=(-1)^{d-i}i!f(i)$ on a row of length $d$ now gives the update explicitly.

$$
D(c)_i=(-1)^{d+1-i}i!\big(f(i-1)+if(i)\big).
$$

The binary digits of $2^n-2^p-1$ are $r-1$ ones, a zero and $p$ ones. The constant $B_0=1$ corresponds to the single coefficient $S(1,1)=1$. By the Stirling recurrence the first run produces $S(r,i)$. The zero multiplies by $i$. The final ones give $f_p$.

## Recovering the proposed expression

For $j\le i$ set $H_{p,j}(i)=\sum_{k=0}^j(-1)^k\binom jk(i-k)^p/j!$. Its recurrence is $H_{p+1,j}(i)=iH_{p,j}(i)+H_{p,j-1}(i-1)$ with the second term omitted for $j=0$. Expanding the row update therefore gives

$$
f_p(i)=\sum_{j=0}^{p}(i-j)S(r,i-j)H_{p,j}(i),
$$

where terms with $j>i$ vanish. Split $i-j=(i-p+1)+(p-j-1)$. The first contribution is $(i-p+1)S(n,i)$. The second has a zero term at $j=p-1$ and contributes $-S(r,i-p)$ at $j=p$. The remaining terms give

$$
f_p(i)=(i-p+1)S(n,i)-S(r,i-p)
+\sum_{j=0}^{p-2}(p-j-1)S(r,i-j)H_{p,j}(i).
$$

Here a negative Stirling index gives zero, so terms with $j>i$ can be omitted. The sum is empty at $p=1$. To see why the first contribution uses $S(n,i)$, apply the same $p$ updates to the unweighted row $S(r,i)$. Each update raises its first index by one. Also $H_{p,p}(i)=1$ for $i\ge p$ by the recurrence, starting with $H_{0,0}=1$.

Substituting into the signed factorial sum gives the requested expression. The recurrence for $H$ follows by splitting $(i-k)^{p+1}$ into $(i-k)^p(i-k)$ and using $k\binom jk=j\binom{j-1}{k-1}$. It also shows that division by $j!$ is exact.

## Lean declarations

The namespace `MissingDigit` contains `source_exists` and `source_unique` for the sequence, `mo434911_compact` for the division-free version and `mo434911` for the original formula. The lemma `dif_weighted` justifies the integer divisions.
