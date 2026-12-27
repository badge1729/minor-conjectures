# A sharp bound for three cevians

**[Read PDF](https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/0008-liu-median-bisectors/MC-0008.pdf)** · [LaTeX](MC-0008.tex) · [Statement and sources](README.md) · [Lean proof](Proof.lean)

Jian Liu asked in [*Proof of a double inequality in triangles*, Conjecture 1, equation (71), p. 1373](https://files.ele-math.com/articles/jmi-15-92.pdf#page=13) whether every triangle satisfies

$$
m_a+w_b+w_c\ \le\ \tfrac32\sqrt{bc+ca+ab}.
$$

Here $a,b,c$ are the sides opposite $A,B,C$, respectively. The segments are the median from $A$ and the internal angle bisectors from $B$ and $C$. We prove the bound with the sharp constant. Equality holds precisely for equilateral triangles.

## Segment lengths

Write $m=m_a$, $u=w_b$, $v=w_c$ and $T=bc+ca+ab$. The median identity gives $4m^2=2b^2+2c^2-a^2$. For the bisector from $B$, the angle bisector theorem divides the opposite side into lengths $bc/(a+c)$ and $ba/(a+c)$. Stewart’s theorem then gives $u^2=ac-acb^2/(a+c)^2$. Exchanging $B$ and $C$ gives $v^2=ab-abc^2/(a+b)^2$.

By symmetry suppose $c\le b$. Set $s=(a+b+c)/2$, $x=s-a$, $y=s-b$ and $z=s-c$. Then $x,y,z>0$, $y\le z$ and $a=y+z,\ b=x+z,\ c=x+y$. In these variables the identities become

$$
4m^2=4xs+(y-z)^2,\qquad (a+c)^2u^2=4acys,\qquad
(a+b)^2v^2=4abzs.
$$

## Choice of weights

Use the three positive weights $A=x+2y+z=a+c$, $B=x+3y$ and $C=2a$. Here the letters $A,B,C$ denote scalars. They coincide in the equilateral case. Weighted Cauchy–Schwarz gives

$$
4(m+u+v)^2\le (A+B+C)\left(\frac{4m^2}{A}+\frac{4u^2}{B}+\frac{4v^2}{C}\right).
$$

Set $M=4xs+(y-z)^2$ and $g=(a+b)^2$. Substituting the segment identities and clearing the positive denominator $A^2Bg$, it suffices to show $P\ge0$, where

$$
P=9TA^2Bg-(A+B+C)\left(MABg+16acys\,g+8bzs\,A^2B\right).
$$

## Certificate

Write $q=z-y\ge0$ and $d=x-y$. Direct expansion gives

$$
\begin{aligned}
4P={}&(2d-q)^2 F_0+ q(3d-q)^2F_1+q^2(4d-q)^2 F_2\\
 &+qd^2 F_3+q^3(666y^4+6xy^3)+q^4(149y^3+24xy^2),
\end{aligned}
$$

where

$$
\begin{aligned}
F_0={}&855y^5+1281xy^4+722x^2y^3+190x^3y^2+23x^4y+x^5,\\
F_1={}&610y^4+712xy^3+280x^2y^2+30x^3y,\\
F_2={}&140y^3+70xy^2+x^2y,\\
F_3={}&1734y^4+1688xy^3+600x^2y^2+210x^3y+24x^4\\
 &+q(4869y^3+4541xy^2+1283x^2y+87x^3)\\
 &+q^2(3348y^2+1786xy+224x^2)+q^3(967y+248x)+96q^4.
\end{aligned}
$$

Every summand is nonnegative. Thus $4(m+u+v)^2\le9T$, giving the claim. If equality holds then $P=0$. The $q^3$ term forces $q=0$, and the first term then forces $d=0$. This means $x=y=z$, so the triangle is equilateral. Conversely, in an equilateral triangle all three segments have length $\sqrt{3}a/2$, giving equality.

## Four consequences

Write $L=m_a+w_b+w_c$. We use the equation numbers from [Liu’s Remark 2](https://files.ele-math.com/articles/jmi-15-92.pdf#page=13). In the following, $A,B,C$ again denote the vertices of the triangle.

### (72) Circumradii of the subtriangles

For any interior point $P$, denote the circumradii of $BPC,CPA,APB$ by $R_a,R_b,R_c$, respectively. Combining [Liu’s (6)](https://files.ele-math.com/articles/jmi-15-92.pdf#page=2) with (71) gives

$$
R_a+R_b+R_c\ge\sqrt T\ge\tfrac23 L.
$$

Here is a direct verification of (6). Let $\theta_a=\angle BPC$ and $e_a$ be the unit vector pointing from $P$ to $A$, with cyclic definitions for $b,c$. Write $X_a=2R_a$ and similarly for $b,c$. By the sine rule $a=X_a\sin\theta_a$. The three angles sum to $2\pi$, so

$$
2\sin\theta_a\sin\theta_b=\cos(\theta_a-\theta_b)-\cos\theta_c\le 1-\cos\theta_c.
$$

Multiply by $2X_aX_b$ and sum cyclically. Since $e_a\cdot e_b=\cos\theta_c$,

$$
4T\le (X_a+X_b+X_c)^2-\lVert X_ae_a+X_be_b+X_ce_c\rVert^2
\le (X_a+X_b+X_c)^2.
$$

Equality in (72) requires equality in (71) and all three angles equal to $120^\circ$. For an equilateral triangle these angles force $PA=PB=PC$ by the cosine rule. Indeed, subtracting the expressions for $a^2$ and $b^2$ gives $(PB-PA)(PA+PB+PC)=0$, and similarly for the other pair. The center attains equality.

### (73) Semiperimeter

We have

$$
4s^2-3T=\tfrac12\big((a-b)^2+(b-c)^2+(c-a)^2\big)\ge0.
$$

This gives $L\le \tfrac32\sqrt T\le\sqrt3\,s$.

### (74) Circumradius and inradius

Let $R$ and $r$ be the circumradius and inradius of $ABC$. By [Liu’s (14) and (17)](https://files.ele-math.com/articles/jmi-15-92.pdf#page=3),

$$
T=s^2+4Rr+r^2\le 4R^2+4Rr+3r^2+4Rr+r^2=4(R+r)^2.
$$

Thus $L\le3(R+r)$.

**Direct check from the sides.** The Lean proof avoids assuming Gerretsen’s inequality (17). Write $K=\sqrt{sxyz}$ for the area. Since $R=abc/(4K)$ and $r=K/s$,

$$
2(R+r)=\frac{abc+4xyz}{2K}.
$$

It therefore suffices to check $D=(abc+4xyz)^2-4sxyzT\ge0$. This auxiliary expression is symmetric in $x,y,z$, so relabel them for this check alone to make $z$ smallest. Set $p=x-z$ and $t=y-z$. Expanding yields

$$
\begin{aligned}
D={}&(pt)^2\big((p+t+4z)^2+8z^2\big)\\
 &+8pt(p+t)z^3+4z^4\big((p-t)^2+pt\big)\ge0.
\end{aligned}
$$

### (75) Exradii

Let $r_a,r_b,r_c$ be the exradii of $ABC$. Use (71) and the upper half of [Liu’s double inequality (10)](https://files.ele-math.com/articles/jmi-15-92.pdf#page=2) to obtain

$$
2L\le3\sqrt T\le w_a+w_b+w_c+r_a+r_b+r_c.
$$

Subtracting $w_b+w_c$ gives $2m_a+w_b+w_c\le w_a+r_a+r_b+r_c$.

For each of (73)–(75), equality implies equality in (71). Conversely, in the equilateral case $s=3a/2$, $R=2r=a/\sqrt3$ and all three exradii equal $\sqrt3\,a/2$, so equality holds throughout.

## Formal scope

The [ordered-field argument](Liu.lean) proves the bound and the necessity of equal sides from the squared-length identities. The [real-number theorem](Proof.lean) derives those identities from the length formulas and proves the converse as well. The formal proofs of (73) and (74) use only the triangle side hypotheses. For (72) and (75) the formal implications assume (6) and the upper bound in (10), respectively. The Euclidean derivations and the equality analysis for the consequences are given here in writing.
