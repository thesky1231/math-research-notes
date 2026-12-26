# A joint bound for the missing classes

This supplement sharpens the estimate obtained by adding the separate rows in [the earlier note](proof.md). Its proof uses [JointBound.lean](JointBound.lean), which imports [A232898.lean](A232898.lean).

Write $C_i=\binom{2i}{i}$ and let $M(p^2)$ be the number of classes modulo $p^2$ missed by $C_k+k$ for $1\le k$ and $2k\le p^4+6$. The first assertion in [OEIS A232898](https://oeis.org/A232898) predicts zero missing classes.

**Theorem.** For every prime $p$,

$$
M(p^2)^{12}\le19^{12}p^{19}.
$$

Equivalently the omitted proportion is at most $19p^{-5/12}$. No assertion of full coverage follows from this bound.

## Counting pairs in the plane

Assume $p\ge43$, let $h=(p-1)/2$, and work over $\mathbb F_p$. Use coordinates $(c,y)$ and consider the lines

$$
y=d-c C_d(4+2/t),\qquad
0\le d\le h,\quad 1\le t<h.
$$

If the class $x+py$ is omitted with $0\le x,y<p$, the previous digit argument forces $x\le h$. The point $(C_x,y)$ lies on none of these lines. Indeed any such incidence gives a witness with base-$p$ digits $x,d,p-t,t$, from least to most significant.

There are $L=(h+1)(h-1)$ distinct lines. The intercept determines $d$ and the slope then determines $t$, since $C_d\ne0$. If $E$ points are outside the union and $r(P)$ counts the lines through a point, then

$$
\sum_P r(P)=pL,\qquad
\sum_P r(P)^2\le pL+L(L-1).
$$

The second inequality counts ordered pairs of lines. Distinct lines meet in at most one point. Cauchy–Schwarz gives $(pL)^2\le(p^2-E)L(p+L)$, hence $EL\le p^3$. As $5L\ge p^2$, we obtain $E\le5p$.

## Controlling repeated multipliers

The map $x\mapsto C_x$ can repeat values. Fix a positive integer $K$. Call $x\le h$ close if $C_{x+d}=C_x$ for some $1\le d<K$ with $x+d\le h$. For each such gap the recurrence for $C_i$ gives a polynomial equation

$$
\prod_{j=0}^{d-1}(4(X+j)+2)-\prod_{j=0}^{d-1}(X+j+1)=0.
$$

Its degree is at most $d$. It is nonzero because the second product vanishes at $X=-1$ and the first does not when $2d<p$. Thus fewer than $K^2$ low digits are close. This is the short-gap method for multiplicities of factorial residues, as in [Garaev, Luca and Shparlinski, Theorem 12](https://arxiv.org/abs/math/0403422), applied to the central binomial recurrence.

The row estimate in the earlier note bounds the contribution of close digits by $16K^2((5p^3)^{1/4}+6)$. Among the remaining low digits the map

$$
x+py \longmapsto ((C_x,y),\lfloor x/K\rfloor)
$$

is injective on omitted classes. Two different low digits in the same block with the same multiplier would make the smaller one close. The first component takes at most $E$ values. Thus, uniformly in $K\ge1$,

$$
M(p^2)\le16K^2((5p^3)^{1/4}+6)+5p(\lfloor p/K\rfloor+1).
$$

## Choosing the gap

Put $u=p^{1/12}$. If $u\le9/5$, then $u^5\le19$ and $M(p^2)\le p^2=u^{24}\le19u^{19}$. Otherwise $p\ge43$. Take $K=\lceil u^5/2\rceil$. From $u^5\ge18$, $u^7\ge10$ and $u^9\ge96$ we have

$$
K\le(5/9)u^5,\quad p/K+1\le(21/10)u^7,\quad
16((5p^3)^{1/4}+6)\le25u^9.
$$

Consequently $M(p^2)\le(25(5/9)^2+5(21/10))u^{19}<19u^{19}$.

## Verification

From the repository root run `lake build SunPrimeSquares` and then `lake env lean sun-prime-squares/AuditJoint.lean`.

[The audit](joint_audit.txt) records the theorem statement and checks the axioms of the main result and its supporting lemmas.
