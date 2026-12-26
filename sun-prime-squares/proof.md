# Prime-square coverage by shifted central binomial coefficients

## 1. Results

Let $C_i=\binom{2i}{i}$, and write $M(n)$ for the number of classes modulo $n$ missing from

$$
\{C_k+k: k\ge1,\quad 2k\le n^2+6\}.
$$

The first assertion of [Sun’s conjecture in OEIS A232898](https://oeis.org/A232898) is $M(n)=0$ for every positive integer $n$. This is equivalent to asking whether the first complete set of residues occurs by the stated cutoff, since increasing the cutoff preserves completeness.

**Theorem 1.** For every prime $p$,

$$
M(p^2)^4\le21000p^7.
$$

In particular $M(p^2)/p^2\to0$ as $p$ tends to infinity through primes. For every fixed $x\in\{0,\ldots,p-1\}$, at most $16((5p^3)^{1/4}+6)$ digits $y\in\{0,\ldots,p-1\}$ can give a missing class $x+py$.

For the next results suppose $p\ge43$ is prime and $h=(p-1)/2$. Work in $\mathbb F_p$ except where a modulus is specified. Put

$$
U_j=(2j+1)C_j,\qquad
Q_p=\{U_b/U_j:0\le b,j<h\}.
$$

Every $U_j$ here is nonzero. The upper endpoint for $j$ is strict, whereas $C_h$ is still nonzero.

**Theorem 2.** For any $0\le y\le h$ and $c\ne0$, the set

$$
S_{c,y}=\left\{\frac{d-y}{cC_d}: 0\le d\le h,\ d\ne y\right\}
$$

contains a nonzero square and satisfies $4|S_{c,y}|^2+5\ge p$. Multiplying $c$ by a nonsquare also shows that $S_{c,y}$ contains a nonsquare.

**Theorem 3.** Each of the following implies $M(p^2)=0$.

1. For $t=|\mathbb F_p^\times\setminus Q_p|$, one has $4t^2+5<p$.
2. Every nonzero square lies in $Q_p$.
3. The multiplicative order of $16$ modulo $p$ is $h$.

The third condition implies the second. All three are sufficient conditions. The proof below leaves open whether the first or second always holds, as well as the full conjecture.

## 2. A four-digit witness

Write the target class as $x+py$ with both digits in $[0,p-1]$. If $2x\ge p$ or $2y\ge p$, take

$$
k=p^2(p-1)+x+py.
$$

Doubling this integer causes a carry in one of the two low digits and another in the third. Kummer’s theorem gives $p^2\mid C_k$. We have $0<k<p^3$, so the original cutoff holds.

Henceforth $0\le x,y\le h$. Choose $0\le d\le h$ and $0\le b,j<h$. Set

$$
B=pb+p-1-j,\qquad k=p^2B+pd+x.
$$

These base-$p$ digits give exactly one carry on doubling, from the third digit into the fourth. They also give $1\le k<hp^3<p^4/2$. We claim

$$
U_j C_k\equiv-p\,U_b C_d C_x\pmod{p^2}. \tag{1}
$$

To see this, write $(pq+r)!=p^q q! L(q,r)$ with $0\le r<p$. The remaining product $L(q,r)$ runs over the integers up to $pq+r$ that are prime to $p$, so
$L(q,r)\equiv((p-1)!)^q r!\pmod p$. Since $2B=p(2b+1)+p-2-2j$,

$$
\frac{C_B}{p}\equiv
 U_b\frac{(p-1)!(p-2-2j)!}{((p-1-j)!)^2}
 \equiv-\frac{U_b}{U_j}\pmod p.
$$

The last step uses $(p-1-i)!\,i!\equiv(-1)^i(p-1)!\pmod p$. If $2r<p$ and $p\mid C_q$, the same factorial decomposition gives $C_{pq+r}\equiv C_q C_r\pmod{p^2}$. Appending $d$ and then $x$ proves (1). These digit identities use the p-adic lemmas of [@Cameron-Lyons](https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a232898.R1.H1.R1.H2.R1.lean) and the carry bound of [@ordinarybob](https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a232898.R1.H1.R1.lean).

Equation (1) shows that the desired class occurs if

$$
\frac{d-y}{C_x C_d}=\frac{U_b}{U_j}. \tag{2}
$$

Thus we only need $S_{C_x,y}\cap Q_p\ne\varnothing$. In particular, Theorem 2 gives the first two implications of Theorem 3 immediately.

## 3. How many distinct candidates are there?

Put $a_i=(i-y)/(cC_i)$. For every $0\le i<h$ such that $i,i+1\ne y$, write $a=a_i$ and $b=a_{i+1}$. The identity $(i+1)C_{i+1}=2(2i+1)C_i$ gives

$$
a(i+1)(i+1-y)-2b(2i+1)(i-y)=0.
$$

The leading and linear coefficients of this quadratic in $i$ are $a-4b$ and $(2-y)a-(2-4y)b$. Subtracting $(2-y)$ times the first from the second gives $6b\ne0$. Each ordered pair therefore occurs at most twice. There are at least $h-2$ eligible indices and at most $|S_{c,y}|^2$ ordered pairs. It follows that $p\le4|S_{c,y}|^2+5$. This also works if the set of candidate values is replaced by any superset.

## 4. A nonzero square among the candidates

Let $\chi$ denote the quadratic character of $\mathbb F_p$, extended by zero. Assume for a contradiction that $\chi((d-y)cC_d)=-1$ for all $d\ne y$ in the half-block. This is exactly the failure of the desired square assertion, since multiplying the candidate by $(cC_d)^2$ preserves its square class.

### 4.1. Two distinct reflected roots

First suppose $2y\ne h$. By Wilson’s theorem and the complementary factorial identity,

$$
\chi(C_d C_{h-d})
=\chi((2d)!(p-1-2d)!)=\chi(-1).
$$

Multiply the character assumptions at $d$ and $h-d$. For $d\ne y,h-y$, we obtain $\chi((d-y)(d-h+y))=1$. Let $A<B$ be $2y$ and $2(h-y)$ in increasing order. Both are even and $A+B=p-1$. Thus for $q(v)=(v-A)(v-B)$ the character is $+1$ at every even representative except the two roots.

The full character sum of $q$ is $-1$. Indeed, away from $B$ we may replace $q(v)$ by $(v-A)/(v-B)$, which takes every field value except 1 once. There are $h-1$ even nonroots and $h$ odd representatives. Consequently every odd representative must have character $-1$.

Now use the polynomial identity

$$
q(2v-A)q(2v-B)=4(2v-A-B)^2q(v). \tag{3}
$$

If $A>2$, take $v=1$. Both $2-A$ and $2-B$ have odd representatives after adding $p$. The left side of (3) has character $+1$, while the right has character $-1$.

If $A\le2$, take $v=4$. Then $8-A$ is an even nonroot and $8-B$ has an odd representative after adding $p$. This time the two characters are $-1$ and $+1$, respectively. The square factor in (3) is nonzero in both cases since $2v+1<p$. Both possibilities are impossible.

### 4.2. The middle shift

The remaining case is $4y+1=p$. Then $p\equiv1\pmod4$. Since $-y=1/4$ in the field, the assumption at $d=0$ gives $\chi(c)=-1$. For every other admissible $d$ it gives

$$
\chi(B_d)=1,\qquad B_d=(4d+1)C_d,\qquad 0\le d\le h,\ d\ne y.
$$

We prove by strong induction that all positive integers $q\le h$ have character $+1$. The following exact identities start the induction.

$$
\begin{aligned}
 B_2 B_5&=2\cdot378^2,\\
 B_5&=3\cdot42^2,\\
 B_2 B_4 B_{11} B_{12} B_{14}&=7\cdot297145100397600^2,\\
 B_2 B_4 B_5 B_6 B_{11} B_{12} B_{14}&=11\cdot2620819785506832000^2.
\end{aligned}
$$

All these indices are allowed. The only possible excluded indices among them at $p\ge43$ would give $p=45,49,57$, all composite.

Assume that all positive integers below $q$ have character $+1$. Whenever $r\equiv1\pmod4$, $0<r<p$ and $r<2q+1$, put $d=(r-1)/4$. Then $2d<q$, so $\chi(C_d)=\chi((2d)!)=1$. Using $B_d$ gives $\chi(r)=1$. This applies in particular to $q\equiv1\pmod4$. Multiples of 2 or 3 also follow by induction and the displayed identities.

It remains to treat $q\ge13$ with $q\equiv3\pmod4$ and $3\nmid q$. The preceding observation gives $\chi(q+2)=1$. The even numbers $q+1,q+3,q+5$ have character $+1$ by division by 2 and induction.

* If $q\equiv1\pmod3$, take $2d=q+3$. Then $4d+1=2q+7$ is divisible by 3 with quotient below $q$.
* If $q\equiv2\pmod3$, take $2d=q+5$. Then $4d+1=2q+11$ and $q+4$ are both divisible by 3 with quotients below $q$.

Both choices give $d\le h$ and $\chi(4d+1)=1$, hence $d\ne y$. From $\chi(B_d)=1$ we get $\chi((2d)!)=1$. All factors of this factorial except possibly $q$ have character $+1$, forcing $\chi(q)=1$ as well.

Finally, $-1$ is a square since $p\equiv1\pmod4$. Every nonzero element or its negative has a representative in $[1,h]$. The induction would make every nonzero element a square, a contradiction. This proves Theorem 2.

## 5. Reflected quotients

The identity $tU_t=(4t+2)U_{t-1}$ implies

$$
4\cdot16^j U_{h-1-j}=-C_h U_j,\qquad 0\le j<h. \tag{4}
$$

For $j=0$ this is $4U_{h-1}=2h C_h=-C_h$. The two sides of (4) have the same ratio at each successive step, by $2h=-1$ in the field. The product formula for $C_h=\binom{p-1}{h}$ gives $C_h=(-1)^h$.

If 16 has order $h$, then $h$ is odd. Otherwise $16^{h/2}=2^{p-1}=1$ by Fermat’s theorem. Equation (4) now gives $U_{h-1-j}/U_j=1/(4\cdot16^j)$. The powers of 16 form the whole subgroup of squares, since they are squares and there are $h$ of them. These ratios therefore cover the squares as well. This proves the last implication of Theorem 3.


## 6. The unconditional bound for each row

We now prove Theorem 1. The argument is independent of the quotient-set hypotheses. Assume $p\ge43$. Take $b=t$ and $j=t-1$ in (2). Then $U_b/U_j=4+2/t$. For every $0\le d\le h$, set

$$
A_d=C_x C_d,\qquad D_d=-2A_d,\qquad L_d=d-4A_d.
$$

With $0^{-1}=0$, a witness exists if the representative of $t_d=D_d/(y-L_d)$ lies in $[1,h-1]$. The weights $D_d$ are nonzero. All pairs $(D_d,L_d)$ are distinct because $L_d-2D_d=d$. We bound the number of $y$ for which every test fails.

### 6.1. An elementary complete-sum bound

Let $\psi(u)=\exp(2\pi i u/p)$ and

$$
K(a,b)=\sum_{z\in\mathbb F_p}\psi(az+b/z),\qquad b\ne0.
$$

Group the terms of $K(a,b)^2$ according to the sum $s$ of their two arguments. At $s=0$ the contribution has magnitude at most $p$. For $s\ne0$, substituting $z=sw$ gives $\psi(as)F(b/s)$, with

$$
F(u)=\sum_{w\in\mathbb F_p}\psi(uG(w)),\qquad
G(w)=w^{-1}+(1-w)^{-1}.
$$

Each fibre of $G$ has at most four elements. Outside $\{0,1\}$ one has $G(w)=1/(w(1-w))$, so two equal values have arguments that coincide or sum to one. Character orthogonality gives

$$
\sum_u |F(u)|^2=p\,|\{(v,w):G(v)=G(w)\}|\le4p^2.
$$

Cauchy–Schwarz over $s$ gives $|K(a,b)|^4\le p(p^2+4p^2)=5p^3$. Write $R=(5p^3)^{1/4}$.

### 6.2. Pairwise correlations

For distinct pairs $(a,s),(b,t)$ with nonzero weights, consider

$$
\sum_y\psi\left(\frac a{y-s}-\frac b{y-t}\right).
$$

When $s=t$, the sum is zero by orthogonality and the permutation $y\mapsto(y-s)^{-1}$. Otherwise $z=1+(t-s)/(y-t)$ permutes the field. Away from the two poles the phase argument is

$$
\frac{a+b}{t-s}-\frac b{t-s}z-\frac a{t-s}\frac1z.
$$

The complete sum with this new expression has magnitude at most $R$. The two exceptional terms change the sum by at most 4 in total. The same bound holds when both weights are doubled.

Put $N=h+1$ and $S_j(y)=\sum_{d=0}^h\psi(jt_d)$ for $j=1,2$. Expanding the square and using the diagonal contributions and these correlation bounds gives

$$
\sum_y|S_j(y)|^2\le Np+N^2(R+4)\le N^2(R+6).
$$

### 6.3. Detecting failure with two frequencies

For a representative $t\notin[1,h-1]$, write $u=\Im\psi(t)$. Then $-1\le u\le1/10$. Indeed, at the possible positive endpoint $h$ one has $u=\sin(\pi/p)<1/10$. Thus

$$
4\Re\psi(2t)-8\Im\psi(t)=4-8u^2-8u\ge3.
$$

On a failed row entry this inequality holds for every $d$, so $3N\le4|S_2(y)|+8|S_1(y)|$. Squaring yields $9N^2\le48|S_2(y)|^2+96|S_1(y)|^2$. Summation over the failures bounds their number by $16(R+6)$. For $p<43$ this row estimate is automatic.

Since the high units digits have no missing classes, $M(p^2)\le\lfloor(p+1)/2\rfloor\,16(R+6)$. For $p>21000$ one has $R\ge2000$ and the last bound is at most $(161/20)pR$. Taking fourth powers gives the stated bound because $5(161/20)^4<21000$. For $p\le21000$ the trivial estimate $M(p^2)\le p^2$ suffices.

## 7. What is still needed

For the square modulus it would suffice to prove that the quotient set omits fewer than $\sqrt{(p-5)/4}$ nonzero elements for every $p\ge43$. The stronger condition $Q_p=\mathbb F_p^\times$ has also been checked in the [finite experiment](README.md#finite-experiment) for primes through 100,000. The experiment neither proves a uniform bound on the required index differences nor rules out failures beyond that range. The case of prime moduli in the original question is a separate issue.
