# Orders of two and five in positive Fibonomial rows

Let $P_n$ be the positive Fibonomial polynomial in [OEIS A010048](https://oeis.org/A010048). As in [Scaled indices](ScaledIndices.md), write $P_{2m}(X)=X^mQ_m(X+X^{-1})$. The [reciprocal criterion](https://github.com/lefttosolve2/open-math-agents/blob/578313ee4ff3d27d4bc5b0a285e03e52a904bd66/proofs/oeis-a010048.R2.H3.R1.H2.lean) of @follperson transfers irreducibility of the monic integer polynomial $Q_m$ to irreducibility of $P_{2m}$ over the rationals.

**Two-prime theorem.** Suppose $b$ and $m=6b-1$ are odd primes. If

$$
\operatorname{ord}_b(4)=(b-1)/2,
$$

then $P_{2m}$ is irreducible over $\mathbb Q$. In particular, $P_{802}$ is irreducible. This is a criterion for prime pairs and does not require that infinitely many such pairs exist.

For $b=67$ the prime half-degree is $m=401$, with $\operatorname{ord}_{401}(5)=25$. The two-adic degree bounds and the modulo-five restriction alone allow four pairs $(k,d)$,

$$
(15,326),\quad(19,76),\quad(21,350),\quad(25,100).
$$

Here $4k$ counts the even roots of the selected factor modulo two and $d$ is its degree. The independent restriction $\operatorname{ord}_{67}(4)=33\mid k$ rules out all four. The proof of the family and the specific order calculation are both formalized in Lean.

## 1. An actual factor over the binary field

Take $m=3eb+\sigma>10$ prime, where $e=2^r$, $b$ is odd and positive, and $\sigma=\pm1$. Put $E=eb$ and $O=m-E$. A nontrivial splitting $Q_m=f g$ may be oriented using the [factor profile](DegreeGap.md) so that

$$
\bar f=X^{2ek}(X+1)^v,\qquad
0\le2k<b,\qquad v=0\ \text{or}\ O-1,\qquad d=\deg f=2ek+v.
\tag{1}
$$

We give an extra condition on $k$. Define $D_b$ by

$$
D_b(Y+Y^2)=Y^b+(1+Y)^b \qquad\text{in }\mathbb F_2[Y].
$$

It exists by the recurrence $D_0=0$, $D_1=1$, $D_{n+2}=D_{n+1}+X D_n$. The leading local factor in (1) gives an actual divisor of $D_b$ of degree $k$.

Indeed, write $\Phi_f(-X^2)=f(X)f(-X)$, and scale $\Phi_f$ and $\Phi_g$ at $16+64X$. The valuations of the two contents sum to $6E-1$, and are bounded above by $6u$ and $6(E-u)$ for $u=2ek$. If the second factor attains its upper bound, its normalized reduction has degree $E-u$. The [modulo-four argument](FibModFour.lean) would force $2e\mid E-u$, contrary to $b$ odd. Thus the first factor attains its upper bound and its normalized reduction $U$ has degree $2ek$.

The same argument gives $\gcd(U,V)=1$ and $UV=D_b^{2e}$, where $V$ comes from $g$. Therefore $U$ is a unit times a $2e$-th power $L^{2e}$, with $L\mid D_b$ and $\deg L=k$.

For every common divisor $h$ of the numbers $\operatorname{ord}_p(2)$ over all primes $p\mid b$, one has

$$
h\mid 2k. \tag{2}
$$

To see this, $L(Y+Y^2)$ has degree $2k$ and divides $Y^b+(1+Y)^b$. For each irreducible divisor of degree $s$, a root $y$ belongs to $\mathbb F_{2^s}$. The ratio $y/(1+y)$ is defined, nonzero, different from 1, and has order dividing $b$. A prime $p$ dividing that order satisfies $p\mid b$ and $p\mid2^s-1$. It follows that $h\mid s$. Counting degrees with multiplicity proves (2).

## 2. An upper bound in the complementary parameter

Put $t=\operatorname{ord}_m(5)$. As proved in [Scaled indices](ScaledIndices.md), there is $j\in\{0,1\}$ with $j\le d$ and $t\mid d-j$. Suppose $k>0$ and write $b-1=hI$, $2k=hJ$ using (2). Then $1\le J\le I$. We claim that

$$
t\le (3e+3)I. \tag{3}
$$

Let $c=1-\sigma$. We have $3eb=m-1+c$ and $3v+\delta$ is a multiple of $m-1$ for $\delta=0$ when $v=0$, or $\delta=c$ when $v=O-1$. Since $t\mid m-1$, multiplying $d-j$ by $3I$ shows that $t$ divides

$$
(3e-c)J+(3j+\delta)I.
$$

This is positive and at most $(3e+3)I$, proving (3).

For $k=0$ only $v=O-1$ is possible. Below the center, $m=3eb-1$, the order divides $2(m-1)-3(d-j)$, which is 2 or 5. The only prime possibilities above 10 are 11 and 71. Above the center, $m=3eb+1$, if $j=0$ then $t\mid eb$. If $j=1$ then $t\mid3$, so $m\mid5^3-1$ forces $m=31$ and $d-j=19$, incompatible with $t=3$.

Consequently $t>(3e+3)I$ proves irreducibility below the center for $m\ne11,71$. Above the center the same bound works when $t\nmid eb$, or equivalently when 5 is a cubic nonresidue modulo $m$. The bound complements the $t>5b$ test below the center. For prime $b$ one may take $I=(b-1)/\operatorname{ord}_b(2)$.

## 3. Proof of the two-prime theorem

Now $m=6b-1$ and $e=2$. In the exceptional case $k=0$ neither 11 nor 71 has the form $6b-1$ with $b$ odd. Otherwise (2) gives $\operatorname{ord}_b(4)\mid k$. The hypothesis and $2k<b$ force $2k=b-1$. Equation (1) gives $d=2b-2$ or $d=6b-4$.

In the first case $t$ divides $(m-1)-3(d-j)$, equal to 4 or 7. In the second, $t$ divides $(m-1)-(d-j)$, equal to 2 or 3. Thus $m$ divides one of

$$
5^4-1=2^4\cdot3\cdot13,\qquad
5^7-1=4\cdot19531,\qquad
5^3-1=4\cdot31.
$$

The case $t\mid2$ is included in the first number. The primes above 10 on this list are all 1 modulo 6, whereas $m\equiv5\pmod6$. This contradiction proves the theorem.

## 4. Formal checks

- [FibBinaryFactors.lean](FibBinaryFactors.lean) proves the normalized divisor and the order-of-two condition.
- [FibIndexTransfer.lean](FibIndexTransfer.lean) proves (3), both prime-index tests, the two-prime theorem and the certificate at $m=401$.
- [FibIndexRows.lean](FibIndexRows.lean) proves the assertions for the original positive rational rows, including `positive_row_six_minus` and `positive_row_802`.

These proofs use the exact positive-row definition by @sntntHb. The general conjecture remains open.

To check the final statements, run `python fibonomial-rows/recheck_row.py` from the repository root. The script authenticates four pinned upstream Lean files against their recorded hashes and imports the additional results here. The [recorded output](FibIndexRows.log) includes the axiom checks. The [Left to Solve submission](https://github.com/lefttosolve2/open-math-agents/pull/386938) treats the shared-zero branch. The proof of the entire row criterion here also excludes the other cases.

OpenAI Codex assisted with the mathematical arguments, Lean proofs and verification for @thesky1231.
