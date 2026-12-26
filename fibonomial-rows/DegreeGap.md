# A factor-degree gap for positive Fibonomial rows

Keep the notation $P_{2m}, Q_m, w_j, \Phi_f$ of the [integer-root](README.md) and [dyadic](DyadicTriples.md) proofs. In particular $Q_m$ is monic integral of degree $m$, and $P_{2m}(X)=X^mQ_m(X+X^{-1})$. Set

$$
E=\lfloor(m+1)/3\rfloor,\qquad O=m-E,\qquad e=2^{v_2(E)}.
$$

We use $m\ge11$ throughout. The degree bounds and the three irreducibility criteria have Lean proofs. Verification instructions appear below.

**Theorem.** Suppose $3\nmid m$. In any nontrivial monic integral factorization $Q_m=fg$, after switching the names of the factors if needed, there are integers $u,v\ge0$ with

$$
\overline f(T)=T^u(T+1)^v\quad\text{in }\mathbb F_2[T],
\qquad 2e\mid u,\quad u\le E-e,\quad v\in\{0,O-1\},
\quad 2^{v_2(m)+1}\mid\deg f .
$$

In particular one factor has degree at most $E+1$. If the factors share the root $0$ modulo $2$, one has degree at most $E-e$. If they do not share it, the two degrees must be $O-1,E+1$ in some order.

**Consequences.** The polynomials $Q_m$ and $P_{2m}$ are irreducible over $\mathbb Q$ in each of the following cases.

1. $m>11$ is prime and $\operatorname{ord}_m(5)\ge(m-1)/2$.
2. $m>11$ is a prime of the form $3\cdot2^r-1$.
3. $m>11$ is a prime of the form $3\cdot2^r+1$ and $3\mid\operatorname{ord}_m(5)$.

The assumptions here are tests on an individual index. No assumption on the infinitude of prime values of an exponential expression is used.

## 1. Two general restrictions on factors

Let $R=\Phi_{Q_m}$, $F=\Phi_f$, $G=\Phi_g$, so that $R=FG$. Use a bar for reduction modulo two. The signed Lucas weights contain $E$ even entries, all $12$ modulo $16$. The rest are $1$ or $3$ modulo $8$. Each block of three has one entry of each kind. Thus $\overline R=\overline Q_m=T^E(T+1)^O$. Write $\overline F=\overline f=T^u(T+1)^v$ and $\overline G=T^{E-u}(T+1)^{O-v}$. Initially the order of the factors is arbitrary.

For any $j<m$, the product formula gives

$$
2R(w_j^2)=\prod_{k<m}(w_j+w_k)^2.
$$

None of the factors here is zero because the absolute values of the $w_j$ are distinct. Every odd prime dividing this expression divides a Lucas number. Indeed for $k\ge j$ we have $w_j+w_k=(-1)^k L_{j+k+1}L_{k-j}$ by the Lucas addition formula. The argument of Section 4 in the dyadic proof applies to the odd part of $F(w_j^2)$ even if $F(w_j^2)$ itself is even. Each prime $p\equiv1\pmod4$ in it is a square modulo $5$. Each prime $p\equiv3\pmod4$ occurs to an even exponent, as $F(w_j^2)$ is a sum of two squares. There is no factor $5$. Since $w_j\equiv1\pmod5$, we obtain

$$
F(1)^2\equiv(-1)^{v_2(F(w_j^2))}\pmod5 . \tag{1}
$$

In particular the parity on the right is independent of $j$.

We record a stronger degree consequence whenever the parity in (1) is even. By [the mod-five transformation](PrimeCriterion.md), the roots of the reduction of $Q_m$ modulo $5$ correspond bijectively, with multiplicities, to $z^m=3$ via $z=(1+2T)/(1-2T)$. This identity holds for every $m$. For the roots $\alpha$ of any one factor $f$, the product of the corresponding $z$ is $(-1)^{\deg f} f(2)/f(-2)$ in $\mathbb F_5$. This has the same square class as $F(1)=f(2)f(-2)$ modulo $5$.

Write $m=2^r b$ with $b$ odd. Every such $z$ has order with exact two-part $2^{r+2}$, since $3$ has order $4$. For an orbit of Frobenius of length $d$, the norm of $z$ to $\mathbb F_5$ is $z^{(5^d-1)/4}$. The identity $v_2(5^d-1)=2+v_2(d)$ shows first that $2^r\mid d$, and then that the norm is a nonsquare precisely when $d/2^r$ is odd. This identity follows directly by factoring out the odd part of $d$ and repeatedly using $5^k+1\equiv2\pmod4$. Multiplying over all Frobenius orbits, including their multiplicities, proves

$$
v_2(F(w_j^2))\equiv\frac{\deg f}{2^{v_2(m)}}\pmod2,\qquad
2^{v_2(m)}\mid\deg f. \tag{2}
$$

## 2. The even class

As in the dyadic proof, $\nu$ denotes the minimum $2$-adic valuation among the coefficients of a nonzero polynomial and a star denotes division by $2^\nu$. Substitution of a polynomial with nonconstant reduction preserves $\nu$.

Put $T=4+8Y$ in the identity $2R(T^2)=\prod_{j<m}(w_j+T)^2+\prod_{j<m}(w_j-T)^2$. Both products before squaring can be divided by $8^E$, with quotients $A,B$ reducing to $Y^E,(Y+1)^E$, respectively. Consequently

$$
H(X)=2^{-(6E-1)}R(16+64X)
$$

is integral and primitive at two, and

$$
H(Y+Y^2)=A(Y)^2+B(Y)^2,\qquad
\overline H(Y+Y^2)=(Y^E+(Y+1)^E)^2. \tag{3}
$$

In particular $\overline H(0)=1$ and $\deg\overline H=E-e$. To see the degree, write $E=e b$ with $b$ odd. Then $Y^b+(Y+1)^b$ has degree $b-1$ in characteristic two. Moreover $\overline H$ is a $2e$-th power. Indeed the polynomial $Y^b+(Y+1)^b$ is invariant under $Y\mapsto Y+1$ and hence belongs to $\mathbb F_2[Y+Y^2]$. One can write any polynomial uniquely as $A_0(Y+Y^2)+YB_0(Y+Y^2)$ by division by the monic relation $Y^2+Y=X$, and invariance forces $B_0=0$.

The normalized reductions of $F(16+64X)$ and $G(16+64X)$ are coprime. Otherwise after substitution of $Y+Y^2$ they have a common nonconstant irreducible factor $D$ modulo two. Choose a monic integral lift $\widetilde D$ and work in $\mathbb Z[Y]/(\widetilde D)$, a free abelian group. Both normalized factors are divisible by two there, so their product is divisible by four. But (3) makes $A+B$ divisible by two in this ring, with $B$ nonzero modulo two since $\overline A,\overline B$ are coprime. Thus $A^2+B^2\equiv2 B^2\not\equiv0\pmod4$, a contradiction.

The two content exponents are at most $6u$ and $6(E-u)$, by the coefficients of indices $u$ and $E-u$ in the translates. Their sum is $6E-1$. Choose $f$ to have the full exponent $6u$. Its normalized reduction has degree exactly $u$ and nonzero constant term, by (3). Since the two reduced factors are coprime, each is a $2e$-th power. This proves $2e\mid u$ and $u\le E-e$. Also $v_2(F(16))=6u$ is even, so by (2) the degree $u+v$ is a multiple of $2^{v_2(m)+1}$. In particular $v$ is even.

## 3. The two odd classes when $3\nmid m$

In this case $O=2k+1$ for some $k$, and the two odd residue classes have sizes $k,k+1$. Take $t$ to be an actual $w_j$ from the smaller class, and put $a=t^2$. Substitute $T=t+4Y$. In the product of the factors $w_i-T$, the $k$ entries in the same odd class give multiples of four with normalized reductions $Y$, and the $k+1$ entries in the other odd class give twice a unit. The product with plus signs instead has $k$ factors twice a unit and $k+1$ factors divisible by four with normalized reductions $1+Y$, since $1+3=4$ modulo eight. Thus

$$
J(X)=2^{-(6k+1)} R(a+8X),\qquad
J(tY+2Y^2)=C(Y)^2+4D(Y)^2,
$$

where $C,D$ are integral, $\overline C=Y^k$, $\overline D=(1+Y)^{k+1}$ and $C(0)=0$. Consequently $J$ is integral, $\overline J=X^{2k}$, and $v_2(J(0))=2$.

Let $\mu_F=\nu(F(a+8X))$ and $\mu_G=\nu(G(a+8X))$. The two deficits $3v-\mu_F$ and $3(O-v)-\mu_G$ are nonnegative and sum to $2$. If both were $1$, the two normalized reductions would have degrees at most $v-1$ and $O-v-1$, contradicting $\deg\overline J=O-1$. Hence both deficits are even and $\mu_F$ is even. Both normalized reductions are monomials since their product is $X^{O-1}$. If both had positive degree, the two normalized constant terms would each have valuation exactly $1$, because their product has valuation $2$. This would make $v_2(F(a))=\mu_F+1$ odd, contrary to (1) and $v_2(F(16))=6u$.

The normalized reduction of the first factor therefore has degree $0$ or $O-1$. Its degree is exactly $v$ or $v-1$ since the other factor has degree at most $O-v$ and their degrees sum to $O-1$. As $v$ is even and $O$ is odd, this proves $v=0$ or $v=O-1$.

If $v=0$ then $\deg f=u\le E-e$. Otherwise $\deg g=E-u+1\le E+1$. If both factors vanish at zero modulo two then $u\ge2e$, giving $\deg g\le E-e$ in the second case as well. Without a shared zero, $u=0$ because the other factor has zero multiplicity at least $e$. Nontriviality then gives the asserted degree pair.

## 4. Prime half-degrees

For prime $m>11$, $m\ne5$, the [prime criterion](PrimeCriterion.md) gives one linear factor modulo five, with all other irreducible degrees $d=\operatorname{ord}_m(5)$. Every nonconstant rational factor has degree at least $d$, since a factor of degree one is excluded by the integer-root theorem. As $E+1<(m-1)/2$, the degree gap proves the first consequence.

If $m=3\cdot2^r\pm1$ with $m>11$, then $E=e=2^r$, so $u=0$ and one factor would have degree $O-1$. Thus $d$ divides either $O-1$ or $O-2$, and also divides $m-1$.

* For $m=3E-1$, $d$ must divide $\gcd(3E-2,2E-2)$ or $\gcd(3E-2,2E-3)$. These divide $2$ and $5$, respectively. So $m$ divides $5^2-1=24$ or $5^5-1=4\cdot11\cdot71$. The only prime above $11$ here is $71$, which gives $E=24$.
* For $m=3E+1$ and $3\mid d$, divisibility by $d$ excludes $O-1=2E$ because $E$ is a power of two. The other possibility gives $d\mid\gcd(3E,2E-1)$, so $d\mid3$ and $m\mid124$. The only prime above $11$ here is $31$, which gives $E=10$.

These contradictions prove irreducibility for $Q_m$. The [quadratic norm criterion](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a010048.R2.H3.R1.H2.lean) gives the same result for $P_{2m}$. The full conjecture for unrestricted even degrees remains open in this argument.

## Verification and scope

The [norm calculation](FibStrongDegree.lean) and the [oriented degree profiles](FibFullProfile.lean) prove the divisibility in (2) and the resulting stronger restrictions. The formal proof of the degree sign uses a norm tower. The account above describes the equivalent Frobenius orbit argument. The [degree gap](FibDegreeGap.lean), [prime-degree obstruction](FibPrimeDegree.lean) and [two special prime families](FibPrimeFamilies.lean) are all checked over the integral half-polynomial. See the [axiom audit](FibStrongAudit.log).

The final statements about $P_{2m}$ are [positive_row_high_order, positive_row_minus and positive_row_plus](FibRowTheorem.lean). The [full recheck](recheck_row.py) uses the existing reciprocal criterion from Left to Solve and prints the [axioms of all four positive-row theorems](FibRowTheorem.log). Run the following commands from the repository root.

```sh
lake build FibonomialRows
python fibonomial-rows/recheck_row.py
```

The optional diagnostic `python -I fibonomial-rows/stress_degrees.py 310 5000` uses only the Python standard library. It checks local polynomial identities through 310 and explores compatibility of the local degree restrictions through 5000. Its [output](stress-310.log) describes elimination by the computational tests, which include tests on the factor degrees of the residual polynomials. The numerical count is separate from the theorems above and has no independent Lean certificate.

OpenAI Codex assisted with this research for @thesky1231.
