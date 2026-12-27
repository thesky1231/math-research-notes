# Scaled dyadic indices for positive Fibonomial polynomials

Write $P_n(X)=\sum_{k=0}^n c(n,k)X^k$ with the positive Fibonomial coefficients of [OEIS A010048](https://oeis.org/A010048), and $P_{2m}(X)=X^mQ_m(X+X^{-1})$. We use $m>10$. Our conclusions of irreducibility are for $Q_m$ over $\mathbb Z$. They imply the corresponding statements for $P_{2m}$ over $\mathbb Q$ by Gauss's lemma and the [reciprocal criterion](https://github.com/lefttosolve2/open-math-agents/blob/578313ee4ff3d27d4bc5b0a285e03e52a904bd66/proofs/oeis-a010048.R2.H3.R1.H2.lean) of @follperson.

Throughout the note,

$$
m=3 e b+\sigma,\qquad e=2^r,\qquad b>0,\qquad \sigma\in\{-1,1\}.
$$

The criteria below apply to every qualifying index. No infinitude of primes of a prescribed form is assumed.

## 1. A prime divisor of the half-degree

Let $m=ap$ where $p>10$ is prime and $a\ge1$. Put $c=a-\sigma$ and $t=\operatorname{ord}_p(5)$.

**Theorem.** Assume $\gcd(2c,b)=1$. Either of the bounds

$$
t>3b(a+2),\qquad r\ge8b(a+2) \tag{1}
$$

suffices for the following conclusion. If $Q_m=f g$ is a nontrivial splitting then $p\equiv1\pmod3$. One of $f,g$ has odd constant term and degree $m-eb-1$. In particular $p\equiv2\pmod3$ gives irreducibility.

For example $959=7\cdot137=3\cdot2^6\cdot5-1$ has $t=136>135$. The other sign occurs at $2305=5\cdot461=3\cdot2^8\cdot3+1$ with $t=115>63$. These certify the positive rows of degree $1918$ and $4610$. For odd $b$, the coprimality assumption is automatic when $(a,\sigma)=(7,-1)$ or $(5,1)$. In both instances any prime $p=m/a$ has residue 2 modulo 3.

### Proof

For any integral factor of degree $d$ in a splitting of $Q_m$ there is an integer $j$ such that

$$
0\le j\le\min(a,d),\qquad d\equiv j\pmod t. \tag{2}
$$

Indeed, reducing modulo 5 preserves all degrees by monicity. The Lucas recurrence gives the [modulo-five projection](FibDegreeParity.lean)

$$
\overline{Q_m}\mid (X-2)^m-3(-1)^m(X+2)^m.
$$

Since $p$ is odd, choose $z\in\mathbb F_5^\times$ with $z^p=3(-1)^m$. Set $U=(X-2)^a$ and $V=z(X+2)^a$. Separate $U^p-V^p$ into $U-V$ of degree at most $a$ and the geometric sum. The first factor is nonzero by evaluation at $-2$. In the residue field of each irreducible divisor of the geometric sum, $U/V$ has exact order $p$. The denominator is nonzero by coprimality, and $U=V$ would give $pV^{p-1}=0$. Thus every such divisor has degree divisible by $t$. Counting degrees with multiplicities proves (2), even if $p\mid a$ or $5\mid m$.

By the [factor profile](DegreeGap.md), orient a nontrivial splitting so that $f$ has degree $d$ of one of the following forms, with $0\le 2k<b$,

$$
\begin{array}{c|c|c}
 d & x & \delta\\ \hline
 2ek & k & 0\\
 2ek + (m-eb-1) & k+b & 1-\sigma
\end{array}
$$

Here $\bar f=X^{2ek}(X+1)^{d-2ek}$ over $\mathbb F_2$. In both cases $d+\delta=2ex$ with $0<2x<3b$. Since $t\mid p-1$, we have $3eb\equiv c\pmod t$. Multiply the degree identity by $3b$ and apply (2) to get

$$
3b(j+\delta)\equiv2cx\pmod t.
$$

Both sides are nonnegative and at most $3b(a+2)$. The first bound in (1) makes the congruence an equality. Consequently $b\mid x$ by coprimality. This forces $x=b$, which is the second case with $k=0$. The claimed constant term and degree follow, and the equality becomes $3(j+\delta)=2c$. Hence $3\mid c$, so $a\equiv\sigma\pmod3$. Since $ap\equiv\sigma\pmod3$, this forces $p\equiv1\pmod3$.

For the second bound in (1), put $u=b(a+2)$. Then $a<u<2^u$ and

$$
a5^{3u}< (2\cdot5^3)^u < 2^{8u}\le2^r\le m=ap.
$$

Thus $p>5^{3u}$. Since $p\mid5^t-1$, we have $t>3u$, as required.

## 2. Sharper criteria at prime half-degrees

Suppose now that $m$ itself is prime and put $t=\operatorname{ord}_m(5)$. Then $j$ in (2) is 0 or 1.

**Minus sign.** If $m=3eb-1$ and $Q_m$ is reducible, some $k$ with $0\le2k<b$ must satisfy

$$
t\mid2b-4k\quad\text{or}\quad t\mid5b-4k
\quad\text{or}\quad
\big(k>0\ \text{and}\ (t\mid4k\ \text{or}\ t\mid3b-4k)\big). \tag{3}
$$

This is the same congruence as above, using $c=2$ and both rows of the table. Every displayed multiple is positive and at most $5b$. Thus $t>5b$ suffices for irreducibility. For odd $b$ and even $t$ the bound $t>2b$ suffices, since two candidates are odd. For arbitrary $b$, $r\ge12b$ suffices because $2^{12}>5^5$ and $m>2^r$.

**Finite corollary.** Every prime $m=3\cdot2^r b-1>10$ with odd $b\le43$ and $m\notin\{11,71\}$ gives an irreducible $Q_m$. For $r<12b$ the [Lean certificate](FibScaledCheck.lean) loops over $b=1,3,\ldots,43$ and the indicated exponents. It skips $r=0$ since the index is then even. Apart from the small and exceptional inputs, divisibility by $7,11$ or $13$ also excludes primality here. For each remaining index and each candidate $q$ in (3), it verifies $m\nmid 5^q-1$ by kernel evaluation. The two exclusions concern the reach of this test. The already available [finite-range argument](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a010048.R2.H3.R1.H1.R1.H2.R1.H1.lean) treats those indices separately. Its proof is independent of this certificate.

**Plus sign.** Suppose $m=3eb+1$, $b$ is odd and $6b\mid t$. Then $Q_m$ is irreducible. Indeed $d$ is even and (2) gives $t\mid d$. Hence $3b\mid 2ex$ in either row of the table. Since $\gcd(3b,2e)=1$, we get $3b\mid x$, contrary to $0<2x<3b$.

## 3. Verification

- [FibScaledPrimes.lean](FibScaledPrimes.lean) proves (3), the bounds and the plus-sign criterion.
- [FibScaledCheck.lean](FibScaledCheck.lean) checks the finite range for the minus sign using ordinary natural-number operations.
- [FibPrimeCofactors.lean](FibPrimeCofactors.lean) proves (2), both bounds in (1), the forced degree and the cofactor criterion.
- [FibScaledAudit.lean](FibScaledAudit.lean) checks the declarations and reports their axioms.

The proofs rely on the prior local degree argument and the modulo-five projection. Neither finite experimental factorization nor a search for primes is an assumption in the theorems.
