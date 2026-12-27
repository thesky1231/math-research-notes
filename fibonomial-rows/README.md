# No integral roots of the half-degree Fibonomial polynomials

Let $F_0=0$, $F_1=1$, $F_{n+2}=F_{n+1}+F_n$, and put $L_n=2F_{n+1}-F_n$. Write $c(n,k)$ for the positive Fibonomial coefficient of [OEIS A010048](https://oeis.org/A010048). Define

$$
P_n(X)=\sum_{k=0}^n c(n,k)X^k,\qquad
Q_m(T)=c(2m,m)+\sum_{j=1}^m c(2m,m+j)D_j(T),
$$

where $D_j(X+X^{-1})=X^j+X^{-j}$ are Dickson polynomials. Thus $P_{2m}(X)=X^mQ_m(X+X^{-1})$ by symmetry of the coefficients.

**Theorem.** For every $m\ge2$ and every $a\in\mathbb Z$, $Q_m(a)\ne0$.

This proves the full integer-root assertion in the [integral-factor reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a010048.R2.H3.R1.H1.R1.lean), including all indices outside the range of the [previous finite certificate](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a010048.R2.H3.R1.H1.R1.H1.R1.H1.lean). The theorem also covers the powers of two excluded from that step. The lower limit is sharp since $Q_1(T)=T+1$.

A consequence is that $P_{2m}$ has no quadratic factor over $\mathbb Q$ for $m\ge2$. Indeed a monic quadratic factor would have integer coefficients and constant term $\pm1$ by Gauss's lemma. Constant term $-1$ gives a positive real root, impossible because all coefficients of $P_{2m}$ are positive. Constant term $1$ gives a root of $Q_m$ at the integer trace. Ralf Stephan's full irreducibility conjecture on A010048 still requires ruling out higher-degree factorizations.

A [separate argument](DyadicTriples.md) rules out all nontrivial factors for the infinite family of degrees $6\cdot 2^r$, $r\ge0$. The [Lean theorem for the original row](FibRowTheorem.lean) is checked against the project definition of `fibPoly`. The [Left to Solve submission](https://github.com/lefttosolve2/open-math-agents/pull/379856) concerns the uniform integer-root theorem.

A [factor-degree restriction](DegreeGap.md) gives three additional irreducibility criteria for rows of degree $2m$ with $m$ prime. One covers all primes $m>11$ for which the order of $5$ modulo $m$ is at least $(m-1)/2$. The [second Left to Solve submission](https://github.com/lefttosolve2/open-math-agents/pull/380081) reduces the higher-degree obstruction by separating common roots modulo two. Its contents predate these stronger degree estimates.

A [two-prime criterion using odd Fibonacci ranks](OddRank.md) handles additional even degrees. Its [Lean verification](FibRankRows.lean) includes both degree 54 and degree 40,895,488. A separate computation checks 1,718 distinct even degrees for primes through 100,000.

The [binary and mod-five tests](BinaryOrders.md) prove irreducibility at degree 802 and throughout a family with prime half-degree $6b-1$. [Scaled-index criteria](ScaledIndices.md) include prime and composite half-degrees. A [separate restriction](Balanced.md) handles factor degrees for indices divisible by three. The [axiom report](FibIndexRows.log) covers the final statements about the original polynomials, including the concrete example.

## 1. A recurrence

Put $c(n,k)=0$ outside $0\le k\le n$. For even $n$ we have

$$
c(n+2,k+1)=L_{n+1}c(n,k)+(-1)^{k+1}\bigl(c(n,k+1)+c(n,k-1)\bigr)
\qquad(0\le k\le n).
$$

To see this, put $t=n-k$. Multiply by $F_{k+1}F_{t+1}$ and apply the factorial ratios. The required identity after removing $c(n,k)$ is

$$
F_{n+1}F_{n+2}-L_{n+1}F_{k+1}F_{t+1}
=(-1)^{k+1}(F_k F_{k+1}+F_t F_{t+1}).
$$

This follows by expanding $F_{k+t+1}=F_k F_t+F_{k+1}F_{t+1}$ and $F_{k+t+2}=F_k F_{t+1}+F_{k+1}F_{t+2}$ and using $F_{j+1}^2-F_j F_{j+1}-F_j^2=(-1)^j$ for $j=k,t$. Summing the recurrence and keeping the endpoints gives

$$
P_{2m+2}(X)=(1+X^2)P_{2m}(-X)+L_{2m+1}X P_{2m}(X).
$$

Consequently $Q_0=1$ and

$$
Q_{m+1}(a)=L_{2m+1}Q_m(a)+(-1)^m a Q_m(-a). \tag{1}
$$

## 2. Two Lucas identities

Set $w_k=(-1)^kL_{2k+1}$, so $w_0=1$ and $w_1=-4$. The same Fibonacci formulas give

$$
\begin{aligned}
L_j^2-5F_j^2&=4(-1)^j,\\
w_k+1&=(-1)^k L_k L_{k+1},\\
w_k-4&=(-1)^k(3F_k-F_{k+1})L_{k+2}.
\end{aligned}
$$

Here $3F_k-F_{k+1}=L_{k-1}$ for $k\ge1$ and equals $-1$ for $k=0$. Thus any prime dividing either $w_k+1$ or $w_k-4$ divides a Lucas number. Also no Lucas number is divisible by $5$.

## 3. The odd norm

Suppose $Q_m(a)=0$, with $m\ge2$. Then $5\nmid a$, since otherwise (1) gives $Q_m(a)\equiv\prod_{k<m}L_{2k+1}\not\equiv0\pmod5$.

Choose $v=1$ when $a$ is even and $v=-4$ when $a$ is odd. The integer $N=a^2+v^2$ is positive and odd. For any prime $p\mid N$, both $a$ and $v$ are nonzero modulo $p$. Set $r=v/a$ in $\mathbb F_p$, so $r^2=-1$. Equation (1) gives

$$
Q_m(a)+rQ_m(-a)=(1+r)\prod_{k=0}^{m-1}
\bigl(L_{2k+1}-(-1)^k ar\bigr)
\quad\text{in }\mathbb F_p .
$$

A factor vanishes since $ar=v$ is one of $w_0,w_1$. Because $Q_m(a)=0$, the same left side also vanishes on replacing $r$ by $-r$. The prefactor $1-r$ is nonzero since $p$ is odd. There must be an index $k<m$ with $w_k=-v$ in $\mathbb F_p$. By Section 2, $p\mid L_j$ for some $j$.

Now $5F_j^2=-4(-1)^j=(2r^{j+1})^2$ in $\mathbb F_p$. The right side is nonzero. Hence $5$ is a nonzero square modulo $p$, and quadratic reciprocity makes $p$ a nonzero square modulo $5$. Every prime divisor of $N$ therefore has square $1$ modulo $5$, giving $N^2\equiv1\pmod5$. But $v^2\equiv1$ and $a^2\equiv1$ or $4\pmod5$, so $N^2\equiv4$ or $0\pmod5$. This contradiction proves the theorem.

## Lean verification

The formal statement is [FibRoot.no_integer_root](FibObstruction.lean). The earlier modules are [FibInput](FibInput.lean), [FibArithmetic](FibArithmetic.lean) and [FibTransform](FibTransform.lean). The first module credits the earlier [Left to Solve reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a010048.R2.H3.R1.lean) for the elementary Fibonomial identities. [FibAudit.lean](FibAudit.lean) instantiates the theorem with the explicit Dickson sum and prints the axioms of the main lemmas. The [audit output](FibAudit.log) lists only the standard three axioms.

From the repository root, run `lake build FibonomialRows` to compile the integer-root argument, the audit and the proof of irreducibility for the half-degree polynomial. To check the final step back to the original row, run `python fibonomial-rows/recheck_row.py`. The [instructions and proof](DyadicTriples.md) explain the four pinned upstream sources. The proof uses Lean 4.33.1 with Mathlib. It applies (1) inside a quadratic algebra over the integers, then proves the vanishing criterion directly in prime fields. OpenAI Codex assisted with this research for @thesky1231.
