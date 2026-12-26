# A prime half-degree criterion

Use the notation of the [integer-root argument](README.md). In particular $Q_m$ is the monic integral polynomial characterized by $P_{2m}(X)=X^m Q_m(X+X^{-1})$.

**Proposition.** If $m$ is an odd prime different from $5$ and the multiplicative order of $5$ modulo $m$ is $m-1$, then both $Q_m$ and the positive Fibonomial row $P_{2m}$ are irreducible over $\mathbb Q$.

In fact, for arbitrary odd prime $m\ne5$, each nontrivial integral factorization of $Q_m$ has one factor of degree divisible by $\operatorname{ord}_m(5)$ and the other of degree congruent to $1$ modulo that order.

**Proof.** Put $w_j=(-1)^j L_{2j+1}$ where $L_j$ are the Lucas numbers. They satisfy $w_0=1,w_1=-4$ and $w_{j+2}=-3w_{j+1}-w_j$. Thus $w_j\equiv1\pmod5$ for all $j$. With $\epsilon_m=(-1)^{m(m-1)/2}$, the Lucas recurrence for the half-degree polynomials gives

$$
\begin{aligned}
Q_m(T)+2Q_m(-T)&\equiv3\epsilon_m(1-2T)^m,\\
Q_m(T)-2Q_m(-T)&\equiv-\epsilon_m(1+2T)^m
\end{aligned}\qquad\pmod5.
$$

Adding these identities shows that the roots of $\overline Q_m$ in an algebraic closure of $\mathbb F_5$ correspond to

$$
u^m=3,\qquad u=\frac{1+2T}{1-2T}.
$$

The pole $T=1/2$ is excluded by the formula, and $u=-1$ is not a solution. As $m$ is odd, $u_0=3^m$ satisfies $u_0^m=3$ in $\mathbb F_5$. Since $m\ne5$, all $m$ roots are distinct. The root $u_0$ gives a linear factor. The other roots are $u_0\zeta$ for primitive $m$th roots of unity $\zeta$, and each Frobenius orbit has length $\operatorname{ord}_m(5)$. This proves the claimed degree constraint by reduction of monic integral factors modulo $5$.

When the order is $m-1$, a nontrivial factorization over $\mathbb Q$ would require a monic integral linear factor by Gauss's lemma. This contradicts the integer-root theorem. The implication for $P_{2m}$ follows from [FibNorm.irreducible_iff_half](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a010048.R2.H3.R1.H2.lean) by @follperson with OpenAI Codex. Equivalently, $Q_m(2)Q_m(-2)\equiv2$ or $3\pmod5$ by the displayed identities, so the norm of the quadratic discriminant in the root field is a nonsquare.

This argument makes no assumption on how often the order criterion occurs. OpenAI Codex assisted with this proof for @thesky1231.
