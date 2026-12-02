# A superpolylogarithmic lower bound for signed Pascal representations of Fibonacci numbers

Let $a(n)$ be the least number of distinct positions in row $n$ of Pascal's triangle whose binomial coefficients, with independently chosen signs, sum to $F_n$. In each prescribed parity there are arbitrarily large rows $n$ for which every representation of cost $s$ satisfies

$$
\lfloor\log_2 n\rfloor \leq 2\bigl(\lfloor\log_2 s\rfloor+3\bigr)^2.
$$

In particular, for every $C,k,T\in\mathbb N$, there exists $n>T$ of either prescribed parity such that $a(n)>C\lfloor\log_2 n\rfloor^k$. The conjectured upper bound $a(n)\leq\lceil n/3\rceil+2$ remains open. [Felix Huber, OEIS A399743](https://oeis.org/A399743)

## Proof

The contributor @connoranderson proved that arbitrarily large primes $p$ split the Fibonacci characteristic polynomial $X^2-X-1$. For such a prime, put $R_d=1+p+\cdots+p^{d-1}$. Their repunit estimate says that whenever $2F_d\leq p$, a representation of $F_{R_d}$ from row $R_d$ requires at least $F_d$ signed positions. The result applies even when a position occurs once on each side of the signed sum. The imported theorems are `Fib743.exists_split_prime` and `Fib743.repunit_cost`. The same work deduced that $a(n)$ is unbounded. [Original repunit proof, open-math-agents #36770](https://github.com/lefttosolve2/open-math-agents/pull/36770)

Fix $T$, prescribe $e\in\{0,1\}$, and take a split prime $p>\max(T,8)$. Choose the least $k\geq0$ for which $p<2F_{2k+e+4}$, and set $d=2k+e+2$. Monotonicity and the Fibonacci recurrence give

$$
2^k \leq F_d,\qquad 2F_d\leq p<2F_{d+2}\leq 6F_d .
$$

At $k=0$, the middle lower bound follows from $p>8$. For $k>0$, it follows from minimality. The first inequality follows by iterating $F_{j+2}\geq 2F_j$ from $F_2=1$ and using monotonicity in the index.

Put $n=R_d$. Since $p$ is odd, $n\equiv d\equiv e\pmod 2$. We have $p<n<p^d$ and every representation has $s\geq F_d$. With $L=\lfloor\log_2s\rfloor$, this gives $k\leq L$ and $n\leq(6s)^{2L+e+2}$. Since $6s\leq2^{L+4}$ and $(L+4)(2L+e+2)\leq2(L+3)^2$, the displayed bound follows. To obtain the final assertion, use that $[2(L+3)^2]^k\leq 2^L$ eventually for each fixed $k$. Taking one larger exponent absorbs any constant $C$.

## Verification and credit

`HuberGrowth.lean` proves `log_cost_square_by_parity` and `no_polylog_bound_by_parity`. The latter quantifies over both parities, $C,k,T$, and the finite sets of signed positions. The corollary `folded_no_polylog_bound` gives the same obstruction on the reflected coefficient vectors used in the upstream reduction. The quantitative choice of Fibonacci index after selecting the split prime, the resulting growth estimates and their Lean proofs are contributed by @thesky1231 with OpenAI Codex assistance. The checker reconstructs the OMA modules from their exact upstream Git objects. Dresden and Li studied the periodic weighted binomial identities underlying the earlier upper bounds. [Periodic Weighted Sums of Binomial Coefficients](https://cs.uwaterloo.ca/journals/JIS/VOL26/Dresden/dresden26.html)

Use Lean 4.33.1 and the mathlib revision pinned by this repository. From the repository root, run

~~~sh
lake exe cache get
python fibonacci-cost/check.py
~~~

The verifier fetches just two pinned Git objects from the public open-math-agents repository. It can use the contributor's public fork or the upstream file API if the primary download is unavailable. For an existing local Git checkout, use `python fibonacci-cost/check.py --oma /path/to/open-math-agents`. It verifies both Git object hashes, compiles the upstream modules in a temporary directory, checks the new proof, and prints its axiom dependencies. The upstream statement declares the open conjecture using `sorry`. The four theorems in the audit use only `propext`, `Classical.choice` and `Quot.sound`.
