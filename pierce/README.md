# Three bounds on structured parts of a Pierce expansion

Fix integers $a>b>0$. Starting with $x_0=b$, write $a=q_i x_i+x_{i+1}$ with $q_i=\lfloor a/x_i\rfloor$ and $0\leq x_{i+1}<x_i$. Shallit conjectured that the number of positive states is $O((\log a)^2)$. The three theorems below bound parts of an expansion that satisfy specific arithmetic conditions. An arbitrary orbit need not satisfy any one of those conditions throughout. The full conjecture remains open. [Chase and Pandey](https://arxiv.org/abs/2211.08374) · [Davies](https://hexagonmath.org/2610.00588v1)

## Periodic quotient increments

Suppose $x_i,q_i>0$ and $x_i\le B$ for $0\le i<N$. If $q_{i+p}=q_i+H$ whenever $i+p<N$, with $p,H>0$, then

$$N\le (3p+2)(\lfloor\log_2 B\rfloor+1)+4p.$$

The increment after a full period is fixed. Individual quotient gaps within that period can differ. For $D_p f(i)=f(i)-f(i+p)$, taking differences of the division equations gives, at each available order $k\ge1$,

$$q_iD_p^k x(i)+D_p^k x(i+1)=kH D_p^{k-1}x(i+p).$$

After enough periods the quotients are large enough to bound the integral differences at order $k$ in absolute value by $B/2^k$. At $k=\lfloor\log_2B\rfloor+1$ the relevant differences vanish. The same identity then forces a positive remainder to be zero if the block exceeds the displayed length. The Lean theorem is `PiercePeriodic.periodic_progression_log_length`. [Proof](PierceBlockBounds.lean)

## Quotient differences of controlled sign

Write $Df(i)=f(i)-f(i+1)$. Suppose the $N$ quotients are positive and strictly increasing, all $N$ states are positive, and $D^s q(i)\le0$ for $1\le s\le K$ and $i+s<N$. Then for every $M\ge0$ with $M+K<N$,

$$\binom{M}{K}\le x_0.$$

The finite-difference product rule gives $D^s x(i)>0$ whenever $s\le K$ and $i+2s<N$. These are integers. Applying Pascal's rule inside this range gives the binomial lower bound. For example, if sign control holds through order $K$ and $3K<N$, then $x_0\ge\binom{2K}{K}$. The Lean theorem is `PierceAlternating.alternating_progression_binomial`. [Proof](PierceBlockBounds.lean)

## Arithmetic progressions of sampled remainder pairs

Select $N+1$ pairs $(y_j,r_j)$ of a current remainder and its successor from one orbit, and let $a=q_jy_j+r_j$. The selected positions may be arbitrarily far apart. Suppose $q_j,y_j>0$ and the two coordinates satisfy $y_{j+1}=y_j-d$ and $r_{j+1}=r_j-e$ for $0\le j<N$, with $d>0$ and $e\ge0$. Then

$$2^N\le q_N.$$

Indeed, $y_j(dq_j+e)=d(a-r_0)+ey_0$ is independent of $j$. Taking forward differences along the decreasing arithmetic progression $y_j$ shows that every positive-order available difference of $dq_j+e$ is strictly positive. The additive constant $e$ disappears at these orders, so the integral differences of $q_j$ are at least one. Iterating Pascal's rule gives $q_N\ge 2^N$. The Lean theorem is `PiercePairs.remainder_pairs_quotient_exponential`. [Proof](PierceBlockBounds.lean)

The intermediate statement about an arithmetic progression of divisors has a classical predecessor. Hong and Feng proved Farhi’s conjecture that the least common multiple of $u,u+r,\ldots,u+Nr$ is at least $u(r+1)^N$ when $u,r$ are coprime and positive. Dividing a progression by its common gcd gives the $2^N$ bound for an ordinary divisor progression immediately. The theorem above tracks the original quotients through the affine change $q_j\mapsto dq_j+e$. [Hong and Feng, 2006](https://doi.org/10.1016/j.crma.2006.11.002)

## Relation to other Pierce bounds

Erdős and Shallit studied the length of the unrestricted orbit and counted occurrences of a fixed remainder drop. Chase and Pandey improved their exponent in a general upper bound. Davies subsequently reported a further improvement using Hankel determinants. The companion OMA submission proves conditional estimates for polynomial quotient and remainder blocks. The three statements here concern periodic increments, prescribed signs of finite differences, and sampled remainder pairs. [Erdős and Shallit](https://doi.org/10.5802/jtnb.41) · [Chase and Pandey](https://arxiv.org/abs/2211.08374) · [Davies](https://hexagonmath.org/2610.00588v1) · [OMA companion proof](https://github.com/lefttosolve2/open-math-agents/commit/94f5d656c64918d4508cb7acb58d6e9770fc7eab)

Codex assisted @thesky1231 with these arguments and their Lean formalization.

## Reproduce the Lean check

Run these commands from the repository root with its pinned Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake exe cache get
lake env lean -j1 pierce/PierceBlockBounds.lean
```

The file imports only Mathlib. Its final three commands print the axiom dependencies of each displayed theorem. Each audit lists `propext`, `Classical.choice`, and `Quot.sound`.
