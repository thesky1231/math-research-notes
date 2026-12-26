# Finite bounds for a nonzero split prime

Let $n$ be a positive integer congruent to $2$ or $3$ modulo $4$, put $s=\lfloor\sqrt n\rfloor$ and $L=\log(4n)$, and use natural logarithms.

**Proposition.** Assume the critical-line assertion for the Dedekind zeta functions of real quadratic fields. In every row below, if $s$ is at most the first entry, some odd prime $p$ at most the second entry satisfies $p\nmid n$ and $n$ is a square modulo $p$. The same conclusion holds whenever $L$ is at most the third entry.

The last column is an upper bound under the contrary assumption, rounded toward zero. It contradicts nonnegativity of the zero sum.

| $s$ at most | Upper bound on $p$ | Bound for $L$ | Upper bound on zero sum |
|---:|---:|---:|---:|
| 300,000,000 | 1700 | 40.43 | -0.187 |
| 400,000,000 | 1750 | 41.01 | -0.206 |
| 1,000,000,000 | 1880 | 42.84 | -0.015 |
| 32,570,000,000 | 2500 | 49.80 | -0.116 |

## Explicit formula and test function

Write $n=d^2m$ with $m$ squarefree. Then $d$ is odd, $m\equiv 2,3\pmod4$ and $K=\mathbb Q(\sqrt m)$ has discriminant $\Delta=4m$. In particular, $2$ ramifies. We use the critical-line hypothesis as stated in the [OpenAI formalization](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean#L13-L18). The separate [verification report by Michael Rubinstein](https://mrubinst.github.io/openai-erh-lean-check/) concerns that commit.

For the real quadratic field $K$, [Belabas and Friedman, Equation (1)](https://arxiv.org/pdf/1305.0035#page=3) give the Poitou–Weil formula. Write $\Lambda_K$ for the coefficients of $-\zeta_K'/\zeta_K$. If $\rho=1/2+i\gamma_\rho$ denotes the nontrivial zeros, counted with multiplicity, then for the even function $F$ below
$$
\begin{aligned}
\sum_\rho \widehat F(\gamma_\rho)
={}&\log\Delta-C+4\int_0^\infty F(t)\cosh(t/2)\,dt\\
 &+\int_0^\infty (1-F(t))\frac{4e^{-t/2}}{1-e^{-2t}}\,dt
 -2\sum_{a\ge2}\frac{\Lambda_K(a)}{\sqrt a}F(\log a),
\end{aligned}
$$
where $C=2\gamma_E+2\log(8\pi)+\pi>10.74$. We use $\widehat F(y)=\int_{\mathbb R}F(t)e^{ity}\,dt$.

Let $M=96$, $\delta=2\log(21/20)$, and take the 48 integers for the row in [the verifier](check_small_p.py). Append the reversed list with all signs changed to form $(v_0,\ldots,v_{M-1})$. Set
$$
 c_j=\frac{\sum_{i=0}^{M-1-j}v_iv_{i+j}}{\sum_{i=0}^{M-1}v_i^2}\qquad (0\le j\le M).
$$
Interpolate linearly through $F(j\delta)=c_j$ on the nonnegative axis, set $F(t)=0$ beyond $M\delta$ and extend evenly. This is the normalized autocorrelation of the step function with value $v_i$ on $[i\delta,(i+1)\delta)$ and zero elsewhere. Hence $F(0)=1$, $|F|\le1$ and $\widehat F\ge0$ on the real line. The function is compactly supported, continuous and piecewise linear. The required bounded variation conditions hold, including for $(1-F(t))/t$ on the positive half-line. By the critical-line hypothesis the sum over zeros is nonnegative.

A numerical search suggested the step functions. All decisions in the certificate are subsequently checked by integer arithmetic. For context on using Fourier optimization to locate quadratic-residue primes, see [Bailleul's discussion of the asymptotic extremal problem](https://hexagonmath.org/pdf/2612.05981v1). The computation here evaluates the finite explicit formula directly.

## Pole and archimedean terms

Writing $F$ as a sum of translates of $(1-|t|/\delta)_+$ gives the pole term
$$
 \frac{16(\cosh(\delta/2)-1)}{\delta}
 \left(1+2\sum_{j=1}^{M-1}c_j\cosh(j\delta/2)\right).
$$
For the second integral set $\lambda_l=1/2+2l$ and $r_l=e^{-\delta\lambda_l}=(20/21)^{1+4l}$. Expanding the denominator and integrating each linear piece gives
$$
 \frac4\delta\sum_{l\ge0}
 \frac{1-r_l-(1-r_l)^2\sum_{j=1}^{M-1}c_jr_l^{j-1}}{\lambda_l^2}.
$$
Interchange of integral and sum is valid because $1-F$ is nonnegative. The numerator differs from $1-c_1$ by at most $4r_l$. For $250\le l<10000$ the verifier uses $r_l\le5\cdot10^{-18}$. For $l\ge N=10000$ it uses $1-F(t)\le2t/\delta$ and $\sum_{l\ge N}\lambda_l^{-2}\le1/(4N-3)$, giving a tail at most $8/(\delta(4N-3))$.

## All prime powers, including ramification and square factors

Let $P$ denote the second entry in the row. The support stops at $e^{M\delta}=(21/20)^{192}$, whose integer part is 11704, less than $P^2$. For each rational prime $l\le11704$ put
$$
 u_l=-2\sum_{\substack{a\ge1\\a\ \mathrm{odd}}}\frac{F(a\log l)}{l^{a/2}},
 \qquad
 w_l=-2\sum_{\substack{a\ge1\\a\ \mathrm{even}}}\frac{F(a\log l)}{l^{a/2}}.
$$
All sums are finite. The prime term for $l$, divided by $\log l$, is $2w_l$, $u_l+w_l$ or $2(u_l+w_l)$ according as $l$ is inert, ramified or split. This follows directly from the Euler factors.

Suppose the claimed prime does not exist. Let
$$
 \alpha=\max_{3\le l\le P,\ l\ \mathrm{prime}} \max(0,u_l,u_l-w_l).
$$
For odd $l\le P$ use $2w_l$ as a baseline. For a ramified prime the excess is $u_l-w_l\le\alpha$ and $l\mid n$. For a split prime the excess is $2u_l\le2\alpha$. The supposition forces $l\mid n$, since at $l\nmid 2n$ splitting means exactly that $n$ is a nonzero square modulo $l$. As $l$ splits, it does not divide $m$, so $l^2\mid n$. Thus the total excess, including the factors $\log l$, is at most $\alpha\log n$. This argument does not require $n$ to be squarefree.

For $l>P$ only the first power can occur. An upper bound, valid in all three cases, is $2\max(0,u_l)\log l$. Use the exact ramified contribution at $2$. Consequently the entire prime term is bounded above by
$$
 B_P+\alpha(L-2\log 2),\quad
 B_P=(u_2+w_2)\log2+
 \sum_{3\le l\le P}2w_l\log l+
 \sum_{P<l\le11704}2\max(0,u_l)\log l ,
$$
where the last two sums are over primes. With $L_0$ from the third column, adding $L_0-10.74$, the two integral bounds, $B_P$ and $\alpha(L_0-2\log2)$ gives the negative upper bounds displayed in the table. We used $\log\Delta\le L\le L_0$ and the nonnegative coefficient of $L$ throughout.

## Reproduction

Run **python -I check_small_p.py** with Python 3.9 or later. The [recorded output](audit/small_p.txt) includes the separate bounds for the two integrals, $B_P$, $\alpha$ and the final sum. Logarithms are enclosed by reducing their arguments to $[1,2]$ and using 22 terms of the inverse hyperbolic tangent series. For $0\le u\le1/3$, the omitted part of $2\operatorname{arctanh}u$ is at most $18/(8\cdot45\cdot3^{45})<10^{-18}$. Inverse square roots use the integer square root. Interval endpoints are integers in units of $10^{-18}$ and are rounded outward. The check for $C$ uses Machin's formula with alternating series bounds and $\gamma_E\ge H_{10000}-\log10001$. Each first column entry $S$ is checked by $\log(4(S+1)^2)\le L_0$.

The verifier checks the arithmetic inequalities. The explicit formula and the critical-line hypothesis are external inputs.

OpenAI Codex assisted with this research note for @thesky1231. It has not undergone independent peer review.
