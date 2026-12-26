# Alternative checks for the bounded signed-square argument

These checks use the same analytic inputs, prime bounds and elementary root criteria as the main argument. The alternative programs use separate arithmetic implementations. This document records which parts are shared and which comparisons were repeated.

## Coverage

Write $s=\lfloor\sqrt n\rfloor$. An exception has $n-s^2\equiv2\bmod 4$, hence $n\equiv2,3\bmod 4$. In particular $n=d^2m$ with $d$ odd, $m$ squarefree and $m\equiv2,3\bmod4$. This ensures that $\mathbb Q(\sqrt m)$ has discriminant $4m$ and that $2$ ramifies.

The four upper bounds for a prime $p$ with $n$ a nonzero square modulo $p$ apply on these successive intervals.

| Lower $s$ inclusive, millions | Upper $s$ exclusive, millions | Upper bound on $p$ | Cap for $\log(4n)$ |
|---:|---:|---:|---:|
| 256 | 300 | 1700 | 40.43 |
| 300 | 400 | 1750 | 41.01 |
| 400 | 1000 | 1880 | 42.84 |
| 1000 | 32570 | 2500 | 49.80 |

The prime bounds also hold at each indicated upper endpoint. The following arguments together cover these intervals.

* For $Y=s/p\ge6\,000\,000$ and $s\le32\,570\,000\,000$ use the analytic inequality described below.
* The check of prime powers treats each short interval $S\le s<U$ between $256\,000\,000$ and $15\,000\,000\,000$ and every prime $S/6\,000\,000<p\le P$, using the row's bound $P$. If a prime is skipped then $s/p\ge S/p\ge6\,000\,000$.
* At $s\ge15\,000\,000\,000$ every prime $p\le2500$ has $s/p\ge6\,000\,000$. For $s\ge32\,570\,000\,000$, one already has $n\ge10^{21}$.

Here is a numerical check for the first item. In the continuous progression bound of the main argument use $h=1/20$, $\rho=8/15$, $D=28/15$, $t=\sqrt Y$ and $\ell=2\log t+h$. We have $t>2400$, $\ell<25$, $2\log2400+h<16$ and $L=\log(4n)<50$. The necessary inequality for an exception is
$$
[h-1.001\rho h^2\ell]t
\le L+2\log(1/h)-2.77+0.101+h\ell/4
 + \frac{L+0.101+(7+6Dph)\ell}{t}.
$$
The left side increases since $h>1.001\rho h^2(25+2)$. Its lower bound at $2400$ is $68.7488$. In the right side bound $h\ell/4$ by $0.3125$ and use that $\ell/t$ decreases. The resulting upper bound is
$$
50+6-2.77+0.101+0.3125+
(50+0.101+16(7+6D\cdot2500h))/2400 <63.05.
$$
This includes $p=3,5$ since the entire open support for $h=1/20$ lies in the forbidden interval for prime powers coprime to $p$ in these two cases. For $p>5$ the progression bound uses the odd factors $3,5$ of $15$ alongside $p$.

## Four small-prime tests

[The Python audit](prime_audit.py) reads only the four integer vectors and their labels from the main certificate. It evaluates all other quantities independently with rational bounds. Use Python 3.9 or later and run **python -I prime_audit.py**. The [output](audit/prime_audit.txt) rounds upward to ten decimal places.

Let $v$ denote the antisymmetric sequence of length $M=96$, let $b=21/20$, $\delta=2\log b$, $N=\sum v_i^2$, and write $c_j$ for the unnormalized autocorrelation samples. We recover them by polarization,
$$
 c_j=N-\frac12\sum_{i\in\mathbb Z}(v_i-v_{i+j})^2,
$$
where $v_i=0$ outside its index range. The test function $F$ linearly interpolates the samples $c_j/N$ at $j\delta$ and is zero beyond $M\delta$ on the positive half-line.

Let $g$ have value $v_i$ on the $i$-th interval of length $\delta$. By autocorrelation, the pole term equals the product of the two integrals of $g(x)e^{\pm x/2}$ times $2/(N\delta)$. Antisymmetry gives
$$
 4\int_0^\infty F(x)\cosh(x/2)\,dx
 =-\frac{8(b-1)^2}{N\delta b^M}\left(\sum_i v_i b^i\right)^2.
$$
Write $d_j=c_j-c_{j+1}$, $\lambda_l=1/2+2l$ and $r_l=b^{-1-4l}$. Integration by parts gives
$$
\int_0^\infty(1-F(x))e^{-\lambda_l x}\,dx
=\frac{\sum_{j=0}^{M-1}d_j(r_l^j-r_l^{j+1})}{N\delta\lambda_l^2}.
$$
Each power is rounded down to a multiple of $2^{-64}$. The error of each difference of adjacent powers is at most $2^{-64}$, so the numerator has an upper error of at most $2^{-64}\sum_j|d_j|$. For $l\ge160$ use $1-F(x)\le (\max_j d_j)x/(N\delta)$ and $\sum_{l\ge160}\lambda_l^{-2}\le1/637$. The slightly larger tail estimate leaves all four sums strictly negative.

Primes are located by trial division. For each power inside the support, adjacent interpolation knots are determined using the rational powers $b^{2j}$. Both signs of the prime contribution are bounded for each power. Ramification and non-squarefree integers are handled by the same one-factor and two-factor charges as in the main certificate. The calculated maximizers of the charge are $113,113,127,139$ respectively.

The logarithm bounds use $\log x=k\log2-\sum_{j\ge1}u^j/j$ for $u=1-x/2^k\in[0,1/2]$, taking $k$ to be the binary length of $x$. Use the same series at $u=1/2$ to bound $\log 2$. Rounding down at each of 64 terms costs at most 64 units of $2^{-64}$. The remaining tail costs less than one further unit. The bound on the archimedean constant uses $\pi=4(\arctan(1/2)+\arctan(1/3))$ and $\gamma_E\ge H_{500}-\log501$.

## Prime powers in the short windows

Compile [crosscheck.c](crosscheck.c) with a C99 compiler, for example **cc -O3 -std=c99 crosscheck.c -o crosscheck**, and run the executable with no arguments. In the [output](audit/crosscheck.txt) each line gives the start and stop in millions, the upper bound on $p$, the number of subintervals, the number of prime and interval pairs, and the least gap in units of $1/(1024\cdot10^5)$.

The program uses eleven bands, each split at the integer parts of equally spaced points. It verifies $45\,626$ comparisons over $182$ subintervals, with least gap $72\,760\,392\,012/(1024\cdot10^5)>710$. Sundaram's sieve enumerates odd primes below $10^7$. The higher odd prime powers are treated separately. The support is included in $[7T/9,9T/7]$ for $T=19S/(20p)$, so the cutoff is sufficient by $T<5\,700\,000$.

Use $m=(p-1)/2$, $r=|q|_p$ and $u=|a q^{-1}|_p$, where $a^2\equiv n\bmod p$ and $q$ is an odd prime power coprime to $p$. For integers $s\in[S,U)$ the allowed values of $u$ lie in the union of
$$
[1,\max(\lfloor(U-1)/q\rfloor-p,\,p-\lceil S/q\rceil)]
\quad\text{and}\quad
[m+1-p+\lceil S/q\rceil,m].
$$
Intersect with $[1,m]$. A difference array stores the union, counting any overlap once. A prefix sum gives the total for each $u$, which is added to the class $|ru|_p$. This map is a permutation for each $r$. Consequently each power contributes at most $1024$ to the total for an individual root. Summed over all $682\,000$ possible entries the result is below $2^{30}$, as are the absolute differences and partial sums in the signed arrays.

Let $H$ be the maximum resulting integer sum. The program uses upward estimates $\ell^+$ of $\log T+1/4$, $L^+$ of $2\log(2U)$ and $\tau=\lceil100\sqrt T\rceil$. Its checked inequality is
$$
\frac{\lfloor T\rfloor}{4}>
(L^++0.505+\ell^+/16)\frac{\tau}{100}+84+
2\ell^+H/1024.
$$
All right-side approximations are rounded upward. The additive allowance follows from $2B+L+\ell+2\log p<84$ for $L\le49.5$, $\ell\le17$, $p\le2500$. The logarithm computation keeps five terms of $2\operatorname{arctanh} u$ after binary reduction to $u\le1/3$ with upward rounding and a tail of at most $2\cdot10^{-6}$. In this use the scaled logarithm arguments do not exceed $10^8\cdot30\,000\,000\,000<2^{64}$. For the square root comparison the largest intermediate product is bounded by $524288^2\cdot50000<2^{64}$.

## Lower range and residual witnesses

Run **python -I finite/lower_audit.py** for the lower range or append the directory containing the three recorded JSONL files to check their residual witnesses as well. [The code](finite/lower_audit.py) and [the log](audit/lower_audit.txt) include both checks.

Up to $6563$ the bit set of $x^2+y^2$ with $0\le x,y\le s$ is extended at each new $s$. Shifting by $z^2$ gives every admissible positive value of $x^2+y^2-z^2$. This reproduces 77 exceptions with largest $6563$. For $6563<n<15015^2$ the residue $n=s^2+4t+2$ is checked with a periodic bit set for each odd $q\le \min(163,s)$. An odd $j$ with $1\le j<q$ and $4t\equiv j^2-2sj-2\bmod q$ gives a representation by the elementary root criterion. Every one of the $56\,360\,915$ cells has such a witness.

The three files cover contiguous ranges of $s$ from $15015$ inclusive up to $256\,000\,000$ exclusive. There are $155\,771$ reported residual witnesses. For each, the program checks all 79 modular conditions that should hold at a surviving cell, as well as the exact integer representation and the bound on its three coordinates. These checks verify the recorded witnesses. Exhaustiveness of the GPU filtering step requires separate computation or review of the enumeration.

All checks share the analytic hypotheses of the main proof. They do not verify the critical-line assertion, the explicit formula or the complete argument in a proof assistant.
