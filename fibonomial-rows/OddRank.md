# Odd Fibonacci ranks and degrees of factors of positive Fibonomial rows

For the positive coefficients $c(n,k)$ in [OEIS A010048](https://oeis.org/A010048), put
$P_n(X)=\sum_{k=0}^n c(n,k)X^k$. We consider $n=2m>0$. The criterion below is sufficient for irreducibility at individual even degrees. It does not assert that an appropriate prime exists for every degree.

## 1. A criterion with two primes

Let $p\ne2,5$ be a prime and let $h$ be its Fibonacci rank, the least positive index with $p\mid F_h$. Assume $h$ is odd and divides $p+1$. Set

$$
e=2^{v_2(p-1)-2},\qquad m=e h,\qquad L=2e .
$$

Here $h$ odd forces $4\mid p-1$, as proved below. Choose either square root $i$ of $-1$ modulo $p$. For every solution of $y^L=i$ in $\mathbb F_{p^2}$, put $x=(y-1)/(y+1)$.

**Theorem.** If for every such $x$ and every prime $\ell\mid h$ we have

$$
x^{(p+1)/\ell}\ne 1, \tag{1}
$$

then $P_{2m}$ is irreducible over $\mathbb Q$.

**An automatic case.** Let $h$ and $p=2h-1$ be odd primes with $5$ a quadratic nonresidue modulo $p$. The criterion holds for $m=h\,2^{v_2(h-1)-1}$. Indeed the Fibonacci rank divides $(p+1)/2=h$, as seen below, and it is greater than one. The only test is $x^2\ne 1$, which follows from the fractional transformation. This statement makes no assertion about the infinitude of such prime pairs.

## 2. The odd-rank identity at arbitrary even degrees

We first prove an identity valid for every $m$ divisible by the odd rank $h$. In this section $L=2m/h$ may be any even positive integer.

Work in an algebraic closure of $\mathbb F_p$ and let $\alpha,\beta$ be the roots of $T^2-T-1$, so $\beta=-\alpha^{-1}$. Then
$F_j=(\alpha^j-\beta^j)/(\alpha-\beta)$ and $L_j=\alpha^j+\beta^j$ is the Lucas number. The quotient $q=\alpha/\beta=-\alpha^2$ has order exactly $h$. It belongs to $\mathbb F_p^\times$ when the quadratic splits, and otherwise $q^p=q^{-1}$. Thus $h\mid p-1$ or $h\mid p+1$. Moreover

$$
A=\alpha^h=\beta^h=F_{h+1}\in\mathbb F_p,\qquad A^2=(-1)^h=-1.
$$

This gives $p\equiv1\pmod4$. Conversely if $p\equiv1\pmod4$ and $5$ is a nonsquare, then $\alpha^p=\beta$ and $q^{(p+1)/2}=(-1)^{(p+1)/2}\alpha^{p+1}=1$. In particular the rank is odd and divides $(p+1)/2$.

The [Lucas recurrence](README.md) is
$P_{2j+2}(X)=(1+X^2)P_{2j}(-X)+L_{2j+1}X P_{2j}(X)$.
For a square root $i$ of $-1$ in $\mathbb F_p$ this gives

$$
P_{2j+2}(X)+iP_{2j+2}(-X)
=\big(L_{2j+1}X+i(1+X^2)\big)\big(P_{2j}(X)-iP_{2j}(-X)\big).
$$

Iterate, alternating the sign of $i$. Setting $C=(-1)^{m-1}i$ and $w_j=(-1)^jL_{2j+1}$, the product becomes

$$
P_{2m}(X)+iP_{2m}(-X)=(1+i)\prod_{j=0}^{m-1}(1+X^2-Cw_jX).
$$

The prefactor follows by evaluation at zero. Each quadratic is
$(1-C\alpha q^jX)(1+C\alpha^{-1}q^{-j}X)$.
In a block of length $h$, $q^j$ runs through all $h$-th roots of unity. The two products in that block give

$$
(1-C^h A X^h)(1+C^h A^{-1} X^h)=(1-C^h A X^h)^2.
$$

Choose the sign of $i$ so that $C^h=A$, which is possible since $h$ is odd. With the opposite sign the blocks give $(1-X^h)^2$. Addition proves the identity in $\mathbb F_p[X]$

$$
2P_{2m}(X)=(1+i)(1+X^h)^L+(1-i)(1-X^h)^L . \tag{2}
$$

Consequently a root $z$ is characterized by

$$
z^h=x,\qquad x=\frac{y-1}{y+1},\qquad y^L=i. \tag{3}
$$

The poles and $x=0,1,-1$ are excluded since $i\ne0,1,-1$ and $L$ is even. Changing $i$ to $-i$ sends the parameter set to its inverses and replaces every $x$ by $-x$. Since $h$ is odd, it replaces the roots $z$ by $-z$. This preserves all factor degrees and the test (1).

## 3. The complete list of degrees modulo an odd-rank prime

Still take arbitrary $m$ with $h\mid m$. Take one representative $x$ of each distinct Frobenius orbit in (3), and let $k$ be its orbit length. The following rule lists the degrees of all the monic irreducible factors of $P_{2m}$ over $\mathbb F_p$. Multiply the stated multiplicities by $p^{v_p(L)}$.

* If $h\mid p^k-1$, define $\omega=x^{(p^k-1)/h}$ and $D=\operatorname{ord}(\omega)$. This orbit contributes $h/D$ factors of degree $kD$.
* Otherwise it contributes one factor of degree $k$ and $(h-1)/2$ factors of degree $2k$.

Indeed the transformation in (3) preserves Frobenius orbits, and the substitution $z\mapsto z^h$ is separable away from zero. The roots of $y^L-i$ have multiplicity $p^{v_p(L)}$. In the first case, every $h$-th root $z$ of $x$ satisfies $z^{p^k}=\omega z$ with $\omega\in\mathbb F_{p^k}$. The orbit of $z$ must have length a multiple of $k$, and this equation gives exactly $kD$. In the second case $p^k\equiv-1\pmod h$, so $\gcd(h,p^k-1)=1$ and exactly one $h$-th root belongs to $\mathbb F_{p^k}$. All the others appear over $\mathbb F_{p^{2k}}$ by multiplication by the $h$-th roots of unity. The asserted counts follow from the $kh$ distinct roots above this orbit.

In particular every integral monic divisor of $P_{2m}$ has degree a subset sum of this list. The rule can be combined across primes even when the test in Section 1 is unavailable.

## 4. Proof of the criterion

Now take $m=eh$ as in Section 1. Every $y$ in (3) has order exactly $4L$, since $L=2e$ is a power of two. Since $p-1$ is an odd multiple of $2L$, we have $y^p=-y$. Therefore $x^p=x^{-1}$ and $k=2$ for every orbit. This also proves that all the tests take place over $\mathbb F_{p^2}$.

In Section 3 we have $\omega=x^{(p^2-1)/h}$. The order of $x$ divides $p+1$, and $\gcd(p-1,h)=1$. For each prime $\ell\mid h$,

$$
\omega^{h/\ell}=1
\quad\Longleftrightarrow\quad
x^{(p+1)/\ell}=1.
$$

Thus (1) makes the order of $\omega$ equal to $h$. Every irreducible factor over $\mathbb F_p$ has degree $2h$.

The independent [degree constraint modulo five](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a010048.R1.H2.R1.lean) of @huynd2210, extending @follperson's power-of-two method, gives $2e\mid d$ for every monic integral divisor of degree $d$ of $P_{2m}$. Briefly, the same product identity at $5$ has $q=1$ and $\alpha=\beta=3$, so it gives a fractional parameter of exponent $2m$ instead of $L$. Every root parameter has order with two-part $8e$. A root of degree $s$ therefore requires $8e\mid5^s-1$, and $v_2(5^s-1)=2+v_2(s)$ gives $2e\mid s$.

It follows that every integral monic divisor has degree divisible by $\operatorname{lcm}(2e,2h)=2eh=2m$. By Gauss's lemma this proves irreducibility over $\mathbb Q$.

## 5. Reproducible calculations

The script [odd_rank.py](odd_rank.py) uses only integer arithmetic. Its [recorded output](odd-rank.log) is a computational check of the criterion. Running `python -I odd_rank.py 100000` finds 1,722 successful primes, giving 1,718 distinct certified even degrees $n$, including 394 multiples of six. The largest such $n$ is 40,895,488. These are selected indices, not a consecutive range. The script also checks identity (2) against the original integer Fibonomial coefficients in 281 small examples. For example $(m,p,h,e)=(27,53,27,1)$ and $(138,137,69,2)$ both pass, as does $(76,113,19,4)$.

## 6. Lean statements and their scope

The modules beginning with `FibRank` prove the two-prime criterion and the automatic prime-pair case. The sufficient condition is stated in the polynomial form

$$
\gcd\left(Y^{4e}+1,\ (Y-1)^{(p+1)/\ell}-(Y+1)^{(p+1)/\ell}\right)=1
\quad \text{in }\mathbb F_p[Y]\quad(\ell\mid h,\ \ell\text{ prime}).
$$

Indeed the roots of the first polynomial run through both choices $y^{2e}=\pm i$. The substitution $y\mapsto 1/y$ changes $x$ to $-x$, preserving (1) since $(p+1)/\ell$ is even. Thus each gcd is $1$ exactly when the corresponding test (1) succeeds.

The Lean result `FibRoot.Rank.positive_row_two_primes` uses the original rational row definition. The hypotheses are $p$ prime, $p\ne5$, $h$ odd with $h\mid p+1$, $p\mid F_h$, $p\nmid F_j$ for $0<j<h$, $p=4\cdot2^r t+1$ with $t$ odd, and the displayed coprimality conditions for $e=2^r$. The conclusion is irreducibility of $P_{2h 2^r}$. For `positive_row_prime_pair` it suffices to give the two primes, $p+1=2h$, $5$ a nonsquare modulo $p$, and the same decomposition of $p-1$.

Two concrete rows are also checked against the original definition. For degree $54$, the odd rank $27$ at $p=53$ is composite. The sole order test uses $\ell=3$ and $(p+1)/\ell=18$. Modulo $Y^4+1$, the difference $(Y-1)^{18}-(Y+1)^{18}$ reduces to $30Y$ over $\mathbb F_{53}$. For degree $40{,}895{,}488$, the automatic case uses the primes $h=39{,}937$, $p=79{,}873$ with $p-1=4\cdot512\cdot39$. The checker [recheck_rank.py](recheck_rank.py) assembles the upstream definitions and verifies both examples along with the general theorems.

The unrestricted degree-multiset formula in Section 3 is a paper argument. Its special degree-divisibility consequence used in the criterion is proved in Lean. The full enumeration in Section 5 uses the Python checker.

Run the following commands from the repository root to check the formal statements and reproduce the numerical experiment.

```sh
python fibonomial-rows/recheck_rank.py
python -I fibonomial-rows/odd_rank.py 100000
```

The [axiom report](FibRankRows.log) includes both general criteria and the two examples over the original rational polynomial. The recheck script also accepts `--oma PATH` to use a local upstream checkout with the pinned statement.

## Related work

The [Left to Solve board](https://lefttosolve.com/p/oeis-a010048) includes an observation by @Loungeless on odd Fibonacci ranks and the support of the coefficients modulo $p$. The degree bound for $X^h+1$ alone does not bound the factors of (2). The underlying congruences for Fibonomial coefficients are part of a broader literature, including [Holte's Lucas-type theorem](https://www.fq.math.ca/Scanned/32-1/holte.pdf). The derivation above gives the polynomial identity and orbit counts directly.

OpenAI Codex assisted with this research for @thesky1231.
