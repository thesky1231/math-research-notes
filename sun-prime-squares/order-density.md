# Complete coverage for a density-one set of prime squares

Write $C_d=\binom{2d}{d}$. For [OEIS A232898](https://oeis.org/A232898), let a prime $p$ be *exceptional* if some class modulo $p^2$ is absent from

$$
\{C_k+k:1\le k,\quad 2k\le p^4+6\}.
$$

This note concerns the first assertion of part (i), restricted to prime-square moduli. The quantifier over residue classes matters. The result below says that for almost every prime, **every** class is present.

**Theorem.** Put $q_p=\operatorname{ord}_p(16)$ for odd primes. For $p\ge31^4$, the inequality $q_p\ge 2p^{7/8}$ implies complete coverage. Moreover, on using the external Dedekind-zeta result and the prime-order theorem specified in Section 5, one obtains

$$
\#\{p\le X:p\text{ exceptional}\}
 \ll \frac{X\log\log X}{(\log X)^2}.
$$

Thus the exceptional primes have relative density zero. The estimate for individual large orders uses no zeta-function input. Neither conclusion rules out all exceptional primes.

**A second consequence.** Whenever $p\ge43$ is prime, $p\equiv1\pmod4$ and $q_p=(p-1)/4$, there is complete coverage. The small range of this assertion uses exhaustive finite computation.

## 1. The reflected coset

Let $p\ge43$ be prime, put $h=(p-1)/2$, and define $U_j=(2j+1)C_j$ for $0\le j<h$. We work in $\mathbb F_p$ and write $H=\langle16\rangle$, $q=|H|$ and $m=(p-1)/q$. Since $16$ is a square, $q\mid h$.

For a target $x+py$ we may assume $0\le x,y\le h$ by the two-carry construction in [the main note](proof.md#2-a-four-digit-witness). The same section shows that an index with digits $x,d,p-1-j,b$ works as soon as

$$
\frac{d-y}{C_d C_x}=\frac{U_b}{U_j},
\qquad 0\le d\le h,\quad 0\le b,j<h.
$$

The reflection identity $4\cdot16^jU_{h-1-j}=-C_h U_j$ gives a whole multiplicative coset in the quotient set, namely $\kappa H$ with $\kappa=-C_h/4$. It suffices that the values

$$
V_d=\frac{d-y}{cC_d},\qquad 0\le d\le h,\quad d\ne y
$$

meet $H$ for every $c\ne0$. In fact take $c=C_x\kappa$. If $V_d\in H$, choose $0\le j<q$ with $16^j=V_d^{-1}$ and take $b=h-1-j$.

## 2. A uniform shifted character sum

Extend multiplicative characters by zero at zero and set $V_y=0$. For a nonprincipal character $\chi$, let

$$
S=\sum_{d=0}^h\chi(V_d).
$$

For an integer $1\le K\le h$ put $L=h+2-K$ and

$$
E=\frac pK+
 \frac{(K-1)(2K+5)}{3K}\sqrt p+
 \frac{2(K-1)(K-2)}{3K}.
$$

We claim that

$$
|S|\le K-1+\sqrt{LE}. \tag{1}
$$

This is a short-shift argument of the type used by [Garaev, Luca and Shparlinski](https://arxiv.org/abs/math/0403422). For $0\le n<L$ and $0\le s<K$, the central binomial recurrence gives

$$
V_{n+s}=\frac{R_s(n)}{cC_n},\qquad
R_s(X)=(X+s-y)\prod_{i=1}^s\frac{X+i}{4(X+i)-2}.
$$

On this interval no denominator vanishes. For complete field sums define $R_s$ to be zero at every pole of the displayed product, even if a factor cancels.

For $s>t$, away from zeros and poles the correlation is the character of

$$
\frac{R_s(X)}{R_t(X)}
  =\frac{X+s-y}{X+t-y}
     \prod_{i=t+1}^{s}\frac{X+i}{4(X+i)-2}.
$$

Let $r\ge2$ be the order of $\chi$. Represent the quotient in this last display by the numerator times the denominator to the power $r-1$, retaining the factors before cancellation. The character of this polynomial agrees with $\chi(R_s(X))\overline{\chi(R_t(X))}$ except possibly at the $2t$ roots of the common factors removed from the two products. The original correlation is zero at those roots, so the total correction has absolute value at most $2t$.

The polynomial has at most $2(s-t)+2$ distinct roots. The $2(s-t)$ roots $-i$ and $1/2-i$ are pairwise distinct, since $1\le i\le K-1<h$. Before including the two linear factors with $y$, each of these roots has multiplicity 1 or $r-1$. If $s-t\ge2$, at least one such multiplicity survives unchanged. If $s-t=1$, the two extra roots differ by 1 and cannot coincide with both of the two basic roots, which differ by $1/2$, since $p>3$. In either case the polynomial cannot be a constant times an $r$th power.

The [Weil character bound as stated by Mei-Chu Chang, Theorem 1.5](https://math.ucr.edu/~mcc/paper/DubProc.pdf#page=2) now gives

$$
\left|\sum_{z\in\mathbb F_p}\chi(R_s(z))
          \overline{\chi(R_t(z))}\right|
 \le (2(s-t)+1)\sqrt p+2t. \tag{2}
$$

Summing the $K$ diagonal bounds $p$ and twice (2) for $0\le t<s<K$ yields

$$
\sum_{z\in\mathbb F_p}\left|\sum_{s=0}^{K-1}\chi(R_s(z))\right|^2
 \le K^2 E.
$$

For each shift $s$, the interval $s,\ldots,s+L-1$ omits precisely $K-1$ terms from $0,\ldots,h$. Average these $K$ truncated sums. The common multiplier $\chi((c C_n)^{-1})$ at each $n$ has modulus one. Cauchy–Schwarz and extension of the resulting sum of squares to all $z\in\mathbb F_p$ give (1).

## 3. An explicit threshold

For $p\ge31^4$ let $u=p^{1/4}\ge31$ and choose $K=\lceil6u/5\rceil$. Then $2\le K\le h$ and $L\le p/2$. Inserting $6u/5\le K\le6u/5+1$ into the separate terms of $E$ gives

$$
E \le \frac{49}{30}u^3+\frac53u^2+\frac45u+\frac23
 <\frac{169}{100}u^3.
$$

For the last inequality divide by $u^3$ and use $u\ge31$. Hence

$$
B:=K-1+\sqrt{LE}
 \le \frac65 u+\frac{13}{10\sqrt2}u^{7/2}
 <\frac{23}{25}u^{7/2}.
$$

Character orthogonality on $\mathbb F_p^\times/H$ gives at least

$$
\frac{h-(m-1)B}{m}
$$

indices with $V_d\in H$. The principal character contributes $h$ because the single zero was omitted. If $q\ge2p^{7/8}$ then $(m-1)B<(23/50)p<h$. This proves the individual-prime criterion.

## 4. Fourth-power cosets

The same argument applies to any subgroup of index 4, even when its generator is unrelated to 16. Here $3B<(69/25)u^{7/2}<h$, using $u\ge31$. Thus for every prime $p\equiv1\pmod4$ in this range, for each $y$ the unscaled nonzero values $(d-y)/C_d$ meet every coset of the fourth powers.

For the interval $43\le p<31^4$, [the finite check](quartic-check.md) gives the same statement for every one of the 36,430 primes congruent to 1 modulo 4. If $q=(p-1)/4$ then $H$ is exactly this subgroup, so Section 1 applies. This conclusion uses no assumption on the distribution of primes satisfying the order condition.


## 5. Deduction for almost all primes

Here we use an external result on the zeros of Dedekind zeta functions. The exact input is that for every number field, all zeros of its continued Dedekind zeta function in $0<\Re s<1$ have $\Re s=1/2$.

The [December 2026 OpenAI preprint and formalization](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026) supply this assertion. The [Lean theorem `dedekindZeta_criticalLine`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean#L13-L18) concerns the entire function obtained by multiplying by $s-1$, which has the same zeros in the open strip. [Michael Rubinstein’s independent replay](https://mrubinst.github.io/openai-erh-lean-check/) reports successful kernel and statement checks at that exact commit. The external proof has not been rerun as part of this project.

Under this zeta-function input, for fixed $a\in\mathbb Z\setminus\{0,\pm1\}$ and any $\psi(t)\to\infty$, the order of $a$ modulo $p$ exceeds $p/\psi(p)$ for all but a set of primes of relative density zero. See [Agrawal and Pollack, §1, page 1](https://arxiv.org/pdf/2006.15200#page=1) for this consequence of Hooley’s method and the relevant hypothesis. Taking $a=16$ and $\psi(t)=\log t$ gives the density-one assertion, since $p/\log p>2p^{7/8}$ eventually. No primitive-root density formula is needed, and the order theorem permits a perfect power as base.

For the quantitative version, [Kurlberg and Pomerance, Theorem 23, page 15](https://kurlberg.github.io/eprints/rsa.pdf#page=15) give, under the same zeta-function input and for $1\le Y\le\log X$,

$$
\#\{p\le X: \operatorname{ord}_p(16)\le p/Y\}
 \ll \pi(X)/Y+X\log\log X/(\log X)^2.
$$

The primes dividing the base can be omitted. For the precise zeta-function convention in the order estimates, see [Kurlberg, §2.1](https://arxiv.org/pdf/math/0202053#page=3). Put $Y=\log X$. For $p\ge31^4$ with $p>(2\log X)^8$, every exceptional prime satisfies $q_p<2p^{7/8}<p/\log X$. The primes below the two cutoffs contribute $O(1+(\log X)^8)$ and the stated estimate follows.

## 6. Verification boundary

The density deduction combines a paper argument with the cited external results. It is independent of the finite check in Section 4. The local Lean files verify the algebraic transfer and the short-shift inequalities under explicitly stated hypotheses. They do not import the external proof of the extended Riemann hypothesis or prove the prime-order distribution theorem. See [the verification guide](order-verification.md) for the exact statements. The argument leaves open the full plus-sign conjecture in A232898, including possible exceptional prime squares and the separate case of prime moduli.
