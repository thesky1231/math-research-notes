# An explicit upper bound for exceptional bounded signed-square representations

**Theorem.** Every integer $n\ge10^{30}$ has a representation

$$
 n=a^2+b^2-c^2,\qquad a,b,c\in\mathbb Z,\qquad
 \max(a^2,b^2,c^2)\le n.
$$

The proof uses the [three-prime criterion](ThreePrimes.md) and the critical-line theorem for Dedekind zeta functions of **real quadratic fields**. The latter is an external input. We cite the [December 2026 preprint and formalization](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026), the [Lean theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean#L13-L18) and [Rubinstein's independent check](https://mrubinst.github.io/openai-erh-lean-check/). Equivalently, the argument below is an implication from that critical-line assertion. This note is a written proof. We have not recompiled the external theorem here.

[Chojecki](https://arxiv.org/abs/2603.18087) gave a proof of the sufficiently-large assertion of [Erdős problem 1148](https://www.erdosproblems.com/1148) via equidistribution. The question in [MO 513036](https://mathoverflow.net/questions/513036/conditions-on-numbers-n-with-only-bad-representations-n-x2-y2-z2) asks for arithmetic criteria excluding possible exceptions. We give a numerical cutoff by a different method. The much sharper proposed last exception 6563 in [OEIS A390380](https://oeis.org/A390380) remains unresolved here.

## 1. The smoothed prime-ideal count

Let $K$ be a real quadratic field of discriminant $D$. Put $A(s)=-\zeta_K'(s)/\zeta_K(s)$ and let $\Lambda_K(m)$ be its Dirichlet coefficients for $\Re s>1$. At prime powers one has $0\le\Lambda_K(p^j)\le2\log p$, and other coefficients vanish. At an unramified prime $p$ the first-power coefficient is $2\log p$ or zero according as $p$ splits or is inert. These facts follow by logarithmic differentiation of the Euler product.

All logarithms are natural. For $0<t\le1$ put $w(t)=t\log(1/t)$. We claim that for $x\ge10^5$,

$$
 W_K(x)=\sum_{m\le x}\Lambda_K(m)w(m/x)
 \ \ge\ \frac{x}{4}-\frac{\sqrt x}{3}\log D-2. \tag{1}
$$

Here are the constants and a derivation. Normalize the completed function as

$$
 \xi(s)=s(s-1)(D/\pi^2)^{s/2}\Gamma(s/2)^2\zeta_K(s).
$$

It is entire of order one and invariant under $s\mapsto1-s$. See [Counting zeros of Dedekind zeta functions, Section 2](https://arxiv.org/pdf/2102.04663#page=3) for these standard facts. Write $\rho$ for its zeros, with multiplicity. The Hadamard product centered at $1/2$, paired by $\rho\leftrightarrow1-\rho$, gives $\xi'/\xi(s)=\sum_\rho^*1/(s-\rho)$, where the star indicates that pairing. Indeed the paired factors in the centered variable are even and the remaining exponential factor must be constant by the functional equation. A central zero contributes its multiplicity times $1/(s-1/2)$.

The Euler product excludes zeros to the right of 1. To recall the boundary argument, for $\sigma>1$ and $t\ne0$ we have
$$
 3A(\sigma)+4\Re A(\sigma+it)+\Re A(\sigma+2it)\ge0,
$$
since $3+4\cos v+\cos(2v)\ge0$ and the coefficients are nonnegative. If $1+it$ were a zero, multiplying by $\sigma-1$ and letting $\sigma\downarrow1$ would give at most $3-4<0$. The pole at 1 is simple and canceled in the completion. The functional equation now excludes zeros of $\xi$ on or to the left of the line $\Re s=0$.

Since $\Re\rho=1/2$ by the cited theorem, the value at 2 gives

$$
 \sum_\rho\frac1{|1+\rho|^2}
 =\frac23\,\frac{\xi'}{\xi}(2)
 =\frac{\log D+3-2\log\pi-2\gamma-2A(2)}3
 \le\frac{\log D}3 . \tag{2}
$$

Here $\gamma$ denotes Euler's constant. The inequality uses $A(2)\ge0$, $\gamma>1/2$ and $\log\pi>1$.

For completeness, the exact smoothed formula is

$$
\begin{aligned}
 W_K(x)={}&\frac{x}{4}-1
 -\sum_{\rho}\frac{x^\rho}{(1+\rho)^2}
 -2\sum_{j\ge1}\frac{x^{-2j}}{(1-2j)^2}\\
 &+x^{-1}\bigl(A(-1)\log x+A'(-1)\bigr).
\end{aligned} \tag{3}
$$

One can verify it without moving a contour. For $x=e^u$, the Laplace transform of the left side in $u\ge0$ is $A(s)/(s+1)^2$ for real $s>1$. Logarithmically differentiating the completion yields

$$
 A(s)=\frac1s+\frac1{s-1}+\frac12\log(D/\pi^2)
       +\psi(s/2)-\frac{\xi'}{\xi}(s),
$$

where $\psi=\Gamma'/\Gamma$. Subtract the constant and linear Taylor terms at $s=-1$ and divide by $(s+1)^2$. Each simple fraction $1/(s-a)$ becomes $1/((1+a)^2(s-a))$. The [partial fractions of the digamma function](https://dlmf.nist.gov/5.7#E6) contribute poles at $0,-2,-4,\ldots$ of residue $-2$. All resulting series converge absolutely. Adding back the Taylor terms gives precisely the transform of (3), with the zero sum justified by (2). Both sides are continuous and of exponential order. Uniqueness also follows by substituting $v=e^{-u}$ in the transforms at all sufficiently large integer $s$. After multiplication by a fixed large power of $v$, the difference is a continuous function on $[0,1]$ orthogonal to every polynomial.

The functional equation gives

$$
\begin{aligned}
 A(-1)&=\log(D/\pi^2)+\psi(-1/2)+\psi(1)-A(2),\\
 A'(-1)&=\tfrac12(\psi'(-1/2)-\psi'(1))+A'(2).
\end{aligned}
$$

Using the [special values](https://dlmf.nist.gov/5.4) and recurrence of $\psi$, the digamma sum is $2-2\gamma-2\log2>-2$ and the half-difference of derivatives is $2+\pi^2/6>0$. We have $A(2)\le 2\sum_{m\ge2}(\log m)/m^2<4$ and $-A'(2)\le 2\sum_{m\ge2}(\log m)^2/m^2<6$. For each sum, bound the nonnegative unimodal summand by its integral from 1 to infinity plus its maximum. The integrals are 1 and 2, and the maxima are below 1. Thus $A(-1)>-9$ and $A'(-1)>-6$. The two negative error terms beyond $-1$ cost at most $(9\log x+6)/x+2/(x^2-1)<1$. Applying (2) in (3) proves (1).

## 2. Consequences of a failure of representation

A perfect square has a representation, so assume $n$ is nonsquare and take $K=\mathbb Q(\sqrt n)$. Its discriminant satisfies $D\le4n$. For each $p\nmid 2n$, splitting in $K$ is equivalent to $n$ being a nonzero square modulo $p$. Write $x=n^{1/6}\ge10^5$ and $L=\log x$.

Suppose $n$ has no bounded representation. By the [three-prime criterion](ThreePrimes.md), for every $0<y\le x$ there are fewer than $3\sqrt y+6$ split primes $p\nmid2n$ in $(y/3,y]$. For $y<9$ the count is trivial.

Apply this at $y=x/3^j$ for all $j\ge0$. On the first interval $w(p/x)\le1/\mathrm e$, and on each subsequent interval $w(p/x)\le j\log(3)/3^j$, by monotonicity below $1/\mathrm e$. Hence the first-power contribution away from $2n$ is at most

$$
 2L(3\sqrt x\,U+6V),\qquad
 U=\mathrm e^{-1}+\log(3)\frac{3^{-3/2}}{(1-3^{-3/2})^2}<0.70,\qquad
 V=\mathrm e^{-1}+\tfrac34\log(3)<1.2 .
$$

Dividing by $\sqrt x$, this is at most $4.25 L$ since $\sqrt x\ge316$. The first powers of primes dividing $2n$ contribute at most $2\log(2n)/\mathrm e<0.2\sqrt x$.

For higher prime powers use the elementary estimate $\theta(y)=\sum_{p\le y}\log p\le y\log4$. To see this, induct on integers. At $2m+1$ the primes strictly above $m+1$ up to $2m+1$ divide $\binom{2m+1}m\le 2^{2m}$, since the two largest coefficients agree. Combine with the inductive bound at $m+1$. Even integers above 2 add no prime. The cases up to 2 are immediate.

Thus

$$
 \sum_{j=2}^{\lfloor L/\log 2\rfloor}\theta(x^{1/j})
 \le(\log4)\left(\sqrt x+x^{1/3}
       +\left(\frac{L}{\log2}-3\right)x^{1/4}\right)
 <3\sqrt x .
$$

After division by $\sqrt x$ both nonconstant terms are decreasing on the specified range, and the inequality holds at $10^5$. This part of $W_K(x)$ is at most $6\sqrt x/\mathrm e<2.21\sqrt x$.

## 3. Comparison

Combining the upper bounds with (1) and $\log D\le6L+\log4$ yields

$$
 \frac{\sqrt x}{4}
 \le 6.25 L +\frac{\log4}3+0.2+2.21+\frac2{\sqrt x}
 < 6.25 L + 3 .
$$

At $x=10^5$ the left side exceeds 79 and the last expression is less than 75. Their difference is strictly increasing for $x\ge10^5$, a contradiction. This proves the theorem.

OpenAI Codex assisted with this research note for @thesky1231. It has not undergone independent peer review. The finite-field and arithmetic reduction are checked separately in Lean. The analytic estimate in this document is a paper argument.
