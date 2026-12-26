# An independent check of the explicit formula

This derivation verifies the normalization of the [Poitou–Weil formula in Belabas and Friedman, Equation (1)](https://arxiv.org/pdf/1305.0035#page=3) used for real quadratic fields. It uses the same critical-line assertion as the main argument.

Let $K$ be real quadratic of discriminant $\Delta$ and let
$$
 \xi(s)=s(s-1)(\Delta/\pi^2)^{s/2}\Gamma(s/2)^2\zeta_K(s).
$$
This function is entire of order one and satisfies $\xi(1-s)=\xi(s)$. These facts follow from the standard completion and functional equation, for example [Counting zeros of Dedekind zeta functions, Section 2](https://arxiv.org/pdf/2102.04663#page=3). Let $\Lambda_K(m)$ denote the nonnegative Dirichlet coefficients of $A(s)=-\zeta_K'(s)/\zeta_K(s)$. For a real quadratic field they satisfy $\Lambda_K(m)\le 2\log m$.

The [OpenAI formalized theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean#L13-L18) concerns the open critical strip. Its entire function agrees with $(s-1)\zeta_K(s)$ by analytic continuation. To also exclude boundary zeros, use
$$
 3A(\sigma)+4\Re A(\sigma+iu)+\Re A(\sigma+2iu)\ge0
 \qquad(\sigma>1),
$$
because $3+4\cos v+\cos(2v)=2(1+\cos v)^2$. If $u\ne0$ and the multiplicities of zeros at $1+iu$ and $1+2iu$ are $m_1$ and $m_2$, multiply by $\sigma-1$ and let $\sigma$ decrease to $1$. The simple pole at $1$ gives $3-4m_1-m_2\ge0$, forcing $m_1=0$. The Euler product in $\Re s>1$ and symmetry of $\xi$ finish the boundary check. The factors at $0,1$ remove the two poles of the completion and leave nonzero values.

Consequently every zero of $\xi$ has the form $1/2+i\gamma$ with $\gamma$ real. Count them with multiplicity. The order-one Hadamard product centered at $1/2$ gives, for real $a>1/2$,
$$
 2\frac{\xi'}{\xi}(1/2+a)=\sum_\gamma \frac{2a}{a^2+\gamma^2}.
$$
Indeed $\sum_\gamma(1+\gamma^2)^{-1}<\infty$, and the factors for opposite ordinates pair to $1+(s-1/2)^2/\gamma^2$. The remaining exponential must be constant by evenness. A possible central zero contributes its multiplicity times $2/a$.

## Exponential tests

Use the transform $\widehat F(y)=\int_{\mathbb R}F(t)e^{iyt}\,dt$. For $F(t)=e^{-a|t|}$ the last sum is exactly $\sum_\gamma\widehat F(\gamma)$. At $s=1/2+a$, logarithmic differentiation gives
$$
2\frac{\xi'}{\xi}(s)=
 \frac2s+\frac2{s-1}+\log(\Delta/\pi^2)+2\psi(s/2)-2A(s).
$$
By the [partial fractions for the digamma function](https://dlmf.nist.gov/5.7#E6),
$$
 \psi(1/4+a/2)-\psi(1/4)
 =2\int_0^\infty \frac{e^{-t/2}(1-e^{-at})}{1-e^{-2t}}\,dt .
$$
This follows by expanding the denominator as a geometric series and integrating the nonnegative terms. The [reflection and duplication identities](https://dlmf.nist.gov/5.5) and $\psi(1)=-\gamma_E$ give $\psi(1/4)=-\gamma_E-3\log2-\pi/2$.

With $C=2\gamma_E+2\log(8\pi)+\pi$, the formula thus reads
$$
\begin{aligned}
 \sum_\gamma\widehat F(\gamma)
={}&F(0)(\log\Delta-C)
  +4\int_0^\infty F(t)\cosh(t/2)\,dt\\
 &+\int_0^\infty (F(0)-F(t))\frac{4e^{-t/2}}{1-e^{-2t}}\,dt
 -2\sum_{m\ge2}\frac{\Lambda_K(m)}{\sqrt m}F(\log m).
\end{aligned}
$$
The pole integral here equals $2/s+2/(s-1)$. Linearity now gives the same formula for any polynomial $P(e^{-|t|})$ with $P(0)=0$.

## Approximation of the tests in the proof

First take $F$ smooth, even and compactly supported. Define $f(x)=F(-\log x)$ on $(0,1]$ and set $f(0)=0$. This function vanishes near $0$. Approximate $f''$ uniformly by a polynomial with error at most $\varepsilon$ and integrate twice, matching $f(0)=f'(0)=0$. The resulting polynomial $P$ has $P(0)=0$. For $E(t)=F(t)-P(e^{-|t|})$, on $t\ge0$ one has
$$
 |E(t)|+|E'(t)|+|E''(t)|\le 4\varepsilon e^{-t}
$$
with right derivatives at zero. Two integrations by parts in the cosine transform give $|\widehat E(\gamma)|\ll\varepsilon/(1+\gamma^2)$, including the boundary term involving $E'(0+)$. Hence the zero sum converges to the desired one. The pole integral and prime sum have errors $O(\varepsilon)$ by exponential decay and $\sum_{m\ge2}(\log m)m^{-3/2}<\infty$. The remaining integral has error $O(\varepsilon)$ because $|E(0)-E(t)|\le 4\varepsilon\min(t,2)$.

Finally, the compactly supported tests used here are even, continuous and piecewise smooth with bounded derivative and finitely many smooth pieces extending through their endpoints. Their distributional second derivatives are finite signed measures. Convolve such a test with smooth, nonnegative, even approximate identities of integral one supported in shrinking intervals. This gives uniform convergence, a common compact support and a common Lipschitz bound. Its transforms are bounded in absolute value by $|\widehat F(\gamma)|\ll(1+\gamma^2)^{-1}$, using the second derivative measure. Therefore dominated convergence applies to the zero sum and both integrals, while the prime sum has only finitely many terms. This proves the formula with exactly the signs and constants used in the small-prime and short-window tests.

OpenAI Codex assisted with this verification for @thesky1231. It is a paper derivation and has not undergone independent peer review.
