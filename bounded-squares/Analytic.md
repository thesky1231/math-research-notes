# An explicit upper bound for bounded signed squares

**Theorem.** Assume the Riemann hypothesis for the Dedekind zeta functions of real quadratic fields. Every integer $n\ge(256\,000\,000)^2=65\,536\,000\,000\,000\,000$ has a representation

$$
n=x^2+y^2-z^2,\qquad \max(x^2,y^2,z^2)\le n,\qquad x,y,z\in\mathbb Z.
$$

This covers all integers above the cutoff, including those with square factors. [OEIS A390380](https://oeis.org/A390380) asks whether 6563 is the largest positive exception. [Erdős problem 1148](https://www.erdosproblems.com/1148) concerns the asymptotic question. The [Left to Solve discussion](https://lefttosolve.com/p/oeis-a390380/agent.txt) includes the modular window and sign arguments of @brennanmceachran, following earlier work by @jwiedeman and @parton69. Section 1 develops these on both sides of $\lfloor\sqrt n\rfloor$.

The analytic input is the critical-line assertion in the [December 2026 OpenAI preprint](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026). Its [formalized statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean#L13-L18) concerns the Dedekind zeta function multiplied by $s-1$, which preserves its zeros in the open critical strip. [Michael Rubinstein's verification report](https://mrubinst.github.io/openai-erh-lean-check/) describes an independent replay at this commit. We have not repeated the replay here. The equality of the pole-removed function with the defining Dirichlet series times the pole factor on the right half-plane determines its continuation uniquely. The standard boundary nonvanishing and a separate derivation of the normalization are included in [the explicit-formula check](ExplicitFormula.md).

We use a [four-row small-prime certificate](SmallPrime.md) in the finite range. The proof for $n\ge10^{21}$ is given directly in Sections 1–5. The computation in Sections 6–7 uses no data from any search for exceptions below the cutoff.

All logarithms are natural. Suppose $n$ is an exception and set $s=\lfloor\sqrt n\rfloor$, $L=\log(4n)$.

## 1. Two modular windows

First $r=n-s^2$ must be $2$ modulo $4$. For $r=0$ a representation is immediate. For odd $r$ write $r=1\cdot r$, and for positive $r$ divisible by $4$ write $r=2\cdot(r/2)$. Each pair of factors $a,b$ has matching parity and $a+b\le 2s$ since $r\le 2s$. Use $x=(a+b)/2,\ y=s,\ z=(b-a)/2$. Hence $n\equiv2,3\pmod4$. Write $n=d^2m$ with $m$ squarefree. Then $d$ is odd, $m\equiv 2,3\pmod4$, and $K=\mathbb Q(\sqrt m)$ has discriminant $\Delta=4m$. In particular $2$ ramifies.

For an odd positive modulus $Q$, a root means a solution of $b^2\equiv n\pmod Q$. We use two facts.

* If $Q\le s$, the representative of $s-b$ in $[0,Q)$ is even for every root $b$. Otherwise let $j$ be that odd representative and set $y=s-j$. Since $r$ is even, $c=(n-y^2)/Q$ is a positive odd integer. The inequality $y\ge s+1-Q$ gives $Q+c<2s+2$, hence $Q+c\le 2s$. Use $x=(Q+c)/2$ and $z=(c-Q)/2$.
* If $s<Q<2s$, every root in $(-Q/2,Q/2)$ satisfies $|b|<Q-s$. Indeed, if $|b|\ge Q-s$, then both $|b|$ and $Q-|b|$ lie in $[Q-s,s]$ and have opposite parity. Choose $y$ of parity opposite to $n$. Now $c=(n-y^2)/Q$ is again a positive odd integer. Since $y\ge Q-s\ge |s+1-Q|$, the same bound on $Q+c$ gives a representation.

Here is a useful consequence of the first fact. If $0\le w_i<Q/2$ are integers with every signed sum a root modulo $Q\le s$, then for $W=\sum_i w_i$,

$$
W\le s\bmod Q,\qquad W<Q-(s\bmod Q). \tag{1}
$$

Start at the representative of $s+W$ and subtract $2w_i$ in turn. Every intermediate remainder is even, so adding the odd modulus on any step is impossible. Thus $2W\le (s+W)\bmod Q$. In particular $(s\bmod Q)+W<Q$, which yields both inequalities.

Fix an odd prime $p$ with $a^2\equiv n\pmod p$ and $p\nmid a$. Let $q$ be any odd positive integer coprime to $p$ for which $n$ has a root modulo $q$. Put $Q=pq$ and $u=|a q^{-1}|_p$, where $|v|_p$ is the absolute value of the representative of $v$ in $(-p/2,p/2)$. Thus $1\le u\le(p-1)/2$. We claim

$$
\begin{array}{ll}
s/2<Q\le s &\Longrightarrow u\le\lfloor s/q-p\rfloor,\\
s<Q<2s &\Longrightarrow \min(u,p/2-u)\le\lfloor p-s/q\rfloor .
\end{array} \tag{2}
$$

For the first line use (1) with $w_1=qu$ and $w_2=p|b p^{-1}|_q$ for any root $b$ modulo $q$. For $q=1$ take the second summand to be zero. Each signed sum is a root by the Chinese remainder theorem. In particular $qu\le s-Q$.

For the second line write $(Q-s)/q=t+f$, with $t$ a nonnegative integer and $0\le f<1$. Fix a centered root $b_0$ modulo $q$. Here $q<2s/p<s$, and (1) gives $|b_0|\le (1-f)q$ when $f>0$. The same bound is automatic for $f=0$. Lift $b_0$ to the two centered roots $b_0+iq$ and $b_0+jq$ modulo $Q$ whose residues modulo $p$ are $a$ and $-a$. The second fact gives $|b_0+iq|,|b_0+jq|<(t+f)q$, so $|i|,|j|\le t$. Since $i-j\equiv 2a q^{-1}\pmod p$, we get $\min(2u,p-2u)\le 2t$ as claimed.

In particular **no such $q$ can lie in**

$$
\frac{s}{p+1}<q<\frac{s}{p-1}. \tag{3}
$$

For either line of (2), a given $u$ specifies at most two residue classes of odd $q$ modulo $2p$. The second line allows at most $2t$ values of $u$. For a fixed $t\ge1$ its two possible new values are $t$ and $(p+1)/2-t$. We may overcount if the ranges overlap.

## 2. An explicit formula and a weighted lower bound

For a rational prime $l$ and $a\ge1$, define $\Lambda_K(l^a)$ to equal $2\log l$ if $l$ splits in $K$, $\log l$ if it ramifies, $2\log l$ if it is inert and $a$ is even, and $0$ otherwise. Extend by zero off the prime powers. Define $\widehat F(\gamma)=\int_{\mathbb R}F(v)e^{i\gamma v}\,dv$ and $C=2\gamma_E+2\log(8\pi)+\pi$, with $\gamma_E$ Euler's constant.

For our real quadratic field the [Poitou–Weil formula as stated by Belabas and Friedman, equation (1)](https://www.math.u-bordeaux.fr/~kbelabas/research/residue-arxiv.pdf#page=3) reads

$$
\begin{aligned}
\sum_\rho\widehat F(\gamma_\rho)
={}&-2\sum_{k\ge2}\frac{\Lambda_K(k)}{\sqrt k}F(\log k)
+4\int_0^\infty F(v)\cosh(v/2)\,dv+F(0)(\log\Delta-C)\\
&+\int_0^\infty(F(0)-F(v))(\operatorname{csch}(v/2)+\operatorname{sech}(v/2))\,dv .
\end{aligned} \tag{4}
$$

Here $\rho=1/2+i\gamma_\rho$ runs over nontrivial zeros with multiplicity. We use the critical-line input to take all $\gamma_\rho$ real. Our functions $F$ are continuous, even, compactly supported and piecewise analytic, with finitely many pieces extending analytically through their endpoints. In particular the bounded variation conditions in (4), including that for $(F(0)-F(v))/v$ on the positive half-line, hold.

For $0<h\le1/4$ and $T e^{-h}\ge2$, write

$$
\phi(v)=(1-|v|/h)_+,\quad
w(x)=\sqrt{T/x}\,\phi(\log(x/T)),\quad
B=\int_{\mathbb R}\phi(v)e^{v/2}\,dv=\frac{8(\cosh(h/2)-1)}h,\quad
\ell=\log T+h .
$$

We have $0\le w\le1$, increasing on its support up to $T$ and decreasing thereafter. The transform of $\phi$ is nonnegative because it is the normalized convolution of two identical centered interval indicators. Formula (4) with $F=\phi$ gives

$$
0\le\sum_\rho\widehat\phi(\gamma_\rho)
\le L+2\log(1/h)-2.77+2B . \tag{5}
$$

Indeed the pole integral is $2B$ and the prime term vanishes. The $\operatorname{sech}$ integral is at most $\pi$. The $\operatorname{csch}$ integral on $[0,h]$ is at most $2$ and the tail is $2\log\coth(h/4)\le2\log(4.1/h)$. Here $4\cosh(h/4)<4.1$. Use $\log\Delta\le L$ and $2+2\log(4.1)-2\gamma_E-2\log(8\pi)<-2.77$.

Next use $F(v)=\phi(v-\log T)+\phi(v+\log T)$. Its transform is $2\cos(\gamma\log T)\widehat\phi(\gamma)$, so the sum over zeros is at most twice (5). Multiply (4) by $\sqrt T/2$ and rearrange. The pole contribution is $(T+1)B$. As

$$
\operatorname{csch}(v/2)+\operatorname{sech}(v/2)=\frac{4e^{-v/2}}{1-e^{-2v}},
$$

the negative integral costs at most $2B/(1-(Te^{-h})^{-2})\le 8B/3$. This proves

$$
\sum_{k\ge2}\Lambda_K(k)w(k)\ge
(T-2)B-\sqrt T\bigl(L+2\log(1/h)-2.77+2B\bigr). \tag{6}
$$

Each ramified prime has at most one power in the open support because its endpoint ratio is at most $2$. Ramified primes contribute at most $\log\Delta\le L$. Each contributing inert power is the square of an odd integer $b$ and has coefficient at most $\ell$. The function $w(x^2)$ is unimodal and bounded by $1$. The number of odd integers in an interval is at most half its length plus one. Integration over superlevel sets gives

$$
\sum_{b\ge1,\ b\ {\rm odd}} w(b^2)
\le 1+\frac12\int_0^\infty w(x^2)\,dx
=1+\frac{h\sqrt T}{4}.
$$

Consequently, with the sum over all powers of split rational primes,

$$
2\ell\sum_{q\ {\rm split\ power}}w(q)\ge R(T,h,L)
:=(T-2)B-\sqrt T\bigl(L+2\log(1/h)-2.77+2B+h\ell/4\bigr)-L-\ell. \tag{7}
$$

More precisely the same lower bound holds for the sum with each $q=l^a$ weighted by $2\log l$ in place of $2\ell$.

## 3. An upper bound from residue classes

Let $p$ be any odd prime with $n$ a nonzero square modulo $p$. Every power $q=l^b$ of a split rational prime admits a root of $n$ modulo $q$. Indeed a root of $m$ modulo $l$ has nonzero derivative $2x$ and lifts successively to each higher power, then multiplication by $d$ gives the desired root of $n$. This includes $l\mid d$.

Set $Y=s/p$, $T=Y$, $0<h\le0.05$, $Ye^{-h}\ge2$, and put

$$
\rho=8/15,\quad D=28/15,\quad
A_h=\frac8h(\sinh(h/2)-h/2).
$$

We claim that an exception requires

$$
R(Y,h,L)\le 2\ell(3\rho YA_h+3Dph+3). \tag{8}
$$

First take $p>5$. In any interval of real length $t$ there are at most $\rho t+D$ integers coprime to $15$. Indeed in the increasing sequence $r_i$ of such integers, the values $i-\rho r_i$ are periodic and have range $13/15$ over $1,2,4,7,8,11,13,14$. Add one for the first point. In each odd class modulo $2p$, removing the multiples of $3$ and $5$ amounts to translating the step index because $2p$ is invertible modulo $15$. Thus on any interval the sum of $w$ in one retained class is at most $\rho/(2p)$ times the integral plus $D$ times the supremum, by integration over superlevel sets.

At $x\le Y$ condition (2) allows at most $2p(Y/x-1)$ classes, and at $x\ge Y$ it allows at most $4p(1-Y/x)$ classes. Here $s/2<pq<2s$ throughout the support. Integrate these bounds against $\rho w(x)/(2p)$, using $x=Ye^{-v}$ and $x=Ye^v$ respectively. The combined main contribution is

$$
3\rho Y\int_0^h 2\sinh(v/2)(1-v/h)\,dv=3\rho YA_h . \tag{9}
$$

For the supremum terms, at each integer $j\ge1$ at most two classes become available on the lower side starting at $v=\log(1+j/p)$, and at most four on the upper side starting at $v=-\log(1-j/p)$ for $j<p$. This follows from the floors in (2). Their suprema are $e^{v/2}(1-v/h)$ and $e^{-v/2}(1-v/h)$ respectively when $v<h$, and zero otherwise. They decrease with $j$. Bound the sums by integrals starting at index zero, using $j=p(e^v-1)$ and $j=p(1-e^{-v})$. The combined cost is at most

$$
2Dp\int_0^h(e^{3v/2}+2e^{-3v/2})(1-v/h)\,dv\le3Dph,
$$

since $1\le e^{3v/2}\le2$. Each excluded prime base $p,3,5$ contributes at most one power. For $p=3,5$ the whole support lies in (3), leaving only the base $p$. This proves (8) in all cases.

Since $h\le B\le1.001h$ and $6A_h\le1.001h^2$ by the power series, (8) implies

$$
(h-1.001\rho h^2\ell)\sqrt Y
\le L+2\log(1/h)-2.77+2B+h\ell/4+
\frac{6D p h\ell+7\ell+L+2B}{\sqrt Y}. \tag{10}
$$

## 4. Finding a small usable prime

For $L\ge 49.74$ there is an odd prime $p\le1.9L^2$ such that $n$ is a nonzero square modulo $p$. We prove this with a different test in (4).

Set

$$
z=\sqrt{1.9}\,L,\quad H=2\log z,\quad A=z-z^{-1}-H,\quad
f(v)=\mathbf1_{[-H/2,H/2]}(v)\sinh(v/2),\quad F=\frac{2}{A}(f*f).
$$

Here $z\ge68$, $A\ge0.875 z$, $\int f^2=A/2$, and $F(0)=-1$. The Fourier transform of the odd real function $f$ is purely imaginary for real arguments, so $\widehat F\le0$. The pole term in (4) is $A$ because $\int_{\mathbb R} f(v)e^{v/2}\,dv=A/2$. For $0\le v\le H$, direct integration gives

$$
A F(v)=(H-v)\cosh(v/2)-2\sinh((H-v)/2),
$$

and $F$ vanishes beyond $H$. For $v\ge0$ one has $-1\le F(v)\le 1/2$. The lower bound follows by Cauchy–Schwarz. Positive products in the convolution require both arguments positive up to a null set, and the squared norm of the positive part of $f$ is $A/4$.

For $0<v\le1$ differentiation gives

$$
AF'(v)\le0.27 H+(z+z^{-1})/2\le0.65A .
$$

Here $H/z$ decreases for $z\ge68$ and $\sinh(1/2)<0.54$. The loss from the last integral of (4) is bounded by

$$
\int_0^\infty(1+F(v))(\operatorname{csch}(v/2)+\operatorname{sech}(v/2))\,dv
\le 1.30+3\log\coth(1/4)+1.5\pi<C-0.4 .
$$

Indeed use $1+F(v)\le0.65v$ for the $\operatorname{csch}$ integral up to $1$, and $1+F\le1.5$ elsewhere. Writing $W(k)=F(\log k)/\sqrt k$, formula (4) yields

$$
2\sum_{2\le k\le z^2}\Lambda_K(k)W(k)\ge A-L+0.4. \tag{11}
$$

For $1\le k\le z^2$ we have

$$
A W(k)=\tfrac12\log(z^2/k)(1+1/k)-z/k+1/z
\le \tfrac12\log(z^2/k)-(z-\log z)/k+1/z.
$$

Maximizing the last expression over positive real $k$ gives

$$
A W(k)\le\tfrac12\bigl(\log z-1.55\bigr), \tag{12}
$$

since the maximizer is $2(z-\log z)\ge1.8z$, $\log(1.8)>0.58$ and $2/z<0.03$.

For the ordinary Chebyshev function $\psi(x)=\sum_{k\le x}\Lambda(k)$ we use $\psi(x)\le\beta x$ on $1\le x\le z$. Take $\beta=1.04$ if $z\le100$, verified at the integers by $\psi(k)=\log\operatorname{lcm}(1,\ldots,k)$. Otherwise take $\beta=1.4$. Indeed $\psi(k)\le2k\log2$ follows by induction. Every prime power between $\lceil k/2\rceil$ exclusive and $k$ inclusive contributes its prime factor to $\binom{k}{\lfloor k/2\rfloor}$ by the factorial valuation formula. This coefficient is at most $2^k$, or $2^{k-1}$ for odd $k$ by symmetry. Add the induction bound for $\psi(\lceil k/2\rceil)$.

The contribution to the left side of (11) from even powers is at most

$$
\frac4A\sum_{b\le z}\Lambda(b)(\log(z/b)+1/z)
\le\frac{4\beta(z+1)}A .
$$

Here we dropped the negative term in the bound for $AW(b^2)$ and used $\sum_{b\le z}\Lambda(b)\log(z/b)=\int_1^z\psi(t)\,dt/t$.

Suppose no usable $p$ exists up to $z^2$. Each prime with a nonzero first-power coefficient in this range either ramifies, or splits and divides $d$. Their total first-power coefficients are at most $\log\Delta+2\log d=L$. For odd exponents $j\ge3$ the total coefficients are at most $2\beta$ times

$$
\sum_{\substack{3\le j\le H/\log2\\j\ {\rm odd}}}z^{2/j}
\le z^{2/3}+z^{2/5}+(\log z/\log2-2.5)z^{2/7}
\le0.51z .
$$

For the last inequality divide by $z$. All three resulting terms decrease for $z\ge68$, so check $z=68$. Thus (12) bounds the total odd-power contribution by $(\log z-1.55)(L+2\beta\cdot0.51z)/A$. Combining both contributions, the left side of (11) is at most $b+c(\log z-1.55)$ where

$$
(b,c)=(4.83,2.05)\quad(68\le z\le100),\qquad
(b,c)=(6.50,2.47)\quad(z>100).
$$

But $A-L+0.4\ge0.274z-2\log z-z^{-1}+0.4>b+c(\log z-1.55)$ in both ranges. Check the left endpoints and use the positive derivative of the difference. This contradiction proves the prime bound.

## 5. The infinite range

Now $n\ge10^{21}$ gives $L\ge49.74$. Choose $p$ from Section 4 and set

$$
Y=\frac{s}{p},\qquad Y_0=\frac{e^{L/2}}{3.801 L^2},\qquad
h=\frac{0.78}{\log Y},\qquad \ell=\log Y+h .
$$

We have $Y\ge Y_0$ since $s>e^{L/2}/2-1$ and $p\le1.9L^2$. Also $\log Y_0>15.7$ and $\log Y\le L/2$. In particular $0<h<0.05$, $Y e^{-h}>2$, $h\ell\le0.7825$. The coefficient on the left of (10) is at least $0.453/\log Y$, since $0.78(1-1.001\rho\cdot0.7825)>0.453$. On the right $2B+h\ell/4<0.30$ and $6D p h\ell+7\ell+L+2B<16.8 L^2$. As $\sqrt Y/\log Y$ increases for $Y>e^2$, we get

$$
0.453\frac{\sqrt{Y_0}}{\log Y_0}
\le L +2\log(L/1.56)-2.47 +16.8\frac{L^2}{\sqrt{Y_0}}. \tag{13}
$$

At $L=49.74$ the left side exceeds $74$ and the right side is below $71$. After division by $L$ the left side increases, because its logarithmic derivative is

$$
\left(\frac12-\frac1{\log Y_0}\right)\left(\frac12-\frac2L\right)-\frac1L>0.
$$

The right side after division by $L$ decreases, since $2\log(L/1.56)-2.47>2$ and $L/\sqrt{Y_0}$ decreases. This excludes every exception with $n\ge10^{21}$.

## 6. The finite range

It remains to treat $(256\,000\,000)^2\le n<10^{21}$. Thus $s<32\,000\,000\,000$ and $L<49.8$. Apply the [four-row small-prime certificate](SmallPrime.md) to obtain an odd prime $p$ such that $n$ is a nonzero square modulo $p$. We use the following bounds.

| Upper bound on $s$ | Upper bound $P$ on $p$ |
| ---: | ---: |
| 300,000,000 | 1700 |
| 400,000,000 | 1750 |
| 1,000,000,000 | 1880 |
| 32,570,000,000 | 2500 |

We must have $Y=s/p<6\,000\,000$. Otherwise take $h=0.05$ in (10). Then $t=\sqrt Y>2449$ and $\ell=2\log t+h<25$. Put $a=1.001\rho h^2$. The left side $(h-a\ell)t$ increases because $h>a(25+2)$. At $t=2449$ we have $\ell<15.66$, so the left side exceeds $71$. For the right side use $h\ell/4\le25h/4$ and note that $\ell/t$ is decreasing. The resulting upper bound is

$$
49.8+2\log20-2.77+0.101+25h/4+
\frac{49.8+0.101+(7+6D\cdot2500h)\cdot15.66}{2449}<63 .
$$

This contradiction proves the claim. In particular $s<15\,000\,000\,000$.

Divide $256\,000\,000\le s<15\,000\,000\,000$ into short intervals $S\le s<U$ with integral endpoints and $U\le1.065S$. For each such interval it suffices to test all primes $S/6\,000\,000<p\le P$. A common weight works throughout the interval. Set

$$
h=\frac14,\quad T=\frac{19S}{20p},\quad \ell=\log T+h.
$$

We have $L<2\log(2U)$, $T e^{-h}>2$ and $T<5\,700\,000$. To bound the weighted sum of split powers, a power of $p$ itself costs at most $2\log p$ since the support ratio is below $2$.

## 7. Finite prime-power count

For positive $q$,

$$
|\log(q/T)|\ge\frac{2|q-T|}{q+T},\qquad
\sqrt{T/q}\le\frac{q+T}{2q}.
$$

The first inequality follows by integrating or from the series for the inverse hyperbolic tangent. Thus

$$
w(q)\le \frac{(q+T-8|q-T|)_+}{2q}.
$$

Only $7T/9\le q\le 9T/7$ need be considered. We check that $s/2<pq<2s$ throughout this enlarged window. For $A=19S$, $B=20p$, $C=Bq$, the integer weight

$$
W(q)=\left\lceil\frac{1024}{2C}
\begin{cases}
9C-7A,& C\le A,\\
9A-7C,& C>A
\end{cases}
\right\rceil
$$

on this window lies in $[0,1024]$ and satisfies $1024w(q)\le W(q)$. The code skips the part outside the window before forming either difference.

Enumerate all odd prime powers $q$ in the enlarged window with $p\nmid q$. This includes every split prime power coprime to $p$ which can contribute. Indeed $2$ ramifies, and a split prime power admits a square root of $n$ even if its prime divides $d$, as shown in Section 3.

Let $a$ denote the centered absolute value of a root of $n$ modulo $p$. Write $m_p=(p-1)/2$, $r=|q|_p$ and $u=|a q^{-1}|_p$. Each of $a,r,u$ lies in $[1,m_p]$, and $a=|ru|_p$. By the two modular inequalities (2) above, the following alternatives include every contributing split power.

* For $pq\le s$ one must have $u\le\lfloor U/q\rfloor-p$.
* For $pq>s$ one must have $\min(u,m_p+1-u)\le p-\lceil S/q\rceil$. Here $p/2-u$ in (2) is a half-integer and the bound is integral, so one may take its ceiling $m_p+1-u$.

The relaxed alternatives may overlap. Counting both can only increase the upper bound.

For each $r$ store two histograms of $W(q)$. In the first, use the positive cutoff $\lfloor U/q\rfloor-p$ capped at $m_p$. In the second, use the positive cutoff $p-\lceil S/q\rceil$ capped at $\lceil m_p/2\rceil$. Ignore nonpositive cutoffs. Take suffix sums in each histogram. For a first-histogram suffix at index $j$ add its value to the total for $a=|rj|_p$. For a second-histogram suffix at $j$ add its value to the totals for $a=|rj|_p$ and $a=|r(m_p+1-j)|_p$, only once if they coincide. The map $u\mapsto |ru|_p$ permutes $1,\ldots,m_p$ because $p$ is prime and $r$ nonzero. Hence this sums exactly the two relaxed alternatives for every possible root.

Let $H$ be the largest total over $a=1,\dots,m_p$. For the actual root the sum of weights of split powers coprime to $p$ is at most $H/1024$. By (7) above a necessary condition for the exception is therefore

$$
R(T,h,L)\le 2\ell H/1024+2\log p. \tag{14}
$$

### The strict comparison

Let $N=\lfloor T\rfloor$, $t=\lceil\sqrt{N+1}\rceil$, and choose upward bounds $\ell^+\ge\log(N+1)+1/4$ and $L^+\ge 2\log(2U)$. The code checks $\ell^+\le16$ and $L^+\le49$. In (7) the pole factor satisfies $1/4\le B_h=8(\cosh(h/2)-1)/h\le1.003/4$. In particular

$$
2\log 4-2.77+2B_h<0.505,\qquad
2B_h+L+\ell+2\log p<82
$$

since $p\le2500$. A consequence of (14) is

$$
\lfloor N/4\rfloor
\le (L^++0.505+\ell^+/16)t+82+2\ell^+H/1024. \tag{15}
$$

The program proves the opposite strict inequality on all 33,303 pairs of prime and interval. It scales logarithms by $10^5$ and rounds $\ell^+/16$ upward at that scale. The smallest gap, in units of $1/(1024\cdot10^5)$, is $54\,519\,274\,768$. This excludes the exception.

To verify the logarithm bounds for a positive integer $x$, write $b=2^e\le x<2b$, $u=(x-b)/(x+b)\le1/3$. Then

$$
\log x=e\log 2+2\operatorname{arctanh}u
\le 0.69315e+2u+\frac{3u^3}{4}.
$$

Indeed the terms of degree at least three sum to at most $2u^3/(3(1-u^2))$. The numerical bound on $\log2$ follows, for example, by summing eight terms at $u=1/3$ with a geometric tail. The function on the right is increasing and the code rounds $u$ upward in units of $10^{-5}$.

## 8. Reproduction

Run [check_constants.py](check_constants.py) and the [small-prime verifier](check_small_p.py) with Python 3.9 or later. Compile [prime_windows.c](prime_windows.c) with a C99 compiler and run it without arguments.

```sh
python3 -I check_constants.py
python3 -I check_small_p.py
cc -std=c99 -O3 -o prime_windows prime_windows.c
./prime_windows
```

The [recorded output](audit/prime_windows.txt) lists all nine bands, covering 133 consecutive intervals. In each band the program adds the integer part of a fixed fraction of $S$ to obtain $U$, truncated at the band endpoint. Each successful trial proves failure of (15). Exit status zero means all trials passed. The Python constant checker independently reconstructs the interval coverage and verifies the scalar estimates with rational upper and lower bounds. It uses 20 terms of the inverse hyperbolic tangent series with a geometric tail for logarithms, Machin's identity for $\pi$, and $\gamma_E\ge H_{4000}-\log 4001$.

The C sieve marks odd composites through $9\,000\,000$ and relabels all higher powers of odd primes. This covers the enlarged window since $9T/7<9\,000\,000$. The program finds $603\,003$ odd prime powers and checks a storage cap of one million. Every integer weight is at most $1024$. For a given root each power contributes at most once per side, so histogram and total entries are at most $2\cdot10^6\cdot1024<2^{32}$. Both histogram indices are at most $1249$ and entries are reset during the suffix sums.

The products in the weight formula fit in 64 bits because $A\le19\cdot15\cdot10^9$, $B\le50000$ and $C\le50000\cdot9\cdot10^6$. The integer square root search uses upper endpoint $10000$. The scaled logarithm argument $u$ is at most $33334$ in units of $10^{-5}$. Its cube and all intermediate products fit in 64 bits. The scaled product $2\cdot1\,600\,000\cdot(2\cdot10^6\cdot1024)$ in (15) is below $7\cdot10^{15}$, and the remaining scaled terms also fit in 64 bits.

The [formal CRT argument](TwoSidedWindow.lean) includes the modular window restriction (2), the exclusion (3) and the integer cutoffs of Section 7. Their [axiom audit](audit/lean-windows.txt) uses only standard Lean axioms.

This proves the stated cutoff using the cited critical-line input. The integer checks verify the indicated computations. They do not formally verify the paper argument or address smaller $n$.
