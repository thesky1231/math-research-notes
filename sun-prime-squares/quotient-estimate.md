# Short quotients of shifted central binomial coefficients

This supplement is a mathematical argument. The asymptotic estimate here has not been formalized in Lean. The interpolation obstruction in Section 1 is independently verified in [NoAffine.lean](NoAffine.lean), with [the audit](no_affine_audit.txt) and [its input](AuditNoAffine.lean). The [main Lean file](A232898.lean) proves the separate implication from a small quotient complement to coverage in [OEIS A232898](https://oeis.org/A232898).

For an odd prime $p$ set $h=(p-1)/2$ and
$U_j=(2j+1)\binom{2j}{j}\in\mathbb F_p^\times$ for $0\le j<h$.
Write $Q_p=\{U_b/U_j:0\le b,j<h\}$.

**Claim.** As $p$ tends to infinity through primes,

$$
|\mathbb F_p^\times\setminus Q_p|
  \ll p^{5/6}(\log p)^{2/3}.
$$

The same bound holds if one keeps only positive prime differences $b-j\le p^{1/6}(\log p)^{1/3}$. This proves an asymptotic density statement for the quotient set. It falls short of the sufficient condition $4|\mathbb F_p^\times\setminus Q_p|^2+5<p$ for complete coverage modulo $p^2$.

The argument adapts the short-difference strategy used for factorials by [Grebennikov, Sagdeev, Semchankau and Vasilevskii](https://arxiv.org/abs/2204.01153). The maps here are rational functions. We give a separate irreducibility argument and use triangular weights in the second moment.

## 1. Rational maps with consecutive factors

For a positive integer $d$ let

$$
f_d(X)=4^d\prod_{i=1}^d\frac{X+i+1/2}{X+i}
       =\frac{P_d(X)}{Q_d(X)},
$$

where $Q_d$ is monic. For the remainder of this note all differences $d$ are primes with $53\le d<p/4$. The displayed polynomials are coprime, and the zeros and poles are simple. We have $f_d(j)=U_{j+d}/U_j$ for $0\le j\le h-1-d$.

**Lemma.** Over $\overline{\mathbb F}_p$ the off-diagonal curve with equation

$$
\frac{P_d(X)Q_d(Y)-P_d(Y)Q_d(X)}{X-Y}=0
$$

is irreducible.

**Proof.** Work over the algebraic closure $k$ of $\mathbb F_p$. Put $f=f_d$ and let $G$ be the group of the splitting field of $P_d(X)-TQ_d(X)$ over $k(T)$ acting on its $d$ roots. This polynomial is irreducible, since it is linear in $T$ with coprime coefficients, and separable since $p>d$. If the transitive group $G$ is not doubly transitive, [Burnside’s theorem in the form proved by Müller](https://arxiv.org/pdf/math/0310200#page=1) places it in the affine group on $\mathbb F_d$.

The map at infinity has expansion $4^d(1+d/(2X)+O(X^{-2}))$ and is unramified there. No branch value is zero or infinity, since the zeros and poles are simple. At each branch value $\beta$, the ramification indices of its fibre give exactly the cycle lengths of some element of $G$. For completeness, in a local parameter $u$ at a point above $\beta$ we have $f-\beta=u^e g(u)$ for a unit $g$. Since $p>d$, the unit has an $e$th root in $k[[u]]$. The change of parameter $u\mapsto u g(u)^{1/e}$ exhibits the $e$ local branches as series in $(T-\beta)^{1/e}$. Taking the least common multiple $L$ of the indices in the fibre, multiplication of $(T-\beta)^{1/L}$ by a primitive $L$th root of unity acts by an $e$-cycle on each group of branches and restricts to a permutation in $G$.

A nonidentity affine transformation of a prime field either is a translation with one cycle of length $d$, or has a single fixed point and all other cycles of the same length $r\ge2$. The contributions to the total ramification, divided by $d-1$, are respectively $1$ and $1-1/r$. The sum of the contributions is 2 by [tame Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1F). Equivalently, $P_d'Q_d-P_dQ_d'$ has degree $2d-2$, and its zeros have multiplicities $e-1$.

Write $\infty$ for the translation case in this list of integers $r$. The only possible lists are

$$
(\infty,\infty),\quad (\infty,2,2),\quad
(2,2,2,2),\quad (3,3,3),\quad (2,4,4),\quad (2,3,6).
$$

Indeed each contribution is at least $1/2$, and three finite entries require $1/r_1+1/r_2+1/r_3=1$.

Set $m=12$ and $H(T)=\prod_\beta(T-\beta)^{m(1-1/r_\beta)}$ with $1/\infty=0$. All exponents are integers and the degree is $2m$. The function

$$
g(X)=H(f(X))/f'(X)^m
$$

has no finite pole. At a ramified point with index $r_\beta$ the orders of numerator and denominator are both $m(r_\beta-1)$. For a translation branch the numerator has order $md$ and the denominator $m(d-1)$. At a simple pole of $f$ the two pole orders are $2m$. At infinity $f'$ has a zero of order two in the coordinate $1/X$ and $H(f)$ stays finite. Consequently $g$ is a polynomial of degree at most $2m$.

Let $x_i=-i-1/2$ and $D_i=f'(x_i)$ for $1\le i\le d$. Since $H(0)\ne0$, the polynomial $G_0(Z)=g(-Z-1/2)$ is nonzero and $G_0(i)=H(0)D_i^{-m}$. At the simple root $x_i$, the derivative of the numerator is $4^d(-1)^{i-1}(i-1)!(d-i)!$ and the quotient $Q_d(x_{i+1})/Q_d(x_i)$ equals $(-i-1/2)/(d-i-1/2)$. Consequently

$$
\frac{D_{i+1}}{D_i}=
\frac{i(d-i-1/2)}{(d-i)(i+1/2)}
\quad (1\le i<d).
$$

Thus
$$
G_0(Z+1)Z^m(d-Z-1/2)^m
=G_0(Z)(d-Z)^m(Z+1/2)^m. \tag{1}
$$
Initially (1) holds at $Z=1,\dots,d-1$. The difference has degree at most $4m=48$ and $d-1>48$, so it is an identity. Taking $Z=0,-1,\dots,-24$ successively forces $G_0$ to vanish at all 25 points. The factors on the right are nonzero at these points because $d<p/4$ and $p>212$. This contradicts $\deg G_0\le24$. The theorem `QuotientInterpolation.no_affine_interpolation` verifies this last polynomial argument over every field of characteristic $p>4d$. Its recurrence is (1) after clearing the two denominators of 2.

Hence $G$ is doubly transitive. After adjoining one root $Y$, its stabilizer acts transitively on all other roots. The off-diagonal polynomial is therefore irreducible over $k(Y)$. It has no nonconstant content in $k[Y]$, since a common zero of the coefficients would force both $P_d$ and $Q_d$ to vanish there. This proves the lemma.

## 2. Mixed curves

For distinct prime differences $d,e$ the polynomial

$$
P_d(X)Q_e(Y)-Q_d(X)P_e(Y)
$$

is also absolutely irreducible. In fact $k(X)/k(T)$ and $k(Y)/k(T)$, given by $T=f_d(X)=f_e(Y)$, have coprime degrees $d,e$. Their compositum has degree divisible by both and at most $de$, hence degree $de$. Therefore the equation for $X$ stays irreducible over $k(Y)$, and there is again no content in $k[Y]$.

For $d,e\le D$, the curves used below have total degree at most $2D<p$. Removing the diagonal for $d=e$ leaves a polynomial of degree $d-1$ in $X$, since the $X^d$ coefficient before division is $4^d Q_d(Y)-P_d(Y)\ne0$. In the mixed case the corresponding coefficient is $4^d Q_e(Y)-P_e(Y)\ne0$. Thus the irreducible curves all have degree strictly greater than one and no affine line component.

## 3. Weighted curve counts

Let $J=\{0,\ldots,\lfloor p/8\rfloor-1\}$ and $L=|J|$. On the additive group of $\mathbb F_p$ use the triangular weight $w=1_J*1_J/L$, with ordinary, unnormalized convolution. Thus $0\le w\le1$, $\sum w=L$, and its support consists of admissible starting indices for every $d\le D$ when $D=o(p)$. With the unnormalized Fourier transform we have

$$
\sum_\xi|\widehat w(\xi)|=L^{-1}\sum_\xi|\widehat{1_J}(\xi)|^2=p.
$$

For any of the curves $F(X,Y)=0$ above,

$$
\sum_{F(x,y)=0} w(x)w(y)=L^2/p+O(D^2\sqrt p). \tag{2}
$$

The affine point count for an absolutely irreducible plane curve is $p+O(D^2\sqrt p)$, including singular curves. See the estimate of Aubry and Perret stated in [Grebennikov et al., Section 3, proof of Lemma 4](https://arxiv.org/pdf/2204.01153#page=5). For any nonzero pair of frequencies $(u,v)$, the complete sum with phase $ux+vy$ over the affine points has modulus at most $2(\deg F)^2\sqrt p$ by [Garaev and Hernández, Lemma 1](https://arxiv.org/pdf/1505.05912#page=3). Their hypothesis holds because there is no divisor $uX+vY+c$.

In Fourier inversion the zero frequency gives the main term of (2) with the stated error. The others contribute at most $O(D^2\sqrt p)(\sum_\xi|\widehat w(\xi)|/p)^2$. No denominator or numerator vanishes on the support of $w$. For $x$ in this support and $1\le i\le D$, one has $1\le x+i<h$, so both $x+i$ and $2(x+i)+1$ are nonzero modulo $p$. The possible extra points from clearing denominators consequently carry zero weight. In a same-map collision, points where the off-diagonal curve meets the diagonal are harmless because we only need an upper bound and all weights are nonnegative.

## 4. The complement

Take all primes $d$ between 53 and $D$, numbering $m_D\asymp D/\log D$, and set

$$
R(z)=\sum_{d}\ \sum_{\substack{x\in\operatorname{supp}(w)\\ f_d(x)=z}} w(x).
$$

Then $\sum_z R(z)=m_D L$. For distinct $d,e$, (2) counts the contribution to the second moment. For $d=e$ the off-diagonal curve gives an upper bound for all unequal pairs by (2), and the diagonal costs at most $L$. Therefore

$$
\sum_z \left(R(z)-\frac{m_D L}p\right)^2
\ll m_D L+m_D^2D^2\sqrt p.
$$

Each missing nonzero value has $R(z)=0$ and contributes $(m_D L/p)^2$. Since $L\asymp p$, the complement has size
$O(p/m_D+D^2\sqrt p)$. Taking $D=\lfloor p^{1/6}(\log p)^{1/3}\rfloor$ proves the claim.


## 5. Application to the number of omitted classes

Write $M(p^2)$ for the number of classes omitted in the original interval. The preceding estimate gives

$$
M(p^2)\ll p^{25/18}(\log p)^{4/9}.
$$

This corollary uses Weil’s Kloosterman bound and the preceding geometric argument. The Lean result in [the joint bound](joint-bound.md) is the separate elementary estimate $M(p^2)\le19p^{19/12}$.

Indeed, put $t=|\mathbb F_p^\times\setminus Q_p|$ and let $N=(p+1)/2$. Write $C_d=\binom{2d}{d}$. For each omitted class $x+py$, form the point $(a,b)=(1/C_x,-y/C_x)$ in $\mathbb F_p^2$. As in [the digit construction](proof.md#2-a-four-digit-witness), both digits are in the lower half. For each of the $N$ indices $0\le d\le h$ the linear projection

$$
(a,b)\longmapsto (ad+b)/C_d
$$

takes values in the complement of $Q_p$, of size $t+1$ including zero. Write $E$ for the number of distinct points obtained. For each projection, Cauchy–Schwarz gives at least $E^2/(t+1)-E$ ordered collisions of distinct points. Any pair of distinct points collides for at most one $d$. Thus

$$
N(E^2/(t+1)-E)\le E(E-1).
$$

The finite projection bound is formalized in [Projections.lean](Projections.lean), which imports [JointBound.lean](JointBound.lean). Its theorem `SquareProjection.projected_bound` uses the equivalent coordinates $(C_x,y)$ and includes zero in the set of allowed exceptions. See [the checks](projection_audit.txt) and [their input](AuditProjections.lean).

Since $t=o(p)$, for all sufficiently large $p$ this gives $E\le(t+1)(N-1)/(N-t-1)\ll t+1$.

For a fixed $x$, the [row estimate](proof.md#6-the-unconditional-bound-for-each-row) improves to $O(\sqrt p)$ by using [Weil’s bound, with a proof by Harcos](https://www.renyi.hu/~gharcos/weil.pdf#page=1). One adds one for the zero argument in our convention. Both Kloosterman coefficients in a distinct-pole correlation are nonzero.

Finally use the [short-gap decomposition](joint-bound.md#controlling-repeated-multipliers) with a positive integer $K$. The at most $K^2$ close low digits contribute $O(K^2\sqrt p)$ missing classes. Each point $(a,b)$ and each block $\lfloor x/K\rfloor$ account for at most one other missing class. Hence

$$
M(p^2)\ll K^2\sqrt p+(1+p/K)(t+1).
$$

Take $K=\lceil p^{4/9}(\log p)^{2/9}\rceil$ and apply the bound for $t$ from Section 4. The resulting omitted proportion is $O(p^{-11/18}(\log p)^{4/9})$.
