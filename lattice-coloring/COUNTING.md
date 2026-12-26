# Positive relative lower density of three greedy bins

**Status.** This is an analytic proof for the [greedy lattice rule](LatticeColoring/Definitions.lean).
The [dyadic classification](LatticeColoring/DyadicBins.lean) and the small
connector colors used below have Lean proofs. So does the abstract finite
moment inequality in Section 2. The analytic estimates and their application
to the coloring have not been formalized in Lean or independently peer
reviewed.

## Theorem

Let $f$ be the greedy coloring in [OEIS A382518](https://oeis.org/A382518),
using nondegenerate lattice triangles with three distinct squared lengths.
For each $k=3,4,5$ there is a constant $c_k>0$ such that, for sufficiently
large $Y$,

$$
 \#\{Y<n\le 2Y:f(n)=k\}\ \ge\ c_k\,\frac{Y}{\sqrt{\log Y}} .
 \tag{1}
$$

This counts distinct squared lengths, once each. By the Landau–Ramanujan
theorem the right side has the same order as the number of sums of two
squares in this interval. In particular each bin has positive relative
lower density among representable lengths, also within its own exact
2-adic layer. No assertion is made about the existence or value of a limiting
proportion. [The classical counting asymptotic, formula (12)](https://arxiv.org/pdf/2109.03288#page=5)

Section 8 gives a uniform local version. For $64\sqrt Y\le H\le Y$, the
number in $(Y,Y+H]$ is bounded above and below by positive constant
multiples of $H/\sqrt{\log Y}$. Its proof also gives the needed comparison
with the full set of represented lengths directly.

We prove a slightly more general statement. Identify integer vectors with
Gaussian integers and write $Q(z)=z\bar z$. Call a vector odd when its norm
is odd. Let all positive odd represented norms be colored red, blue or green.
Suppose the color is a function of the norm. Impose these restrictions on
pairs of odd vectors $z,w$ whenever $0,z,w$ form a nondegenerate scalene
triangle.

* If $Q(z-w)\in\{2,4,8\}$, the vectors cannot both be red.
* If $Q(z-w)=10$, the vectors cannot both be blue.

Then the green norms satisfy (1). To apply this statement take
$s\in\{1,2,4\}$ and color $Q(z)$ by $f(sQ(z))$. The first two colors are
bins 1 and 2. By the [classification](DYADIC.md), the third is precisely
bin $3+\log_2 s$. The [common seeds](LatticeColoring/DyadicSeeds.lean)
and the lattice similarity of squared scale $s$ give the pair restrictions.
Taking $X=Y/s$ in the result for green norms in $(X,2X]$ proves (1).

The main point is to use **two possibly different representations of
the same central norm**. Each representation is tested against two
neighbors. Weighting the representations keeps a few highly represented
norms from accounting for the entire count.

## 1. Geometric tests and weights

Take the two ordered lists of offsets

$$
 P=(2+2i,\,1-i), \qquad B=(1+3i,\,-1+3i).
$$

For $P$, the two squared steps from the center are 8 and 2, and the
squared step between the neighbors is 10. For $B$ the corresponding
numbers are 10, 10 and 4. Consequently a red center forces a green
neighbor in test $P$, and a blue center forces a green neighbor in test
$B$, whenever all three pair restrictions apply. These conclusions
hold at any representation of the central norm.

All logarithms are natural. Put $L=\log X$, $\ell=\log L$,
$\eta=49/100$. For a nonzero Gaussian integer let $\Omega(z)$ count
its Gaussian prime factors with multiplicity, up to units. Write

$$
 w(z)=2^{-\Omega(z)}.
$$

For an ordered pair $D=(d_1,d_2)$ of distinct nonzero fixed offsets of
even norm, put $d_0=0$ and define

$$
 W_D(z)=\prod_{j=0}^2 w(z+d_j)
$$

when all the following conditions hold, and put it equal to zero
otherwise.

1. All three norms are odd and belong to $(X,2X]$.
2. For each pair of the three vectors, its triangle with 0 is nondegenerate
   and scalene.
3. Each $\Omega(z+d_j)$ is at least $\eta\ell$.

Define $T_D(n)=\sum_{Q(z)=n} W_D(z)$. We use only the two tests above
and their versions with a neighbor as center, such as
$(-d_1,d_2-d_1)$. Moving the center within a triple preserves the weight
and the conditions. A useful consequence of the third condition is

$$
 0\le W_D(z)\le L^{-\gamma},\qquad
 \gamma=3\eta\log 2>1 .
 \tag{2}
$$

Here are the estimates needed. All constants may depend on the finite
list of offsets. The estimates are uniform in $X$.

$$
\begin{aligned}
 \sum_n T_D(n)^j &\ll X L^{-j-1/2} && (j=1,2,3), \tag{3}\\
 \sum_n T_P(n)T_B(n) &\gg X L^{-5/2}. \tag{4}
\end{aligned}
$$

Sections 3–7 give proofs. First we show that these estimates suffice.

## 2. Converting weighted tests to distinct norms

Let $S$ be the integers in $(X,2X]$ and let $G\subseteq S$ be the green
norms. Write $U=T_P$, $V=T_B$. For each test $D$ let $D_1,D_2$ be
the two tests with a neighbor as center. Put

$$
 A=U+T_{P_1}+T_{P_2}+T_{B_1}+T_{B_2}.
$$

We claim that

$$
 \sum_{n\in S}\min(U(n),V(n))\le \sum_{m\in G}A(m).
 \tag{4a}
$$

At a green center use $U(n)$ on the right. At a red center count the
triples contributing to $U(n)$ from one of their green neighbors.
These are covered by $T_{P_1}$ and $T_{P_2}$ on the right. For each
choice of neighbor the translation is injective on the original vectors
and preserves the weight. At a blue center do the same for $V(n)$.
Unrepresented or even central indices have both weights zero.

Since $(uv)^2\le\min(u,v)(u^3+v^3)$ for $u,v\ge0$, Cauchy–Schwarz
and (4a) give

$$
 \left(\sum_{n\in S} U(n)V(n)\right)^2
 \le\left(\sum_{m\in G} A(m)\right)
    \left(\sum_{n\in S}(U(n)^3+V(n)^3)\right).
$$

Square once more and use Cauchy–Schwarz on $G$ to obtain

$$
 \left(\sum_{n\in S} U(n)V(n)\right)^4
 \le \#G \left(\sum_{m\in G}A(m)^2\right)
    \left(\sum_{n\in S}(U(n)^3+V(n)^3)\right)^2 .
 \tag{4b}
$$

The [finite inequality](LatticeColoring/WeightedCounting.lean) is
checked in Lean with the mass bound (4a) as a hypothesis. By (3)
and the elementary inequality $(a_1+\cdots+a_5)^2\le5\sum a_i^2$,
the second moment of $A$ is $O(XL^{-5/2})$. Applying (3) and (4)
in (4b) now gives

$$
  X^4 L^{-10}\ll\#G\,(X L^{-5/2})(X L^{-7/2})^2,
  \qquad \#G\gg X/\sqrt L .
$$

## 3. Elementary estimates for Gaussian integers

We record the details of the estimates to specify the uniformity needed
in (3) and (4). Use one representative of every Gaussian prime up to
associates. Denote such a prime by $\pi$ and put $q=Q(\pi)$. We use unique
factorization and the Chinese remainder theorem in $\mathbb Z[i]$, which
is Euclidean by rounding both coordinates of a quotient. An ideal
generated by $d$ has index $Q(d)$ and is a rotated square lattice of
spacing $\sqrt{Q(d)}$.

For $T\ge3$,

$$
 \sum_{q\le T}\frac{\log q}{q}\ll\log T,\qquad
 \sum_{q\le T}\frac1q=\log\log T+O(1).
 \tag{5}
$$

For the first estimate sum $\log Q(z)$ over $0<Q(z)\le T$. Each prime
with $q\le T$ has $\gg T/q$ multiples there, by counting points in a
disk. For the lower bound in the second estimate, the Euler product
$\prod_{q\le T}(1-1/q)^{-1}$ includes the harmonic sum over all
nonzero elements of norm at most $T$ up to units. This sum is
$\gg\log T$. For the upper bound put $\sigma=1+1/\log T$. The first
estimate shows that replacing $1/q$ by $q^{-\sigma}$ costs $O(1)$.
The full Euler product at $\sigma$ is $\ll\log T$ by the disk count and
partial summation. Taking logarithms proves (5), since
$\sum_\pi 1/q^2<\infty$. The identical one-dimensional argument gives
$\sum_{p\le T}1/p=\log\log T+O(1)$ for rational primes $p$.

For fixed $0<u<1$ we will use

$$
 \sum_{0<Q(b)\le T}\frac{u^{\Omega(b)}}{Q(b)}
 \ll_u (\log T)^u.
 \tag{6}
$$

This follows from $4\prod_{q\le T}(1-u/q)^{-1}$. We also need a lower
bound of the same order if $Q(b)$ is odd and $\gcd(b,\bar b)=1$.
To see this, retain only conjugate pairs of nonassociate Gaussian primes
with norm at most $T^\delta$. Choose either no factor or one member of
each pair, with exponent one. The discarded primes are the prime above 2
and the self-conjugate primes up to associates, whose reciprocal norms
have finite sum. Indeed, the latter lie on the axes or diagonals and,
apart from the prime above 2, have square norm. Thus the product over
pairs of $(1+2u/q)$ is $\asymp_\delta(\log T)^u$ by (5). Under its
normalized weights, the mean of $\log Q(b)$ is at most
$u\sum_{q\le T^\delta}(\log q)/q\ll\delta\log T$. Fix $\delta>0$
small enough. Markov's inequality then leaves at least half the mass
with $Q(b)\le T$. These choices have the required coprimality, so

$$
 \sum_{\substack{0<Q(b)\le T,\ Q(b)\ {\rm odd}\\(b,\bar b)=1}}
 \frac{u^{\Omega(b)}}{Q(b)}\gg_u (\log T)^u .
 \tag{7}
$$

## 4. A uniform sieve for one Gaussian variable

We give a short version of the sieve argument, including its lower
bound. It will be used with the other factors of a product held fixed.

Let $a$ range over the Gaussian lattice points of a disk or circular
annulus of area comparable to $H$ and outer radius $O(\sqrt H)$. Its
center may be arbitrary. Let $F_j(a)=\lambda_j a+c_j$ be a fixed
number of nonconstant Gaussian linear forms with $0<t_j<1$ fixed.
Omit any argument where a form vanishes. Write

$$
 D=\sum_j(1-t_j),\qquad
 \Delta=\prod_j\lambda_j\prod_{j<h}(\lambda_jc_h-\lambda_hc_j).
$$

If $\Delta\ne0$, then for an absolute power depending only on the number
of forms,

$$
 \sum_a\prod_j t_j^{\Omega(F_j(a))}
 \ll H(\log H)^{-D}\prod_{p\mid Q(\Delta)}(1+C/p).
 \tag{8}
$$

Here and below $p$ denotes a rational prime. If the $c_j$ belong to a
fixed finite set, all forms with $c_j=0$ have unit leading coefficient,
and the nonzero values have $Q(F_j(a))\le H^{C_0}$ for a fixed $C_0$,
we also have

$$
 \sum_{a,\ Q(a)\ {\rm odd}}\prod_j t_j^{\Omega(F_j(a))}
 \gg H(\log H)^{-D}.
 \tag{9}
$$

The lower bound permits coinciding roots. Its constant is uniform in the
leading coefficients under the stated hypotheses. The constant in the
upper bound is independent of the coefficients, apart from the displayed
product.

### Local weights

Take $Z=H^\epsilon$, with a sufficiently small fixed $\epsilon>0$.
Initially use only primes with $q_0<q\le Z$, where $q_0$ is a sufficiently
large fixed constant. For (8), ignore primes dividing $\Delta$ and
replace each weight by $t_j$ on the single residue $\pi\mid F_j(a)$
and 1 elsewhere. Multiplying the resulting local weights gives an
upper bound for the original weight. There are distinct roots modulo
each retained prime, so its local mean is $1-D/q$.

For (9), enlarge $q_0$ past the norms of the nonzero constants $c_j$.
At each of these medium-sized primes, give weight zero if any
$\pi^2\mid F_j(a)$. Otherwise use the product of the $t_j$ for which
$\pi\mid F_j(a)$. Each form has at most one root modulo $\pi$ and at
most one modulo $\pi^2$, since a nonunit coefficient modulo $\pi$ then
forces the constant to be nonzero modulo $\pi$. The local mean is at
least $1-D/q-O(1/q^2)$, even if roots coincide. This follows by bounding
the loss in a product of numbers in $[0,1]$ by the sum of the losses.

At the finitely many primes with $q\le q_0$, restrict to one fixed
residue class of $a$ modulo a product of bounded powers. It can be
chosen so that $Q(a)$ is odd and all the valuations of the forms at
these primes are bounded independently of the coefficients. In fact,
if $c_j\ne0$ and $e>v_\pi(c_j)$, at most $q^{v_\pi(c_j)}$ residues
modulo $\pi^e$ solve $\pi^e\mid F_j(a)$, by the linear congruence.
For $c_j=0$ the coefficient is a unit. Choose $e$ large enough that
the union of all forbidden classes occupies less than half of the
residues. At $1+i$ this still leaves an odd residue. Apply the Chinese
remainder theorem. Finally, primes above $Z$ contribute only a bounded
number of factors with multiplicity, by $Q(F_j(a))\le H^{C_0}$.
Thus the medium-prime product on the selected class, times a fixed
positive constant, is a lower bound for the original weight. A zero
of any form can simply be omitted.

### Justification for multiplying the means

For clarity, the following truncation argument proves that the average
of the product of the local weights is comparable to the product of
their means. A prescribed class at the small primes only introduces a
fixed density factor.

Denote a local weight by $1-b_\pi$ with $0\le b_\pi\le1$ and mean
loss $O(1/q)$. It is periodic modulo $\pi^2$. Divide the primes into
blocks

$$
  Z^{2^{-j-1}}<q\le Z^{2^{-j}}, \qquad j=0,1,\ldots,
$$

stopping at $q_0$. The sum of mean losses in any block is bounded by
a constant $B_0$ by (5). Use as a comparison model independent uniform
residues modulo all $\pi^2$. In this model the expected product of the
weights in each block is bounded below by a fixed positive $\rho$,
since $q_0$ was taken large.

In block $j$ let $e_d$ be the degree-$d$ elementary symmetric function
of its losses. Write $P_j$ for its true product, $U_j$ for the alternating
sum of the $e_d$ through even degree $m_j=2M+2j$, and $E_j=e_{m_j+1}$.
Bonferroni's inequalities for numbers in $[0,1]$ give
$0\le P_j\le U_j$ and $0\le U_j-P_j\le E_j$. They follow, for instance,
by using independent events of the indicated probabilities. Consequently

$$
 \prod_j U_j-\sum_j E_j\prod_{h\ne j}U_h
 \ \le\ \prod_j P_j\ \le\ \prod_j U_j .
$$

The model mean of $E_j$ is at most $B_0^{m_j+1}/(m_j+1)!$. Choose
$M$ so that the sum of these bounds is at most $\rho/4$. By independence
of blocks, the means of both bounding expressions are comparable to
the mean of the true product. In particular the lower expression has
positive mean at least three quarters of the upper mean.

Each monomial of a bounding expression uses distinct primes with product
of norms at most
$Z^{\sum_{j\ge0}(2M+2j+1)2^{-j}}\le H^{1/20}$ by our choice of
$\epsilon$. Its modulus, including the optional small-prime class, has
norm $O(H^{1/10})$. For a periodic function bounded by 1 with modulus
of norm $d$, its lattice average in the given region differs from the
uniform residue average by $O(\sqrt{d/H}+d/H)$. Indeed each residue is
a translate of a rotated square lattice of spacing $\sqrt d$, and only
cells meeting the boundary cause a discrepancy. There are
$O(H^{1/20}(1+\log\log H))$ monomials with multiplicity by unique
factorization, the disk count and the number of blocks. Their total
normalized error is $O(H^{-1/3})$. This is negligible compared with any
fixed negative power of $\log H$. The Chinese remainder theorem identifies
the uniform residue average of each monomial with its model average.
This proves the asserted comparison.

Multiplying the local means and using (5) now gives (9). For (8) the
omitted primes dividing $\Delta$ cost a factor
$\prod_{\pi\mid\Delta}(1+O(1/q))$, bounded by the product in (8) since
at most two nonassociate Gaussian primes lie above any rational prime.

## 5. Averaging the exceptional-prime factor

This step avoids a loss of a power of $\log\log X$ in the final count.
For a fixed nonzero polynomial $F$ with integer coefficients in the
real and imaginary parts of $h$ Gaussian variables, put

$$
 G(m)=\prod_{p\mid m}(1+C/p)\quad(m\ne0).
$$

For $0<u<1$ fixed, we claim

$$
 \sum_{\substack{0<Q(b_j)\le 2X\ (1\le j\le h)\\F(b)\ne0}}
  G(F(b))\prod_{j=1}^h\frac{u^{\Omega(b_j)}}{Q(b_j)}
  \ll_{F,C,u} L^{hu}.
 \tag{10}
$$

For $h=0$ the assertion is immediate. Everywhere else
$|F(b)|\le X^{O_F(1)}$. For integers $m$ of this size,
$G(m)\ll(1+\ell)^{O_C(1)}$. Indeed split the primes at $L$, use the
rational version of (5) below $L$, and above it use that the number
of distinct prime divisors is $O_F(L)$.

If any $Q(b_j)<\exp(L^{4/5})$, (6) and the preceding crude bound
give $O(L^{hu-u/5}(1+\ell)^{O_C(1)})$, which suffices. For the remaining
variables use dyadic shells $J_j<Q(b_j)\le2J_j$, with
$\log J_j\gg L^{4/5}$. Expand $G(m)$ over positive squarefree divisors
$d\mid m$ with weights $C^{\omega(d)}/d$, where $\omega(d)$ counts
distinct rational prime factors. The terms with $d>\exp(L^{2/3})$
contribute at most

$$
 \exp(-L^{2/3}/2)\prod_{p\mid m}(1+C/\sqrt p)
 \le \exp(-L^{2/3}/2+O_{F,C}(\sqrt L))=o(1)
$$

uniformly, by splitting at $L$ again. Their total is bounded using (6).

For a smaller $d$ and any Gaussian residue $v$ modulo the rational
integer $d$, (8) applied to $dc+v$ gives

$$
 \sum_{\substack{J<Q(b)\le2J\\ b\equiv v\bmod d}}
     \frac{u^{\Omega(b)}}{Q(b)}
 \ll \frac{C_1^{\omega(d)}}{d^2}(\log J)^{u-1}.
$$

In fact the translated annulus of possible $c$ has area comparable to
$J/d^2$, and $\log(J/d^2)\asymp\log J$. The discriminant factor for
this single form is supported on primes dividing $d$.

Modulo a prime $p$, at most $C_Fp^{2h-1}$ residue tuples are zeros
of $F$. For primes not dividing the content this is the elementary
degree bound for a polynomial over a field, obtained by induction on
the variables and the univariate root bound. Enlarge $C_F$ for the
finitely many other primes. By the Chinese remainder theorem at most
$C_F^{\omega(d)}d^{2h-1}$ residue tuples obey $d\mid F(b)$.
Combining these bounds, the total for a fixed tuple of shells is at most

$$
 \left(\prod_j(\log J_j)^{u-1}\right)
 \sum_{d\ {\rm squarefree}}\frac{C_2^{\omega(d)}}{d^2}
 \ll \prod_j(\log J_j)^{u-1}.
$$

Summing the dyadic shells gives (10).

## 6. Upper bounds for repeated central norms

We prove (3) by induction on $j=1,2,3$. Expand the moment as a sum
over ordered $j$-tuples $z_1,\ldots,z_j$ of the same norm in $(X,2X]$.

First set aside tuples in which two centers are related by a map
$z_h=\xi z_i$ or $z_h=\xi\bar z_i$, where $\xi=c/c'$ with
$c,c'\in\{d_1,d_2,\bar d_1,\bar d_2\}$ and $Q(c)=Q(c')$. This set
includes 1. A fixed relation determines one
center from the other. By dropping the determined weight using (2)
and the induction hypothesis, their joint contribution for $j\ge2$
is

$$
 \ll L^{-\gamma} X L^{-(j-1)-1/2}\ll X L^{-j-1/2}.
 \tag{11}
$$

There are no such pairs for $j=1$.

### Factoring equal-norm tuples

Each tuple can be formed from $d=2^{j-1}$ nonzero Gaussian factors,
up to separate unit multipliers. Each center uses every factor once,
either unchanged or conjugated. The columns listing these choices can be
taken to be the $2^{j-1}$ possible conjugation patterns that leave the
first row unchanged. For example, for $j=3$ the centers, up to units,
can be written

$$
 abcd,\qquad ab\bar c\bar d,\qquad a\bar b c\bar d.
$$

To prove the assertion, factor the common norm into rational primes.
For a split prime of exponent $e$, each center uses $e$ Gaussian
prime factors chosen from a conjugate pair. List those $e$ choices
separately for each center in any order. At each of the $e$ positions
group the prime used by the first center into the factor indexed by
the pattern of agreement or conjugation in the other centers. For a
self-conjugate prime up to units, the multiplicity is the same in every
center, and it may be put in the all-unchanged column. Empty columns
are units. The elementary prime alternatives used here follow by
factoring $p=\pi\bar\pi$ when the rational prime $p$ is reducible in
$\mathbb Z[i]$. Irreducible rational primes stay prime. This procedure
covers every tuple, which is enough for upper bounds.

Choose a factor $a$ of maximal norm. Call the remaining factors
$b_1,\ldots,b_{d-1}$ and set $D_0=\prod Q(b_i)$. Then
$X/D_0<Q(a)\le2X/D_0$, with $H=X/D_0\gg X^{1/d}$.
For a row using $\bar a$ conjugate that entire row including its offsets.
The center in row $i$ is now $\lambda_i a$ with $Q(\lambda_i)=D_0$.
The offsets are either the original ones or their conjugates.
All weights are unchanged by conjugation.

Each center contributes one weight $2^{-\Omega(z_i)}$, so the product
of the central weights is exactly

$$
 u^{\Omega(a)}\prod_{h=1}^{d-1}u^{\Omega(b_h)},\qquad u=2^{-j}.
$$

The neighbors supply $2j$ forms $\lambda_i a+c$ with parameter $1/2$.
Together with the form $a$ of parameter $u$ their roots are distinct.
Indeed no offset is zero, offsets in a row differ, and a root equality
between rows would force the two centers to be related by one of the
maps excluded in (11). This uses the equality of the norms of the
coefficients $\lambda_i$.

We may now discard all other restrictions when summing in $a$. For
each of the finitely many choices of maximal factor, units and row
conjugations, $F(b)=Q(\Delta)$ from (8) is a fixed integer polynomial
in the real and imaginary parts of the remaining factors. If it vanishes
identically there are no retained tuples for those choices. Otherwise
restrict to $F(b)\ne0$ and use (8). The contribution is at most

$$
 \ll X L^{u-1-j}
   \sum_{\substack{0<Q(b_h)\le2X\\F(b)\ne0}}
   G(F(b))\prod_h\frac{u^{\Omega(b_h)}}{Q(b_h)}
 \ll X L^{du-1-j}=X L^{-j-1/2}.
$$

Here we used $\log H\asymp\log X$, (10), and
$du=2^{j-1}2^{-j}=1/2$. This completes the induction, including the
single-row case with no remaining factors.

## 7. A lower bound for the two different tests

Use the explicit pair of centers

$$
 z_1=ab,\qquad z_2=a\bar b,
 \qquad Q(b)\le X^{1/4},\quad Q(b)\ {\rm odd},\quad (b,\bar b)=1,
 \qquad 5X/4<Q(ab)\le 7X/4 .
 \tag{12}
$$

Take $a,b$ nonzero and $Q(a)$ odd. A given ordered pair of centers
is counted at most four times, since $a$ is their Gaussian greatest
common divisor up to a unit. For $X$ large all six vectors of the two
tests have odd norms in $(X,2X]$, including the four neighbors.

Temporarily omit the triangle and lower-$\Omega$ restrictions. For fixed
$b$ the product of the two triple weights equals

$$
 (1/4)^{\Omega(b)}(1/4)^{\Omega(a)}
 \prod_{p\in P}(1/2)^{\Omega(ba+p)}
 \prod_{q\in B}(1/2)^{\Omega(\bar b a+q)} .
$$

Apply (9) with $H=X/Q(b)\ge X^{3/4}$ and parameters $1/4$ and four
copies of $1/2$. All hypotheses hold because the shifts are fixed,
the central form is $a$, and the norms of the forms are $O(X)$.
The result for each $b$ is
$\gg (1/4)^{\Omega(b)}(X/Q(b))L^{-11/4}$.
Summing by (7) gives a lower bound $\gg X L^{-5/2}$.

### Removing the two temporary relaxations

The scalene and determinant tests can fail only on a fixed finite union
of affine lines for either center. The norms already exceed every
connector length. Each line supplies $O(\sqrt X)$ centers. Each central
norm has $O_\delta(X^\delta)$ representations for any fixed
$\delta>0$, by the divisor bound. For completeness, unique factorization
bounds the representation count by $4\prod_{p^e\parallel n}(e+1)$.
For $p\ge 2^{1/\delta}$ use $e+1\le 2^e\le p^{\delta e}$, and for
the finitely many smaller primes absorb
$\sup_e(e+1)p^{-\delta e}$ into the constant. Thus these exceptions
are negligible even with all weights replaced by 1.

For the lower-$\Omega$ tests take $\lambda=1/100$. For any of the six
arguments $v$,

$$
 {\bf 1}_{\Omega(v)<\eta\ell}
 \le L^{\lambda\eta}\exp(-\lambda\Omega(v)).
$$

To bound the weighted sum with this extra exponential factor, apply
(8) in $a$ and then (10) in $b$. The roots of the forms are distinct
for every nonzero $b$. The two lists of squared offsets are $\{2,8\}$
and $\{10,10\}$, so $p/b=q/\bar b$ across the lists is impossible.
Within each list the offsets differ.

More explicitly, if the common central parameter on $a,b$ is $u$ and
the four neighbor parameters are $t_1,\ldots,t_4$, the bound is

$$
 \ll X L^{2u-1+\sum_{j=1}^4(t_j-1)} .
$$

The exponent is $-5/2$ for the original parameters. For a small central
argument replace $u=1/4$ by $e^{-\lambda}/4$ on both $a$ and $b$.
For a small neighbor replace just its parameter by $e^{-\lambda}/2$.
Either change lowers the exponent by $(1-e^{-\lambda})/2$, strictly
more than $\lambda\eta$ since
$1-e^{-\lambda}\ge\lambda-\lambda^2/2$. The six discarded sums are
therefore $o(X L^{-5/2})$ altogether.

The retained sum in (12), divided by its multiplicity bound of four,
proves (4). Section 2 now gives (1).


## 8. Short intervals down to the square-root scale

Here is a strengthening of (1). For all large $Y$, uniformly for
$64\sqrt Y\le H\le Y$ and $k=3,4,5$,

$$
 \#\{Y<n\le Y+H:f(n)=k\}\ \asymp\ \frac{H}{\sqrt{\log Y}} .
 \tag{13}
$$

The proof keeps a large common Gaussian factor when estimating the
second and third moments. Without this restriction, the annulus for the
free variable in Section 6 can become too thin for the sieve estimate.

It suffices to work with odd reduced norms in $(X,X+J]$, where
$32\sqrt X\le J\le X$. We then take $X=Y/s,\ J=H/s$ with $s\le4$.
All logarithmic parameters $L,\ell$ still use $X$.

### A disk estimate uniform in the translation

For $R\ge2$, the number of lattice points in a disk of radius $R$
with arbitrary center differs from its area by $O(R^{2/3})$. Here are
details for the version we need. Smooth the indicators of concentric
disks of radii $R\pm h$ with a nonnegative smooth bump of integral
one supported in the disk of radius $h=R^{-1/3}$, obtained by rescaling
one fixed bump. The resulting functions bound the original indicator
above and below. Periodizing each function and expanding its absolutely
convergent Fourier series gives Poisson summation.

For nonzero integer frequencies $m$, the disk transform is
$O(R^{1/2}|m|^{-3/2})$ uniformly in the center. To see this, integrate
a derivative along $m$ and apply the divergence theorem. The resulting
bound is $O(R/|m|)$ times the absolute value of an integral with phase
$2\pi(R\pm h)|m|\cos\theta$ and amplitude $\cos\theta$. For
$T=2\pi(R\pm h)|m|$, remove neighborhoods of radius $T^{-1/2}$ of
the two stationary points. Their contribution is $O(T^{-1/2})$.
On the remainder, one integration by parts gives the same bound since
both the endpoint terms and the integral of the absolute derivative
of $\cot\theta$ there are $O(T^{1/2})$ before the factor $1/T$.
Translation contributes a phase of modulus one.

The bump contributes a factor $O((1+h|m|)^{-3})$ by integration by
parts. Summing in dyadic frequency ranges gives a total nonzero
frequency bound $O(R^{1/2}h^{-1/2})=O(R^{2/3})$. The zero frequency
differs from the original area by $O(Rh)=O(R^{2/3})$, proving the
estimate.

### The sieve in an annulus

In Sections 6 and 7 the range of the free variable will now be an annulus
with squared radii comparable to $X/D_0$ and area comparable to $J/D_0$,
where $1\le D_0\le X^{1/16}$. The same holds for an interior subannulus
of any fixed positive relative width. In (8) and (9) replace
$H(\log H)^{-D}$ by $(J/D_0)L^{-D}$, assuming form norms are bounded by
a fixed power of $X$ for the lower estimate. We justify this change.

Use $Z=X^\epsilon$ with $\epsilon$ small enough for the monomials in
Section 4 to have product of prime norms at most $X^{1/40}$ and
modulus of norm $d\ll X^{1/20}$ including the fixed small-prime class.
Within each residue class, divide by a generator of the modulus.
The two disks then have radii comparable to $\sqrt{X/(D_0d)}$. Summing
their errors over the $d$ residues and normalizing by the area gives

$$
 \ll \frac{X^{1/3}(D_0d)^{2/3}}{J}
 \ll X^{-1/6+(2/3)(1/16+1/20)}
 = X^{-11/120}.
$$

There are $O(X^{1/40}(1+\ell))$ monomials with multiplicity. The total
normalized error is still smaller than any fixed negative power of
$L$. All local mean estimates are unchanged. The same comparison for
the full annulus $D_0=1$ also works for blocks of rational primes
$p\le Z$ with moduli $p$ of Gaussian norm $p^2$, and local losses of
mean $O(1/p)$. In that case count the monomials by their squarefree
rational products.

### Restricting the small prime factors

Choose a sufficiently small constant $\beta>0$ later. For nonzero $v$
write

$$
 S(v)=\prod_{Q(\pi)\le X^\beta} Q(\pi)^{v_\pi(v)} .
$$

In the definition of every test weight require $S(v)\le X^{1/16}$
for each of its three arguments, and replace the interval by $(X,X+J]$.
The condition survives every change of center within a triple.

We claim that the new weights satisfy

$$
 \sum_n T_D(n)^j\ll J L^{-j-1/2}\quad(j=1,2,3),\qquad
 \sum_n T_P(n)T_B(n)\gg J L^{-5/2}.
 \tag{14}
$$

For the upper bound, partition the representations of each $n$
according to their multiset of Gaussian prime factors of norm
$>X^\beta$, up to units. There are $O_\beta(1)$ classes. Indeed,
there are at most $\log(2X)/(\beta\log X)$ such factors with multiplicity,
and only two conjugate choices per factor of a split prime. Thus by
convexity the $j$-th power of the entire sum is at most a constant times
the sum of the $j$-th powers within the classes.

For a tuple in one class all its large primes can be placed in the
all-unchanged column of Section 6. Use that column as the free variable
$a$. The product of the norms of the other columns is
$D_0\le S(z_1)\le X^{1/16}$. The induction for exceptional pairs in
(11) still applies, using the full moment of order $j-1$ as an upper
bound. The remaining tuples are estimated as in Section 6, now by the
annular version of (8) and the unchanged estimate (10). The factor
$X/D_0$ in the calculation becomes $J/D_0$, as required.

For the lower bound, use (12) with

$$
  Q(b)\le X^{1/32},\qquad
  X+J/3<Q(ab)\le X+2J/3 .
$$

All neighbors lie inside the new interval since each squared norm
changes by at most $2\sqrt{2X}\sqrt{10}+10<J/3$ for large $X$.
The annular lower estimate and (7) give $\gg J L^{-5/2}$ before
truncations. The lower-$\Omega$ restrictions cost $o(J L^{-5/2})$
by precisely the exponential tilts of Section 7 and the annular upper
estimate.

For the line exceptions we need a slight refinement. On any fixed
affine line the intersection with an annulus of squared-radius width
$J$ has total length at most $2\sqrt J$, by subtracting the square of
the perpendicular distance from both squared radii. Thus there are
$O(1+\sqrt J)$ lattice points there. Multiplying by $O_\delta(X^\delta)$
as before gives $o(J L^{-5/2})$, for example with $\delta=1/8$.

Finally we bound the losses from the new restrictions on $S$. If a
central restriction fails, then $S(a)>X^{1/32}$ since $Q(b)\le X^{1/32}$
and $S(\bar b)=S(b)$. For a failed neighbor restriction its corresponding
linear form $F(a)$ likewise satisfies $S(F(a))>X^{1/32}$.
In either case, for the affected form $F$ (possibly $F(a)=a$), use

$$
 {\bf 1}_{S(F(a))>X^{1/32}}
 \le \exp(-\lambda_0/(32\beta))\, S(F(a))^{\lambda_0/(\beta L)},
 \qquad \lambda_0=\log(3/2).
$$

The tilted weight in the free variable obeys the same annular upper
estimate with a constant independent of $\beta$. In fact, on primes of
norm $q\le X^\beta$ its parameter $t\in\{1/4,1/2\}$ becomes
$tq^{\lambda_0/(\beta L)}\le3/4$. On omitted primes this still gives
a factor at most one. On retained primes the total increase in the
logarithm of the product of local means is

$$
 \ll \sum_{q\le X^\beta}
    \frac{q^{\lambda_0/(\beta L)}-1}{q}
 \ll \frac1{\beta L}\sum_{q\le X^\beta}\frac{\log q}{q}
 \ll 1
$$

by (5). The uniform block bounds of Section 4 still hold. Averaging
the exceptional-prime factor in $b$ by (10), these six losses together
are at most $C\exp(-\lambda_0/(32\beta)) J L^{-5/2}$, where $C$ does
not depend on $\beta$. Choose $\beta$ small enough compared with the
constant in the untruncated lower bound. This proves (14). Section 2,
with $X$ replaced by $J$ in the prefactors of the estimates, gives
the lower bound in (13).

### Upper bound for all represented lengths in the same intervals

For completeness, we can obtain the required comparison directly.
Write $r(n)=\#\{z:Q(z)=n\}$. For $n=Q(z)>0$,

$$
 \frac1{r(n)}\le\frac14\prod_{\substack{p\mid n\\p\ {\rm split}}}\frac12
$$

by the two independent conjugate choices at each split rational prime.
Dropping primes above $Z$ enlarges the bound. For a split prime
$p=\pi\bar\pi$ the condition $p\mid Q(z)$ is the union of
$\pi\mid z$ and $\bar\pi\mid z$, of proportion $2/p-1/p^2$ modulo $p$.
The corresponding mean local weight is $1-1/p+1/(2p^2)$. By (5) the
sum of reciprocals of split primes up to $Z$ is
$\tfrac12\log\log Z+O(1)$, since all other Gaussian primes contribute
a bounded sum. The rational-prime version of the annular block estimate
therefore gives

$$
 \#\{X<n\le X+J:r(n)>0\}
 =\sum_{X<Q(z)\le X+J}\frac1{r(Q(z))}
 \ll J/\sqrt L .
$$

This proves the upper bound and the relative-density interpretation of
(13) without using a short-interval asymptotic for sums of two squares.

## Scope of the conclusion

The same argument works for any norm coloring obeying the four stated
connector restrictions. In the greedy problem it gives the scale of the
count for each of bins 3, 4 and 5. The proof does not imply that bins 1
and 2 have zero relative density or that the other three bins contain
almost all of their respective layers. The proof gives no useful numerical constant at modest cutoffs. Its final
truncation uses a small saving in a logarithmic exponent.

OpenAI Codex assisted with the mathematical arguments, code, verification and exposition. This is an AI-assisted research draft awaiting independent review.
