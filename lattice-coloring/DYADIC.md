# Three dyadic layers and fourth-root gaps in A382518

Put $Q(x,y)=x^2+y^2$. Write $f(n)$ for the greedy bin of the **squared** length $n$. We use the
[formal rule](LatticeColoring/Definitions.lean) for
[Gordon Hamilton's sequence](https://oeis.org/A382518). The blocking
triangles have integer vertices, nonzero area and three distinct squared
lengths. A positive integer that is not a sum of two squares gets value zero.

## Results

**Classification.** Every positive $n$ with $f(n)\ge3$ satisfies the following rule.

| Exact power of 2 dividing $n$ | Greedy bin |
|---|---|
| $1$ | $3$ |
| $2$ | $4$ |
| $4$ | $5$ |
| $8$ or higher | At least $6$ |

Thus the parity assertion for bin 3 is the first case of one rule. The
hypothesis matters. For instance $f(9)=1$ and $f(10)=2$.
Among $n\le160$, precisely $80=16\cdot5$ and $160=32\cdot5$ are
multiples of 8 with $f(n)\ge3$, by the finite table. Both reach bin 6.
Neither has two shorter bin-6 lengths available to block it. These first
two entries in bin 6 already have different 2-adic orders.
[Classification](LatticeColoring/DyadicBins.lean) ·
[Boundary example](LatticeColoring/DyadicBoundary.lean)

**Gaps.** For every integer $N\ge0$ and each $k\in\{3,4,5\}$, there is an $n$ with

$$
 f(n)=k,\qquad N<n\le N+68\lceil N^{1/4}\rceil+200 .
$$

In particular, every one of these bins is infinite and its successive
gaps at $N$ are $O(N^{1/4})$. The classical two-square argument already
has this exponent for unrestricted sums of two squares. The extra step
here forces a specified greedy bin in five candidates.
[Classical argument, Kalmynin, Theorem 1](https://arxiv.org/abs/1706.07380) ·
[Five candidates](LatticeColoring/DyadicLines.lean) ·
[Gap theorem](LatticeColoring/DyadicGaps.lean)

**Vector densities.** Fix an integer center and a square containing
$2R$ consecutive integer coordinates in each direction. Restrict to
vectors $v$ with $Q(v)$ odd. For the three tests

$$
 f(Q(v))=3,\qquad f(2Q(v))=4,\qquad f(4Q(v))=5,
$$

the lower limits of the proportions as $R\to\infty$ are at least
$3/5,\ 11/20,\ 2/5$, respectively. The bounds are uniform in the
center. Distinct vectors of equal norm are counted separately.
The [finite box theorem](LatticeColoring/DyadicBoxes.lean) gives an
explicit error term. The [separate analytic proof](COUNTING.md) addresses relative lower
density among distinct represented lengths. That argument is not part
of the Lean verification.

## 1. Passing to a smaller lattice

The map $(x,y)\mapsto(x+y,x-y)$ doubles
$Q$ and multiplies determinants by $-2$. Its image consists exactly
of the vectors with even $Q$, since the inverse uses
$((x+y)/2,(x-y)/2)$. Consequently a triple is a lattice triangle
if and only if the triple obtained by doubling all three squared lengths is.
This also holds for any iterated doubling. [Scale proof](LatticeColoring/DyadicScale.lean)

At scale $s$ with current bin $k$, maintain two statements.

* If $f(n)\ge k$, then $s\mid n$.
* If $f(sd)\ge3$, then $f(sd)\ge k$.

Both hold at $(s,k)=(1,3)$. We show that at each of
$(1,3),(2,4),(4,5)$, all members $sd$ of bin $k$ have $d$ odd.

Suppose $d$ is the least even exception. For every odd representable
$m<d$, $f(sm)$ lies in $\{1,2,k\}$. Indeed, a block of bin $k$
would give, after dividing the triangle by the scale, three odd squared
lengths. This is impossible because the sum of the three squared lengths
of a lattice triangle is even. Greediness and the second statement give
the asserted three choices.

After excluding all exceptions, the same argument applies to every odd
representable $m$. Any length reaching bin $k+1$ must now be
$s$ times an even number, and no length $2sd$ in bin 3 or above
can be in bin $k$. This proves both statements at $(2s,k+1)$.
Taking the three successive steps gives the table.

## 2. The common finite data

The [existing certificate through 200](LatticeColoring/Finite.lean)
gives the following facts for each $s\in\{1,2,4\}$.

| Reduced squared length $m$ | Value of $f(sm)$ |
|---|---|
| Every even $m$ with $0<m\le18$ | Less than 3 |
| $2,4,8,16,32$ | 1 |
| $10$ | 2 |
| $13,17,25,29,37,41$ | At least 3 |

Each of the six odd lengths in the last row that is smaller than $d$
therefore has color $k$. This argument only uses the truncated values
$\min(4,f(sm))$ from the old certificate.

Every representable even $d$ from 20 to 116 has a lattice triangle with
two distinct shorter sides in the last row. The following table lists
witnesses in that order. Each entry $(P,R)$ gives
$Q(P)<Q(R)<d$, a nonzero determinant, and squared distance $d$
between the two points.

| $d$ | Points | $d$ | Points | $d$ | Points |
|---|---|---|---|---|---|
| 20 | $(-3,-2),(1,-4)$ | 52 | $(-5,-2),(1,-6)$ | 82 | $(-4,-3),(5,-4)$ |
| 26 | $(-4,-1),(-3,4)$ | 58 | $(-4,-1),(-1,6)$ | 90 | $(-5,-2),(4,-5)$ |
| 32 | $(-4,-1),(0,-5)$ | 64 | $(-4,-3),(-4,5)$ | 98 | $(-3,-2),(4,5)$ |
| 34 | $(-5,0),(-2,-5)$ | 68 | $(-4,-3),(-2,5)$ | 100 | $(-5,-2),(1,6)$ |
| 36 | $(-3,-2),(-3,4)$ | 72 | $(-5,0),(1,-6)$ | 104 | $(-5,-2),(5,-4)$ |
| 40 | $(-4,-3),(2,-5)$ | 74 | $(-5,0),(2,-5)$ | 106 | $(-5,0),(4,-5)$ |
| 50 | $(-5,-2),(-4,5)$ | 80 | $(-5,-2),(-1,6)$ | 116 | $(-6,-1),(4,-5)$ |

The list is exhaustive by taking both nonnegative coordinates from 0 to
10. Each witness blocks bin $k$, disposing of all small cases.
[Kernel verification](LatticeColoring/DyadicSeeds.lean)

## 3. Two five-point configurations

For $d>116$, reflect and exchange coordinates to write $V=(x,y)$
with $Q(V)=d$ and $0\le y\le x$. Then $x\ge8$, $x+y>10$ and
$x+y$ is even. Select one row of the following table.

| Condition | $P$ | $A$ | $B$ | $C$ | $D$ |
|---|---|---|---|---|---|
| $x\ne4y,\ 2x\ne5y,\ x\ne3y+6$ | $(4,1)$ | $(2,3)$ | $(5,2)$ | $(3,-2)$ | $(5,-2)$ |
| Otherwise | $(4,3)$ | $(3,2)$ | $(4,-1)$ | $(1,4)$ | $(5,0)$ |

For any of the five points $R$, put $r_R=Q(V-R)$.
Every $Q(R)$ is in $\{13,17,25,29\}$, and $r_R$ is odd.
The condition $2V\cdot R>Q(R)$ gives $r_R<d$.
Also $r_R>Q(R)$ since $d>4Q(R)$. Thus each triangle $0,V,R$
can rule out color $k$ for $r_R$ once its determinant is nonzero.

Here are direct checks of the exceptional lines. For each of the six
connectors $RS=PA,AB,BP,PC,CD,DP$, the two remaining requirements are

$$
 2V\cdot(S-R)\ne Q(S)-Q(R), \qquad
 \det(V-R,V-S)\ne0 .
$$

Under the octant and parity conditions, the first row can fail only at
$x=4y$, $2x=5y$, or $x=3y+6$. In the second row the possible
failures are $3x=4y$, $2x=3y$, $y=0$, $x=3y+2$, $y=1$,
or $x=3y$. Intersecting the two lists under $x\ge8$, $0\le y\le x$
and even $x+y$ leaves only $(8,2),(9,1)$, both with $x+y=10$.
These checks include $\det(V,R)\ne0$ and all five dot-product tests.
The [Lean proof](LatticeColoring/DyadicPatch.lean) checks the linear
conditions for all eligible $x,y$.

In either row, the connectors around $P,A,B,P$ have colors $1,2,1$,
and those around $P,C,D,P$ have colors $2,1,2$.
All connectors have even squared length, so none can coincide with
either odd radial length at its ends. If all five radial colors were
in $\{1,2\}$, starting at $P$ in color 1 would successively force
$A$ to color 2 and $B$ to color 1, violating $BP$.
Starting in color 2 forces $C$ to color 1 and $D$ to color 2,
violating $DP$. Thus at least one radial length has color $k$.
Its triangle with $0,V$ contradicts the assumed exception.

## 4. Five consecutive points on a diagonal

Take $x+y>0,\ x\ge y,\ Q(x,y)>128$, and put
$V_i=(x+2i,y-2i)$ for $0\le i\le4$. Their squared norms increase
strictly. The line misses the origin. Points $j$ steps apart have
squared separation $8j^2$, at most 128, so every triangle with the
origin and two of the points is scalene and nondegenerate.

The values $f(8),f(32),f(72),f(128)$ are $1,1,2,1$.
If all five points had colors in $\{1,2\}$, then each of the pairs
$(0,3)$ and $(1,4)$ would need at least one point in color 1.
Any choice of these two points has separation 1, 2 or 4 steps, which
is forbidden in color 1. One point must therefore reach at least bin 3.

When $8\nmid Q(x,y)$, all the $Q(V_i)$ have the same 2-adic order.
Indeed, $Q(V_i)-Q(V_0)=4i(x-y)+8i^2$, and $x-y$ is even whenever
$Q(V_0)$ is even. The classification specifies the bin of the point
just found. Reapplying the argument to consecutive disjoint blocks
gives lower density at least $1/5$ along each such ray.

## 5. Scanning near a circle

For $N\ge128$, let $r=\lfloor\sqrt{2N}\rfloor$. Given $k$, choose
the largest $u\le r$ in the indicated residue class and set
$w=\lfloor\sqrt{2N-u^2}\rfloor$. Choose the least $t>w$ in the
second indicated class.

| $k$ | $u\bmod4$ | $t\bmod4$ |
|---|---|---|
| 3 | 1 | 1 |
| 4 | 0 | 2 |
| 5 | 2 | 2 |

The coordinates $x=(u+t)/2,\ y=(u-t)/2$ are integers and the five
squared lengths are

$$
 n_i=\frac{u^2+(t+4i)^2}{2} \qquad (0\le i\le4).
$$

They all exceed $N$ and have the desired 2-adic order. By the diagonal
argument some $n_i$ is assigned to bin $k$.

For any integer $z\ge0$ with $N\le z^4$, we have $12r\le17z^2$
by squaring. The bounds $u\ge r-3$ and $2N<(r+1)^2$ give
$w^2<8r$, so $8w\le27z$. Since $t+4i\le w+20$, we obtain

$$
  n_i-N\le\frac{(w+20)^2-w^2}{2}
          =20w+200\le68z+200.
$$

For $N<128$, the witnesses $137,130,148$ work in bins 3,4,5
respectively. Taking $z=\lceil N^{1/4}\rceil$ proves the bound.

## 6. Counting vectors in translated windows

Work in reduced coordinates, so a point $W$ has color $f(sQ(W))$.
An odd point has color 1, 2 or $k$, where $(s,k)$ is one of our
three layers. We examine points $V-P$ where $V=(x,y)$ is even and
all offsets $P$ are odd, with each coordinate between $-6$ and 6.
Call $V$ regular if for every pair of integers $(a,b)\ne(0,0)$
with $-12\le a,b\le12$, we have $\lvert ax+by\rvert>72$.

For two distinct offsets $P,Q'$, equal radial lengths would force
$2V\cdot(Q'-P)=Q(Q')-Q(P)$. Collinearity would force a similar
linear equality with right side $\det(P,Q')$ up to sign. Each
right side has absolute value at most 72. At a regular center both
are impossible, and the connector has even squared length. Hence
if the connector has color $j$, at most one endpoint has color $j$.

Let $A$ be the cross with center $(1,0)$ and four arms of length 2
parallel to the axes. Every pair in this set has reduced squared
separation 4, 8 or 16, hence connector color 1 at all three scales.

* For bin 3 take $B=\{(0,0),\pm(3,1),\pm(1,-3)\}$. Every connector
  in $B$ has squared length 10, 20 or 40, in bin 2. Among the 25
  offsets $A+B$, fixing the second summand gives at most one color 1.
  Fixing the first gives at most one color 2. There are at least
  $25-5-5=15$ points of color 3.
* For bin 4 take $B=\{(-2,0),(1,1),(-1,-3),(2,-2)\}$. The connector
  lengths after scaling are 20 and 40, both in bin 2. At least
  $20-4-5=11$ points have color 4.

In each case the sums are all distinct because the nonzero squared
separations within $A$ and within $B$ are disjoint.
[Both rectangular counts](LatticeColoring/DyadicWindows.lean)

For bin 5, interlace $A$ with its translate $A+(1,1)$. Read the
columns in order, first the top point and then the bottom point, and
return to the beginning.

| | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| $A$ | $(1,0)$ | $(3,0)$ | $(1,-2)$ | $(-1,0)$ | $(1,2)$ |
| $A+(1,1)$ | $(2,3)$ | $(0,1)$ | $(2,1)$ | $(2,-1)$ | $(4,1)$ |

The cycle has reduced squared step 10, so adjacent positions cannot
both have color 2. Each row contains at most one point of color 1.
If the cycle has at most four points of color 2, this leaves at least
four points of color 5. If it has five, they alternate and fill a row.
The other row then has at least four points of color 5.
[Cycle count](LatticeColoring/DyadicCycle.lean)

For the finite estimate take even centers in a square of side $2r$
with integer corners, including the lower endpoints of the coordinate
intervals and excluding the upper ones. There are $2r^2$ such centers.
An exceptional center lies on a line $ax+by=c$ for one of at most
$25^2\cdot145=90{,}625$ triples. Each line contains at most $2r$
centers. Write $M=\max(0,2r^2-181{,}250r)$. At least $M$ centers
are regular. Summing each local estimate over these centers and fixing
an offset gives an injective translation into the larger concentric
square of side $2(r+6)$. If $C_k$ counts the target vectors in the
larger square, then

$$
 3M\le5C_3,\qquad 11M\le20C_4,\qquad 2M\le5C_5.
$$

These are the [kernel-checked finite estimates](LatticeColoring/DyadicBoxes.lean).
The coarse line count was chosen for simplicity. Dividing by the
$2(r+6)^2$ odd vectors in the larger square and letting $r$ tend
to infinity gives the asserted lower limits.

## Checking the files

The new proof uses the original definitions, elementary triangle facts
and finite certificate. It is independent of the earlier five-case proof
for bin 3. Its Lean entry points are `HamiltonBins.dyadic_bins`,
`HamiltonBins.first_two_in_six`, `HamiltonBins.Dyadic.five_target`,
`HamiltonBins.fourth_root_gap` and `HamiltonBins.Dyadic.three_box_bounds`.
All five depend only on `propext`,
`Classical.choice` and `Quot.sound`. The finite checks use
`decide +kernel`. The results concern the formal greedy rule stated
above. No claim of priority or optimality of the constants is intended.
