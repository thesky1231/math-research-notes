# Every bin recurs in a bounded multiplicative interval

For Gordon Hamilton's [A382518](https://oeis.org/A382518), use the
[greedy rule](LatticeColoring/Definitions.lean) with nondegenerate lattice
triangles having three distinct squared lengths. Write $f(n)$ for the bin
of squared length $n$, with value zero on nonrepresentable positive integers.

Fix any positive bin number $k$. Define

$$
 B_0=1,\qquad B_{j+1}=1+(j+1)B_j,\qquad D(m)=m^2+m^2(m+1)^4.
$$

For every positive integer $X$ there is a $b$ with

$$
 X<b\le 16D(B_k) X,\qquad f(b)=k.
$$

In particular every positive bin occurs infinitely often. For $k=3,4,5$
the [local geometric argument](DYADIC.md) gives much smaller, additive gaps.
The bound here applies even to bins beyond the three dyadic layers.

## A finite obstruction

An edge coloring of a complete graph with at most $j$ colors and no
monochromatic triangle has at most $B_j$ vertices. This is the elementary
multicolor Ramsey bound. At a fixed vertex the neighbors reached by each
color span a graph avoiding that color, so induction bounds each class by
$B_{j-1}$.

Set $m=B_k$. Place $m+1$ lattice points at

$$
 P_i=(i,\ i^2+(m^2+1)i),\qquad 0\le i\le m.
$$

Each squared distance is in $[1,D(m)]$. For $i<j<l$ the adjacent chord
slopes are $m^2+1+i+j$ and $m^2+1+j+l$, so the triangle has positive
area. Put $a=j-i$ and $b=l-j$. If $a\le b$, the second chord rises more
than the first. If $a>b$, the first rise exceeds the second by at least
$m^2+1+i+j-b(l-i)>0$. The longer horizontal gap therefore always gives
the longer chord, with equal horizontal gaps broken by slope. The outside
chord is longer than either. All three squared lengths are distinct.

For a positive sum of two squares $s=u^2+v^2$, multiplication by
$u+iv$ scales squared distances by $s$ and preserves nondegeneracy.
Color each edge by the bin of its scaled squared length. No triangle is
monochromatic because its longest side would have been blocked by the
shorter two. The Ramsey bound forces some edge to have color greater
than $k$. This proves a stronger statement about dilations:

$$
 \forall s>0\text{ representable},\quad
 \exists d\in[1,D(B_k)]\text{ representable with } f(sd)>k.
$$

## Returning to the prescribed bin

Take $s=4(\lfloor\sqrt X\rfloor+1)^2$, so $4X<s\le16X$. Write $c=sd$
for the length supplied above. The actual greedy choice skipped bin $k$.
Consequently there are two squared lengths $0<a<b<c$ in bin $k$ that
form a triangle with $c$. The parallelogram identity gives $c\le 2(a+b)<4b$,
which puts $b$ in the claimed interval.

## Verification

[RamseyBounds.lean](LatticeColoring/RamseyBounds.lean) proves the finite
palette bound, the geometric construction, the dilation theorem
`HamiltonBins.large_bin_multiple`, the interval bound
`HamiltonBins.bin_in_interval` and infinitude
`HamiltonBins.every_bin_infinite`. Run `lake build LatticeColoring`
from the repository root. OpenAI Codex assisted with the argument and
the Lean formalization.
