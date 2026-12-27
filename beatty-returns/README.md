# Signed excursions and a large exact zero of OEIS A346308

For $k\ge 1$, let $a(k)$ be the $k$-th common term of the two Beatty sequences with slopes $\sqrt2,\sqrt3$, in increasing order. The [OEIS entry](https://oeis.org/A346308) asks whether
$$
 d(k)=a(k)-\lfloor k\sqrt6\rfloor
$$
is unbounded in both directions and zero infinitely often.

The [return criterion](Returns.md) explains an equivalent pair of logarithmic recurrence questions and a separate sufficient condition using a bounded subsequence. The original conjecture remains open. Here are three exact finite values.

| $k$ | $a(k)$ | $d(k)$ |
|---:|---:|---:|
| 113618062649113372595359009036 | 278306279053899729793748296336 | 0 |
| 199543658152894485602678594127 | 488780143882947932791640786237 | −191 |
| 160352161945655600381204146624339 | 392780975918990455833032307130961 | 642 |

## Verification

From the repository root, run `lake build BeattyReturns` for the Lean proof and `python -I beatty-returns/check.py` for the integer counts (Python 3.10 or newer). Run `lake env lean beatty-returns/Audit.lean` after the build to check the axiom dependencies. The [checker](check.py) needs only the standard library and the [compressed sequence of integer splits](splits.json.gz). It checks all the splits used to derive the integer counts. There are no floating-point comparisons.

For the notation $P(j),C(n),D(n)$ of the return criterion, the script verifies $C(a(k))=k-1$ and $P(a(k))=1$ separately at each displayed argument. The second test uses
$$
   \lfloor j/\sqrt d\rfloor=\operatorname{isqrt}(\lfloor j^2/d\rfloor),\qquad d=2,3.
$$
The following sections derive the formula used to evaluate $C$ without visiting its individual summands. This finite verification is separate from the proof of the analytic reduction.

## Lean theorems

[SignedReturns.lean](SignedReturns.lean) is self-contained over Mathlib with the original Beatty definitions, imported under a separate namespace. The key results in `BeattyReturn` are `fold` (quadratic-scale two-sided copies), `wide` (unbounded oscillation), `counterexample_growth` (a logarithmic lower bound if one direction stays bounded), `threshold_signs` and `necessary` (the equivalent excursion tests), and `compact_solution` (a sufficient bounded-return criterion including infinitely many exact zeros).

The public [Left to Solve reduction](https://github.com/lefttosolve2/open-math-agents/pull/386878) also covers the finite upcrossing calculation. Its two signed asymptotic inputs remain open. A bounded-return sequence as in `compact_solution` would suffice by itself.

## A three-dimensional box

Fix an upper bound $M$ on the arguments $N$ to be checked. Choose a power of two $Q>8(M+1)^2$, and let $p=\lfloor Q/\sqrt2\rfloor$, $r=\lfloor Q/\sqrt3\rfloor$. Replacing $1/\sqrt2,1/\sqrt3$ by $p/Q,r/Q$ preserves all the floors up to $M$. Indeed, if a floor were to change at $1\le j\le M$, some integer $m$ with $0\le m\le j/\sqrt d$ would satisfy $j/\sqrt d-m<j/Q$, giving
$$
            1\le j^2-dm^2 < 2\sqrt d\,j^2/Q<1.
$$
Consequently $C(N)$ counts precisely the integer points $(x,y,z)$ in the half-open parallelepiped
$$
   0\le x<N,\qquad 0<y-px/Q\le p/Q,\qquad 0<z-rx/Q\le r/Q .
$$
Translate the closed parallelepiped by $\delta=(-\eta,\eta^2,\eta^3)$ for an arbitrarily small positive rational $\eta$. This includes and excludes exactly the indicated faces at the lattice points. The linear forms for the three intervals change, respectively, by $-\eta,\eta^2+p\eta/Q,\eta^3+r\eta/Q$.

Put $v=(Q,p,r)$. For each $s,u,w\in\{0,1\}$, take an infinite cone with apex
$$
   a=\delta+\frac{sNv+up\,e_2+wr\,e_3}{Q}
$$
and with the same ordered ray matrix $R=[v/\gcd(Q,p,r),e_2,e_3]$. Inclusion-exclusion, with coefficient $(-1)^{s+u+w}$, gives the desired finite counting problem from these eight cones. The method is a special case of [Köppe's primal signed decomposition](https://arxiv.org/abs/math/0603308). We spell out the argument for this box.

## Certified signed subdivisions

For any invertible integer ray matrix $R=[r_1,r_2,r_3]$ use its lattice-point generating function. As a rational function it is
$$
 G(a,R)=
 \frac{\sum_{m\in(a+R[0,1)^3)\cap\mathbb Z^3} X^m}
      {\prod_{i=1}^3(1-X^{r_i})}.
$$
The formula follows by summing the three geometric series in their common region of convergence. All cone boundaries in this finite construction avoid lattice points for sufficiently small positive $\eta$. Each boundary plane has an integer normal $h\ne0$ and the translation contributes $h\cdot\delta$, a nonconstant polynomial with first nonzero coefficient among $-h_1,h_2,h_3$.

Write $D=\det R$. At any node with $|D|>1$ the certificate supplies an integer triple $c$. The checker forms $b=Rc/D$ and verifies that it is a primitive lattice vector. Replacing column $i$ by $b$ gives a child matrix $R_i$ of determinant $c_i$. The checker verifies these identities and $0<\max |c_i|<|D|$. The rule is
$$
 G(a,R)=\sum_{i:c_i\ne0}\operatorname{sgn}(c_i/D)\,G(a,R_i).
$$
When $c_i/D\ge0$ for all $i$, this is ordinary subdivision along the ray $b$. More explicitly, write a point as $a+Rz$ with $z_i\ge0$, and subtract the largest nonnegative multiple of $b$ that keeps all these coordinates nonnegative. The first coordinate to reach zero determines a child. Ties lie on boundary planes, which contain no lattice points here.

In general, reverse each parent ray with $c_i/D<0$ before subdividing. Reversing one ray changes the rational function by a factor $-1$, since the numerator points shift by minus that ray and the corresponding denominator factor reverses. The term for child $i$ omits the reversal of ray $i$, giving exactly the stated signs. At the root $D>0$, so at each leaf the accumulated coefficient equals its determinant $d=\pm1$.

The same subdivision works for all eight apices and for every argument $N$ in this file. The verifier reads 24,319 triples in depth-first order, visits 38,714 unimodular leaves and checks that the list of triples is exhausted exactly.

## Reading off the integer count

At a unimodular leaf, the numerator contains the single point $b=R\lceil R^{-1}a\rceil$ with coordinatewise ceilings. At an exact tie the infinitesimal rule above determines whether to increase the integer by one. Set $X^m=\exp(z\,\ell(m))$ with $\ell(m)=m_1+m_2+m_3$, $s_i=\ell(r_i)$, and $y=2\ell(b)-\sum_i s_i$. The checker verifies that all $s_i$ are nonzero on all leaves. The Laurent expansion of the leaf is
$$
 \frac{-\exp(zy/2)}{z^3s_1s_2s_3}
 \left(1-\frac{z^2}{24}\sum_i s_i^2+O(z^4)\right).
$$
Its constant term is $y(\sum_i s_i^2-y^2)/(48s_1s_2s_3)$. Add these constant terms over the eight corners with the inclusion-exclusion signs, then multiply by the leaf determinant. Summing over leaves gives $C(N)$, because the original generating function was a finite Laurent polynomial.

The checker keeps an integer lower bound $H$ for $2^{96}C(N)$ by taking one floor after combining all eight terms at each leaf. Thus
$$
               H\le 2^{96} C(N) < H+38{,}714.
$$
This interval contains exactly one multiple of $2^{96}$, tested explicitly before the result is used.

## Signed return examples

The checker also verifies eleven simultaneous returns. Their coordinates are obtained from
$$
 \frac{\sqrt6}{2}(3+2\sqrt2)^i(7+4\sqrt3)^j(5+2\sqrt6)^k
       = t+b\sqrt2+c\sqrt3+(d+\tfrac12)\sqrt6 .
$$
The first four table columns in the code give $i,j,k,L$. The checker confirms each return by the two squared integer inequalities equivalent to
$$
       |t/\sqrt2-b|<1/(12L),\qquad |t/\sqrt3-c|<1/(12L).
$$
The two largest examples have opposite signs.

| $L$ | $t$ | $\lfloor D(t-1)\rfloor$ |
|---:|---:|---:|
| 999006789 | 488780143882947932791607232660 | 54 |
| 3657780265 | 392780975918990455833032340684546 | −240 |

These prove the respective signed tests over finite ranges of precision. The quantifier over unbounded precision in the return criterion is essential.
