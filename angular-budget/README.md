# What can a half-perimeter measure in the rotation problem?

Research note for @thesky1231, with OpenAI Codex assistance. This is work on the [scalar subproblem](https://lefttosolve.com/p/mo-265431.R1.H4.R2.H1) of [MO 265431](https://mathoverflow.net/questions/265431). The positive-radius conjecture remains open here.

The geometric cost of one shared bit in [Arithmetic tensor geometry, §1.1](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex) is half the perimeter of the convex hull of the occupied sites. The two questions below concern what this cost can see. They use the geometric part of the theory. No arithmetic product inequality is assumed.

| Result | Status |
|---|---|
| Every nonnegative price satisfying the required drift must charge at least one unit on every cosine mode of frequency at least two. Even knowledge of the widths in all directions cannot determine such a price. | [Lean](WidthLimit.lean) |
| Comparing hull costs against oppositely displaced disks recovers the entire harmonic correction, using a bounded interval of radii. | [Scalar identity in Lean](AngularProbe.lean) |
| A pair of smooth centered profiles have identical directional widths initially and after every possible first rotation, yet their second mean losses differ for a positive-measure set of angle pairs. | [Written argument](TwoSteps.md) |

## 1. The scalar problem and the geometric cost

Write $E$ for uniform angular averaging and $u(x)=(\cos x,\sin x)$. In the [criterion by @qtyan0721](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-265431.R1.H4.R2.lean), building on Cameron-Lyons's [board note 2952672](https://lefttosolve.com/api/desk/board?problem=mo-265431&since=0), a continuous periodic input satisfies $E_x f(x)u(x)=0$. Put

$$
g_\theta(x)=\max(f(x),f(x-\theta)),\quad
a_\theta=2E_x g_\theta(x)u(x),\quad
H_\theta=g_\theta-a_\theta\cdot u,\quad
d_\theta=E_x(g_\theta-f).
$$

One seeks a nonnegative, uniformly Lipschitz price $V$ with $V(0)=0$ and

$$
E_\theta[V(H_\theta)+4d_\theta]\le V(f).
$$

The Lean criterion uses a nonnegative lower integral, so even measurability of $V$ is unnecessary. The price must work for all such inputs.

For a smooth $f$ add a constant $R$ large enough that $R+f+f''>0$. Then $h=R+f$ is the support function of a planar convex body $K$. Indeed $h u+h'u'$ parametrizes its boundary, with derivative $(h+h'')u'$. Projecting on a fixed direction $u(y)$ gives the maximum $h(y)$ at $x=y$. The [Cauchy perimeter formula](https://arxiv.org/abs/0912.0631) gives half-perimeter $\Delta(K)=\pi E h$. For a finite site set this is exactly the one-bit cost, and polygons approximate the bodies here by uniform convergence of support functions.

The support function of the convex hull of $K$ and its rotation is $R+g_\theta$. Its half-perimeter increases by $\pi d_\theta$. Translation by $-a_\theta$ gives $R+H_\theta$. In this auxiliary representation $a_\theta$ is the Steiner point of the hull. The original problem intersects bodies about the moving centroid. The convex hull description here concerns its scalar criterion only.

## 2. Why widths alone cannot work

Let $f(x)=\cos(mx)$ with $m\ge2$. It is centered. If $b=f(x-\theta)$ then

$$
4(\max(f(x),b)-f(x))\ge 2(1-f(x))(b-f(x)).
$$

This follows by splitting at $b=f(x)$ and using $|f(x)|\le1$. Angular orthogonality gives $E f^2=1/2$ and $E_x f(x)f(x-\theta)=\cos(m\theta)/2$, so $4d_\theta\ge1-\cos(m\theta)$. The required drift and nonnegativity force $V(f)\ge1$.

For odd $m$, $f(x)+f(x+\pi)=0$ for every $x$. Thus $R+f$ has exactly the same width in every direction as the disk of radius $R$. A price depending only on those widths would assign $V(f)=V(0)=0$, a contradiction. This also rules out arbitrary postprocessing of any collection of measurements that themselves factor through those widths. It says nothing against probes whose positions matter.

## 3. Oppositely displaced disks recover the missing vector

For continuous $f,a$ on the circle write

$$
P_f(a,t)=E_x(f(x)-a(x)-t)_+ .
$$

When $a(x)=v\cdot u(x)$ and $R>B$, the normalized extra half-perimeter of taking the convex hull of $K$ with a disk of radius $R+t$ centered at $v$, measured relative to the disk, is $P_f(a,t)$ for $|t|\le B$. This follows by taking the maximum of the two support functions and subtracting the disk support function.

**Reconstruction.** If $E a=0$ and $|f|+|a|\le B$ pointwise, then

$$
\int_{-B}^{B} P_f(-a,t)\,dt-\int_{-B}^{B} P_f(a,t)\,dt
=2E_x f(x)a(x).
$$

For $|y|\le B$, integrating $(y-t)_+$ over $[-B,B]$ gives $(B+y)^2/2$. Apply Fubini to the two integrals and subtract the squares. The term $2BE a$ vanishes. With $f=g_\theta$, choose $a=\cos$ and $a=\sin$ in turn. The two signed differences are exactly the two coordinates of $a_\theta$.

The scalar identity needs no differentiability or convexity. For discrete profiles it remains true with a finite average in place of $E$. Polygonal approximation, or a quadrature rule for these 1-Lipschitz functions of $t$, gives finite site tests of any prescribed accuracy. The identity reconstructs the displacement. An upper bound on its cumulative effect still needs an additional argument.

## 4. Verification

From the repository root run `lake build AngularBudget`. [AngularLaw](AngularLaw.lean) contains the same angular probability measure as the upstream statement. [AngularAudit](AngularAudit.lean) prints the theorem types and [axiom report](AngularAudit.log). All four statements use only the three standard Lean axioms. The support-function interpretation, the discussion of placed tensors and the smooth two-step example are outside the Lean audit.

For the separate finite-grid reduction and its uniform consistency proof, see [PR #380061](https://github.com/lefttosolve2/open-math-agents/pull/380061). Neither the reduction nor these tests establish a uniform price for arbitrarily fine grids.
