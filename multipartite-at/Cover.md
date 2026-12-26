# A Gaussian product cover for the negative Fourier mass

Research note for @thesky1231, with OpenAI Codex assistance. This is a written argument for [mo-468040.R2.H3.R1.H3](https://lefttosolve.com/p/mo-468040.R2.H3.R1.H3). It has not been independently reviewed or checked in Lean. The [parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/372950) is due to @snowmanonice, whose description suggests testing log determinants against first variations of centered column projections. The random-transversal viewpoint, one-site improvement and two-sample dispersion method are from @yuka30240's [board notes 2488630, 2489023 and 2489025](https://lefttosolve.com/api/desk/board?problem=mo-468040&since=0). The lower bound is in [the separate argument](Argument.md).

## Scope and notation

Let $k\ge4$, $n\ge10^{40}$ be integers with $n$ even and $10^{44}k\le n^2$. Put
$$
 M=(kn)^2+kn,\qquad B=k^{kn^2/2},\qquad
 a=\frac{\pi^2}{6}(1-k^{-2}),\qquad Z=\frac Mk\sqrt{\frac{\pi}{an}}.
$$
Thus $1.5<a<1.65$ and
$$
 Z=\frac{M}{2\pi k}\sqrt{\frac{24\pi k^2}{n(k^2-1)}}.
$$
In H3 the baseline $B$ has no factor $k!$. The permutation is part of the indexing set. This differs from the convention in H2, where the mass is summed over all boxes. Measure distances on the circle $\mathbb R/k\mathbb Z$ in units of one polygon gap. The $M$ grid points are $kb/M$ for integers $0\le b<M$. Write $d(x,y)$ for the shorter circle distance and
$$
 z(x)=e^{2\pi ix/k},\qquad D(x,y)=|z(x)-z(y)|,\qquad
 4d(x,y)/k\le D(x,y)\le2\pi d(x,y)/k.
$$
Each of $k$ parts has $n$ points, allowing repetitions. Write $V=\operatorname{Fin} k\times_{\rm lex}\operatorname{Fin} n$ and let $E$ be the pairs $v<w$ in different parts. Write $x_v=kb_v/M$ for $b_v\in\operatorname{Fin}M$. With $d_*=(k-1)n/2$, the real Fourier summand in the reduction is
$$
 f(x)=\Re\left(\prod_{vw\in E}(z(x_v)-z(x_w))\prod_{v\in V} z(x_v)^{M-d_*}\right).
$$
Thus $W=|f|$ is the product of all chords between different parts, as shown in the lower-bound note. We require $f<0$ and the one-site bound that changing any one $b_v$ to any element of $\operatorname{Fin}M$ raises $W$ by a factor at most $4knM$. In particular no two points of different parts coincide.

We construct nonnegative functions $g_{j,v}$ on $\operatorname{Fin} M$ indexed by $j\in J$, $v\in V$, where
$$
 J=(\operatorname{Perm}(\operatorname{Fin} k)\times\operatorname{Fin}(kn))
 \times\left(\operatorname{Fin} k\to \operatorname{Bool}\times\operatorname{Fin}(kn+1)\right).
$$
An index records the order of the parts and a starting position on a grid of $kn$ points. The remaining $k$ pairs are signs and magnitudes in $\{0,\ldots,kn\}$ specifying signed deviations of the cyclic gaps from $n$. A valid description recovers the sorted list of coarse center positions by successively adding the prescribed gaps to the starting point. Require that the gaps be nonnegative, that their sum be $kn$ and that all but the closing addition stay in $\{0,\ldots,kn-1\}$. Ties and a zero starting position are allowed. All functions for invalid descriptions are zero.

## 1. The loss of a transversal

For a grid assignment let $X_i$ be independent uniform samples from the lists of the $k$ parts. Define the unit Fourier column
$$
 q(x)=k^{-1/2}\big(e^{2\pi i(r-(k-1)/2)x/k}\big)_{r=0}^{k-1},
 \qquad P(x)=q(x)q(x)^*.
$$
A lift of a circle coordinate to $\mathbb R$ can be chosen at will, since changing the lift only multiplies a column by a scalar of modulus one. Near a stated center we always take the closest lift. Let $U$ be the matrix with columns $q(X_i)$, and define
$$
 L=\mathbb E[-\log|\det U|].
$$
The Vandermonde determinant and independence give the exact equality
$$
 W=B\exp(-n^2L). \tag{1}
$$
The span of the projectors will be measured by
$\rho(q,v)=\sqrt{1-|q^*v|^2}=\|qq^*-vv^*\|_F/\sqrt2$ for unit vectors. This distance satisfies the triangle inequality and is bounded by $\|q-v\|$. For $d=d(x,y)$ the inner product has magnitude
$$
 F(d)=\frac{|\sin\pi d|}{k\sin(\pi d/k)},\qquad F(0)=1.
$$
We use
$$
 \rho(q(x),q(y))^2\ge\min(d^2,1/4),\qquad
 F(d)\ge \frac2\pi(1-d)_+. \tag{2}
$$
For $d\le1/2$, expand $1-F^2$ as the average of $1-\cos(2\pi(r-s)d/k)$ over the two frequencies. The bound $1-\cos t\ge2t^2/\pi^2$ on $[-\pi,\pi]$ gives $(4/3)(1-k^{-2})d^2$. For $d\ge1/2$, $k\sin(\pi d/k)\ge\sqrt2$. For the second assertion, $d=0$ follows directly from $F(0)=1$. On $0<d<1$ use $k\sin(\pi d/k)\le\pi d$ and the linear lower bounds $\sin(\pi d)\ge2\min(d,1-d)$. For $d\ge1$ the right side is zero.

## 2. Separating the central fluctuations

Let $r_0=10^{-3}$. Call a part peaked if some closed ball of radius $r_0$ contains at least $3/4$ of its mass. Fix one such preliminary center in each peaked part. Choose a maximal subfamily of these centers at pairwise distances at least $1/2$. Call their parts selected.

In a selected part call a sample near if it lies within $4r_0$ of the preliminary center. Let $\mu_i$ be the mean of these near samples in the local lift. It differs from the preliminary center by at most $1.75r_0$, since the innermost ball has at least $3/4$ of the conditional mass. A near sample lies within $6r_0$ of $\mu_i$. Every other sample lies at distance at least $2r_0$ from it. All samples of an unselected part count as other samples. Call the total of the other-sample probabilities $T$.

Write $t_i=X_i-\mu_i$ for near samples and $t_i=0$ otherwise. Define $Q_j=\sum_i\mathbb E[t_i^j]$ for $j=2,4$. Collapse the near samples to their means, retaining every other sample at its original position. Use tildes for the collapsed data and set
$$
 K=\mathbb E\,\operatorname{dist}_F(\widetilde U,\mathrm U(k))^2.
$$
The main estimate is
$$
 L\ge aQ_2-1200Q_4+K/16. \tag{3}
$$

The matrix $V$ of columns $q(\mu_i)$ for selected indices satisfies $\|V\|_{\rm op}^2\le6$. Indeed, their spacing exceeds $0.49$. For $p(x)=w^*q(x)$, the integrals of $|p|^2$ and $|p'|^2$ over a full period are $\|w\|^2$ and at most $\pi^2\|w\|^2$. On each centered interval of length $0.49$, the center value of $|p|^2$ is at most the interval average plus half its total variation. This follows by integrating the difference from the center on the two half intervals. Summing and using $|(|p|^2)'|\le2|p||p'|$ gives $(1/0.49+\pi)\|w\|^2<6\|w\|^2$.

Write $A$ for the diagonal generator of $q$, so $q'=Aq$, $A^*=-A$, $\|A\|\le\pi$, $q^*q'=0$ and $\|q'\|^2=2a=:C<4$. For selected parts put $H_i=P'(\mu_i)$, and use $H_i=0$ elsewhere. Each nonzero $H_i$ exchanges the two orthogonal directions of $q,q'$ with eigenvalues $\pm\sqrt C$. In particular $\operatorname{tr}H_i^3=0$, $\operatorname{tr}H_i^2\le8$, and
$$
 \big\|\sum_i H_i^2\big\|\le6(C+\pi^2)<84.
$$
Put $Y=\sum_i t_iH_i$. Using the expression
$Y=AV\operatorname{diag}(t_i)V^*+V\operatorname{diag}(t_i)V^*A^*$
on selected indices gives $\|Y\|\le2\pi\cdot6\cdot0.006<1/2$.

For $S=UU^*$ and $W_0=U^*(I-Y)U$ define
$$
 G=\mathbb E[\operatorname{tr}W_0-k-\log\det W_0].
$$
All $W_0$ are positive definite. Since $\operatorname{tr}S=k$ and $\operatorname{tr}Y=0$,
$$
 2L=\mathbb E[\operatorname{tr}(SY)+\log\det(I-Y)]+G. \tag{4}
$$
The independent $t_i$ have mean zero. In the trace term only matching indices contribute. For a near sample,
$$
 |\operatorname{tr}(H_iP(\mu_i+t))-2Ct|\le300|t|^3.
$$
Indeed the expression before subtracting $2Ct$ is the negative derivative of $F(t)^2$. Expand the finite Fourier sum and use $|\sin x-x|\le |x|^3/6$ and $(2\pi)^4/6<300$. Thus the expected trace is at least $2C Q_2-300Q_4$.

The expected quadratic trace of $Y$ is $2C Q_2$ and its expected cubic trace is zero. The remainder from terms of degree four onward in $\log\det(I-Y)$ is at most $\operatorname{tr}(Y^4)/2$ in absolute value. Independence and centering give
$$
 \mathbb E\operatorname{tr}(Y^4)
 \le 3\sum_i\mathbb E[t_i^4]\operatorname{tr}\big(H_i^2\sum_j H_j^2\big)
 \le 2016 Q_4 .
$$
For the first bound only fourth powers and paired indices survive. Use $|\operatorname{tr}(H_iH_jH_iH_j)|\le\operatorname{tr}(H_i^2H_j^2)$ by Frobenius Cauchy–Schwarz and $2\mathbb E[t_i^2]\mathbb E[t_j^2]\le\mathbb E[t_i^4]+\mathbb E[t_j^4]$. Equation (4) now gives $L\ge aQ_2-700Q_4+G/2$.

### Recovering the collapsed transversal

Condition on which samples are near and on all positions of other samples. Use a bar for conditional expectation, and write $m_i=\overline{t_i^2}$ and $F_4=\sum_i\overline{t_i^4}$. Let $D_i=\overline{t_i H_i q(X_i)}$ in this paragraph only, and let $D$ be the matrix of these columns. Put $J=\bar U-D$.

Taylor's bound and centering give $\|\bar U_i-\widetilde U_i\|\le5m_i$ and $\|D_i\|\le 7m_i$. Moreover $\|D\|\le1$. Indeed each $D_i$ is a linear combination of $q(\mu_i)$ and $q'(\mu_i)$ with coefficients bounded in magnitude by $2\pi m_i$ and $\pi m_i$ respectively, by subtracting the constant column before taking the expectation. Thus $\|D\|\le\sqrt6(2\pi+\pi^2)\cdot0.006^2<1$.

Off the diagonal, conditional independence gives $\overline{W_0}=J^*J-D^*D$. The diagonal correction to this identity at $i$ has magnitude at most $40m_i$. In fact $1-\|\bar U_i\|^2\le10m_i$, $2|\bar U_i^*D_i|\le14m_i$, and $|\overline{q(X_i)^*t_iH_iq(X_i)}|\le4\pi m_i$ by subtracting the value at the center. These estimates also hold for fixed other samples, with $m_i=0$. Consequently
$$
 \|\overline{W_0}-J^*J\|_F\le47\sqrt{F_4},
 \qquad \|J-\widetilde U\|_F\le12\sqrt{F_4}.
$$

Take an orthonormal eigenbasis of $J^*J$, with eigenvalues $\sigma_i^2$, and let $\lambda_i$ be the diagonal entries of $\overline{W_0}$ in that basis. Hadamard's determinant inequality applied to $W_0$ followed by scalar Jensen gives
$$
 \overline{\operatorname{tr}W_0-k-\log\det W_0}
 \ge \sum_i(\lambda_i-1-\log\lambda_i)\ge\sum_i(\sqrt{\lambda_i}-1)^2.
$$
For $u,v\ge0$ one has $|u-1|\le|u^2-v^2|+2|v-1|$. If $u+v\ge1$, use the triangle inequality through $v$. Otherwise $|u-1|\le1-v+|u-v|$, and when $v>u$ one can use $v-u\le(v^2-u^2)+(1-v)$; for $v\le u$ the claim is immediate. The singular value formula for distance to the unitaries therefore gives
$$
 \operatorname{dist}_F(\widetilde U,\mathrm U(k))
 \le59\sqrt{F_4}+2\sqrt{\overline{\operatorname{tr}W_0-k-\log\det W_0}}.
$$
Squaring and averaging yields $K\le7000Q_4+8G$, proving (3).

## 3. Cost of other samples and of encoding centers

We claim
$$
 T\le4\cdot10^8 K. \tag{5}
$$
Here we use the two-sample argument of board note 2489023 on the collapsed law. Take two independent copies $\widetilde U,\widetilde U'$ and nearest unitary matrices $Q,Q'$. Independently at each column select either copy with equal probability. The resulting matrix $X$ has the collapsed law. Mix $Q,Q'$ with the same coins to get $Y_0$, and let $P_0$ be a nearest unitary to $X$. Then $\mathbb E\|Y_0-P_0\|_F^2\le4K$ and $\|Y_0\|\le\sqrt2$. Therefore
$$
 \mathbb E\|Y_0^*Y_0-I\|_F^2\le 4(\sqrt2+1)^2 K.
$$
Conditionally on $Q,Q'$, the expectation of this squared norm is $\tfrac12\sum_i\rho(Q_i,Q'_i)^2$, by summing the off-diagonal squared entries of $Q^*Q'$. The triangle inequality in $L^2$ gives
$$
 \mathbb E\sum_i\rho(\widetilde U_i,\widetilde U_i')^2
 \le (2+\sqrt8(\sqrt2+1))^2K<80K
$$
with the last strict comparison interpreted as non-strict at zero.

For each nonpeaked part this expectation per part is at least $r_0^2/4$ by (2). For each selected part it is at least $6r_0^2$ times the other-sample probability, by pairing a near and an other sample. To bound the number of unselected peaked parts, assign each to a selected preliminary center within $1/2$. In each group split the assigned centers by side, pair them on each side, and use the selected center with one residual center if there is one. This makes at least half as many disjoint pairs as assigned centers, each pair at distance at most $1/2$. With probability at least $9/16$ both collapsed points lie within $1.75r_0$ of their preliminary centers. Their distance is then at most $0.504$. The inner product magnitude exceeds $0.6$ by the sine formula. For two different columns of $\widetilde U$,
$$
 |\widetilde U_i^*\widetilde U_j|\le
       \|\widetilde U_i-Q_i\|+\|\widetilde U_j-Q_j\|.
$$
Each pair thus contributes at least $(9/16)\cdot 0.6^2/2>0.1$ to $K$. There are at most $20K$ unselected peaked parts. Combining proves (5).

Round each selected center to the nearest point $c_i$ of $\{0,1/n,\ldots,(kn-1)/n\}$ on the circle. Give unselected parts center zero. Sort cyclically and let $g_j$ be the integer gaps in units of $1/n$, including the closing gap. Break ties arbitrarily. These are encoded by the permitted order, initial point and signed deviations $g_j-n$. Denote by $D_{\rm code}=\sum_j|g_j-n|$ the total magnitude. We have
$$
 D_{\rm code}\le 10^{10}n^2 K+5k. \tag{6}
$$
For a consecutive pair of selected parts with actual mean distance $d$ one has $(1-g_j/n)_+\le(1-d)_++1/n$. The probability of two near samples is at least $9/16$. By (2) and the previous column estimate, the sum of $(1-d)_+^2$ over these pairs is at most $(4K)\pi^2/(4\cdot9/16)<18K$ for $K>0$. Each column occurs in at most two pairs. The other gaps number at most $2T$. It follows that
$\sum_j (1-g_j/n)_+^2\le36K+2k/n^2+2T$. Now use the zero sum of the signed deviations and $2x\le x^2+1$ for their positive deficits.

## 4. A necessary loss at a negative configuration

The following quantitative assertion will keep a fixed exponential saving after the Gaussian normalization:
$$
 K+Q_4\ge 10^{-30} . \tag{7}
$$
Suppose instead that the sum is smaller. From (5), $T<4\cdot10^{-22}$, so every part is selected. With probability at least $1-T$ the collapsed transversal is the single matrix $U_0$ of centers. Thus its distance to the unitary group is at most $\tau=2\cdot10^{-15}$. We may use the uncentered Fourier convention in $U_0$ by multiplying its columns by unit scalars. All singular values belong to $[1-\tau,1+\tau]$.

Consecutive center gaps lie in $[0.99,2)$. Indeed their minimum is at least $0.99$ by (2), since distinct columns have inner product of magnitude at most $3\tau$. If there is a gap of length at least 2, take its midpoint. The squared inner products of its unit column with the centers sum to at most
$$
  2\sum_{j=1}^\infty\frac1{(2\cdot0.99j)^2}<0.9
$$
by counting from each end of the gap and using the chord bound. This contradicts the least singular value of $U_0$.

### Control of Lagrange denominators

Put $z_i=z(\mu_i)$, $p(X)=\prod_i(X-z_i)$, $D_i=|p'(z_i)|$, and
$$
 Q_i(y)=\prod_{j\ne i}\frac{z(y)-z_j}{z_i-z_j}.
$$
The vector of the $Q_i(y)$ is $U_0^{-1}$ applied to the uncentered Fourier column at $y$. Thus
$$
 \big||Q_i(y)|-F(d(y,\mu_i))\big|\le4\tau,\qquad |Q_i(y)|\le1+4\tau . \tag{8}
$$
We will also need the slow variation estimate
$$
 \left|\log(D_i/D_j)\right|\le 10^{-8}\log(2+d(\mu_i,\mu_j)). \tag{9}
$$
Here is a proof independent of a bound on the number of parts. Let
$A_0=U_0^{-1}\operatorname{diag}(0,1,\ldots,k-1)U_0/k$.
By replacing $U_0$ with its nearest unitary and using the singular value bounds, $\|A_0-A_0^*\|\le6\tau$. For $i\ne j$, differentiating the Lagrange basis gives
$$
 (A_0)_{ij}=\frac{z_jp'(z_j)}{k(z_j-z_i)p'(z_i)}.
$$
Conjugate $A_0-A_0^*$ by the diagonal matrix of the phases $p'(z_i)/D_i$. The resulting matrix $H$ has norm at most $6\tau$ and
$$
 k(z_j-z_i)\overline{z_j} H_{ij}=D_j/D_i-D_i/D_j,
$$
also for $i=j$ since both sides then vanish.

For two nonempty lists of distinct indices $I,J$ lying in a circle ball of radius $r$, sum this identity over $I\times J$. The lists may overlap. Subtract the complex point at the center of the ball from each $z$ in $z_j-z_i$. The two terms are separable, giving
$$
 \left|\sum_{i\in I,j\in J}(D_j/D_i-D_i/D_j)\right|
 \le4\pi r\|H\|\sqrt{|I||J|}.
$$
Write $b_I=\tfrac12\log(\sum_I D_i/\sum_I D_i^{-1})$, and similarly for $J$. The left side is $2|\sinh(b_J-b_I)|$ times the product of
$\sqrt{\sum_I D_i\sum_I D_i^{-1}}$ and its analogue for $J$. Hence
$$
 |b_I-b_J|\le\frac{2\pi r\|H\|}{\sqrt{|I||J|}}.
$$
Starting at $i$ and $j$ respectively, grow lists of consecutive centers of sizes $1,2,4,\ldots$, capped at $k$, until their common length $m$ is at least $1+d(\mu_i,\mu_j)$. Each doubling from length $s$ uses a common ball of radius $4s$, and the last two lists lie in a ball of radius $3m$. There are at most $1+\log_2(1+d)$ doublings on either side. The triangle inequality gives (9) with room to spare.

### Improving an outlying point

If every sample is near, the arcs of the parts are disjoint. Cut the circle in a gap between arcs and choose angle lifts $\theta_v$ within that single period. On every edge use
$$
 e^{i\theta_v}-e^{i\theta_w}
 =2i\exp(i(\theta_v+\theta_w)/2)\sin((\theta_v-\theta_w)/2).
$$
The product of the mean phases contributes $\prod_v z(x_v)^{(k-1)n/2}$ by regular degree, canceled by the Fourier weights since $z(x_v)^M=1$. The number of edges is $\binom k2n^2$, divisible by four since $n$ is even. Thus the product of the factors $i$ is one. On each fixed pair of parts all sine factors have the same nonzero sign because the entire two arcs occur in one order and the vertex order is lexicographic by part. There are $n^2$ such factors, an even number. Hence $f>0$.

A negative configuration therefore has a sample $y$ outside the near arc of some part $i$, with $t=d(y,\mu_i)\ge0.002$. We show it can be improved.

Write $b_j$ for the probability of an other sample and put
$$
 \Phi(q)=\sum_{j\ne i}\mathbb E\log D(q,X_j).
$$
Moving just this copy of $y$ to a new grid point $y'$ changes exactly its $n(k-1)$ incident chord factors. Each expectation in $\Phi$ is the corresponding sum of $n$ log chords divided by $n$. Thus the log gain in $W$ is exactly $n(\Phi(y')-\Phi(y))$. For near samples in every part the conditional second moment is at most $2\cdot10^{-15}$ and the mean absolute displacement is at most $5\cdot10^{-8}$.

Take $r=10^{-5}$ and consider grid points $y'$ within $r$ of $\mu_i$ avoiding every sample of other parts. At such a point, conditional near-sample log chords have total error below $10^{-11}$ on replacing all near samples by means. To verify this, the log chord has second derivative of magnitude at most $\pi^2/(4s^2)$ at distance $s$ from its singularity. Throughout the relevant near arcs the distances are at least $0.98$ times the distances from $\mu_i$ to the other centers. The sum of the reciprocal squared center distances is at most $2\sum_{l\ge1}(0.99l)^{-2}<4$. Apply Taylor's theorem with zero mean linear term. By (8), $|Q_i(y')|\ge1-10^{-9}$, using $F(s)\ge1-Cs^2/2$ by averaging cosines.

At the old point $y$, whenever $d(y,\mu_j)\ge0.1$ use the concavity of the log chord on the near arc of $\mu_j$ to bound its conditional mean by the center log chord. At most one $j\ne i$ lies closer. For that index replace the center chord $D(y,\mu_j)$ by $D(y,\mu_j)+10^{-6}/k$, using concavity of log on the positive reals and the bound on mean displacement. Write $d'_j$ for the resulting upper chord estimates at $y$, and $H_i=\prod_{j\ne i}d'_j /D_i$. Then
$$
 \begin{array}{ll}
 H_i\le1-10^{-6}, & 0.002\le t\le2,\\
 H_i\le1.58(3+t)^{10^{-8}}/t, & t\ge2 .
 \end{array} \tag{10}
$$
Indeed if $t\le0.2$ there is no adjustment, so use (2) and (8). From $0.2$ to $2$, the unadjusted term is at most $\sqrt{1-0.2^2}+4\tau$. An adjustment at $j$ adds
$$
 \frac{10^{-6}}{k}\frac{|Q_j(y)|D_j}{D(y,\mu_i)D_i}<2\cdot10^{-6}
$$
by (8), (9) and $D(y,\mu_i)\ge4t/k$. For $t\ge2$ choose the nearest center $j$ to $y$, at distance at most 1. It differs from $i$. The product equals $|Q_j(y)|D_j d'_j/(D_iD(y,\mu_i))$, where $d'_j\le(2\pi+10^{-6})/k$. This proves (10).

Near weights are $1-b_j$. In forming the new-minus-old difference from center chords, replacing these weights by 1 costs at most $T(17+\log(1+t))$, since $d'_j\ge10^{-6}/k$ and $D(y',\mu_j)\le d'_j+2\pi(t+r)/k$.

There are $N\ge rM/k$ permitted points $y'$ because at most $kn$ grid positions were excluded and $n\ge10^{40}$. For each other sample $v$ in a different part, the $l$-th closest permitted point satisfies $D(y',v)\ge 2l/M$. Thus the average of $\log(D(y,v)/D(y',v))$ is bounded above by
$$
 \frac1N\sum_{l=1}^N\log(1+\pi(t+r)M/(kl))
 \le 1+\log(1+\pi(t+r)M/(kN))\le16+\log(1+t).
$$
The first inequality uses $\log N!\ge N\log N-N$. Average over the permitted choices, weighting these costs by the other-sample probabilities. For some $y'$ we have
$$
 \Phi(y')-\Phi(y)\ge\log(1-10^{-9})-\log H_i-10^{-11}
      -T(33+2\log(1+t)).
$$
For $t\le2$ this exceeds $10^{-7}$ by (10). For $t\ge2$ the lower bound formed using the second part of (10) is increasing and already exceeds $0.2$ at $2$. Since $k\le n^2$ and $M\le2n^6$, $\log(4knM)\le\log8+9\log n<n\cdot10^{-7}$. The last inequality holds at $10^{40}$ and its margin then increases. This contradicts the one-site condition and proves (7).

## 5. The common product family

For every valid description $j$ of the $k$ coarse centers $c_i$ define the same function on all copies in part $i$. At a grid point $y=kb/M$ put $s=d(y,c_i)$ and set $g_{j,v}(b)=g_i(y)$ for $v$ in part $i$, with
$$
 g_i(y)=
 \begin{cases}
   \max\{\exp[-n(as^2-3000s^4)],\exp(-n/10^{11})\} & s\le0.01,\\
   \exp(-n/10^{11}) & s>0.01.
 \end{cases}
$$
Each prescribed code yields these functions before seeing a configuration. Any invalid code can have all its functions zero. On $s\le0.01$ we have $3000s^4\le0.3s^2$. With $u=ns^2$, use $e^v-1\le ve^v$ for $v\ge0$ and $u^2e^{-0.45u}\le10$ to obtain
$$
 g_i(y)\le e^{-ans^2}+\frac{30000}n e^{-ans^2/2}+e^{-n/10^{11}}.
$$
On a translated grid the sum of a Gaussian of the shorter distance is at most 2 plus its full-line integral times $M/k$. This follows by splitting at the center and integrating the decreasing tails separately. Therefore
$$
 \sum_y g_i(y)\le (Z+2)+\frac{30000}n(\sqrt2 Z+2)+M e^{-n/10^{11}}
 \le Z\exp(300000000/n). \tag{11}
$$
Here $Z\ge n$, $M/Z\le n^3$, and $n^4e^{-n/10^{11}}<1$ for $n\ge10^{40}$, for example by the tenth term in the exponential series.

For the code constructed in Section 3, every near sample has $s=|t_i+\eta_i|$ with $|\eta_i|\le1/n$. Hence the average quadratic loss in each part increases by at most $a/n^2$, by centering. For the quartic term use $t_i^4\le2s^4+20000\eta_i^4$, separating $s\ge10|\eta_i|$ from the complementary case. It follows that the total near-sample contribution to $-\sum_{i,b}\log g_i(x_{ib})$ is at most
$$
 n^2(aQ_2-1500Q_4)+3k.
$$

By the constant floor in $g_i$, the total cost of other samples is at most $n^2T/10^{11}$. Combining (3), (5) and (6),
$$
\begin{aligned}
 n^2L - \left(-\sum_{i,b}\log g_i(x_{ib})\right)
       -\frac{D_{\rm code}}{2\cdot10^{38}}
 &\ge n^2\left(300Q_4+\frac{K}{16}
        -0.004K-\frac{10^{10}}{2\cdot10^{38}}K\right)-4k\\
 &\ge 0.03n^2(Q_4+K)-4k\\
 &\ge 3n^2/10^{33}-1000k .
\end{aligned}
$$
The last line uses (7). By (1) this is precisely the required product bound
$$
 |f(x)|\le
 B\exp(1000k-3n^2/10^{33})
 \exp(-D_{\rm code}/(2\cdot10^{38}))\prod_{i,b}g_i(x_{ib}).
$$
In the notation of H3, if $q_h$ is the magnitude recorded at slot $h$ of $j$, then
$\exp(-D_{\rm code}/(2\cdot10^{38}))=\prod_h\exp(-1/(2\cdot10^{38}))^{q_h}$.
Each $q_h$ lies between $0$ and $kn$, even if all centers round to one site. Also $\prod_{i,b}g_i(x_{ib})=\prod_{v\in V}g_{j,v}(b_v)$, counting all $n$ copies of every part. The choices of the functions are independent of the input $x$. Only the index $j$ depends on $x$. Together with (11) this proves H3.

Combining with the absolute mass lower bound through the parent reduction's theorem **large_step** yields a nonzero balanced coefficient for every $k\ge4$ and even $n\ge10^{40}$ with $10^{44}k\le n^2$. The missing regime in H1 still includes all bounded even part sizes as the number of parts grows.
