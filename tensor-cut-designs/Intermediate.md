# Intermediate optimal dimensions with the same design parameters

This is an extension of Sections 2–5 of [the design note](README.md).
Here a point permutation may permute whole classes and may act by arbitrary
bijections inside the classes. A permutation is always a relabeling of the
entire enlarged Sylvester design. This keeps every block size fixed.

## Result

Let $s$ be a power of two, let $q=s^e$ with $e\ge2$, and write
$$
 v=q-1,\qquad t=s-1,\qquad H=\frac{q-1}{s-1},\qquad h=H-1 .
$$

For all sufficiently large $q$, uniformly in $s\ge4$ and $e\ge2$,
there exists a simple design with parameters

$$
 2\text{-}(q-1,\ q/2,\ 3(q/2+1)q/4),\qquad
 \#\mathcal B=3(q/2+1)(q-1),
$$

whose optimal norm is $\sqrt q$ and whose least optimal dimension is
$$
 \boxed{D^*=h=\frac{q-s}{s-1}.}
$$

Thus when $q=4^r$ these are the same parameters as in the original
construction of dimensions 2 and $q-2$. The latter corresponds to $s=2$.
For all sufficiently large $q=4^r$ we obtain one dimension for every
proper subfield, together with dimension two. They give $D^*=\sqrt q$ when
$s=\sqrt q$. More generally, for any fixed finite list of distinct
integers $e\ge2$, take $q=2^n$ with $n$ a sufficiently large common
multiple of 2 and the listed degrees. Use $s=2^{n/e}$ separately for
each degree. This gives arbitrarily many distinct minimum dimensions
at exactly the same parameters. For fixed $e$ the intermediate dimension
has order $q^{1-1/e}$.

## 1. A common witness on projective classes

View the nonzero points $X$ as the nonzero vectors in $\mathbb F_s^e$.
Partition them into the $H$ one-dimensional $\mathbb F_s$-subspaces
with zero removed. Each class has size $t$. Assign the same unit vector
$u_C$ to every point of a class $C$, with the $u_C$ forming a centered
regular simplex on $H$ vertices in dimension $h$.

For any nontrivial additive sign character $a$, call a class active if
the character is nontrivial on its underlying subspace. The restriction
to such a subspace is a nonzero binary linear functional, so the sum of
the signs over the class is $-1$. On any other class the sum is $t$.
The number of active classes is $q/s$, by counting the $q/2$ negative
entries. Put $r_C=\sum_{x\in C}a(x)$, so $\sum_C r_C=-1$.

Every base row $V_a=\sum_C r_Cu_C$ has the same norm because its
coefficient multiset is independent of $a$. The vectors are centered,
so this norm is $\sqrt q$ by the base design identity. For $j\in C$
with $a(j)=-1$, the class $C$ is active. Consequently
$$
 \langle V_a,u_C\rangle
 = \frac{H r_C-\sum_D r_D}{H-1}=-1 .
$$
The enlargement has signed sum $-V_a-2u_C$ and hence also norm
$\sqrt q$. All these statements remain true if the points are permuted
in any way preserving the partition into classes. Indeed the induced
permutation of the classes is a symmetry of the regular simplex.
Thus any union of these relabelings has a common witness of dimension $h$.

## 2. How to force the lower bound

Fix one representative $j_C$ in each class $C$. For a fixed $j=j_C$,
the pairing $x\leftrightarrow x+j$ from Section 3 of the design note
preserves both $C\setminus\{j\}$ and $X\setminus C$. The same is true
after relabeling the entire structure by a partition-preserving permutation.
It suffices that the union of the three matchings on $X\setminus C$
be connected for these $H$ representatives. No condition on the internal
matchings or on the other points is needed.

Indeed, the matching equalities force the $j_C$-th Gram row to have
one constant off $C$. Evaluating at the other representatives and using
symmetry shows the constants are all the same, say $c$. We have $c<1$.
Otherwise every point coincides with every representative outside its
own class, which forces all unit vectors to coincide, contrary to
centering. The representative Gram matrix is $(1-c)I+cJ$ and is positive
definite on the zero-sum subspace. Its rank is at least $H-1=h$.

## 3. The matching distribution

Draw three independent uniform permutations preserving the partition
as a set. For fixed $j\in C$, the other $h$ classes fall into groups of
$s$ according to the two-dimensional subspace that they span with $C$.
There are $h/s$ groups. In one group, the edges of $x\leftrightarrow x+j$
give exactly one edge between each pair of classes. Indeed, for distinct
lines $A,B$ in the group, the two summands $j=x+y$, $x\in A$, $y\in B$,
are unique and nonzero. This accounts for all $t=s-1$ points of each
class in that group.

For a uniform relabeling the groups of the external classes form a
uniform partition into $s$-sets. Given the partition, each class assigns
its $t$ actual points to its $t$ neighbors by a uniformly random bijection,
independently at different classes. One way to see this is to condition
first on the original point mapped to $j$ and on the permutation of all
classes. The internal bijections at the external classes are independent
and uniform. Removing the conditioning leaves the asserted law.

We prove that the probability of a disconnected union for one prescribed
$j$ is at most
$$
 \frac{h}{2(h-1)^2t}+O(h^{-3/2})+\exp(-\Omega(h)).
 \tag{1}
$$
All constants below can be chosen absolute for $s\ge4$. The sparse-set
argument works for every $s$ in this range. For dense sets we first
treat all sufficiently large $s$ and then the finitely many smaller values.

## 4. Bounding the probability of an invariant set

If the union is disconnected, some nonempty set $A$ of at most $ht/2$
points is preserved by all three matchings. Put $d_i=|A\cap C_i|$ for
the external classes. Write $\ell$ for the number of nonempty classes
in this profile and
$$
 D=\prod_{i=1}^h\binom{t}{d_i}.
$$
There are $D$ actual sets with these counts. Conditional on a partition
$\mathcal P$, a matching preserves a particular one with probability
$N_{\mathcal P}(d)/D$, where $N_{\mathcal P}(d)$ counts subgraphs of
the disjoint union of cliques having the prescribed degrees. Each
subgraph specifies exactly which neighbors are assigned points in $A$.

Let $a_g$ be the number of nonempty classes in group $g$. We have
$$
 N_{\mathcal P}(d)^2\le
 \prod_{i:d_i>0}\binom{a_{g(i)}-1}{d_i}.
$$
This is the elementary two-cover entropy bound. For a uniform subgraph
in the indicated family, order the edge indicators and use the entropy
chain rule. At each vertex, the entropy of the incident indicators is
at least the sum of their conditional entropies given **all** earlier
edges, since conditioning reduces entropy. Summing over vertices counts
every edge twice. At vertex $i$ the entropy is bounded above by the
logarithm of the displayed binomial coefficient. If the subgraph family
is empty the inequality is immediate.

As $\binom{a-1}{d}/\binom td\le ((a-1)/t)^d$ for $a\ge1$, the
conditional probability is bounded by
$$
 D^{-1/2}\prod_{g:a_g>0} ((a_g-1)/t)^{a_g/2}.
 \tag{2}
$$
An occupied singleton group gives zero.

### Few occupied classes

The mean of the product in (2) over $\mathcal P$ is
$$
 \frac{[x^\ell]P_s(x)^{h/s}}{\binom h\ell},\qquad
 P_s(x)=1+\sum_{a=2}^s\binom sa
      \left(\frac{a-1}{s-1}\right)^{a/2} x^a.
$$
Indeed, the $\ell$ occupied classes are placed uniformly among $h$
slots grouped into labeled $s$-sets.

Write $\mathrm e$ for Euler's number, distinct from the extension
degree $e$. For $x\ge0$ and $y=\mathrm e\sqrt s\,x$,
$$
 P_s(x)\le 1+\sum_{a\ge2} y^a/\sqrt{a!}\le \exp(2y^2).
$$
For the first inequality use $\binom sa\le(\mathrm e s/a)^a$ and
$(a-1)/(s-1)\le a/s$. For the second apply Cauchy–Schwarz with
$2^{-a/2}$ and $(\sqrt2 y)^a/\sqrt{a!}$. The resulting sum is bounded
by $\sqrt{(\exp(2y^2)-1-2y^2)/2}\le\exp(2y^2)-1$.

Bounding the coefficient at $x=\sqrt{\ell/(4\mathrm e^2 h)}$ and using
$\binom h\ell\ge(h/\ell)^\ell$ bounds the mean by
$(C\sqrt{\ell/h})^\ell$ for an absolute constant $C$.
For a fixed profile, cube the unconditional one-matching bound and
multiply by $D$. The factor in the profile sum is now $D^{-1/2}$.
Since
$$
 R_t=\sum_{a=1}^t \binom ta^{-1/2}=1+O(t^{-1/2}),
$$
summing over all profiles with support size $\ell$ gives at most
$$
 \binom h\ell R_t^\ell(C\sqrt{\ell/h})^{3\ell}
 \le (C_1\sqrt{\ell/h})^\ell .
$$
The estimate on $R_t$ follows by separating $a=t,1,2,t-2,t-1$ and
bounding the remaining terms by $\binom t3^{-1/2}$ each.

Choose a fixed sufficiently small $\delta>0$. For
$3\le\ell\le\delta h$ the last bounds sum to $O(h^{-3/2})$,
since the ratio of successive bounds is at most
$C_1\sqrt{\mathrm e\delta}<1/2$ within that range.
The case $\ell=1$ is impossible. For $\ell=2$ there is a single edge
and each of the two counts is one. Two prescribed points from distinct
classes form an edge with probability
$(t/(h-1))t^{-2}=1/((h-1)t)$.
Thus this case contributes just
$\binom h2t^2/((h-1)t)^3=h/(2(h-1)^2t)$ to the union bound.

### Many occupied classes

Let $\ell\ge\delta h$ and let $p$ be the number of partially occupied
classes, meaning $0<d_i<t$. Fix a constant $0<\eta<\delta/2$ to be made
small below. If $p\ge\eta h$, discard the product in (2) and sum
$D^{-1/2}$ over all these profiles. The answer is at most
$3^h(R_t-1)^{\eta h}$ for $R_t-1\le1$. It is exponentially small in $h$
once $t$ is sufficiently large.

Otherwise there are $f=\ell-p\ge\delta h/2$ full classes, and $f\le h/2$
by the size restriction on $A$. A clique meeting a full class cannot
meet an empty one. Thus for every partition under consideration there
is a union of groups containing all full classes and contained in the
union of the full and partial classes.

Fix the identities of these full and partial classes. There are at most
$2^p$ candidates for that union. A particular candidate of size $u$
is a union of groups with probability zero unless $s\mid u$, and
otherwise with probability
$$
 \frac{\binom{h/s}{u/s}}{\binom hu}
 \le \binom hu^{-(1-1/s)} .
$$
For the inequality, split a fixed $h$-set into $s$ parts and select $u/s$
points from each. Furthermore
$\binom hu\binom uf=\binom hf\binom{h-f}{u-f}\ge\binom hf$ and
$\binom uf\le\binom h p$ since $u-f\le p\le h/2$.
Cube this union bound for the three independent partitions, then sum
over the choices of the two class sets. For each $f,p$ the result is
at most
$$
 8^p\binom hp^{4-3/s}\binom hf^{-(2-3/s)}.
$$
This bound only tests the class sets, so there is no additional count
for choices of individual points. Since $\binom hf\ge2^f$,
$s\ge4$ and $\binom hp\le(\mathrm e/\eta)^{\eta h}$ for
$p\le\eta h$, the last expression decays exponentially if $\eta$ is
chosen small enough in terms of $\delta$. The polynomially many $f,p$
do not change that conclusion. This proves (1).

### The remaining bounded values of $s$

Fix $t=s-1$. Use the histogram $n_d$ of the degrees $d=0,\ldots,t$
instead of assigning a count to every class. The number of actual
point sets with this histogram is

$$
 D_*=\binom{h}{n_0,\ldots,n_t}\prod_{d=0}^t\binom td^{n_d}.
$$

Write $N_*$ for the number of subgraphs of one fixed union of cliques
having that degree histogram. A random relabeling, including its class
permutation, is transitive on point sets of a given histogram. The
probability that a given set is preserved is therefore $N_*/D_*$.
The three-matching union bound for this histogram is $N_*^3/D_*^2$.

Put $\nu_d=n_d/h$ and let $\mathcal H$ be entropy in natural logarithms.
For a uniform random subgraph with this histogram, apply the same
two-cover entropy inequality to the incident edge indicators. The
entropy at each vertex is at most the entropy of its degree plus the
conditional mean of $\log\binom{t}{d}$. The mean degree distribution
over vertices is $\nu$. Concavity of entropy therefore gives

$$
 2\log N_*\le h\mathcal H(\nu)+\sum_d n_d\log\binom td
            = \log D_* + O_t(\log(h+1))
$$

by Stirling's formula, omitting empty histogram cells. If no subgraph
exists its contribution is zero. On the compact set of distributions
with $\nu_0\le 1-\delta$ and $\sum_d d\nu_d\le t/2$ the function
$\mathcal H(\nu)+\sum_d\nu_d\log\binom td$ has strictly positive minimum.
Indeed vanishing would require a point mass at either $0$ or $t$.
Thus $D_*$ grows exponentially in $h$, so the bound $N_*^3/D_*^2$
is exponentially small even after summing over the at most
$(h+1)^{t+1}$ histograms. This proves (1) also for each remaining fixed
$t$. Taking the worst constants over the finite list gives uniformity.

## 5. Distinctness and simultaneous success

The bound (1) summed over the $H=h+1$ representatives is at most
$1/(2t)+o(1)\le 1/6+o(1)$, since $h\ge s$ and $h$ tends to infinity
with $q$. No joint independence between the representatives is needed.

Every original block takes $s/2$ points from each of the $q/s$ active
classes. An enlargement takes $s/2-1$ or $s/2$ points there. Therefore
even conditional on the permutation of classes, the number of possible
images of one block is at least
$$
 \binom{s-1}{s/2}^{q/s}
 \ge (2^{s-1}/s)^{q/s} \ge 2^{q/2}\qquad(s\ge8),
$$
and those images are equiprobable. For $s=4$ the first expression is
$3^{q/4}$. Thus for the three copies of the enlarged design the probability
of any repeated block is at most $3((q/2+1)v)^2 3^{-q/4}$, tending to zero. Each individual copy
is simple and is a 2-design by Section 3 of the design note. We have
therefore found three disjoint copies with all the required connectivity
conditions. Their union has the asserted parameters and exact minimum
dimension.

## 6. Finite checks and formalization

[verify_intermediate.py](verify_intermediate.py) checks three explicit
examples by integer arithmetic. For 63 points, three enlarged copies
give 6,237 distinct blocks with pair count 1,584 and $D^*=8$ or $20$,
according to whether the subfield has size 8 or 4. In each case one
representative per class has a connected external graph.

For 15 points use two enlarged copies, giving 270 blocks with pair
count 72. The witness has five classes of three points and dimension
four. The lower bound here uses a slightly different certificate.
For two points $x,y$ in different classes, the three pairs of the
triple $x,y,x+y$ have equal Gram entries by matching propagation.
This also holds in the relabeled coordinate system. On the 90 unordered
cross-class pairs, the graph joining pairs in the same triple is connected
for our two copies. Thus the representative Gram argument applies.

[IntermediateDesigns.lean](IntermediateDesigns.lean) checks the general
class witness and the lower bound from representative connectivity under
explicit finite core and class-sum hypotheses.
[Intermediate15.lean](Intermediate15.lean) checks the 15-point example
including block counts, distinctness, the spanning tree of pair equalities,
the upper bound on every placement and the minimum dimension. Its theorem
`Designs15.Intermediate.three_designs` combines this with the earlier
dimensions 2 and 14. The random existence proof and the finite-field
construction in arbitrary size are written mathematical arguments.

OpenAI Codex assisted with the mathematics, formalization and certificate checks. This note has not undergone independent peer review.
