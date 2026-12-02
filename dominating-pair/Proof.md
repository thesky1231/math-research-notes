# Approximation for two dominating sets with an overlap penalty

Let $G=(V,E)$ be a nonempty finite simple graph, with $n=|V|$ and $D=1+\Delta(G)$. A feasible solution consists of two (possibly equal) dominating sets $A,B$, with cost
$$
c(A,B)=|A|+|B|+|A\cap B|.
$$
There is a deterministic polynomial-time algorithm with approximation ratio $H_{2D}+1\le \ln(2D)+2$, where $H_j=\sum_{s=1}^j1/s$. More generally, any rational $\alpha\ge\ln(2D)$ gives ratio $\alpha+1$. The leading coefficient of $\ln n$ is optimal unless P=NP.

## Rounding

Solve the ordinary fractional domination LP. Its optimum $L$ and optimal weights $x_v$ satisfy
$$
L=\sum_v x_v,\qquad
0\le x_v\le1,\qquad
\sum_{v\in N[u]}x_v\ge 1 \quad(u\in V).
$$
Every dominating set has size at least $L$, so $\mathrm{OPT}\ge2L$. Summing all the constraints and using $|N[v]|\le D$ also gives $L\ge n/D$.

For each vertex independently put $y=\alpha x_v$ and define
$$
p=p(y)=
\begin{cases}
y & 0\le y\le1/2,\\
y/2+1/4 & 1/2<y<3/2,\\
1 & 3/2\le y.
\end{cases}
$$
The vertex is placed in each of the two sets with marginal probability $p$, and in both with probability $q=\max(0,2p-1)$. The outcomes neither, first only, second only, and both have probabilities $1-2p+q,p-q,p-q,q$. The expected contribution $2p+q$ to the cost equals $\min(2y,3)$.

The probability of missing either particular set at a vertex obeys $1-p(y)\le e^{-y}$. On $0\le y\le1/2$ this follows from $1-y\le e^{-y}$. On $1/2<y<3/2$, the function $-\log(3/4-y/2)-y$ is increasing, since its derivative is $1/(3/2-y)-1>0$, and its limiting value at $1/2$ is $\ln2-1/2>0$. For larger $y$ the miss probability is zero.

A vertex $u$ is initially undominated in either specified set with probability
$$
\prod_{v\in N[u]}(1-p(\alpha x_v))
\le \exp\left(-\alpha\sum_{v\in N[u]}x_v\right)
\le e^{-\alpha}.
$$
For every initial pair consisting of an undominated vertex and its set, add that vertex to that set. Repair costs at most two per pair because a new membership contributes one and can create at most one new intersection member. Consequently the expected final cost is at most
$$
2\alpha L + 4n e^{-\alpha}\le 2(\alpha+1)L\le(\alpha+1)\mathrm{OPT}.
$$

## Deterministic implementation

Use conditional expectation of the pessimistic estimator
$$
c(A_{\rm initial},B_{\rm initial})
+2\#\{(u,i):u\text{ initially undominated in set }i\}.
$$
A partial assignment determines cost contributions at fixed vertices; at each remaining vertex the contribution is $2p+q$. A missed domination event has conditional probability zero if the fixed vertices already cover it. Otherwise its conditional probability is the product of $1-p$ over its unfixed closed neighbors. Try all positive-probability outcomes at the next vertex and fix one minimizing this expectation. The weighted average of the candidate expectations equals the previous expectation. After fixing all vertices perform the stated repair.

The LP, the rounding probabilities and each conditional expectation can use rational arithmetic. For example $\alpha=H_{2D}\ge\ln(2D)$, and the harmonic number has a numerator and denominator of polynomial bit length. During the calculation the products and sums use only polynomially many input rationals. This yields a deterministic polynomial-time implementation with the claimed ratio. The empty graph needs no LP and returns two empty sets.

## Lower bound and provenance

The twin construction is already in the original answer by caduk. For every vertex of a graph $G$, create two adjacent twins. For every edge of $G$, join both twins of one endpoint to both twins of the other. Any dominating set in this doubled graph projects to a dominating set of $G$ of at most the same size. Conversely, taking separate copies of the same minimum dominating set gives disjoint dominating sets on the doubled graph, of joint cost $2\gamma(G)$. Thus its optimum equals $2\gamma(G)$, and projecting the smaller set of any feasible pair gives size at most half that pair's cost. Since doubling the number of vertices only adds $\ln 2$ to the logarithm, the $(1-\varepsilon)\ln n$ inapproximability of Minimum Dominating Set, for any fixed $\varepsilon>0$, transfers to the joint problem. The result resolves the approximation question at the level of the leading logarithmic term. [Original question and caduk's answer](https://math.stackexchange.com/questions/4781908/is-there-an-algorithm-for-this-variant-of-the-dominating-set-problem/4782098) · [Lin, discussion of the Min-DS approximation threshold](https://ieee-focs.org/FOCS-2016-Papers/3933a505.pdf#page=1)

The older problem of minimizing the intersection of two minimum dominating sets constrains both sets to have minimum cardinality. This objective instead permits trading cardinality against overlap. [On minimum dominating sets with minimum intersection](https://www.sciencedirect.com/science/article/pii/0012365X9090364N)
The degree-dependent leading term is also sharp. Doubling sends a maximum-degree bound $\Delta$ to $2\Delta+1$. The lower bound $\ln\Delta-C\ln\ln\Delta$ for ordinary domination therefore gives $\ln\Delta'-O(\ln\ln\Delta')$ for the overlap objective on graphs of maximum degree at most $\Delta'$, by taking $\Delta=\lfloor(\Delta'-1)/2\rfloor$. [Chlebík and Chlebíková, Theorem 3](https://researchportal.port.ac.uk/ws/files/82933/DOMINATING_elsart.pdf#page=4)

## Related formulations and scope

The closest published formulation is Bonomo et al.'s rainbow $\{2\}$-domination. It requires both colors in every closed neighborhood, just as the two dominating sets do. It charges two units to a vertex with both colors, so the objective is exactly twice the usual domination number and its solution can simply duplicate one set. Charging three changes the optimization. For example, the two sets can use opposite singletons in a single edge for cost two, whereas duplicating a singleton costs three. Ordinary 2-rainbow domination imposes its coverage condition only at uncolored vertices. Rainbow double domination also requires both colors throughout, but forbids the simultaneous two-color assignment. Standard uncolored set multicover counts multiplicity without requiring one occurrence of each color. Encoding the demands as ordinary two-layer Set Cover preserves feasibility but omits the extra charge. Its direct guarantee after charging for intersections loses a factor of $3/2$. The correlated choice per vertex is what avoids that loss here. [Bonomo et al., Definitions 2.4, 2.6 and 2.12, and Theorem 6.5](https://arxiv.org/abs/1511.00410) · [Multi-cover formulations](https://doi.org/10.1007/s00453-024-01234-3)

The project statement in [PR #85042](https://github.com/lefttosolve2/open-math-agents/pull/85042) formalizes the doubled-graph equivalence. The actual proof sources in [#154889](https://github.com/lefttosolve2/open-math-agents/pull/154889), [#85490](https://github.com/lefttosolve2/open-math-agents/pull/85490), [#127179](https://github.com/lefttosolve2/open-math-agents/pull/127179), [#108895](https://github.com/lefttosolve2/open-math-agents/pull/108895), [#111802](https://github.com/lefttosolve2/open-math-agents/pull/111802), and [#108835](https://github.com/lefttosolve2/open-math-agents/pull/108835) target that same equivalence. The approximation algorithm and analysis address the remaining question on the original post.

[Rounding.lean](Rounding.lean) checks the local cost and miss-probability inequalities, the product bound for a neighborhood, and the final scalar approximation inequality in Lean. [approximate.py](approximate.py) implements the conditional-expectation rounding with exact rational arithmetic, and [verify.py](verify.py) checks it end to end on all labelled simple graphs of orders zero through five. The LP algorithm and the probabilistic or conditional-expectation reasoning are supplied in the mathematical proof above.

## Run the graph-to-pair implementation

Install SymPy 1.14.0 with `python -m pip install sympy==1.14.0`. Send a JSON graph with vertices numbered from zero to `python approximate.py`. For example, the input `{"n": 2, "edges": [[0, 1]]}` returns two sets and their cost. Python callers can use `approximate_pair(n, edges)`. Run `python verify.py` to check all 1,100 labelled graphs on zero through five vertices. For each graph the verifier checks both sets dominate and compares their cost with the exact optimum obtained by enumerating all pairs of dominating sets.

The reference program uses SymPy's exact rational simplex on the **dual** of the fractional domination LP. Its origin is feasible and its optimum is bounded. The simplex routine also returns the dual multipliers, which are the fractional domination weights. The program verifies primal and dual feasibility and equality of their rational objectives before rounding. The theoretical polynomial running time uses a polynomial-time rational LP solver. The reference simplex backend has no polynomial worst-case guarantee. [SymPy 1.14.0 simplex source](https://github.com/sympy/sympy/blob/1.14.0/sympy/solvers/simplex.py)