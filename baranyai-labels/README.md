# Local obstructions to a universal Baranyai labeling

[Ronald Watro's question](https://mathoverflow.net/questions/390539) asks for a fixed integer label on increasing $k$-tuples, with $k>2$. At every positive multiple $N$ of $k$, reduce the labels modulo $M=\binom{N-1}{k-1}$. Distinct intersecting $k$-sets must receive distinct colors. At a single level such a coloring exists by Baranyai's theorem.

The general question remains open. We give a finite test excluding every integer-coefficient polynomial of any degree. For triples, a stronger quantitative test allows arbitrary behavior on sets meeting an arbitrary fixed finite set of vertices.

## A test on the star of zero

Put $K=k-1$ and let $d>1$ divide $K$. Write the vertices on a star edge as $0,u_1+1,\ldots,u_K+1$. Fix $H\ge0$ and set

$$
 t=K(K+1)dH+K,\quad a=(K+1)(d-1),\quad b=(K+1)d.
$$

Suppose the labeling works at the $K+1$ levels $N=K(a+bj)+t+1$, $0\le j\le K$. On the star through zero, consider predicting whether a label is divisible by $d$. Give the predictor every coordinate below $t$ exactly and give it the residue modulo $K$ of each remaining coordinate, distinguishing the two kinds. Even this information is insufficient on the largest of those levels.

Indeed the star has exactly $M$ edges. They all intersect, so their colors run through all residues. At each test level $d\mid M$, as follows from $Kd\mid N-1$ and $K\binom{N-1}K=(N-1)\binom{N-2}{K-1}$. Score a prediction of divisibility by $d-1$ points, and any other prediction by $-1$. Correct predictions sum to zero at each test level.

With $K m+t$ possible tail vertices, the sum of scores of any fixed predictor is polynomial in $m$ of degree at most $K$. To see this, partition the part above the cutoff into $m$ consecutive blocks of size $K$. A pattern using $i$ distinct blocks occurs a multiple of $\binom mi$ times with the multiplier independent of $m$. The Lean proof instead uses vanishing finite differences. The $K+1$ zeros would force a zero sum for every $m\ge0$. Yet we may arrange $Km+t\equiv K\pmod{d K!}$, giving $\binom{Km+t}K\equiv1\pmod d$. The sum of scores is then $-1$ modulo $d$ regardless of the predictions.

Integer-coefficient polynomials respect each coordinate congruence. The contradiction already applies if the polynomial rule holds only on the star. Shifting labels deals with any residue class. Connecting equal feature patterns by legal single-coordinate steps gives the local changes in the [submitted reduction](https://github.com/lefttosolve2/open-math-agents/pull/378414).

## Triples away from an arbitrary exceptional prefix

Let $n=12q+6$. If the same labels work at both $n$ and $n+3$, a rule that predicts their parity using only the ordered input parities makes at least $3q+1$ errors among the newly added triples. The first $T$ such batches are disjoint and force at least $(3T^2-T)/2$ errors altogether.

Write $m=n/2=6q+3$ and group the old vertices in consecutive pairs. Exactly one triple contains all three new vertices. For every other pattern of a new triple the number of occurrences is divisible by $m$. There are $m$ possible old pairs if one is used and $\binom{m}{2}$ choices if two are used. The latter is a multiple of $m$ because $m$ is odd. Thus the predicted signed sum, with scores $\pm1$, is $\pm1$ modulo $m$. The two full levels have as many labels of one parity as of the other, by counting their stars. The actual signed sum on the difference is zero. The predicted sum must be even, hence has magnitude at least $m-1$. Each error accounts for at most two.

Discard the first $s$ vertices, where $4\mid s$ and $s\le n$. Write $m'=(n-s)/2$. Subtracting the corresponding stars from the full difference overcounts triples with two discarded vertices. At most $3\binom{s}{2}$ such new triples occur. The number $E$ of remaining errors satisfies

$$
 m'\le 2E+3\binom{s}{2}+1.
$$

Increasing the cutoff to a multiple of four and then taking $q$ large rules out every fixed exceptional prefix. For any threshold, two increasing triples above it must have opposite label parities while differing by a step of two in just one coordinate. This excludes even an eventual polynomial rule modulo two.

## Verification and provenance

[Lean source](MO390539Research.lean) · [Axiom check](CheckResearch.lean). From the repository root run `lake build BaranyaiLabels` followed by `lake env lean baranyai-labels/CheckResearch.lean`. The eleven audited declarations depend only on the standard Lean axioms. The source includes the two definitions from [the project's original statement](https://github.com/lefttosolve2/open-math-agents/blob/79b9120830d39b0222e37847188cabe1f76b9b9f/statements/mo-390539.lean), with the open theorem omitted. See [LICENSE](LICENSE) and [NOTICE](NOTICE).

Earlier work established the [star observation](https://github.com/lefttosolve2/open-math-agents/pull/271818), [growth constraints](https://github.com/lefttosolve2/open-math-agents/pull/371965) and [bounded-growth obstruction](https://github.com/lefttosolve2/open-math-agents/pull/375629). Our tests apply to labeling rules of unrestricted growth. OpenAI Codex assisted with the arguments, Lean proofs and exposition. This is a research note without independent peer review.
