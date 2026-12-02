# Counting labelled graphs by induced triple type

Brendan McKay asks for a faster way to tabulate labelled graphs by edge count and the number of triples with an odd number of edges. A frontier recurrence computes the whole table, including the finer counts of all four induced triple types, in

$$
2^{\lfloor(n+1)^2/4\rfloor-1}\operatorname{poly}(n)
$$

bit operations for $n\ge1$. It uses at most $2^{\lfloor n^2/4\rfloor}\operatorname{poly}(n)$ bits of working memory. [Original question and comments](https://mathoverflow.net/questions/194345/counting-labelled-graphs-according-to-sets-of-size-3)

## State and recurrence

Label the vertices $0,\ldots,n-1$. At the start of stage $k$, let $A_k$ be the set of possible unordered pairs whose smaller vertex is below $k$. Each of their edge bits has already been chosen. The frontier is

$$
F_k=\{(i,j):0\le i<k\le j<n\}.
$$

For each frontier assignment $s:F_k\to\{0,1\}$, keep a polynomial $D_k(s)$ in $x,y_0,\ldots,y_3$. The coefficient of $x^e y_0^{t_0}\cdots y_3^{t_3}$ counts partial edge assignments on $A_k$ with edge count $e$, recorded triple counts $t_d$, and restriction $s$. A triple has been recorded precisely when its middle vertex is below $k$. Start with $D_0(\varnothing)=1$.

At stage $k$, choose the bits $u_j$ for the new pairs $(k,j)$, $k<j<n$. Then the union of the old frontier and the new pairs gives every bit needed for triples $(i,k,j)$ with $i<k<j$. Their types are

$$
d(i,j)=s(i,k)+s(i,j)+u_j.
$$

Discard the bits $s(i,k)$ and retain the ones $s(i,j)$ for $i<k<j$. Add the bits $u_j$ to obtain the new frontier $s'$. Perform the update

$$
D_{k+1}(s')\mathrel{+}=
D_k(s)\;x^{\sum_{j>k} u_j}
\prod_{i<k<j}y_{d(i,j)}.
$$

Every assignment on $A_{k+1}$ decomposes uniquely into its restriction to $A_k$ and its new bits $u$. The update counts precisely the new edges and the new recorded triples, with the formula determined entirely by $s$ and $u$. This proves the invariant by induction. At $k=n$ the frontier is empty and $D_n(\varnothing)$ is the full generating polynomial. Taking the coefficients after the substitution $y_0=y_2=1$ and $y_1=y_3=y$ gives McKay's original joint table.

## Complexity and prior work

Stage $k$ has at most $2^{k(n-k)}$ old frontier assignments, each with $2^{n-k-1}$ ways to choose the new bits. The sum of their exponents is

$$
k(n-k)+n-k-1=(k+1)(n-k)-1
\le \lfloor(n+1)^2/4\rfloor-1.
$$

For each transition there are only polynomially many possible monomials. The edge exponent is at most $\binom n2$, each of the four triple exponents is at most $\binom n3$, and coefficients fit in $1+\binom n2$ bits. Updating coefficients and assembling the frontier therefore costs only a polynomial factor. Two layers suffice in memory, each with at most $2^{\lfloor n^2/4\rfloor}$ frontier assignments.

The interaction graph for the edge-bit variables is the line graph of $K_n$. The set of bits present during stage $k$ is the path-decomposition bag consisting of all pairs incident with $k$ and all pairs $(i,j)$ with $i<k<j$. This is exactly the construction in Harvey and Wood's pathwidth upper bound, and their matching lower bound identifies the width of $L(K_n)$. The recurrence is weighted counting along that known decomposition. Its specialization records each induced triple at its unique middle vertex. [Harvey and Wood, *Treewidth of the Line Graph of a Complete Graph*, Lemma 12](https://users.monash.edu.au/~davidwo/papers/HarveyWood-JGT14.pdf#page=6)

Scott and Sorkin describe general polynomial-weighted constraint satisfaction and its tree-decomposition algorithms. The explicit recurrence above works directly with the labelled edge bits and retains the four separate triple counts. The complement-symmetry formalization in the project concerns a different claim in McKay's post. [Scott and Sorkin](https://arxiv.org/abs/cs/0604079) · [Complement proof #171901](https://github.com/lefttosolve2/open-math-agents/pull/171901) · [Complement proof #178299](https://github.com/MattGaiser/open-math-agents/blob/90543fe55f5404ac74b7cfa27ad191cf714baaa7/proofs/mo-194345.lean)

The companion script checks every coefficient against a separate exhaustive labelled enumeration for $0\le n\le6$. The odd-triple projection also agrees with the isolated-root recurrence in `parity.py`. Use Python 3.10 or later for the bit-count operation.
