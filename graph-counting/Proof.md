# Counting labelled graphs by edge and odd-triple counts

Brendan McKay asks for the numbers $G(n,e,t)$ of labelled simple graphs with $e$ edges and $t$ three-vertex subsets spanning an odd number of edges. The recurrence below computes the entire table. For $n\ge 1$, its running time is $2^{\lfloor n^2/4\rfloor}\operatorname{poly}(n)$ and its storage is $2^{\lfloor(n-1)^2/4\rfloor}\operatorname{poly}(n)$. All arithmetic is exact. [Original question](https://mathoverflow.net/questions/194345/counting-labelled-graphs-according-to-sets-of-size-3)

## Switching and the frontier

Single out a root, leaving $m=n-1$ ordered vertices. Let $x_i$ be the bit of the original edge from the root to $i$. For $i<j$, put $B_{ij}=G_{ij}\mathbin\oplus x_i\mathbin\oplus x_j$, where $G_{ij}$ is the original edge bit. The variables $x$ and $B$ range freely and determine the entire original graph. This is Seidel switching to a representative in which the root is isolated. [Brouwer and Haemers, *Spectra of Graphs*, §10.2](https://aeb.win.tue.nl/2WF02/spectra.pdf#page=161)

Process the $m$ vertices from left to right. Just before vertex $b$ there are $k$ previous vertices. Store precisely the $k(m-k)$ crossing bits
$$
C_{ac}=B_{ac}\mathbin\oplus x_a=G_{ac}\mathbin\oplus x_c,\qquad a<b\le c .
$$
For each boundary matrix, store a bivariate polynomial. The coefficient of $u^e v^t$ counts all partial choices reaching that boundary and yielding the recorded exponents so far. The initial table contains only the empty boundary, with weight one.

Choose $x_b$ and all the bits $B_{bc}$ for $c>b$. Increase the edge exponent by
$$
d_e=x_b+\sum_{a<b}(C_{ab}\mathbin\oplus x_b).
$$
This counts the edge from the root and all earlier nonroot edges incident with $b$. Each original edge is counted exactly once.

Increase the triple exponent by
$$
d_t=\sum_{c>b} B_{bc}
       +\sum_{a<b<c}(C_{ab}\mathbin\oplus C_{ac}\mathbin\oplus B_{bc}).
$$
For a triple containing the root and $b,c$, its parity equals $B_{bc}$. For the all-nonroot triple $a,b,c$, each switch bit occurs twice in the original edge parity. Writing the first two edges using the stored crossing bits makes the old switch bit cancel. Every triple is counted exactly once, at its smaller nonroot endpoint in the root case and at its median otherwise.

For the new boundary, drop column $b$, retain all other crossing bits, and append row $C_{bc}=B_{bc}\mathbin\oplus x_b$. Add the old polynomial times $u^{d_e}v^{d_t}$ to that destination's polynomial. At the final step the boundary is empty. The invariant, the switching bijection, and the unique charging of every edge and triple give exactly $\sum_{e,t}G(n,e,t)u^ev^t$. For $n=0$ take the constant polynomial one.

## Cost and relation to previous methods

At layer $k$ there are at most $2^{k(m-k)}$ states and $2^{m-k}$ choices per state. The maximum exponent is
$$
\max_{0\le k<m}(k+1)(m-k)=\left\lfloor\frac{(m+1)^2}{4}\right\rfloor.
$$
The storage exponent is the maximum of $k(m-k)$. Each polynomial has at most $(\binom n2+1)(\binom n3+1)$ coefficients, with $O(n^2)$ bits per coefficient. A transition costs polynomial time in this bit model.

A direct vertex-order recurrence on all $n$ vertices works for all four induced-triple statistics: retain the original crossing bits and classify each triple when its median vertex is processed. Its peak state-and-choice exponent is $\lfloor(n+1)^2/4\rfloor-1$. The interval path decomposition behind that bound already appears in Harvey and Wood. The extra saving above combines root switching with the oriented crossing bits $C_{ac}$; the old switch bits need no state space, even though the original edge count is recovered. The calculation for all four induced triple types is given separately with its own implementation. [Four-profile recurrence](FourProfiles.md) [Harvey and Wood](https://arxiv.org/abs/1210.8205)

## Numerical checks

`python parity.py` compares every coefficient to an independent Gray-code enumeration for $0\le n\le7$. It also checks the binomial edge marginals and complement symmetry. For $n=8,9$ the recurrence has respectively 349 and 657 nonzero cells, with mass $2^{28}$ and $2^{36}$. Both tables pass the marginal and complement checks. [Python implementation](parity.py)
