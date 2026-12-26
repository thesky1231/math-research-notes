# Two complete boundary rows

For a prime $p\ge43$, write $h=(p-1)/2$ and $C_i=\binom{2i}{i}$. For every $0\le x<p$, **both** $x$ and $x+ph$ occur as $C_k+k\bmod p^2$ with $1\le k$ and $2k\le p^4+6$. The result has no quotient-set or multiplicative-order hypothesis. It settles the two boundary rows of the carry-free range in [OEIS A232898](https://oeis.org/A232898).

If $x>h$, a known two-carry construction gives both classes, as in [Section 2 of the main note](proof.md#2-a-four-digit-witness). Suppose $x\le h$. Work in the prime field and put $U_j=(2j+1)C_j$.

First, the values $U_0,\ldots,U_{h-1}$ represent both square classes. We have $U_0=1$. If all were squares, then for $1\le t<h$ the identity
$t U_t=2(2t+1)U_{t-1}$
would imply that $(2t)(2t+1)$ is a nonzero square. This is forbidden by the argument of [Section 4.1](proof.md#41-two-distinct-reflected-roots) with roots $0,p-1$ and polynomial $v(v+1)$.

Choose $b<h$ so that $Z=2C_x U_b$ is a nonzero square. For the target $x+py$, it suffices to find $d\le h$ and $j<h$ satisfying

$$
(d-y)U_j=C_x C_d U_b.
$$

Indeed, this is exactly the condition for the four-digit witness with digits $x,d,p-1-j,b$.

* For $y=0$ take $d$ to be the square root of $Z$ in $[1,h]$. Then $j=d-1$ works because $2U_{d-1}=d C_d$.
* For $y=h$ write the odd square root of $Z$ as $2d+1$ with $d<h$. Take $j=d$. Now $2(d-h)=2d+1$ in the field, so again the required identity holds.

The roots satisfy the requested restrictions because two nonzero opposite representatives sum to the odd number $p$. The formal proof is [Edges.lean](Edges.lean). It imports the standalone [A232898.lean](A232898.lean). See [AuditEdges.lean](AuditEdges.lean) and [the recorded checks](edge_audit.txt).
