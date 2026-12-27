# Signed simultaneous returns in OEIS A346308

The [OEIS problem](https://oeis.org/A346308) asks whether the difference between corresponding terms of two increasing sequences is unbounded in both directions and zero infinitely often. More precisely, let $a(k)$ be the $k$-th positive integer lying in both Beatty sequences for $\sqrt2,\sqrt3$, and put $d(k)=a(k)-\lfloor k\sqrt6\rfloor$.

Write $\alpha=1/\sqrt2,\ \beta=1/\sqrt3,\ \gamma=1/\sqrt6$, let $P(j)$ be the indicator of a common hit at $j$, and put
$$
     C(n)=\sum_{0\le j<n}P(j),\qquad D(n)=C(n)-n\gamma.
$$
Let $\|x\|_{\mathbb Z}$ denote the distance to an integer. A return at precision $L\ge1$ is an integer $t>L$ with
$$
  \max\big(\|t\alpha\|_{\mathbb Z},\|t\beta\|_{\mathbb Z}\big)<\frac1{12L}.
$$

**Reduction.** The three assertions about $d$ together are equivalent to the following two assertions, one for each $s\in\{1,-1\}$.
For every $\varepsilon>0$, there are arbitrarily large integers $L$ with a return $t$ at precision $L$ such that
$$
                     s D(t-1)\le\varepsilon\log L.
$$
The two signs may use different witnesses. No upper bound on $t$ is needed in these two tests. These tests remain open.

## Reflection and amplification

For $1\le j\le L$, $r=2,3$, the distance of $j/\sqrt r$ to the nearest integer $m$ is at least $1/(12L)$. Indeed $|j^2-rm^2|\ge1$, and the other factor $r|j/\sqrt r+m|$ is at most $12L$. For a return $t$ at this precision, the inequalities for the floors on translating forward or backward by $j$ therefore do not cross their respective integer boundaries. Using the floor-increment description of Beatty membership gives
$$
 P(t+j)=P(t-1-j)=P(j)\qquad (1\le j<L).
$$
At $j=0$ one must keep the two central terms. Since $P(0)=0$, summation yields
$$
 \begin{aligned}
 D(t+n)-D(n)&=D(t+1)-D(1),\\
 D(t-n)+D(n)&=D(t-1)+D(1),\\
 D(t+n)-2D(n)-D(t-n)&=P(t-1)+P(t)\in [0,2].
 \end{aligned}                                                     \tag{1}
$$
All three formulas hold simultaneously for $1\le n\le L$.

There is always a return with $L<t\le144 L^2$, by partitioning the phase square into $(12L)^2$ half-open cells, taking a difference of two visit times and applying the lower bound above.

The discrepancy has unbounded oscillation. We use the unit $59+42\sqrt2+34\sqrt3+24\sqrt6$ from [@mjkang-estrella's proof of R2.H1](https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/proofs/oeis-a346308.R2.H1.lean#L494-L598). Multiplying its successive powers by $\sqrt6/2$ gives elements $t+b\sqrt2+c\sqrt3+(d+1/2)\sqrt6$ with integer coefficients $t,b,c,d$, and all three nontrivial real conjugates tend to zero. Pairing the conjugates shows $\|t\alpha\|_{\mathbb Z},\|t\beta\|_{\mathbb Z}\to0$ and $\|t\gamma\|_{\mathbb Z}\to1/2$. Thus arbitrarily long blocks have translates with a discrepancy shift of absolute size at least $1/4$, by the first formula in (1). Translating both extrema, then retaining the larger range within the old and new copies, increases the range by at least $1/4$. This proves unbounded oscillation without using the mean absolute value theorem in R2.

If $D\ge-B$ everywhere, set $F(n)=D(n)-B$. If $D\le B$ everywhere, set $F(n)=-D(n)-B-2$. Either hypothesis gives an index $n_0\ge1$ with $F(n_0)\ge1$. In either case (1) with $L=n$ and a short return gives an $m$ with
$$
            n<m\le145n^2,\qquad F(m)\ge2F(n).
$$
Starting at $n_0$, this preserves $F(n)\ge\log(145n)/\log(145n_0)$. For any $N\ge n_0$ the last index $n$ before the chain first exceeds $N$ consequently satisfies
$$
                F(n)>\frac{\log N}{2\log(145 n_0)}.
$$
In particular the lower bound holds at **every** sufficiently large scale.

For every return at precision $N$, use this index $n$ in the second formula of (1). Since $-1\le D(1)\le0$, a one-sided obstruction would force $D(t-1)>\varepsilon\log N$ at all sufficiently large $N$ in the first case, or $-D(t-1)>\varepsilon\log N$ in the second, for the positive constant just found. The respective test rules this out.

Conversely, for fixed $L$, the return times are relatively dense. For each nonempty phase cell fix one visiting time. If $n$ exceeds all the chosen times, subtract the chosen representative of its cell to obtain a simultaneous return within bounded distance of $n$. As $|D(n+1)-D(n)|\le1$, excursions of both signs transfer to these returns. The tests even hold with right side zero. Monotone inversion transfers two-sided unboundedness between $D$ and $d$. The finite-window upcrossing argument of [@mjkang-estrella, following @jh005479-sudo](https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/proofs/oeis-a346308.R2.H2.lean) supplies infinitely many exact zeros. In the proposed reduction this last calculation is separated into the finite arithmetic assertion H3. It concerns only 99 by 41 initial phase pairs, an additional phase between 109 and 157, and the first 117 forward and backward steps. The H3 certificate scans the two counters and clips the interval of feasible additional phases, as in the credited proof. It groups the 4,059 pairs by a new binary partition into 251 rectangles. At each step the verifier checks that no relevant residue wraps or crosses its threshold within that rectangle. The 15,363 scan steps are therefore sufficient for all the phases, including every value of the third phase. The Lean proof also checks the partition coverage recursively. The earlier [R2 reduction by @damred](https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/reductions/oeis-a346308.R2.lean) includes this inversion step.

## A separate recurrence criterion for the zeros

If some sequence of returns at arbitrarily fine precisions has $D(t-1)$ bounded in absolute value, no finite-window argument is needed. Choose the times recursively so that each precision exceeds all earlier times plus a prescribed large radius. Two of the finitely binned values $D(t_i-1),D(t_j-1)$, $i<j$, differ by less than $1/100$. For $s=t_j-t_i$, (1) gives exactly
$$
          D(s+1)-D(1)=D(t_j-1)-D(t_i-1).
$$
The difference $s$ is itself a return of arbitrarily fine prescribed precision. Now $P(46)=1$, $C(46)=18$. Copying these data gives $P(s+46)=1$, $C(s+46)=C(s+1)+18$, while $|C(s+1)-s/\sqrt6|<1/100$. It follows that $k=C(s+1)+19$ satisfies $a(k)=s+46=\lfloor k\sqrt6\rfloor$. In particular these $k$ are unbounded.
