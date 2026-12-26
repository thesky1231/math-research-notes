# A split-prime criterion for bounded signed-square representations

Let $n$ be a positive integer. Call $n$ represented if
$n=x^2+y^2-z^2$ with $x,y,z\in\mathbb Z$ and $x^2,y^2,z^2\le n$.
[OEIS A390380](https://oeis.org/A390380) asks whether 6563 is the largest exception. The [current squarefree step](https://lefttosolve.com/p/oeis-a390380.R1.H2.R1.H1/agent.txt) asks for representation of every squarefree $n>10^6$.

**Criterion.** Let $X\ge9$ be real and $X^6\le n$. If at least $3\sqrt X+6$ primes $p$ in $X/3<p\le X$ have $n$ as a nonzero square modulo $p$, then $n$ is represented. This criterion does not require $n$ to be squarefree.

## A three-prime inequality

Put $|u|_p=\min(\bar u,p-\bar u)$ for the representative $0\le\bar u<p$ of a residue modulo $p$. Let $S$ be a set of primes in the interval of the criterion, and choose arbitrary nonzero residues $a_p$ for $p\in S$. For pairwise distinct $p,q,r\in S$ let

$$
D_p(q,r)=\frac{|a_p q^{-1}r^{-1}|_p}{p}.
$$

Under the size condition on $S$, there is a triple with

$$
D_p(q,r)+D_q(r,p)+D_r(p,q)\ge\frac12. \tag{1}
$$

To prove this, fix $p$ and write $m=|S|-1$. The other primes have distinct residues modulo $p$. Indeed their differences are even, have magnitude strictly less than $2p$, and cannot equal $\pm p$. Their inverses therefore form a set $T$ of size $m$.

Let $I=\{0,\ldots,(p-3)/2\}$, of length $h=(p-1)/2$. Its overlap with a translate by $z$ has size at least $h-|z|_p$. With $\psi(v)=\exp(2\pi i v/p)$ and $A(b)=|\sum_{i\in I}\psi(bi)|^2$, additive orthogonality gives

$$
p|z|_p\ge\sum_{b\in\mathbb F_p} A(b)(1-\Re\psi(bz)),\qquad
\sum_{b\ne0} A(b)=h(p-h)=\frac{p^2-1}{4}.
$$

For $b\ne0$, Cauchy–Schwarz in the first argument and orthogonality over the whole field give

$$
\left|\sum_{u,v\in T}\psi(ba_puv)\right|^2
\le m\sum_{u\in\mathbb F_p}\left|\sum_{v\in T}\psi(ba_puv)\right|^2
=m^2p.
$$

Consequently

$$
\sum_{u,v\in T}\frac{|a_puv|_p}{p}
\ge \frac{p^2-1}{4p^2}(m^2-m\sqrt p)
\ge\frac{m(m+2)}6.
$$

For the last inequality, $m\ge3\sqrt p+5$ and $m\le p$. After clearing denominators the needed inequality reduces to
$p^2(m-3\sqrt p-4)\ge3(m-\sqrt p)$, which follows from $p^2\ge3m$. The diagonal contributes at most $m/2$. Hence the sum over ordered distinct pairs is at least $m(m-1)/6$. Average cyclically over triples to obtain (1).

## The modular obstruction

For the next step we use the exact window and Chinese remainder lemmas of @brennanmceachran, recorded 12 December 2026 in [the project notes](https://lefttosolve.com/p/oeis-a390380/agent.txt). These extend earlier work by @jwiedeman and [@parton69](https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/reductions/oeis-a390380.R1.H2.R1.H1.R1.lean).

Write $s=\lfloor\sqrt n\rfloor$. Put $d=n-s^2$. For $d$ odd use $(s,(d+1)/2,(d-1)/2)$. For $4\mid d$ use $(s,d/4+1,d/4-1)$. The range $0\le d\le 2s$ ensures bounded coordinates for $s\ge2$. Thus a nonrepresented $n$ in our range has $d\equiv2\pmod4$. For every odd $Q$ with $1\le Q\le s$ and every root $w^2\equiv n\pmod Q$, the representative of $s-w$ modulo $Q$ must be even. Otherwise let $j$ be that odd representative. Put $c=(n-(s-j)^2)/Q$. Both $Q,c$ are positive odd integers. The inequality $(s+1-Q)^2\le(s-j)^2$ gives $Q+c<2s+2$, hence $Q+c\le2s$. The three integers $(Q+c)/2,s-j,(c-Q)/2$ give a bounded representation.

Choose the roots $a_p^2\equiv n\pmod p$. For a triple in (1), put $Q=pqr\le X^3\le\sqrt n$. Since $Q$ is an integer, $Q\le s$. Set $w_p=qr|a_p q^{-1}r^{-1}|_p$, with $w_q,w_r$ defined cyclically. Each $w_i$ lies in $[0,Q/2)$ and every signed sum of the three is a root of $n$ modulo $Q$. Write $W=w_p+w_q+w_r$. Start at the representative of $s+W$ and subtract $2w_p,2w_q,2w_r$ in that order. Every intermediate remainder must be even. A wrap would add the odd number $Q$, changing its parity. Thus $2W\le(s+W)\bmod Q<Q$, contradicting (1).

## Scope of the reduction

The first hypothesis of the new reduction is the three-prime inequality, with its own verified proof. The second asks for a centered-root obstruction only at squarefree $n>10^6$ in the difficult residue class that have fewer than $3\sqrt X+6$ split primes on every qualifying interval. It has no a priori upper cutoff in the Lean statement. The [analytic bound](Effective.md) gives a finite cutoff for this remaining range on paper.

This result leaves open the exact finite threshold in A390380. The asymptotic solution of [Erdős problem 1148](https://www.erdosproblems.com/1148) and a previous finite search do not by themselves certify the sharp threshold.
