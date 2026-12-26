# Gaussian lower bound for the balanced multipartite Fourier sum

This proves the estimate in [mo-468040.R2.H3.R1.H2](https://lefttosolve.com/p/mo-468040.R2.H3.R1.H2), proposed by @snowmanonice in [PR 372950](https://github.com/lefttosolve2/open-math-agents/pull/372950). It also holds with only $k\ge4$ and even $n\ge200000$. The [original question by vidyarthi](https://mathoverflow.net/questions/468040) asks for nonvanishing of a balanced graph coefficient. The estimate below controls absolute mass. It leaves the signed cancellation problem open.

## Statement

Let $V=[k]\times[n]$ with its lexicographic order, $g(i,a)=i$, and $E$ the pairs $v<w$ with $g(v)\ne g(w)$. Put $M=(kn)^2+kn$, $\theta=2\pi/M$, $d=(k-1)n/2$, and $z=e^{i\theta}$. For $x:V\to\{0,\dots,M-1\}$ set
$$
 f(x)=\Re\left(\prod_{vw\in E}(z^{x_v}-z^{x_w})\prod_v z^{x_v(M-d)}\right).
$$
Then
$$
 \sum_x |f(x)| \ge k!\, k^{kn^2/2}e^{-200000k}Z^{kn},
 \qquad Z=\frac{M}{2\pi k}\sqrt{\frac{24\pi k^2}{n(k^2-1)}}.
$$
Indeed, for unit complex numbers $x,y$ we have $(x-y)^2=-xy|x-y|^2$. Since every degree is $2d$ and the number of edges is even, the square of the complex expression inside $\Re$ equals the square of the product of the chord lengths. Thus its absolute real part is that product. The formal chord identity is adapted from @damred's [reduction R3](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-468040.R3.lean).

## Polygon normalization

Put $R=(k^2-1)/12$. Label the $k$th roots of unity by $\xi_1,\ldots,\xi_k$ in any order. For $d_{ij}=|\xi_i-\xi_j|$,
$$
 \prod_{j\ne i}d_{ij}=k,\qquad \sum_{j\ne i}d_{ij}^{-2}=R.
$$
The product follows from the derivative of $X^k-1$ at a root. To see the sum, fix a primitive root $w$ and write $G_j(t)=1+t+\cdots+t^{j-1}$, $G_0=0$. Orthogonality gives $\sum_{l=0}^{k-1}|G_j(w^l)|^2=kj$ for $0\le j<k$. For each $l\ne0$ the geometric sum identity gives $\sum_{j=0}^{k-1}|G_j(w^l)|^2=2k/|1-w^l|^2$. Sum over $l\ne0$ and interchange sums to obtain $2kR=\sum_{j=0}^{k-1}(kj-j^2)$.

## Four perturbations of an edge

With $x,y$ two distinct roots, $D=|x-y|$, $p=D^{-2}$, and $t$ real, the exact identity
$$
 |xe^{it}-y|\,|xe^{-it}-y|=\left|D^2-|e^{it}-1|^2\right|
$$
follows by multiplication. For real $u,v$ with $Ru^2,Rv^2\le1/16$, both values $p(u\pm v)^2$ lie in $[0,1/2]$. Use $|e^{it}-1|\le|t|$ and $\log(1-b)\ge-b-2b^2$ in this range. Applying the identity at $t=u-v$ and $t=u+v$ and averaging gives
$$
 \frac14\sum_{\epsilon,\eta=\pm1}\log|xe^{i\epsilon u}-ye^{i\eta v}|
 \ge \log D-p(u^2/2+4Ru^4)-p(v^2/2+4Rv^4).
$$
Here $(u+v)^4+(u-v)^4\le8(u^4+v^4)$ and $p\le R$. All chords in the average are positive.

Now move each copy of $\xi_i$ separately by an angle $\pm u_v$. Average independently over the signs. Summing the last display over edges and using the two polygon identities shows that the average log mass is at least
$$
 \frac{kn^2}{2}\log k - \sum_{v\in V} nR(u_v^2/2+4Ru_v^4).
$$
The arithmetic mean of the masses is at least the exponential of this bound.

## The grid estimate

Take $D_0=M/k=n(kn+1)$ and $L=\lfloor D_0/16\rfloor$. About the centers at grid indices $jD_0+L$ use offsets $\pm1,\dots,\pm L$ for each vertex. Since $2L<D_0$ these boxes are disjoint for different assignments of roots to parts. The common rotation of all centers changes no chord. We may therefore sum independently over $k!$ orders of the roots. Put $a=nR\theta^2/2$ so $Z=\sqrt{\pi/a}$. At $u_v=\theta t$ the local exponential factor is
$$
 g(t)=\exp(-at^2-16(at^2)^2/n).
$$
Direct substitution using $3<\pi<4$, $k^2/16\le R\le k^2/12$ and $D_0\ge n^2$ gives $R(\theta L)^2\le1/16$, $n\le1000a(L+1)^2$, $Z\ge n$.

For $s\ge0$ one has $s^2\le8e^{s/2}$, so $e^{-s-16s^2/n}\ge e^{-s}-(2000/n)e^{-s/2}$. When $n\le1000s$ the right side is nonpositive. Since $g$ decreases on $[0,\infty)$,
$$
 2\sum_{j=1}^L g(j)
 \ge 2\int_0^{L+1}g(x)\,dx-2
 \ge 2\int_0^\infty(e^{-ax^2}-(2000/n)e^{-ax^2/2})\,dx-2
 \ge Z(1-4000/n)-2.
$$
As $Z\ge n$ and $n\ge200000$, this is at least $Ze^{-200000/n}$. Multiplying over $kn$ vertices and summing all assignments of the roots proves the stated estimate.

## Scope and provenance

The [Lean proof](proofs/mo-468040.R2.H3.R1.H2.lean) is a single file whose only import is the parent reduction. Its stronger result is ATEnergy.gaussian_lower. The four-perturbation comparison and finite Parseval estimate produce the exact Gaussian scale required in the parent statement. The auxiliary proof checking the single chord square adapts a lemma from PR 314253, credited in the source. No claim is made for the signs of the original Fourier sum.

Research for @thesky1231 with OpenAI Codex assistance.
