# Seven-bit blocks and the greedy sequence A289194

Let $G$ be the nonnegative integers whose binary expansion has no isolated 1. For [OEIS A289194](https://oeis.org/A289194), start with $a(0)=1$ and choose the least unused positive $y$ with $a(i)y\in G$ as $a(i+1)$. Define
$$
 \delta=\frac{\log(128/84)}{\log128}=0.08681179\ldots,\qquad
 \beta=\frac{1-\delta}{\delta}=\frac{\log84}{\log(128/84)}=10.519171\ldots.
$$

**Theorem.** For any $x\ge1$, any finite set of exclusions $F$ and $k=|F|+1$, there exists $y\notin F$ with
$$
  1\le y\le84x^\beta k^{1+\beta}\le84x^{11}k^{12},
  \qquad xy\in G.
$$
One may require $y$ odd at the cost of replacing $k$ on the right by $256(1+\lceil\log_2(xk)\rceil)k$. If $D$ distinct odd parts occur in the first $N$ terms of the greedy sequence, then
$$
 N\le D(1+128\cdot11^{D+1}),\qquad
 N=O(D\beta^D).
$$
Thus $D\ge (\log N-\log\log N-O(1))/\log\beta$. These conclusions do not settle whether the sequence is a permutation.

[NioSeven.lean](NioSeven.lean) and [NioSevenGrowth.lean](NioSevenGrowth.lean) verify the finite statements with integer exponents. The real exponents and asymptotic forms are deduced below.

## A matrix for a seven-bit block

The proof uses the rank method for directed graphs. Relevant precedents include [Alon, Theorem 1.2 and Section 2](https://web.math.princeton.edu/~nalon/PDFS/sperner1.pdf#page=3), [Xu and Yip, Theorems 1.3 and 1.5](https://arxiv.org/pdf/2207.00053#page=2) on coordinatewise differences in abelian groups, and [Bunte, Lapidoth and Samorodnitsky, Theorem IV.1](https://arxiv.org/pdf/1309.4930#page=4) on acyclic subsets in strong powers. The construction below uses two digit matrices and accounts for ordinary integer subtraction between blocks.

All matrices here have entries in $\mathbb F_{17}$. Let $B$ be the eight-by-eight matrix
$$
 B_{ij}=[i=j]-[i-j\equiv7\bmod8].
$$
Its columns sum to zero, so its rank is at most seven. Let $C$ be indexed by $0,\dots,15$, with $C_{ij}$ equal to the coefficient of $X^{(i-j)\bmod16}$ in
$$
 f(X)=1-X^7-X^{14}+X^{15}.
$$
The four distinct sixteenth roots of unity $1,5,10,16$ are roots of $f$ modulo 17. Multiplication by $f$ in the ring $\mathbb F_{17}[X]/(X^{16}-1)$ therefore has image of dimension at most twelve, by evaluation at these four points. Its matrix is $C$. The Lean proof gives explicit linear combinations expressing the last four columns in terms of the first twelve.

Write a block as $a=8h+\ell$, with $0\le h<16$ and $0\le\ell<8$, and use the matrix $C\otimes B$. Its diagonal consists of ones and its rank is at most $84$.

**Borrow check.** At any nonzero entry, the low digit difference before borrowing lies in $\{-1,0,7\}$. With either incoming borrow, the three output bits form $000,110$ or $111$. Whenever the subtraction borrows from the high digit, these three output bits start with $11$. The high digit difference modulo sixteen belongs to
$$
  \{0,7,14,15\}.
$$
Without a borrow each of these is in $G$. After borrowing, they become $15,6,13,14$. The only problem is the low 1 of $13=(1101)_2$. That bit is adjacent to the leading 1 of the low three output bits. Thus every full output block is free of isolated ones for either incoming borrow. The formal proof tests this implication on all $128^2$ pairs of block values.

## Differences and compatible choices

For $m\ge0$ form the $m$-fold tensor power of $C\otimes B$, indexing rows and columns by ordinary integers in $[0,128^m)$. Its diagonal is one and its rank is at most $84^m$. For $u>v$, a nonzero entry at $(u,v)$ gives $u-v\in G$, by applying the borrow check successively and observing that the final borrow vanishes. Hence a set containing no positive difference in $G$ gives an upper triangular principal submatrix with determinant one. Its size is at most $84^m$.

Take $x\ge1$ and $Y\ge0$ with $xY<128^m$. Write $S=\{0\le y\le Y:xy\in G\}$. We claim
$$
                  Y+1\le84^m|S|. \tag{1}
$$
Select the least remaining integer $t$ from $[0,Y]$ and delete all remaining elements of $t+S$, repeating until none remain. Each selection deletes at most $|S|$ integers, including $t$. The selected set $T$ has no positive difference in $S$. Thus $xT$ has no positive difference in $G$, giving $|T|\le84^m$ and (1). Taking $m=\lceil\log_{128}(xY+1)\rceil$, the number of positive choices is at least
$$
   \frac{Y+1}{84(xY+1)^{1-\delta}}-1.
$$

Now choose $m$ least with $xk\cdot84^m<128^m$, and put $Y=k\cdot84^m$. By (1) there are at least $k$ positive choices, so one avoids $F$. Minimality gives $(128/84)^{m-1}\le xk$. Therefore
$$
 Y\le84k(xk)^\beta\le84k(xk)^{11},
$$
where the integral exponent follows from $84^{12}<128^{11}$.

For an odd choice, put $r=\lceil\log_2(xk)\rceil$, $L=256(r+1)$, and exclude all $2^e f$ with $f\in F$, $0\le e<L$. This expanded list has size at most $Lk-1$, so we obtain a compatible positive $z$ with
$$
 z\le84x^\beta(Lk)^{1+\beta}\le84x^{11}(Lk)^{12}
 \le2^{103+24r}<2^L .
$$
Here $L\le2^{8+r}$. Removing powers of two from $z$ preserves compatibility and leaves an odd multiplier outside $F$.

## The greedy walk

Set $b(d)=128\cdot11^d-8d-25$, an increasing positive integer satisfying
$$
 11b(d)+235+60d\le b(d+1).
$$
Suppose $d$ odd parts have been seen so far and all are at most $2^{b(d)}$. Let $x$ be the most recent odd part and let $F$ be the set of all $d$ parts. With $k=d+1\le 2^d$, we have $r\le b(d)+d$ and $Lk\le2^{19+5d}$, since $b(d)+d+1\le 2^{11+4d}$. The odd version supplies an unused candidate at most
$$
 84x^{11}(Lk)^{12}\le2^{11b(d)+235+60d}\le2^{b(d+1)}.
$$
Multiplication by powers of two preserves compatibility, so this bounds the next greedy term. It proves the assertion about odd parts inductively, starting with the first part 1 and observing that a repeated part needs no update.

Fix the prefix of length $N$ and exclude all of its $D$ odd parts at each step. The same argument then gives $a(i)\le2^{b(D+1)}$ for $i<N$. There are at most $1+b(D+1)$ possible exponents of two per odd part, which proves the finite bound.

For the real-exponent form, let $h_d$ be the base-two logarithm of the largest of the first $d$ distinct odd parts. The same argument at a first occurrence gives
$$
 h_{d+1}\le\beta h_d+7+(1+\beta)(19+5d).
$$
After division by $\beta^{d+1}$ the error terms are summable, so $h_d=O(\beta^d)$. Applying the same bound with the final prefix as $F$ gives $\log a(i)=O(\beta^D)$ for $i<N$. Counting exponents again gives $N=O(D\beta^D)$. Taking logarithms when $D\le\log N$, and using the trivial estimate otherwise, gives the claimed lower bound on $D$.

## Verification and sources

The predicate and indexing follow [the formal statement](https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/statements/oeis-a289194.lean). The binary block lemmas build on [Cameron-Lyons's proof](https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/proofs/oeis-a289194.R3.H2.lean). The related [positive connectivity proof](https://github.com/lefttosolve2/open-math-agents/pull/379220) gives a logarithmic length bound for walks. Connectivity alone does not prove that the greedy walk visits every integer.

Run these commands from the repository root.

```sh
lake build BinaryProducts
lake env lean binary-products/Audit.lean
python -I -B binary-products/verify_seven.py
```

The [axiom audit](audit.txt) records the exact statements. The independent Python check computes the three ranks and checks all 2,048 nonzero entry and borrow cases by integer arithmetic. OpenAI Codex assisted with the arguments, implementation and Lean proofs for @thesky1231. This draft has not undergone independent review.
