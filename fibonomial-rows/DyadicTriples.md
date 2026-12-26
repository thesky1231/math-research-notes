# Irreducibility of the positive Fibonomial rows of degree $6\cdot2^r$

Use the notation of the [integer-root proof](README.md). In particular $c(n,k)$ denotes the positive Fibonomial coefficient of [OEIS A010048](https://oeis.org/A010048),

$$
P_n(X)=\sum_{k=0}^n c(n,k) X^k,\qquad
P_{2m}(X)=X^mQ_m(X+X^{-1}).
$$

The polynomial $Q_m\in\mathbb Z[T]$ is monic of degree $m$.

**Theorem.** For each integer $r\ge0$, both $Q_{3\cdot2^r}$ and $P_{6\cdot2^r}$ are irreducible over $\mathbb Q$.

The proof uses the two evaluations at $1$ and $16$ of a polynomial norm. An elementary coefficient argument confines each of the two residue classes modulo $2$ to one factor. Quadratic reciprocity then forces those two factors to coincide.

## 1. A polynomial norm

Write $e=2^r$ and $m=3e$. Put $w_j=(-1)^j L_{2j+1}$ with $L_j$ the Lucas numbers, and $A(T)=\prod_{0\le j<m}(T+w_j)$. The recurrence proved in [the integer-root argument](README.md) gives

$$
Q_{j+1}(T)=L_{2j+1}Q_j(T)+(-1)^j T Q_j(-T),\qquad Q_0(T)=1. \tag{1}
$$

For $f\in\mathbb Z[T]$, define $f_0,f_1$ by $f(T)=f_0(-T^2)+T f_1(-T^2)$, and write

$$
\Phi_f(X)=f_0(X)^2+X f_1(X)^2.
$$

This is a multiplicative operation, as $\Phi_f(-T^2)=f(T)f(-T)$. It takes a monic polynomial to a monic polynomial of the same degree, and $\Phi_f(X)\equiv f(X)\pmod2$ by the Frobenius identity. Write $R=\Phi_{Q_m}$. We have

$$
2R(T^2)=A(T)^2+A(-T)^2. \tag{2}
$$

Indeed, writing $Q_j(T)=u_j(-T^2)+T v_j(-T^2)$, (1) multiplies $u_j(T^2)\pm T v_j(T^2)$ by $L_{2j+1}\pm(-1)^j T$ respectively. Sum the squares of the resulting two products.

The recurrence $w_{j+2}=-3w_{j+1}-w_j$ starts at $1,-4$. Modulo $16$ its period divides $12$, as is seen from the list

$$
1,12,11,3,12,9,9,12,3,11,12,1.
$$

Every successive block of three positions, beginning at a multiple of three, has one value in each of the classes

$$
\mathcal A:\ 1\bmod 8,\qquad
\mathcal B:\ 3\bmod 8,\qquad
\mathcal E:\ 12\bmod16 .
$$

Consequently $A$ has $e$ factors of each type. Equation (1) modulo $2$ also gives

$$
R(T)\equiv Q_m(T)\equiv T^e(T+1)^{2e}\pmod2. \tag{3}
$$

## 2. Two constant reductions

For a nonzero integer polynomial $H$ denote by $\nu(H)$ the largest $k$ such that $2^k$ divides every coefficient. Reduction of $2^{-\nu(H)}H$ modulo $2$ gives a nonzero polynomial $\overline H_*$ over $\mathbb F_2$. Both the additivity of $\nu$ and the multiplicativity of this normalized reduction follow from the absence of zero divisors over $\mathbb F_2$.

Suppose $B\in\mathbb Z[Y]$ has nonconstant reduction modulo $2$. Then $\nu(H(B))=\nu(H)$ and $\overline{H(B)}_*=\overline H_*(\bar B)$ since substitution of a nonconstant polynomial preserves degree up to multiplication by its positive degree. In particular $\overline{H(B)}_*=1$ implies $\overline H_*=1$.

First set $T=4+8Y$ in (2). Each factor from $\mathcal E$ contributes a factor $8$ to each product. The remaining linear terms reduce modulo $2$ to $Y$ on one side and $1+Y$ on the other. Factors from the other classes reduce to $1$. After division of the right side by $2^{6e}$ its reduction is

$$
Y^{2e}+(1+Y)^{2e}=1,
$$

because $2e$ is a power of two. Since $T^2=16+64(Y+Y^2)$, the preceding substitution observation gives

$$
\nu(R(16+64X))=6e-1,\qquad \overline{R(16+64X)}_*=1. \tag{4}
$$

Now set $T=1+4Y$. For $\mathcal A$, the factors $w_j+T$ and $w_j-T$ contribute $2$ and $4$, respectively, with reduced quotients $1$ and $Y$. For $\mathcal B$ they contribute $4$ and $2$, with reduced quotients $1+Y$ and $1$. Class $\mathcal E$ contributes odd constants modulo $2$. Each product has again been divided by $2^{3e}$ and the sum of squares again reduces to $1$. Here $T^2=1+8(Y+2Y^2)$, so

$$
\nu(R(1+8X))=6e-1,\qquad \overline{R(1+8X)}_*=1. \tag{5}
$$

## 3. A factor cannot share either residue class

We give the elementary divisibility argument. Suppose $R=FG$ over $\mathbb Z$ and that $\bar R(X+a)$ has a zero of multiplicity $h>0$ at $X=0$. Suppose also

$$
\nu(R(a+2^dX))=dh-1,\qquad \overline{R(a+2^dX)}_*=1
$$

with $d\ge1$. Let $u,v$ be the corresponding multiplicities for $F,G$, so $u+v=h$. The normalized reductions of both factors at this scale must be $1$, since their product is $1$. The coefficient of $X^u$ in $F(a+2^dX)$ is $2^{du}$ times an odd integer. If $u>0$ it therefore forces $\nu(F(a+2^d X))\le du-1$, since a nonconstant term cannot achieve the minimum valuation. The analogous statement holds for $v$. If both were positive, adding gives the contradiction $dh-1\le dh-2$.

Apply this to (3)–(5), with $(a,d,h)=(16,6,e)$ and $(1,3,2e)$. Thus exactly one factor has an even value at $16$, and exactly one has an even value at $1$.

## 4. The two classes must belong to the same factor

Suppose $Q_m=fg$ with $f,g$ monic and integral, and put $F=\Phi_f$, $G=\Phi_g$. Both $R(1)$ and $R(16)$ are nonzero. Indeed (2) at $T=1$ or $T=-4$ has just one zero product because the $w_j$ have distinct absolute values and these two arguments are $w_0,w_1$.

For $b=1,16$, every odd prime dividing $R(b)$ divides some Lucas number. This follows from (2) and the identities

$$
w_j+1=(-1)^jL_j L_{j+1},\qquad
w_j-4=(-1)^j L_{j-1}L_{j+2},
$$

using $L_{-1}=-1$. Also $L_j^2-5F_j^2=4(-1)^j$, where $F_j$ here denotes a Fibonacci number. It follows that $5$ divides no $L_j$. For a prime $p\equiv1\pmod4$ dividing a Lucas number, $5$ is a nonzero square modulo $p$ and quadratic reciprocity gives $p^2\equiv1\pmod5$.

Each of $F(b),G(b)$ is a sum of two integer squares. Any prime $p\equiv3\pmod4$ occurs in a nonzero sum of two squares to even exponent, by successively removing common factors from the two coordinates. Thus whenever $F(b)$ or $G(b)$ is odd its square is $1$ modulo $5$.

The recurrence of $w_j$ gives $w_j\equiv1\pmod5$ for every $j$. Therefore (2) gives $2R(1)\equiv4^m\pmod5$, so $R(1)^2\equiv4\pmod5$. If the two even values belonged to different factors, one of $F(16),G(16)$ and the other of $F(1),G(1)$ would be odd. Since $16\equiv1\pmod5$, this would give $R(1)^2\equiv1\pmod5$, a contradiction.

One of the two monic factors $F,G$ must therefore be odd at both $1$ and $16$. By (3) its reduction is a constant. Monicity shows the factor itself is constant. As $\Phi$ preserves degrees, this rules out every nontrivial factorization of $Q_m$. Gauss's lemma proves its irreducibility over $\mathbb Q$.

## 5. Returning to the positive row

The [reciprocal criterion](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a010048.R2.H3.R1.lean) and [the proof of FibNorm.irreducible_iff_half](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a010048.R2.H3.R1.H2.lean), both by @follperson with OpenAI Codex, give $P_{2m}$ irreducible if and only if $Q_m$ is irreducible for every $m>0$. For completeness, the implication used here also follows directly. If $\theta$ is a root of the irreducible $Q_m$, the norm of $\theta^2-4$ equals $Q_m(2)Q_m(-2)$. This product is $R(1)$ modulo $5$ because $2^2\equiv-1\pmod5$, so it is a nonsquare. Hence $X^2-\theta X+1$ is irreducible over $\mathbb Q(\theta)$. A root generates an extension of degree $2m$ over $\mathbb Q$ and is a root of $P_{2m}$ by the reciprocal identity.

This proves the theorem. Other even row degrees remain outside the scope of the result. OpenAI Codex assisted with this research for @thesky1231.

## Lean verification

The final theorem uses the original definition of the row polynomial.

```lean
theorem FibRoot.Triples.irreducible_row (r : ℕ) :
    Irreducible (fibPoly (6 * 2^r))
```

* [FibNormTransform](FibNormTransform.lean) proves multiplicativity of the norm and the sum-of-squares identity.
* [FibBlocks](FibBlocks.lean) computes the two scaled reductions. [FibContents](FibContents.lean) rules out a shared residue class.
* [FibResidues](FibResidues.lean) uses the mod-five obstruction to put the two classes together. [FibTriplePrime](FibTriplePrime.lean) proves irreducibility of the half-degree polynomial over both the integers and the rationals.
* [FibRowTheorem](FibRowTheorem.lean) applies @follperson's independently proved reciprocal criterion and identifies the rational half-polynomial. The [kernel report](FibRowTheorem.log) lists the three standard axioms for the criterion, the two half-degree theorems and the final statement.

With this repository's pinned Lean toolchain and Mathlib cache, run the following from the repository root.

```sh
python fibonomial-rows/recheck_row.py
```

The [checker](recheck_row.py) uses four files from [a pinned Left to Solve commit](https://github.com/lefttosolve2/open-math-agents/tree/578313ee4ff3d27d4bc5b0a285e03e52a904bd66) and verifies their SHA-256 digests. To use a local checkout with those files, add `--oma /path/to/open-math-agents`. This local option was used for the recorded recheck. The upstream files contain the original definitions, two reductions and the discriminant proof. The script drops the unfinished general conjecture and the unused implication targeting it, then compiles the necessary declarations together with the family theorem. It rejects an unexpected axiom report. The dyadic case was also checked separately by importing the upstream proof as `FibNormSource`. The same script now checks the [three prime criteria](DegreeGap.md) in the combined file.
