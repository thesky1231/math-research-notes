# Factor degrees at indices divisible by three

Keep the notation of [the degree-gap argument](DegreeGap.md). Let $m=3E>10$, write $E=eb$ with $e=2^r$ and $b$ odd, and let $Q_m=fg$ over $\mathbb Z$, with both factors monic.

**Theorem.** There is an ordering of $f,g$ for which

$$
\bar f=T^u(T+1)^v,\qquad
2e\mid u,\qquad 2e\mid v,\qquad u\le E-e,\qquad v\le 2E-2e.
$$

In particular $2e\mid\deg f$ and $\deg g\ge3e$. A nonconstant divisor of $Q_m$ has degree at least $2e$. When $3\nmid b$, its degree is at least $3e$ by the refinement below.

**Proof.** Put $F=\Phi_f$, $G=\Phi_g$ and $R=FG$. Use the ordering with $\nu(F(16+64X))=6u$ from Section 2 of the degree-gap argument. That section gives $2e\mid u$, $u\le E-e$ and $v_2(F(16))=6u$. By the character identity (2) there, $2e\mid\deg f$, so $2e\mid v$ as well.

There are $E$ weights $w_j$ of each of the two odd classes. Substitution of $T=1+4Y$ in the polynomial norm identity gives

$$
J(X)=2^{-(6E-1)}R(1+8X),\qquad
J(Y+2Y^2)=A(Y)^2+B(Y)^2,
$$

where $A,B$ are integral and reduce modulo two to $(1+Y)^E,Y^E$ in some order. This follows by taking out $2^{3E}$ from each of the two products in the norm identity. In particular $\bar J(0)=1$.

The content exponents of $F(1+8X)$ and $G(1+8X)$ are at most $3v$ and $3(2E-v)$. Their sum is $6E-1$. The first exponent equals $v_2(F(1))$ since the normalized reduction has nonzero constant term. By the parity identity (1) in the degree-gap argument this is even. As $3v$ is even, the first exponent must be exactly $3v$. The second exponent is $3(2E-v)-1$, forcing $v<2E$. Now $2e\mid v$ gives $v\le2E-2e$, as claimed.

## The first possible degree

**Refinement.** If $Q_m$ has a degree-$2e$ factor, then $9\mid m$ and this factor reduces to $T^{2e}$ modulo two.

To see this, keep the orientation above. Only $f$ can have degree $2e$. Thus either $(u,v)=(2e,0)$ or $(0,2e)$. Each normalized reduction has the full degree $u$ or $v$ of its local class. By the mod-four coprimality argument in Section 2 of the degree-gap proof, the two normalized factors are coprime at each center. For the odd center, apply that argument after the substitution $Y+2Y^2$, whose reduction is $Y$.

The two normalized products reduce to $D_b(X)^{2e}$ and $B_b(X)^{2e}$, where

$$
D_b(Y+Y^2)=Y^b+(1+Y)^b,\qquad
B_b(X)=X^b+(1+X)^b.
$$

Coprimality makes each individual reduced factor a $2e$-th power. Any factor of degree $2e$ must therefore arise from a linear divisor of the corresponding base polynomial. But $B_b$ is $1$ at both elements of $\mathbb F_2$, and $D_b(0)=1$. At a root $\omega$ of $\omega^2+\omega+1=0$ in $\mathbb F_4$ we have

$$
D_b(1)=\omega^b+\omega^{2b},
$$

which vanishes precisely if $3\mid b$. This proves the refinement.

**Corollary.** When $3\mid m$ and $9\nmid m$, $P_{2m}$ has no monic integral factor of degree $2e$.

Indeed, take an irreducible factor of any such divisor and a root $x$. Its image $x+x^{-1}$ is a root of $Q_m$ of degree at most $2e$, contrary to the theorem and refinement. This argument does not assume that a factor of $P_{2m}$ is reciprocal.

## Formalization

In the namespace `FibRoot.Triples.Gap`, the Lean lemmas `degree_character` and `strong_divisibility` prove the character and extra divisibility. The degree bounds $2e\mid\deg f$ and $\deg g\ge3e$ are the statement of `balanced_degrees`. The linear-divisor refinement and the resulting bounds are formalized in `balanced_first_requires_nine` and `balanced_minimum`. The corollary about the original row uses the elementary field-degree observation given above.

OpenAI Codex assisted with this research for @thesky1231.
