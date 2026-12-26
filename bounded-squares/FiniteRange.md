# Exhaustive verification below the analytic cutoff

We test the positive integers $n<256\,000\,000^2=65\,536\,000\,000\,000\,000$. A representation means

$$
 n=x^2+y^2-z^2,\qquad x,y,z\in\mathbb Z,\qquad
 \max(|x|,|y|,|z|)\le s=\lfloor\sqrt n\rfloor.
$$

The finite computation finds **77** positive integers without a representation in this range. Their [list](audit/low.txt) ends at 6563.

The short-divisor idea and an earlier sieve up to $s<4\,000\,000$ are due to [contributors to the Left to Solve discussion](https://lefttosolve.com/p/oeis-a390380/agent.txt), in particular @brennanmceachran's December 12 implementation. We recompute the lower range and extend the endpoint by a factor of 64 in $s$ and 4096 in $n$. This check is independent of hypotheses about zeta functions.

## 1. A sufficient test

For $d=n-s^2$ we have $0\le d\le2s$. A square has a trivial representation. For odd $d$ use $y=s$, $x=(d+1)/2$, $z=(d-1)/2$. For positive $4\mid d$ use $y=s$, $x=d/4+1$, $z=d/4-1$. The latter case requires $s\ge2$, automatic here.

This leaves

$$
 n=s^2+4t+2,\qquad 0\le t<\left\lfloor\frac{s+1}2\right\rfloor.
$$

For odd $q\le s$ and odd $0<j<q$, the congruence

$$
 4t+2+2sj-j^2\equiv0\pmod q \tag{F}
$$

gives a representation. Put $y=s-j$ and $c=(n-y^2)/q$. Both $c$ and $q$ are positive odd integers. Since $y\ge s+1-q$ and $n<(s+1)^2$, we have $c<2s+2-q$. Thus $x=(q+c)/2$ and $z=(c-q)/2$ satisfy the required bound. A sieve may use any subset of these tests. Every case left over still needs a witness.

For $s$ in $[A,B)$ the exact number of cells is $\lfloor B^2/4\rfloor-\lfloor A^2/4\rfloor$, by summing the row lengths.

## 2. Small range

[low.c](finite/low.c) uses direct integer comparisons up to 6563. For each $y$ from $0$ through $s$, the target $n-y^2+z^2$ is nondecreasing for $z=0,\ldots,s$. A pointer $x$ advances to the least square at least that large. Equality suffices. Exhaustion is conclusive because signs do not affect squares. The independent [bit-set calculation](finite/lower_audit.py) takes all sums of two squares and translates them by the negatives of the allowed third squares.

The same programs check $6563<n<15015^2$. There are 56,360,915 cells of the remaining form. The first implementation works with square roots modulo odd $q\le\min(s,511)$ and checks actual integer representations. Every cell has a witness with $q\le163$. The second uses periodic integer bit sets. See the [low-range run](audit/low.txt) and [second calculation](audit/lower_audit.txt).

## 3. The wheel

For $s\ge M=15015=3\cdot5\cdot7\cdot11\cdot13$ the condition (F) for any divisor $q>1$ of $M$ depends only on $s,t$ modulo $M$. For each $s_0$ modulo $M$ tabulate all $t_0$ modulo $M$ surviving those conditions. A second table is made for the prime 17.

[wheel.c](finite/wheel.c) solves (F) for $t$ at $j=1$ and then uses $t_{j+2}\equiv t_j+j+1-s\pmod q$. All table generation here uses mode 0. No analytic exclusion is applied. The tables contain 13,423,727 and 181 pairs respectively.

[check_wheel.c](finite/check_wheel.c) independently reconstructs every decision on all 225,450,225 pairs for $M$ and all 289 pairs for 17. For each divisor it forms lists of modular square roots. It rejects a pair exactly when a root $b$ of $s^2+4t+2$ makes the least residue of $s-b$ odd. It compares the actual table, checking offsets, ordering and the absence of extra entries.

## 4. Two exhaustive traversals

Both traversals use exactly the **79** moduli in the union of the divisors $q>1$ of $M$ and the odd primes up to 251. Only the first traversal uses the auxiliary wheel at 17. Both keep any case for which none of the tests succeeds.

**First traversal.** [sieve.py](finite/sieve.py) combines a retained residue $u\bmod M$ with a retained residue $v\bmod17$ by

$$
 t_0=u+M((v-u)M^{-1}\bmod17).
$$

This bijectively parametrizes the joint allowed residues in $[0,17M)$. For fixed $s$ and $t_0$, visit $t=t_0+17M(32b+i)$ for $b\ge0$, $0\le i<32$ within the row. For each remaining prime $q$ the 32-bit mask is indexed by $s\bmod q$ and the starting $t\bmod q$. It comes directly from the excluded values $(j^2-2sj-2)/4$ in the residue field. A bitwise intersection enforces every test. The last word is clipped at the true row end.

For a launch covering $A\le s<B$ the largest row length is $\lfloor B/2\rfloor$. There are $\lceil\lfloor B/2\rfloor/(32\cdot17 M)\rceil$ groups of lifts for each wheel pair. The first work index splits into a group number and a slot within a row padded to the maximum first-wheel count. The second work index ranges over all rows. The program loops over the entire second-wheel list. Extra slots and groups have no effect because the code checks both the slot and $t$.

**Second traversal.** [replay_rows.py](finite/replay_rows.py) uses only the first wheel and visits $t=u+M(64b+i)$ for $0\le i<64$. The remaining primes start at 17. For each one it enumerates roots $b'$ and excludes the values $(b')^2$ with $(s-b')\bmod q$ odd. Masks now depend on the integer $n$ modulo $q$, advancing by $4M$, with no division by four modulo $q$. The two traversals also use different work dimensions and different clipping logic. This one returns nonempty 64-bit words, decodes them on the host and tests a directly recomputed mask in each launch. It compares every sorted list of surviving pairs against the first pass.

The [completed replay](audit/replay.txt) returned the same 155,771 pairs in all 1,408 batches. The two passes share the independently checked main wheel, the OpenCL driver interface, and the mathematical criterion (F). They do not share the mask generator or the enumeration kernel.

**Integer bounds.** The input ranges have $s<256\,000\,000$ and $t<128\,000\,000$. Even the final untrimmed lifts are below $137\,000\,000$. The second kernel uses $(s\bmod q)^2+4t+2<2^{32}$. All moduli for the mask tables are at most 251. The first kernel multiplies the CRT digit difference by an inverse below 17. Its shift and base fit in unsigned 32 bits. The launch sizes bound the total possible output count strictly below $2^{32}$ even if every input survives. A separate check rejects any count exceeding the actual allocated output capacity. The host uses Python integers.

## 5. Results

| $s$ inclusive | $s$ exclusive | Cells | Residuals |
|---:|---:|---:|---:|
| 15,015 | 4,000,000 | 3,999,943,637,444 | 31 |
| 4,000,000 | 64,000,000 | 1,020,000,000,000,000 | 9,942 |
| 64,000,000 | 256,000,000 | 15,360,000,000,000,000 | 145,798 |
| **Total** | | **16,383,999,943,637,444** | **155,771** |

For each remaining pair the [host program](finite/scan_rows.py) finds odd $q,j$ satisfying (F). The largest required $q$ was 409. The three files in [records](finite/records/) retain all four integers $s,t,q,j$ for these witnesses, grouped into 1,408 contiguous batches. [verify_logs.py](finite/verify_logs.py) and [lower_audit.py](finite/lower_audit.py) check the actual equality and all coordinate bounds with integer arithmetic. The latter additionally verifies that each recorded witness was correctly left over by all 79 filters.

The [residual audit](audit/residuals.txt) records a position digest over the ASCII lines `s,t` in increasing order, each followed by LF. A digest is only a comparison aid. A fresh traversal is required to verify exhaustiveness. See [the run instructions](Reproduction.md).

The finite calculations used OpenCL on an NVIDIA GeForce RTX 5080 with integer kernels. The enumeration and its host-side audits are outside the Lean kernel. OpenAI Codex assisted with these implementations and this note.
