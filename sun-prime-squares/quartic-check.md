# Exhaustive check of the small prime range

For every prime $43\le p<31^4$ with $p\equiv1\pmod4$ and every integer $0\le y\le(p-1)/2$, the values

$$
(d-y)\binom{2d}{d}^{-1}\bmod p,\qquad
0\le d\le\min(84,(p-1)/2),\quad d\ne y
$$

meet all four cosets of the fourth-power subgroup. The [CSV table](quartic.csv) has one row for each of the 36,430 eligible primes. The number `max_d` is the least cutoff working simultaneously for all $y$ at that prime. The maximum is 84 and is attained at $p=854849$.

This finite check closes the range below the analytic threshold in [the order argument](order-density.md#4-fourth-power-cosets). The separate density-one proof uses only the large-prime argument.

## Independent algorithms

The [first implementation](quartic_check.c) labels the cosets using a quadratic nonresidue. Its image in the quotient of order four generates that quotient. Fourth powers are generated from the finite differences of $i^4$ for $1\le i\le(p-1)/2$. Negating an argument preserves its fourth power, so those arguments suffice. The code checks that each class contains $(p-1)/4$ nonzero elements. The recurrence $C_d/C_{d-1}=(4d-2)/d$ supplies the labels of the central binomial coefficients. For each $d$, shifted binary masks test 64 values of $y$ at a time.

The [second implementation](quartic_euler.c) computes Euler powers $i^{(p-1)/4}$ by binary powering at prime arguments and multiplicativity at composite arguments. It labels each of the four roots of unity as a power of a square root of $-1$. It reconstructs the central binomial coefficients from factorials modulo $p$ and scans each $y$ separately. These checks work because $u/v$ is a fourth power in the cyclic prime field precisely when $u^{(p-1)/4}=v^{(p-1)/4}$ for nonzero $u,v$.

Both C programs check every prime and every $y$ in the stated range. They return an error if a coset has not occurred by $d=\min(128,(p-1)/2)$. They use only integer arithmetic. Each unreduced product of two field elements is below $31^8$ and fits in 64 bits. The two outputs agreed byte for byte on the verification machine.

A [third script](verify_quartic.py) uses Python’s exact integers, `math.comb` and direct modular powers. By default it rechecks the complete list of primes by trial division and recalculates 172 selected rows, including all maxima. Use `--full` to request a separate full Python pass.

## Reproduction

Run the following with a C99 compiler, Python 3.10 or later, and a POSIX shell. The original two complete runs used Clang 22.1.4. Different line-ending conventions can change a CSV file’s raw hash.

```sh
cc -std=c99 -O3 quartic_check.c -o quartic_check
cc -std=c99 -O3 quartic_euler.c -o quartic_euler
./quartic_check > first.csv
./quartic_euler > second.csv
cmp first.csv second.csv
python3 verify_quartic.py --csv first.csv
python3 -c 'from pathlib import Path as P; assert P("first.csv").read_text() == P("quartic.csv").read_text()'
```

The local SHA-256 of the original CSV with CRLF line endings was `9159343e75daee6e296b83e57721f43d7a081497e8ae62612b8819cf67a5b14c`. These are computational checks outside the Lean kernel.
