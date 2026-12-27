# Directed four-cycles in Eulerian orientations of $K_{10,n}$

A computer-assisted proof by @thesky1231 with OpenAI Codex assistance. The finite verification uses C and Python. The formal Lean reduction treats the finite support test below as an explicit hypothesis. The calculation has not been verified by the Lean kernel or peer reviewed.

**Result.** For every positive integer $n$, every Eulerian orientation of $K_{10,n}$ has a decomposition into directed four-cycles. The assertion for $K_{n,10}$ follows by exchanging parts. This is a computer-assisted argument. The finite search and its independent arithmetic replay are described below. Cases with neither part of size ten are not claimed here.

## Background and scope

The general question is due to Brualdi and Shen (2002). See [the statement and earlier ranges in Li and Wang, §1.1](https://arxiv.org/abs/2612.27174) and [Left to Solve](https://lefttosolve.com/p/brualdi-shen-directed-four-cycle-decomposition). Li and Wang cover a part of size at most six and sufficiently unequal sizes. On the Left to Solve board, @yuka30240 described an enumeration for eight rows in note 3250653 and other constructions in notes 3251957, 3251958 and 3253098. We use the matching formulation from the proof of Li and Wang’s Theorem 1.3. The new reduction uses extremal **real** dependencies of distinct column types and replacements which work for every matching of the replacement column. No eight-row computation is used.

## Matching and replacement

Write $+1$ at $(x,i)$ when the arc runs from row $x$ to column $i$, and $-1$ otherwise. A balanced column has five entries of each sign, and a balanced table has all row sums zero as well. The $252$ column types are the weight-five masks on ten bits. Bits are numbered from zero. The sign vector of a mask is $v(x)$.

In a column, choose any bijection from its positive rows to its negative rows, recording each match as a transition $u\to w$. The resulting transitions cover each cell once. If their total signed count on each unordered pair of rows is zero, pair every transition with a reverse transition. The two come from distinct columns because they require opposite signs at the same two rows. They give a directed four-cycle, and no arc is used twice.

Call a multiset of columns **removable** if we can delete it or replace it by one balanced column so that

* each row sum is preserved, and
* for every matching of the replacement, the original columns admit matchings with the same net transition counts. For a deletion the required counts are zero.

We use only two to seven original columns. If the shorter table can be decomposed, replace the matching on its new column by the certified matchings on the original columns. Net counts remain zero. A complementary pair is removable by using inverse bijections. A balanced four-column table is also removable. Indeed, every row has its two positives at one of the six edges of $K_4$, and the resulting multigraph is regular. Opposite edges have equal multiplicities, so the rows can be paired as opposites. The empty table needs no cycles.

## The finite search

Take a nonempty balanced table, first excluding complementary pairs. Its multiset of columns gives a positive dependence on the distinct types in its support $S$. A minimal nonempty support $L$ of a positive real dependence is a circuit. Its relation is unique up to scale and every proper subset is independent. Otherwise perturb the positive coefficients in a second dependence direction until a coefficient first vanishes, keeping a nonzero relation with nonnegative coefficients. All vectors lie in the nine-dimensional hyperplane of coordinate sum zero, so $|L|\le10$.

We use three kinds of circuit certificates.

1. **Removal within $L$.** A balanced four-set, or five or seven distinct columns admitting a replacement matching for every bijection, is enough.
2. **Separation.** A vector $a\in\{-1,0,1\}^{10}$ satisfies
   $$
     \sum_{x\in L} a\cdot v(x)>0.
   $$
   For each of the 252 types $y$ with $a\cdot v(y)<0$, adjoining one copy of $y$ to $L$ produces a removable submultiset. This includes the case $y\in L$. Consequently one of those removals occurs in any balanced table containing $L$. Otherwise all occurrences beyond the designated copy of $L$ would have nonnegative dot product, contradicting balance.
3. **Stars.** The exceptional six-column support has a centre $h$ with coefficient three. The five other masks are
   $$
     (\overline h\setminus\{u\})\cup\{\pi(u)\},\qquad u\in\overline h,
   $$
   for a bijection $\pi:\overline h\to h$, each with coefficient one. One extra copy of $h$ gives a removable seven-column multiset.

For the last case, any two stars in a table with no already certified two-, four- or five-column removal have the same centre. Fixing one star by row permutations, the replay checks all $252\cdot120=30240$ choices of the other one. The 120 choices that survive have the same centre. Every column occurring in a balanced table lies in some positive circuit inside its support. In fact, subtract the largest possible positive multiple of a circuit from the original nonnegative dependence and repeat. At each step the support gets strictly smaller. Thus if only stars occur, the whole support consists of their common centre and masks meeting it in just one bit. With $b$ copies of the centre among $n$ columns, dotting the total with $v(h)$ gives $10b-6(n-b)=0$. Since the table contains the six distinct masks of a star, $b\ge2$, and its seven-column replacement applies.

This proves that every nonempty balanced table has a shortening. Induction on its number of columns proves the result. The proof includes widths two and four, width zero as the auxiliary base case, and all other even widths. Odd widths are impossible by the row sums.

## A finite support test convenient for formalization

Equivalently, for every nonempty set $S$ of distinct column types, either it contains a removable subset, or there is an integer vector $a$ with entries in $[0,100000]$ for which
$$
 \sum_{x\in S}a\cdot v(x)>0,\qquad
 y\in S,\ a\cdot v(y)<0\ \Longrightarrow\
 S+\{y\}\text{ contains a removable submultiset}.
$$
Here the plus sign means **one extra copy** even for a type already present.

To verify this claim using the preceding circuit certificates, suppose $S$ contains no removable subset. If it supports a dependence positive on all its elements, apply the circuit argument. A separator for $L$ is nonnegative on $S\setminus L$, since a negative type there would give a direct removal in $S$. In the all-star case use $a=-v(h)$. Each other type contributes six, the centre contributes minus ten, and the extra centre is removable. Adding a common integer to all entries of the separator does not change any dot product.

If no such positive dependence exists, zero is outside the relative interior of the convex hull of the vectors. Separation gives a linear functional nonnegative on them all and positive on at least one. For completeness the coefficient bound is elementary. Use $d\le9$ coordinates on which projection is injective on their span, where $d$ is the dimension of that span. In these coordinates impose nonnegativity against each vector and normalize the sum of the dot products to one. This gives a nonempty compact polytope: boundedness follows by applying the inverse of the matrix of any $d$ independent vectors, since every dot product is between zero and one. At a vertex, $d-1$ independent dot products vanish. The vector of signed maximal minors of these $d-1$ rows, with its sign chosen correctly, is a nonzero separator. Its integer entries have absolute value at most $(d-1)!\le40320$. The empty minor at $d=1$ is one. Extend by zeros and add a common constant, giving entries in $[0,80640]$. This establishes the finite test independently of any width cutoff.

## Verifying the replacements

For five columns whose row sums are all $+1$ or $-1$, encode each of the five negative rows by the pair of its positive positions and each of the five positive rows by the pair of its negative positions. We obtain two multisets of five edges on five vertices. The five columns are balanced exactly when these two multigraphs have the same degree sequence. Listing the two multisets with their labelled degrees gives 12,904 profiles. Permuting the columns and reversing all signs gives 107 representatives.

For each representative, enumerate every bijection between the five positive and five negative rows of the replacement. An exact cover has one item for every original cell and one for every required transition. Its options are internal alternating rectangles and realizations of one required transition using two cells in a common column. A separate routine replays a successful cover by deleting cells and adding signed transitions. All bijections must succeed before a profile is accepted. Of the 107 representatives, 86 pass, accounting for 10,332 labelled profiles. Of the 49 representatives without a proper balanced subblock, 41 pass. A failed search only excludes that profile from this shortcut. No proof depends on the failure being correct. Exactly the same positive-witness check is applied to the named seven-column cases.

## Verifying the circuit search

The 252 mask types form 126 complementary pairs. Use the member without bit nine as representative of each pair. For a linearly dependent set with all proper subsets independent, the unique dependence fixes the signs that make it positive, up to reversing every sign. Hence there is no need to enumerate signs separately.

Starting from one column, generate independent sets by adjoining unused complementary pairs, keeping one or more representatives up to row permutations. Before an insertion, a pair of column types are called near if their Hamming distance is two or eight. In the first pass the new column must have maximum near-degree in the enlarged set, ties allowed. Every independent set or circuit has such a possible last element. Its deletion leaves an independent set. Near-degree is unchanged by row permutations and replacing individual columns by their complements. Induction therefore gives coverage. The second pass uses minimum near-degree instead.

For duplicate removal, both passes permute the ten rows and sort the resulting column indices. The actual sorted indices are packed in seven-bit fields in a 64-bit word for sets of size at most nine. Each word represents an actual row permutation of the retained set up to complements. The hash table compares full words. Even incomplete symmetry reduction would only add work. No mathematical conclusion relies on the refinement heuristic being a complete isomorphism test.

Project away the last row, determined by the others. The first pass uses exact fraction-free elimination, checking divisibility and size at every step. In the second pass, elimination is performed over the field of 257 elements, using a different pivot order. A $t$-row sign minor is divisible by $2^{t-1}$ by row subtraction. Its normalized absolute value is at most $t^{t/2}/2^{t-1}<77$ for $1\le t\le9$, by Hadamard's inequality. Thus zero tests are exact, and the normalized Cramer numerators and denominator are recovered with sign from their centred residues. Both passes check the resulting dependence directly in all ten original integer coordinates. A dependent extension with a zero coefficient is not a circuit and can be discarded.

The passes find the same numbers of independent representatives, respectively 1, 2, 7, 34, 239, 2,337, 26,871, 297,225 and 2,389,450 at sizes one through nine. Different last-element rules revisit some circuits differently. At support size ten the passes check 6,289,702 and 8,041,240 circuit occurrences. Across **all** support sizes, after using the five-column shortcut the residual counts are as follows.

| Pass | Balanced four | Seven-column lift | Separator | Star | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| Maximum near-degree | 2 | 78 | 56 | 1 | 137 |
| Minimum near-degree | 2 | 112 | 130 | 1 | 245 |

Three separators in the first pass and two in the second use a seven-column lift with one repeated column. The two arithmetic traversals share the basic mask representation and witness checker. The passes share the local witness checker and were developed together.

## Reproduction

Use Python 3.10 or newer with assertions enabled, and a C11 compiler supporting the GCC or Clang population-count builtins. No third-party Python package is needed. Run the following commands in this directory.

```sh
python3 witness.py five
cc -std=c11 -O3 census.c -o census
./census > first.log
cc -std=c11 -O3 -DAUDIT census.c -o audit
./audit > second.log
python3 residuals.py
python3 orbits.py
python3 decompose.py
```

The first step generates the table in `five.h`. `residuals.py` checks all exceptional cases and writes both certificate lists. In either arithmetic pass the search uses approximately 150 MiB of memory. The supplied logs capture the actual replay.


The [orbit comparison](orbits.py) checks agreement of the two lists after quotienting by row permutations and overall sign reversal. The [output](orbits.log) gives 92 exceptional types. The [construction program](decompose.py) uses the verified local moves to produce rectangles and replay their cell coverage. Its [regression log](decompose.log) covers 141 balanced inputs, including every circuit with the multiplicities in the first exceptional list. These examples check the implementation. The all-width argument rests on the exhaustive support test and induction.

For a concrete input, run `python3 decompose.py 31 992`. Each integer encodes one column by its ten bits, with row 0 in the low bit. Each output tuple `[i,j,x,y]` denotes the four-cycle from row x through column i to row y and back through column j. Both rows and columns are zero-indexed. Use Python without optimization so all certificate checks run.
