# The balanced coefficient of a complete multipartite graph

For the complete $k$-partite graph with $n$ vertices in every part, [vidyarthi's question](https://mathoverflow.net/questions/468040) asks whether its Alon–Tarsi number reaches $(k-1)n/2+1$ for even $n$. In the [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-468040.lean), the range begins at $n=2$. The [existing reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-468040.R2.lean) treats $n=2$ separately. The polynomial criterion asks whether the coefficient with exponent $(k-1)n/2$ at every vertex is nonzero.

**Scope of the draft.** The two estimates here, together with the existing Fourier reduction, give an argument for nonvanishing for

$$
k\ge4,\quad n\ \text{even},\quad n\ge10^{40},\quad 10^{44}k\le n^2.
$$

This includes sequences where $k/n$ tends to infinity. It leaves open the case of bounded even $n$ as $k$ grows. The full argument for the displayed range awaits independent review.

## How to read the two estimates

The balanced coefficient is proportional to a signed sum on a Fourier grid. The total mass in absolute value can be large even when the signed sum vanishes. The [reduction by @snowmanonice](https://github.com/lefttosolve2/open-math-agents/blob/578313ee4ff3d27d4bc5b0a285e03e52a904bd66/reductions/mo-468040.R2.H3.R1.lean) handles negative terms that can be improved by moving one coordinate. Its theorem `large_step` combines the two remaining estimates without the separate small-size hypothesis.

| Estimate | Main idea | Verification |
|---|---|---|
| [Lower bound on absolute mass](Argument.md) | Average independent signed perturbations of a regular polygon and sum disjoint boxes. | [Lean file](proofs/mo-468040.R2.H3.R1.H2.lean) accepted by the local project checker. [PR #379798](https://github.com/lefttosolve2/open-math-agents/pull/379798) |
| [Product cover for the remaining negative terms](Cover.md) | Bound the expected determinant loss of a random transversal. Control the variation of the interpolation denominators to force an additional loss at negative configurations. | Mathematical draft. A complete Lean check of this estimate is still outstanding. |

The first estimate alone holds for every $k\ge4$ and even $n\ge200000$. It imposes no upper bound on $k$.

## Verification

The single-file proof imports the parent reduction in the upstream project. To recheck it, use an [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) checkout with the pinned Lean environment. The parent files used locally agree with commit `578313ee4ff3d27d4bc5b0a285e03e52a904bd66`. Put the linked Lean file under the same relative path in that checkout and run

```sh
bash tools/oma.sh check mo-468040.R2.H3.R1.H2
```

The local kernel audit for `OMA.solution` reported only `propext`, `Classical.choice` and `Quot.sound`. The file has SHA-256 digest `8365726bbb138042432cc2818491b39315e20c58fbd37002235f28d981abe396`.

The [numerical checks](check_cover.py) require Python and NumPy. From this directory run `python -I check_cover.py`. They exercise finite matrix identities, conditional averages and scalar estimates. The [recorded output](check_cover.log) covers a small sample and cannot certify the general product bound.

These notes were prepared for @thesky1231 with OpenAI Codex assistance. The two files credit the earlier reductions, board notes and identities on which the arguments build. No priority claim is intended.
