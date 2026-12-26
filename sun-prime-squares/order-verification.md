# Verifying the order and density arguments

[The order and density note](order-density.md) proves the mathematical results by using external theorems. The following Lean code verifies the specified implications. No local file declares the inputs as axioms.

| File | Result |
|---|---|
| [OrderBridge.lean](OrderBridge.lean) | A hit in a reflected multiplicative coset gives a valid four-digit index. Orthogonality over all multiplicative characters converts a uniform bound into a coset hit. |
| [ShiftMoment.lean](ShiftMoment.lean) | The central binomial recurrence, the cost of discarding shifted endpoints and the Cauchy–Schwarz step give a uniform character estimate from a complete second moment. |
| [WeilBridge.lean](WeilBridge.lean) | The pairwise correlation inequality implies the second moment with the exact constants in the paper. |
| [OrderThreshold.lean](OrderThreshold.lean) | The cutoff $31^4$, the ceiling of $6p^{1/4}/5$ and the explicit large-order and index-at-most-four criteria are checked. |
| [Density.lean](Density.lean) | The large-order criterion transfers a relative-density-zero small-order estimate to a relative-density-one conclusion for complete coverage. A separate theorem combines the analytic criterion with the finite fourth-power check. |

## Inputs retained in the formal statements

* `PairInput` is equation (2) in the note, for each prime above the threshold at the specified window length. The paper derives this from the Weil bound for multiplicative character sums.
* `SparseOrderInput` states that primes with $\operatorname{ord}_p(16)<2p^{7/8}$ have relative density zero. Section 5 of the note gives the external results supplying this input.
* `SmallFourthInput` is the finite fourth-power statement in [the computation note](quartic-check.md). It is needed only for the small-prime part of `quartic_family`. The proof of `density_one` does not use this input.

The local project uses Lean 4.33.1 and the Mathlib revision in [the base README](README.md). Run both commands from the repository root.

```sh
lake build SunPrimeSquares
lake env lean sun-prime-squares/AuditOrder.lean
```

[AuditOrder.lean](AuditOrder.lean) prints the inputs and endpoint statements. [The recorded audit](order_audit.txt) checks eleven declarations, all with only `propext`, `Classical.choice` and `Quot.sound`. This audit concerns the local implications. The external analytic results and finite computations are separate.
