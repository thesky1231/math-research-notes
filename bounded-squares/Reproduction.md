# Reproduction guide

These checks accompany a draft mathematical argument. Files are relative to [this directory](README.md). Use Python 3.10 or later, a C99 compiler, and a 64-bit little-endian host. The analytic certificates and finite arithmetic checks use integer or rational comparisons. Timings and progress percentages are for display only. Keep Python assertions enabled. No third-party Python packages are needed for the computations.

## 1. Analytic estimates

Run these commands from the bounded-squares directory. The examples use a POSIX shell. On Windows, use the compiler available to you and add the appropriate executable suffix. Our runs used Clang 22.1.4.

```sh
python -I check_constants.py
python -I check_small_p.py
python -I prime_audit.py
cc -std=c99 -O3 prime_windows.c -o prime_windows
./prime_windows
cc -std=c99 -O3 crosscheck.c -o crosscheck
./crosscheck
```

* [check_constants.py](check_constants.py) verifies numerical inequalities, endpoints, and coverage parameters. Its [output](audit/constants.txt) reports 133 intervals and 33,303 prime/interval pairs.
* [check_small_p.py](check_small_p.py) verifies the four autocorrelation certificates. Every upper bound in the last column of the [output](audit/small_p.txt) must be negative. [prime_audit.py](prime_audit.py) reads just the four vectors and uses an alternative calculation. Its [output](audit/prime_audit.txt) also has strictly negative final bounds.
* [prime_windows.c](prime_windows.c) checks the 33,303 weighted prime-power comparisons. [crosscheck.c](crosscheck.c) separately handles 45,626 comparisons on 182 different subintervals. The recorded [first](audit/prime_windows.txt) and [second](audit/crosscheck.txt) runs have positive gaps throughout. The [alternative checks](IndependentChecks.md) explain the second implementation.

## 2. Check the low range, tables and stored witnesses

From this point work inside the finite directory.

```sh
cd finite
cc -std=c99 -O3 low.c -o low
./low
python -I lower_audit.py records
python -I verify_logs.py records/first4.jsonl records/start64.jsonl records/middle256.jsonl
cc -std=c99 -O3 wheel.c -o wheel
cc -std=c99 -O3 check_wheel.c -o check_wheel
cc -std=c99 -O3 wheel_audit.c -o wheel_audit
./wheel 15015 w15015.bin 0
./wheel 17 w17.bin 0
./check_wheel 15015 w15015.bin 13423727
./check_wheel 17 w17.bin 181
./wheel_audit 15015 w15015.bin
./wheel_audit 17 w17.bin
python -I mask_audit.py .
```

The zero argument is important. It selects the unconditional modular test. The [table checks](audit/wheels.txt) exhaust the pairs in both wheels. [mask_audit.py](finite/mask_audit.py) checks the [two mask sets](audit/masks.txt) without an OpenCL runtime. For each mask it checks bit zero by a centered-root test and checks that shifting the mask by one bit gives the low bits of the mask for the next residue. This determines all the bits by induction.

The [witness audit](audit/residuals.txt) checks 155,771 explicit witnesses and the 1,408 batch boundaries. Reading only these records cannot test that no candidates were omitted. Recompute the traversal to check that part.

## 3. Full enumeration

For these commands the host needs an OpenCL 1.2 GPU runtime. Set the device substring to match the device present, for example `--gpu AMD`. Both implementations used the same physical GPU, an NVIDIA GeForce RTX 5080. The integer computations depend on the arithmetic and memory model stated in [the finite proof](FiniteRange.md). The duty parameter introduces pauses to limit sustained GPU use and does not select a subsample.

The simplest replay uses the supplied record files and the second implementation. First generate and check the wheel files as in section 2. Run the following from inside the finite directory, without Python isolated mode so the local driver module can be imported.

```sh
python -B replay_rows.py records/first4.jsonl records/start64.jsonl records/middle256.jsonl --gpu NVIDIA
```

The [recorded replay](audit/replay.txt) reached the upper endpoint. The output must reach 256000000 with 155771 matches and position digest `4b22ae473063fb2d13a0ff37381cee4b51d921e0b7ec7b8d3a0cca2c695440c5`. The program raises an exception at the first discrepancy. It compares all sorted survivor lists with the certificate and directly checks every residual representation.

A fresh first traversal starts with three unused output paths. Existing paths resume completed batches after checking the settings and boundaries.

```sh
python -B scan_rows.py 15015 4000000 rerun4.jsonl --rows 100000 --gpu NVIDIA
python -B scan_rows.py 4000000 64000000 rerun64.jsonl --rows 100000 --gpu NVIDIA
python -B scan_rows.py 64000000 256000000 rerun256.jsonl --rows 250000 --gpu NVIDIA
python -I verify_logs.py rerun4.jsonl rerun64.jsonl rerun256.jsonl
python -B replay_rows.py rerun4.jsonl rerun64.jsonl rerun256.jsonl --gpu NVIDIA
```

## 4. Modular proof in Lean

From the repository root, use the pinned Lean 4.33.1 and Mathlib version, then run

```sh
lake build BoundedSquares
lake env lean bounded-squares/AuditWindows.lean
```

[TwoSidedWindow.lean](TwoSidedWindow.lean) treats the two modular windows in the upper proof, including the open forbidden interval and the integer cutoffs for each histogram. [WindowScore.lean](WindowScore.lean) verifies the comparison of the sum over a qualifying subset with the maximum weighted histogram score. [The audited statements](audit/lean-windows.txt) make the hypotheses explicit.

## 5. Manuscript

The [TeX source](paper/last-exception.tex) includes [one typeset verification record](paper/verification-strip.pdf) generated from the audit results. Compile from inside the paper directory with XeLaTeX twice, or run `tectonic last-exception.tex`. The supplied graphic suffices for compilation. To regenerate the graphic from the logs, use `python record.py ..` there with ReportLab and Matplotlib installed.

## 6. Scope

All checks above supplement the written proofs. They do not verify the external theorem about Dedekind zeta functions, prove the explicit formula, or constitute a full Lean formalization. An earlier [Lean contribution](https://github.com/lefttosolve2/open-math-agents/pull/379180) proves a different three-prime criterion. It is independent of the final two-modulus argument.
