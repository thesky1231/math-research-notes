# Bounded representations by three signed squares

Is 6563 the largest positive integer that cannot be written as $a^2+b^2-c^2=n$ with each of $a^2,b^2,c^2\le n$? See [A390380](https://oeis.org/A390380), its complement [A393168](https://oeis.org/A393168) and [Erdős problem 1148](https://www.erdosproblems.com/1148).

* The [three-prime criterion](ThreePrimes.md) proves representability if some interval $(X/3,X]$, with $9\le X\le n^{1/6}$, contains at least $3\sqrt X+6$ primes at which $n$ is a nonzero square. The estimate comes from additive Fourier analysis on a finite field. The modular obstruction it uses was previously developed in the Left to Solve discussion, with individual credits in the proof.
* An [effective estimate](Effective.md) gives representation for **all $n\ge10^{30}$** by using this criterion and the external critical-line theorem for Dedekind zeta functions of real quadratic fields. This is a written proof. The final cutoff and the analytic inputs are outside the local Lean verification.

The proposed sharp threshold is still open in this work. The earlier theorem for all sufficiently large $n$ is due to [Chojecki](https://arxiv.org/abs/2603.18087). Our goal is a numerical bound and direct arithmetic tests for the remaining cases. OpenAI Codex assisted with the research, formalization and verification for @thesky1231. Independent mathematical review is welcome.
