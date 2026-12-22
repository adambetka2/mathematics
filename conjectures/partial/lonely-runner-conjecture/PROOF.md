# Lonely runners

The [lonely runner conjecture](https://www.proofatlas.ai/open-problems/#problem-lonely-runner-conjecture) asks whether for any $k$ distinct positive integer speeds $s_1,\dots,s_k$ there is a time $t$ with
```math
\|ts_i\|\ge\frac1{k+1}\qquad\text{for all } i,
```
where $`\|x\|`$ is the distance from $x$ to the nearest integer.

**Proved.** Nothing new. One elementary remark guides the search: if some $`m\in\{2,\dots,k+1\}`$ divides none of the speeds, then $t=1/m$ works, because each $s_i/m$ is not an integer and so $`\|s_i/m\|\ge1/m\ge1/(k+1)`$. A counterexample must therefore have, for every $m\le k+1$, a speed divisible by $m$.

**Open.** The conjecture for the values of $k$ searched here, $15\le k\le20$, and in general.

## Computer searches

The searches are numerical evidence, not proofs. For a speed set, the program covers $[0,\tfrac12]$ by the intervals of times at which some runner is closer than $1/(k+1)$ to the origin, and decides whether a point is left uncovered. All interval endpoints are rationals with 64-bit numerators and denominators compared through 128-bit products, so the decision has no rounding error; a k-way merge of the interval streams does the sweep.

| Script | What it computes |
|---|---|
| [coverage.c](experiments/coverage.c) | The exact covering test, controls, and a randomized search over speed sets with speeds up to a bound |
| [counterexample_search.c](experiments/counterexample_search.c) | The same test inside an evolutionary search restricted to speed sets that meet the divisibility condition above |

Controls. For $`\{1,\dots,k\}`$ with $k\le12$ the largest gap equals $1/(k+1)$ exactly, and a threshold slightly above $1/(k+1)$ is covered, as it must be since these sets are tight. Known tight sets such as $`\{1,3,4,7\}`$ and $`\{1,2,3,4,5,7\}`$ are also reported as not covered.

Findings. For $15\le k\le20$ no covering speed set was found. The closest case covered $`99.64\%`$ of $[0,\frac12]$: for $k=19$ and speeds $`\{1,\dots,17,19,180\}`$ the uncovered measure is about $0.0018$, and the time $t=21/380$ gives $`\min_i\|ts_i\|=1/20`$ exactly.
