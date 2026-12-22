# Coven–Meyerowitz tiling conditions

The [Coven–Meyerowitz conjecture](https://www.proofatlas.ai/open-problems/#problem-coven-meyerowitz-tiling-conjecture-for-finite-sets-of-integers) asks whether every finite set of integers that tiles $\mathbb Z$ by translations satisfies condition (T2).

For a finite set $A\subset\mathbb Z_{\ge0}$ let $A(x)=\sum_{a\in A}x^a$, and let $S_A$ be the set of prime powers $s$ with $\Phi_s\mid A(x)$. The conditions are

- (T1) $A(1)=\prod_{s\in S_A}\Phi_s(1)$;
- (T2) if $s_1,\dots,s_k\in S_A$ are powers of distinct primes, then $\Phi_{s_1\cdots s_k}\mid A(x)$.

Coven and Meyerowitz proved that (T1) and (T2) imply tiling, that every tile satisfies (T1), and that a tile satisfies (T2) when $|A|$ has at most two prime factors. Łaba and Londner proved (T2) for tilings $A\oplus B=\mathbb Z_M$ with $M=p^2q^2r^2$. A tiling of $\mathbb Z$ reduces to a tiling of a cyclic group $\mathbb Z_M$.

**Proved.** Nothing new is proved here.

**Open.** (T2) for tilings of $\mathbb Z_M$ when $M$ has at least three prime factors and is not covered by the results above.

Earlier notes for this folder assert, without a written proof, that a minimal counterexample $A\oplus B=\mathbb Z_M$ has both factors aperiodic, neither in a coset of a proper subgroup, and $p^2\mid M$ for every prime $p\mid M$. If that holds, the smallest open modulus is $M=1800=2^3\cdot3^2\cdot5^2$. There (T1) forces $S_A$ to contain one power of each of $2,3,5$, so $|A|=30$ and $|B|=60$, and there are $3\cdot2\cdot2=12$ ways to split the prime powers. The searches below concentrate on this modulus.

## Computer experiments

All computations are in floating point with SciPy and HiGHS. They are evidence, not certificates.

### Difference-count relaxation

For a tiling $A\oplus B=\mathbb Z_M$ let $f(g)$ and $b(g)$ count the ordered pairs of elements of $A$, respectively $B$, whose difference has $\gcd$ with $M$ equal to $g$. Their transforms under the Ramanujan kernel $K(d,g)=\mu(q)/\varphi(q)$, $q=d/\gcd(d,g)$, are nonnegative, vanish exactly at the $d$ with $\Phi_d\mid A$ (respectively $\Phi_d\mid B$), and tiling makes $f,b$ disjointly supported away from $g=M$ and the transforms complementary at every $d>1$. A failure of (T2) at a target $`d^*`$ adds the constraint $`\hat F(d^*)>0`$. If the resulting system is infeasible, the relaxation proves (T2) for that split and target.

- For $`M\in\{36,72,100,108,144,225\}`$, which have two primes, the system was infeasible in every case tested.
- For $M=900$ and $`S_A=\{4,5,9\}`$ the system was feasible at $`d^*\in\{20,45,180\}`$, with reported values $\hat F(20)=125$, $\hat F(45)=106.25$, $\hat F(180)=143.75$. Since (T2) holds at $M=900$, this relaxation alone cannot decide (T2) once three primes are present.

### Extra cyclotomic divisors on $\mathbb Z_{1800}$

Exact-cover integer programs, Szabó-type constructions and simulated annealing produced many tiles $A$ with $|A|=30$, aperiodic and not in a coset of a proper subgroup, for which $\Phi_{d}\mid A$ for some $d$ that is a (T2) target of the other factor. A complement $B'$ of such an $A$ with $\Phi_d\nmid B'$ would violate (T2). None was found in any of the 12 splits.

For one split, $`S_A=\{2,3,25\}`$ with $\Phi_{360},\Phi_{72}\mid A$, one coordinate of the $\Phi_{360}$ residue of a complement was optimized over relaxed complements $g$ with $\mathbf 1_A*g=1$. It reaches $12.0$ for nonnegative fractional $g$ and $9.7397$ for positive definite $g$, but $0$ when $g(0)=1$ is also imposed, and the integer program over 0–1 complements returned $0$ as both minimum and maximum. So the weaker relaxations allow residues that genuine complements do not have.

### Scripts

| Script | What it computes |
|---|---|
| [cyclotomic.py](experiments/cyclotomic.py) | Cyclotomic divisibility tests and the 12 splits of $M=1800$ |
| [cyclotomic_1800.py](experiments/cyclotomic_1800.py) | Divisibility checks on standard tilings, calibrated at $M=900$ |
| [ramanujan_lp.py](experiments/ramanujan_lp.py) | The difference-count relaxation at $M=36,72,900$ |
| [ramanujan_lp_strict.py](experiments/ramanujan_lp_strict.py) | Strict version with disjoint $S_A,S_B$ at $M=36,72$; imports `ramanujan_lp.py` |
| [strict_36_72.py](experiments/strict_36_72.py) | Strict relaxation at $M=36,72$ |
| [two_prime.py](experiments/two_prime.py) | Relaxation at $M=100,108,144,225$ and top-level targets at $M=1800$ |
| [ramanujan_900.py](experiments/ramanujan_900.py) | Feasible solution of the relaxation at $M=900$ |
| [exact_900.py](experiments/exact_900.py) | Integer program and linear programs for the $M=900$ solutions |
| [integer_ramanujan.py](experiments/integer_ramanujan.py) | Relaxation with integer difference counts at $M=900$ |
| [strict_900_1800.py](experiments/strict_900_1800.py) | Strict relaxation at $M=900$ and $1800$ |
| [exact_cover.py](experiments/exact_cover.py) | Exact-cover search for tiles and complements with prescribed divisors |
| [exact_cover_1800.py](experiments/exact_cover_1800.py) | Extra divisors on $\mathbb Z_{900}$ and all 12 splits of $\mathbb Z_{1800}$ |
| [search_1800.py](experiments/search_1800.py) | Guided search for (T2) violations on $\mathbb Z_{1800}$ |
| [split_diagnosis.py](experiments/split_diagnosis.py) | The relaxed complements of one split and the two-prime infeasibility at $M=36$ |
| [szabo_unsupported.py](experiments/szabo_unsupported.py) | Szabó tilings of $\mathbb Z_{900}$ and $\mathbb Z_{180}$ and their extra divisors |
| [szabo_1800.py](experiments/szabo_1800.py) | A Szabó tiling of $\mathbb Z_{1800}$ and complements with extra divisors |
| [vuza_tilings.py](experiments/vuza_tilings.py) | Vuza aperiodic tilings and their extra divisors |
| [functional_tilings.py](experiments/functional_tilings.py) | A fractional complement of a 0–1 set in $\mathbb Z_{30}$ |
| [annealing.cpp](experiments/annealing.cpp) | Simulated annealing for (T2) violations on $\mathbb Z_{1800}$ |

Some scripts still refer to a scratch directory that no longer exists, for imports or for saving candidates.
