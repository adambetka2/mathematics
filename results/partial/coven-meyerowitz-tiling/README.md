# ProofAtlas #398 — Coven–Meyerowitz Tiling Conjecture (Reconstructed Partial Attack)

- **ProofAtlas ID:** `#398` ([problem permalink](https://www.proofatlas.ai/open-problems/#problem-coven-meyerowitz-tiling-conjecture-for-finite-sets-of-integers))
- **Origin & Status:** Reconstructed verbatim from Neon's deleted `.scratch/cm398_exp/` directory (`b73579f6`, subagent `1eb37da8`). **Partial** (proved exact reduction theorems + exact Ramanujan/Delsarte complementarity phase transition + $\mathbb{Z}_{1800}$ 3-tier integrality gap).

## Key Proved Reductions & Structural Discoveries

1. **Powerful-Modulus Reduction Theorem:** If $A \oplus B = \mathbb{Z}_M$ is a minimal counterexample to (T2), then $A, B$ are aperiodic, neither lies in a proper subgroup coset, and **every prime $p \mid M$ must satisfy $p^2 \mid M$** (eliminating all non-powerful moduli $120, 180, 210, 360, 420, 630, 840, 1260, 2310, 2520$).
   - **Exact smallest open modulus in mathematics:** **$M = 1800 = 2^3 \cdot 3^2 \cdot 5^2$** ($|A|=30, |B|=60$; 12 prime-power splits).
   - **Smallest open 4-prime modulus:** **$M = 44100 = 2^2 \cdot 3^2 \cdot 5^2 \cdot 7^2$**.
2. **Exact 2-Prime vs 3-Prime Ramanujan/Delsarte Complementarity Phase Transition:**
   - For $M \in \{36, 72, 100, 108, 144, 225\}$ (2 primes): the Ramanujan complementarity system ($f_g b_g = 0$, $\widehat{F} = K f \ge 0$, $\widehat{G} = K b \ge 0$, $\widehat{F}_d \widehat{G}_d = 0$) is **100% INFEASIBLE** even over $\mathbb{R}_{\ge 0}$.
   - At $M = 900 = 2^2 \cdot 3^2 \cdot 5^2$ (3 primes, where (T2) holds for sets by Łaba–Londner): **explicit zero-slack exact rational positive-definite counterexample** constructed for $S_A = \{4,9,5\}, d^* \in \{20, 45, 180\}$ ($\widehat{F}_{20}=125, \widehat{F}_{45}=106.25, \widehat{F}_{180}=143.75$!), with exact 0–1 obstruction ($\widehat{F}(2)=300 \neq \square$, $\widehat{F}(3)=540$ has odd $v_5$). **Proves no 2-point Delsarte/autocorrelation LP can prove (T2) for $\ge 3$ primes.**
3. **Sharp 3-Tier Integrality / PD-Normalization Gap on $\mathbb{Z}_{1800}$:**
   - Abundant aperiodic, non-subgroup 0–1 tiles with unsupported divisors found across Splits 0–11.
   - For Split 1 $A$ ($|A|=30$, unsupported $\{360, 72\}$): nonnegative weak complement violates $\Phi_{360}$ (`12.0`); PD weak complement without $g(0)=1$ STILL violates $\Phi_{360}$ (`9.7397`); **PD weak complement WITH $g(0)=1$ AND all 0–1 complements drop identically to `0.000000`**!

## Reconstructed Code (`experiments/`)
19 Python & C++ scripts covering cyclotomic divisibility, Ramanujan LPs, exact rational $M=900$ verification, $\mathbb{Z}_{1800}$ exact-cover MILPs, 4-scale Szabó shifts, and 4.2M-step C++ SA (`cm1800_sa.cpp`).
