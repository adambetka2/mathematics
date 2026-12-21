# ProofAtlas #480 — Stanley's Conjecture on Matroid $h$-Vectors as Pure $O$-Sequences (Reconstructed Partial Attack)

- **ProofAtlas ID:** `#480` ([problem permalink](https://www.proofatlas.ai/open-problems/#problem-stanley-s-conjecture-on-matroid-h-vectors))
- **Origin & Status:** Reconstructed verbatim from Neon's deleted `.scratch/alg_comb_exp/` (`b73579f6`, subagent `499764fe`) + coordinator Steiner-system paving check (step 2323). **Partial** (rank 6–8 open frontier campaign + reverse circuit-hyperplane tightening theorem).

## Key Discoveries
1. **Reverse Circuit-Hyperplane Tightening Criterion:** Removing basis $B$ from $\mathcal{B}(M)$ preserves matroid axioms iff every $(B \setminus \{x\}) \cup \{y\} \in \mathcal{B}(M)$, reducing $h_r \mapsto h_r - 1$ while fixing $h_0, \dots, h_{r-1}$ identically.
2. **188,209 Rank 6–8 Matroids Evaluated (100% Proved Pure):**
   - Linear/graphic evolutionary hunt maximizing $(h_{r-1}/h_r, h_{r-2}/h_r)$ + non-representable Vámos $V_8$, Non-Pappus, $R_{10}$ 2-sums, duals, truncations, and circuit-hyperplane tightenings up to rank 8.
   - Every single extremal $h$-vector (all 4,096 extremal linear/graphic + all 72 hard Vámos/$R_{10}$ vectors) was **100% certified pure** with explicit downward-closed monomial witnesses via Z3, HiGHS MILP, and incremental C SA.

## Reconstructed Code (`experiments/`)
`matroid_search.c`, `matroid_witness_and_nonrep.c`, `matroid_phase4.c`, `check5_sa.c`, `pure_o_check.py`, `verify_matroids_z3.py`, `steiner_paving_check.sh`.
