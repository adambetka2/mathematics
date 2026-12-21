# ProofAtlas #275 — Conforti–Cornuéjols Conjecture (Reconstructed Partial Attack)

- **ProofAtlas ID:** `#275` ([problem permalink](https://www.proofatlas.ai/open-problems/#problem-conforti-cornuejols-conjecture))
- **Conjecture:** Every clutter with the packing property has the max-flow min-cut (MFMC) property.
- **Origin & Status:** Reconstructed verbatim from Neon's deleted `.scratch/borsuk_cc_exp/` directory (`b73579f6`, subagent `ad1b1dc2`). **Partial** (proved sharp $n \ge 15$ rank-3 linear theorem + exhaustive 168 half-integral skeleton audit).

## Key Proved Theorem & Search Findings
1. **Proved $n \ge 15$ Sharp Lower Bound (2026 Rank-3 Linear Reduction):**
   Any linear, loose-triangle-free, even-degree 3-uniform hypergraph with $\Delta \ge 4$ has **$n \ge 15$ vertices**: a degree-4 vertex $v_0$ has 8 distinct neighbors $N$, each forcing a distinct edge inside $M = V \setminus (\{v_0\} \cup N)$ forming a triangle-free graph with $\ge 8$ edges; by Mantel's theorem $\lfloor |M|^2/4 \rfloor \ge 8 \implies |M| \ge 6 \implies n \ge 1 + 8 + 6 = 15$ (independently confirmed by Z3 for $n = 9..13$).
2. **Explicit $n=15,16,17$ Skeletons & Odd-Hole-Blocking Synthesis:** Constructed packing-at-$w=1$ skeletons with $\tau^*_w = \tau_w = 6 > 5 = \nu_w$, eliminating up to 21 consecutive MNI minors before hitting a forced wall.
3. **Exhaustive $S_4 \times S_2$ Audit of ALL 168 6-Edge Half-Integral Skeletons ($n=8..14$):** 37 ideal non-MFMC, 0 packing; denominator-3 search (6,000 trials) found 8 ideal non-MFMC, 0 packing.

## Reconstructed Code (`experiments/`)
8 Python scripts (`cc_verify.py`, `cc_rank3_hunt.py`, `cc_deep_hunt.py`, `cc_inspect_n16_17.py`, `cc_synth_loop.py`, `cc_tau3_duality.py`, `cc_n11_blocking.py`, `cc_final_hunt.py`).
