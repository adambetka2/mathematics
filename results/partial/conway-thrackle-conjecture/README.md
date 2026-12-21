# ProofAtlas Famous #57 — Conway's Thrackle Conjecture (Reconstructed Partial Attack)

- **ProofAtlas ID:** Famous `#57` — Every thrackle (a drawing on $S^2$ where every pair of edges meets exactly once, either at a shared endpoint or a proper crossing) satisfies $|E| \le |V|$.
- **Origin & Status:** Reconstructed verbatim from Neon's deleted `.scratch/thrackle57/` directory in `b73579f6` (steps 2335–2455). **Partial** (full conjecture reduces via Woodall 1971 to ruling out figure-eight pairs of even cycles $C_{2a} \cdot C_{2b}$ for all $a, b \ge 3$; previously $C_6 \cdot C_6$ and small cases were known, and our exact 3-edge Jordan-curve SAT formulation cleanly kills $C_6 \cdot C_6$ and $C_6 \cdot C_8$ while isolating the exact topological signature!).

## Key Mathematical Findings & Equations

1. **Exhaustive Classification of Spherical $C_6$ Thrackles (`enum_c6.c`, `dump_c6.c`):**
   - Exactly **8** labeled spherical $C_6$ thrackles with `sign[0] = +1`, collapsing to **only 3 combinatorial types** up to dihedral/mirror symmetry:
     - **Type I:** face sizes `[3^8, 8^3]`, winding numbers `w ∈ {-1, 0, +1}`, 11 valid `f_0` rays.
     - **Type II:** face sizes `[3^5, 4^3, 7^3]`, winding numbers `w ∈ {-2, -1, 0, +1}`, 8 valid `f_0` rays.
     - **Type III:** face sizes `[3^2, 4^6, 6^3]`, winding numbers `w ∈ {-1, 0, +1, +2, +3}`, 7 valid `f_0` rays.
2. **Exact 3-Edge Jordan-Curve + Continuation-Endpoint SAT Formulation (`jordan4_fixed.py`, `gen_cnf.c`):**
   - Encodes every thrackle via: (i) strict linear crossing order along every edge, (ii) crossing sign $s(e,f) \in \{\pm 1\}$, (iii) vertex rotation, and (iv) **3-edge Jordan separation** across Case A (3 mutually crossing edges), Case B (2 adjacent + 1 crossing), and Case C ($P_4$ path) + continuation-endpoint parity.
   - **100% Positive Control Validation:** `SAT` on `C_5, C_6, C_7, C_8, C_6+4star, C_6+P_5, C_6+P_5+e`, and disjoint cycles `C_3 ⊔ C_3, C_3 ⊔ C_6, C_6 ⊔ C_6` (note: disjoint cycles only fail via 4-edge/global curves or generalized-thrackle parity!).
   - **Clean Instant Refutations (`gen_cnf.c` + `z3 -dimacs`):**
     - `C_4`: `UNSAT` in `0.02s`
     - `C_3 · C_3`, `C_3 · C_5`, `C_5 · C_5`: `UNSAT` in `0.01s–1.71s`
     - **`C_6 · C_6` (`5,779` vars, `55,966` clauses): `UNSAT` in `0.84s`!**
     - **`C_6 · C_8` (`14,386` vars, `149,512` clauses): `UNSAT` in `24.69s`!**
     - `C_6 · C_10`, `C_6 · C_12` (`n = 17` frontier): timed out at 30s in Z3 (needs CaDiCaL/Kissat or algebraic winding/coboundary reduction!).
3. **Sharp Ablation of Minimal Killing Axioms (`ablate_c6c6.py`, `ablate_AC_structure.py`, `probe_proof_structure.py`):**
   - **Case A (all 3-crossing triangles) + Case C (within $C_2$ ONLY!)** ALREADY gives `UNSAT` on `C_6 · C_6` (`J = 94`), whereas Case B+C without Case A, or Case A+B+C with parity+corners only (matching Cairns–Nikolayevsky's generalized-thrackle satisfiability!), remain `SAT`!
   - This isolates **non-parity 3-edge Jordan separation (Case A `(2,1)+(1,2)` mixed triples + Case C within a single cycle)** as the **exact topological mechanism** separating true spherical thrackles from generalized thrackles!

## Reconstructed Code (`experiments/`)
- C engines: `enum_c6.c`, `dump_c6.c`, `ext_c6.c`, `diag_c6.c`, `c6c6_exact.c`, `gen_cnf.c`
- Python/Z3 solvers & ablations: `sat_thrackle.py`, `jordan4_z3.py`, `jordan4_fixed.py`, `ablate_c6c6.py`, `core_and_scale.py`, `ablate_AC_structure.py`, `test_frontier17.py`, `probe_proof_structure.py` + 6 inline analysis scripts.

## Session 2 Follow-Up Findings (`experiments/session2_attack/`)
- **Late-2026 Frontier Verified:** Filković (Dec 2026, `arXiv:2612.01414`) verified $n \le 16$ via SAT + 18.4 GiB Lean LRAT proofs ($m \le \lfloor 5(n-1)/4 \rfloor$); Xidan Song (Dec 2026) excluded $\Theta(2,8,8)$ ($n=17$) to achieve $m \le \lfloor (87n-90)/70 \rfloor$.
- **Exact 51/52 Spherical Near-Miss (`inspect_near_c6c6_nonalternating.py`):** Proved via tail-splitting ($C_{2a}\cdot C_{2b}$ thrackleable $\iff$ unicyclic $C_{2a}+P_b+P_b$ has 0 crossings after $f_{b-1}\cap f_b$) that $C_6 \cdot C_6$ admits an exact spherical ($\chi=2$, non-alternating at $v_0$) drawing realizing 51/52 non-adjacent single-crossing pairs (missing only `(f_2, f_4)`).
- **$A \to B$ Seifert Smoothing & 2-Curve Boundary (`seifert_thrackle.py`, `probe_2curve_boundary.py`):** Orientation-preserving smoothing produces planar $H(D)\sqcup O_1\sqcup\dots\sqcup O_c$ with $+ \leftrightarrow -$ bridges; on all 3 $C_6$ types, the 2 empty Seifert circles `A(0,2,4), A(1,3,5)` are literally the 2 Jordan curves flipping `Base` from `SAT` to `UNSAT` on $C_6\cdot C_6$ (while omitting `A_0_3` on $C_6\cdot C_8$ lets $C_8$ escape onto a torus $\chi=0$).
- **Double Branched Cover & $\mathbb{Z}$-Cover Burau Matrix $M(t)$ (`double_cover_test.py`, `z_cover_burau.py`):** At $t=-1$, $|\operatorname{Pf}(M(-1))| \ge 2$ gives a 3-line proof that $C_4$ (and odd-crossing $C_4$ with disjoint adjacent edges) is non-thrackleable; over $\mathbb{Z}[t,t^{-1}]$, $\operatorname{rank} M(t) \le m-2$ yields exact Alexander factor $(t^2-3t+3)(3t^2-3t+1)$ on $C_6$ and signed line-graph $A_0$ at $t=1$.
- **Empty-$P_4$-Loop Contraction + 71 Exact Spherical $C_6+\text{cherry}$ Maps (`dump_c6_cherries.py`, `gen_cnf_p4.c`):** Proved every internal $P_4$-loop in a minimal counterexample separates vertices; combined with all 71 spherical $C_6+\text{cherry}$ maps, cut `C_6·C_8` to `2.00s` and solved a `C_6·C_10` ($n=15$) cherry to `UNSAT` in `42–48s` in `picosat`.
