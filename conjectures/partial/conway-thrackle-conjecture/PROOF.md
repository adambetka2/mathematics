# Conway's thrackle conjecture for small figure-eights

Conway's thrackle conjecture states that a thrackle, a drawing of a graph on the sphere in which every two edges meet exactly once, either at a common endpoint or at a proper crossing, has at most as many edges as vertices; in the approach followed here a counterexample is reduced to a thrackled figure-eight $C_{2a}\cdot C_{2b}$, two even cycles sharing one vertex, with $a,b\ge3$.

There is no Lean proof in this folder. All results below are computations; the solver answers depend on the SAT encoding described in Step 2, whose correctness is argued but not formally verified.

**Proved (by computer).**

1. Up to fixing one crossing sign there are exactly $8$ labelled thrackle drawings of $C_6$ on the sphere, forming $3$ combinatorial types up to rotation and reflection.
2. Under the encoding of Step 2, the following are not thrackleable: $C_4$; $C_3\cdot C_3$, $C_3\cdot C_5$, $C_5\cdot C_5$; $C_6\cdot C_6$; $C_6\cdot C_8$.

**Open.** The conjecture itself; $C_6\cdot C_{10}$, $C_6\cdot C_{12}$ and larger figure-eights in general; a formal proof that the encoding of Step 2 consists of necessary conditions.

## Method

**Step 1. Drawings of $C_6$.** An exhaustive search over crossing orders along the six edges lists the thrackle drawings of $C_6$ with the first crossing sign fixed. There are $8$, of three types:

| Type | Face sizes | Winding numbers | Simple routes for a new edge at vertex $0$ |
|---|---|---|---:|
| I | $3^8,\ 8^3$ | $-1,0,1$ | 11 |
| II | $3^5,\ 4^3,\ 7^3$ | $-2,-1,0,1$ | 8 |
| III | $3^2,\ 4^6,\ 6^3$ | $-1,0,1,2,3$ | 7 |

([c6_enumerate.c](experiments/c6_enumerate.c), [c6_dump.c](experiments/c6_dump.c), [c6_trace.c](experiments/c6_trace.c), [winding.sh](experiments/winding.sh)) The other scripts read the eight drawings that `c6_dump.c` writes to `.scratch/c6_all.txt`, so run it first, from the repository root.

**Step 2. A SAT encoding.** The variables are a strict linear order of the crossings along every edge, a sign for each crossing, and the rotation at each vertex. The constraints are Jordan separation for every triple of edges, in three cases: three mutually crossing edges (A), two adjacent edges and one crossing edge (B), and a path of three edges (C), together with a parity condition at continuation endpoints. ([jordan_fixed.py](experiments/jordan_fixed.py), [jordan_z3.py](experiments/jordan_z3.py), [cnf.c](experiments/cnf.c), [sat_thrackle.py](experiments/sat_thrackle.py))

**Step 3. Consistency checks.** The encoding is satisfiable for the thrackleable graphs $C_5$, $C_6$, $C_7$, $C_8$, $C_6$ with a pendant star of four edges, $C_6$ with a pendant path $P_5$, and $C_6+P_5+e$. It is also satisfiable for the disjoint unions $C_3\sqcup C_3$, $C_3\sqcup C_6$, $C_6\sqcup C_6$, which these local constraints do not exclude; so the encoding is a relaxation. ([jordan_control.sh](experiments/jordan_control.sh), [two_cycles.py](experiments/two_cycles.py))

**Step 4. Refutations.** Z3 on the DIMACS output of Step 2 reports unsatisfiable for $C_4$ in $0.02$ s, for $C_3\cdot C_3$, $C_3\cdot C_5$, $C_5\cdot C_5$ in $0.01$–$`1.71`$ s, for $C_6\cdot C_6$ ($5{,}779$ variables, $55{,}966$ clauses) in $0.84$ s and for $C_6\cdot C_8$ ($14{,}386$ variables, $149{,}512$ clauses) in $24.69$ s. Fixing the $C_6$ drawing to each of the $8$ drawings of Step 1 gives the same answers. For $C_6\cdot C_{10}$ and $C_6\cdot C_{12}$ Z3 times out after $30$ s. ([cnf.c](experiments/cnf.c), [fixed_c6.sh](experiments/fixed_c6.sh), [core_scale.py](experiments/core_scale.py))

## What the refutation uses

- For $C_6\cdot C_6$, the constraints of case A together with case C inside the second cycle already give unsatisfiable. Cases B and C without A remain satisfiable, and so do all three cases when only parity and corner conditions are kept, which are the conditions satisfied by the generalized thrackles of Cairns and Nikolayevsky. So the refutation rests on genuine Jordan separation, not on parity. ([c6_pair.py](experiments/c6_pair.py), [c6_pair.c](experiments/c6_pair.c), [ac_structure.py](experiments/ac_structure.py), [proof_structure.py](experiments/proof_structure.py))
- Smoothing the crossings in an orientation-preserving way produces Seifert circles. On all three types of $C_6$, the two empty Seifert circles through the vertices $0,2,4$ and $1,3,5$ are exactly the two Jordan curves whose constraints turn the encoding of $C_6\cdot C_6$ from satisfiable to unsatisfiable. For $C_6\cdot C_8$, dropping one such curve lets the second cycle be drawn on a torus. ([seifert_thrackle.py](experiments/seifert_thrackle.py), [two_curve_boundary.py](experiments/two_curve_boundary.py))
- $C_6\cdot C_6$ has a spherical drawing, non-alternating at the shared vertex, in which $51$ of the $52$ pairs of non-adjacent edges cross exactly once; only one pair fails. ([nonalternating.py](experiments/nonalternating.py))
- A Burau-type matrix $M(t)$ of the double branched cover gives, at $t=-1$, a Pfaffian of absolute value at least $2$ for $C_4$, which excludes it; over $\mathbb Z[t,t^{-1}]$ one finds $\mathop{\mathrm{rank}}M(t)\le m-2$ and the factor $(t^2-3t+3)(3t^2-3t+1)$ for $C_6$. ([double_cover.py](experiments/double_cover.py), [burau_cover.py](experiments/burau_cover.py))
- Adding the $71$ spherical drawings of $C_6$ with a cherry and the condition that an internal loop on a path of three edges separates vertices in a minimal counterexample reduces $C_6\cdot C_8$ to $2.00$ s and solves one $C_6\cdot C_{10}$ cherry case as unsatisfiable in $42$–$`48`$ s with picosat. The separation condition is argued, not formally proved. ([c6_cherries.py](experiments/c6_cherries.py), [c6_cherries.txt](experiments/c6_cherries.txt), [cnf_p4.c](experiments/cnf_p4.c), [c6_extensions.c](experiments/c6_extensions.c))

For comparison, Filković (arXiv:2612.01414) reports a SAT verification of the conjecture for graphs with at most $16$ vertices, with LRAT proofs, and the bound $m\le\lfloor5(n-1)/4\rfloor$; Song reports the exclusion of $\Theta(2,8,8)$ and the bound $m\le\lfloor(87n-90)/70\rfloor$.

## Files

| File | Content |
|---|---|
| [c6_enumerate.c](experiments/c6_enumerate.c), [c6_dump.c](experiments/c6_dump.c), [c6_trace.c](experiments/c6_trace.c) | Enumeration and description of the $C_6$ drawings |
| [planar_map.sh](experiments/planar_map.sh), [dual_rays.sh](experiments/dual_rays.sh), [winding.sh](experiments/winding.sh), [edge_extension.sh](experiments/edge_extension.sh) | Faces, rays and winding numbers of the $C_6$ maps |
| [jordan_fixed.py](experiments/jordan_fixed.py), [jordan_z3.py](experiments/jordan_z3.py), [sat_thrackle.py](experiments/sat_thrackle.py), [two_cycles.py](experiments/two_cycles.py) | The SAT encoding in Z3 |
| [cnf.c](experiments/cnf.c), [cnf_p4.c](experiments/cnf_p4.c) | DIMACS generators for figure-eights |
| [c6_pair.py](experiments/c6_pair.py), [c6_pair.c](experiments/c6_pair.c), [ac_structure.py](experiments/ac_structure.py), [proof_structure.py](experiments/proof_structure.py), [core_scale.py](experiments/core_scale.py) | Ablations and unsatisfiable cores |
| [seifert_thrackle.py](experiments/seifert_thrackle.py), [two_curve_boundary.py](experiments/two_curve_boundary.py), [nonalternating.py](experiments/nonalternating.py) | Seifert circles and near-thrackle drawings |
| [double_cover.py](experiments/double_cover.py), [burau_cover.py](experiments/burau_cover.py) | Branched cover matrices |
| [c6_cherries.py](experiments/c6_cherries.py), [c6_cherries.txt](experiments/c6_cherries.txt), [c6_extensions.c](experiments/c6_extensions.c) | $C_6$ drawings with a cherry |
| [fixed_c6.sh](experiments/fixed_c6.sh), [jordan_control.sh](experiments/jordan_control.sh) | Driver scripts |
