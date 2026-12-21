# Partial ProofAtlas Open Problems & Reconstructed ProofAtlas500 Attacks (`results/partial/`)

All **partial** ProofAtlas open-problem packages — separating genuinely **novel / beyond-literature** Lean 4 results built with our repository's internal frameworks from **literature formalizations** and **reconstructed deleted ProofAtlas500 attacks** recovered from Antigravity conversation `b73579f6-9da0-4746-b754-2a0ccddde18a` (and its 8 subagents).

---

## 1. Novel / Beyond-Literature Internal-Machinery Partial Packages (4-Kernel Lean 4 Verified)

| Folder | ProofAtlas # | Conjecture | Lean 4 Status | Reconstructed `b73579f6` Follow-Up |
| --- | :---: | --- | --- | --- |
| [haldane-full-conjecture](haldane-full-conjecture/) | `#056` | Full Haldane Conjecture ($\forall S \in \mathbb{Z}_{\ge 1}$) | **55 roots, `28,375` decls** — Spin-2 Large-$D$ $D \ge 7.8$ ($L_0=12$), 4-Corner Cross-Axis, Schur RG, 80.4% $D=0$ $L=8$, 4D YM `100×` & `8×`-smaller `(2t)³×t` upgrades | — |
| [haldane-spin-2-chain](haldane-spin-2-chain/) | `#056` | Spin-2 Haldane Purity Bootstrap & Quantum Strain | **29 roots, `41,426` decls** — Post-squaring `1/35` 4D YM & `1/9` 1+1D, quantum dressed strain, Spin-2 $D \ge 20$ | — |
| [vertex-transitive-expander-cutoff](vertex-transitive-expander-cutoff/) | `#455` | Peres Vertex-Transitive Expander Cutoff | **62 roots, `44,109` decls** — Weakly symmetric & weighted-product cutoff, universal time-Fisher $\le 1/t$, $H'' \le 0$, supermodular L–R surface, Jensen-gap cancellation | [proofatlas500_attack/REPORT.md](vertex-transitive-expander-cutoff/proofatlas500_attack/REPORT.md) (`7` scripts: metabelian $\Theta(t^2)$ varentropy falsification, backward-martingale & Bregman–Pinsker identities) |
| [plurality-is-stablest](plurality-is-stablest/) | `#396` | Plurality Is Stablest / Gaussian Simplex ($q \ge 3$) | **29 audited roots (52,209 decls) + 2 newly compiled radial modules** — 100% pure-Lean zero-quadrature $q=3, \rho \in (0, 0.45]$ & newly compiled all-negative $\rho \in (-1, 0)$ radial bound (`fourier_layer_cake.lean`, `negative_rho.lean`; not yet in `audit.lean`), Lean+quadrature $\rho \le 0.738$, Bellman & Riesz–Baernstein no-go; 2D circular Riesz + Gaussian bridge in `wip/` incomplete/uncompiled | [proofatlas500_attack/REPORT.md](plurality-is-stablest/proofatlas500_attack/REPORT.md) (`10` scripts: coupled 3-arc disproof on $S^1$ & $\mathbb{R}^2$, finite-$\rho$ Milman–Neeman no-go, $q=4..6$ MC) |
| [lieb-thirring-radial-sharp](lieb-thirring-radial-sharp/) | `#263` | Sharp 3D Lieb–Thirring Conjecture ($L_{1,3} = \frac{1}{15\pi^2}$) | **25 roots, `47,902` decls** — Exact `1.000000 · L_cl` radial $d \ge 6$, $SO(d_1)$ $d_1 \ge 6$, 3D $\ell \ge 1$, anisotropic rigidity beating Read–Schulz `2/√3` | [proofatlas500_attack/REPORT.md](lieb-thirring-radial-sharp/proofatlas500_attack/REPORT.md) (`4` scripts: exact $\frac{1}{3}-\frac{1}{3}=0$ Liouville shield budget, Darboux peeling disproof, 3D FFT audit) |

---

## 2. Literature Formalizations (Lean 4) + Reconstructed ProofAtlas500 Follow-Ups

| Folder | ProofAtlas # | Conjecture | Lean 4 Status | Reconstructed `b73579f6` Follow-Up |
| --- | :---: | --- | --- | --- |
| [frankl-union-closed-sets](frankl-union-closed-sets/) | `#301` | Frankl Union-Closed Sets Conjecture ($p = 1/2$) | **36 theorems** — Boppana/AHS $p \ge (3-\sqrt{5})/2$ + classical $p=1/2$ classes | [proofatlas500_attack/REPORT.md](frankl-union-closed-sets/proofatlas500_attack/REPORT.md) (`3` C++ Dual-Horn / SA engines on $|U|=13..21$) |
| [hadamard-maximal-determinant](hadamard-maximal-determinant/) | `#372`, `#234` | Hadamard Maximal Determinant & Existence | **27 theorems** — Fischer, Hadamard, Barba, Ehlich–Wojtas, Sylvester, Paley I, $D(1)\dots D(6)$ | — |
| [conway-99-graph](conway-99-graph/) | Famous `#63` | Conway's 99-Graph ($\mathrm{srg}(99,14,1,2)$) | **33 theorems** — Exact spectrum, no Cayley on order-99 groups, prime-automorphism obstructions | [proofatlas500_attack/REPORT.md](conway-99-graph/proofatlas500_attack/REPORT.md) (`search84.c` + 11 spectral / $B_7$ / 5v–6v Flag-Algebra PSD scripts) |
| [polya-dirichlet-eigenvalues](polya-dirichlet-eigenvalues/) | `#295` | Pólya's Conjecture for Dirichlet Eigenvalues | **46 theorems** — $d$-D boxes + Weyl, Pólya tiling domains, universal Berezin–Li–Yau | — |

---

## 3. Reconstructed Deleted ProofAtlas500 Packages (Recovered from Neon's `b73579f6` Team)

| Folder | ProofAtlas # | Open Problem | Reconstructed Artifacts | Key Beyond-Literature Findings / Obstructions |
| --- | :---: | --- | --- | --- |
| [reed-chromatic-bound](reed-chromatic-bound/) | `#408` | Reed's Conjecture on Chromatic Number | **6,428 LOC deleted Lean 4** (`statement.lean`, `brooks_and_small_deg.lean`, `alpha_two_and_classes.lean`) + circulant script | Full Lean Brooks's theorem + $\Delta \le 4$ + high-clique + WIP Tutte/Vizing/$\alpha \le 2$/line-graph/chordal/cograph formalizations |
| [conway-thrackle-conjecture](conway-thrackle-conjecture/) | Famous `#57` | Conway's Thrackle Conjecture | **20 C/Python/Z3 files + 8 Session-2 scripts** | Exhaustive 3-type $C_6$ & 71 $C_6+\text{cherry}$ spherical maps; exact 51/52 spherical $C_6\cdot C_6$ near-miss; $A\to B$ Seifert 2-curve boundary; double-cover Pfaffian & $\mathbb{Z}$-cover Burau $M(t)$; Empty-$P_4$-Loop SAT cutting $C_6\cdot C_8$ to `2.00s` & solving $C_6\cdot C_{10}$ cherry in `42–48s` |
| [earth-moon-problem](earth-moon-problem/) | Famous `#81` | Earth–Moon Problem ($9 \le \chi_2 \le 12$) | **5 C/Python files** | Exact biplanar triangulation+swap optimizers (`n=13..20`), hitting $I_3=0, \chi=9$ at $n=13$ and $I_3=5$ (`E=102/102`) at $n=19$ |
| [coven-meyerowitz-tiling](coven-meyerowitz-tiling/) | `#398` | Coven–Meyerowitz Tiling Conjecture | **19 Python/C++ files** | Powerful-Modulus Reduction ($M=1800$ smallest open); exact 2-prime vs 3-prime Ramanujan/Delsarte phase transition & $M=900$ explicit rational PD counterexample; $\mathbb{Z}_{1800}$ 3-tier gap |
| [fourier-entropy-influence](fourier-entropy-influence/) | `#298` | Fourier Entropy–Influence Conjecture | **4 Python files** | Exact balanced equivalence, single-step restriction identity, $L^1$-coarea relaxation, Rényi-$\alpha$ no-go, O'Donnell–Tan `6.27895` SA rediscovery |
| [eisenbud-green-harris](eisenbud-green-harris/) | `#441` | Eisenbud–Green–Harris (EGH) Conjecture | **4 C engines** | 2,650 char-2/3 regular sequences (`890k` tight hits) + 22,351 monomial & 9,922 char-2 Artinian Gorenstein LPP-beating ideals checked (0 violations) |
| [charney-davis-conjecture](charney-davis-conjecture/) | `#419` | Charney–Davis Conjecture (Flag 5-Spheres) | **3 C engines** | Exact move/doubling identities ($\gamma_3(D(B))+\gamma_3(D(B'))=2\gamma_3(L)$); 18k+ states & 5,848 chordless 4-sphere doublings; 100% induced 4-cycle barrier at $\gamma_3=0$ |
| [stanley-matroid-h-vector](stanley-matroid-h-vector/) | `#480` | Stanley Matroid $h$-Vectors as Pure $O$-Sequences | **7 C/Python/Z3 files** | Reverse circuit-hyperplane tightening theorem; 188,209 rank 6–8 matroids (incl. Vámos/$R_{10}$ 2-sums) 100% certified pure |
| [stanley-csf-trees](stanley-csf-trees/) | `#499` | Stanley CSF Tree Conjecture | **3 C engines** | Exact 16-mul merge DP scanning **6.063 billion** 30-vertex trees beyond Heil–Ji's $n=29$ frontier (0 collisions) |
| [borsuk-partition-4d](borsuk-partition-4d/) | `#461` | Borsuk Partition in $\mathbb{R}^4$ ($5 \le b_4 \le 6$) | **10 C/Python files + 8 Session-2 scripts** | Petersen $SO(4)$ 5-cone rotation ($R=0.5480 \to 0.99732 < 1$); exact continuum 5-ball ($R \ge 0.570$) & 4-ball+residual ($R \ge 0.580$, `0.566–0.810`) covers; flat-cap+4-wedge exact $\sqrt{10/3}$ identity; $Z_5$/$T_d$-scalloped $S^3$ & 1-contact lens continuum barriers |
| [conforti-cornuejols](conforti-cornuejols/) | `#275` | Conforti–Cornuéjols Conjecture | **8 Python/Z3 files** | Proved sharp $n \ge 15$ Mantel bound for 2026 rank-3 linear reduction; exhaustive 168 6-edge half-integral skeletons audited |
| [cerny-conjecture](cerny-conjecture/) | `#264` | Černý Conjecture on Shortest Reset Words | **6 C/shell files** | >3.5M exact 20-bit subset-BFS evaluations across 5 specialized C engines (incl. non-Eulerian multi-defect $\ge 2$) |
| [ryser-latin-transversals](ryser-latin-transversals/) | `#479`, `#485` | Ryser & Ryser–Brualdi–Stein Transversals | **9 C engines** | 10-core MitM bitmask engines: `1,737` at $n=11$, `51,939` at $n=13$ (#479); `82,000` ($D_5$) at $n=10$, `2,377,728` at $n=12$ (#485); falsified $\mathbb{Z}_4$-basin for $t(9)=68$ |
| [lonely-runner-conjecture](lonely-runner-conjecture/) | `#403` | Lonely Runner Conjecture | **2 C engines** | Exact `__int128` rational interval-union verifier running 27.5M evals on open frontier $k=15..20$ (99.64% coverage max) |
| [f-conjecture-m0n](f-conjecture-m0n/) | `#327` | F-Conjecture on $\overline{M}_{0,n}$ | **5 Python files** | 3-line all-$n$ $S_n$-symmetric codim-1 proof; unique codim-2 $S_s$-Keel relation; $\mathrm{PGL}_2$-invariant Berkovich tree & 27-Keel LP on $\overline{M}_{0,9}$ |
| [list-edge-coloring](list-edge-coloring/) | `#343` | List Edge-Coloring Conjecture (LECC) | **6 Python/Z3/C files** | Found non-bipartite non-planar Class-1 `AT=0` cubic graphs; exhausted all $4^{11}$ $C=4$ 3-lists on `nb_cub(8)#3` (0 failures) |
| [erdos-nesetril-strong-coloring](erdos-nesetril-strong-coloring/) | `#488` | Erdős–Nešetřil Strong Edge-Coloring ($\Delta=4$) | **1 C engine** | Exact strong-coloring search on 4-regular circulants ($n=10..31$) and SA ($n=11..22$); `found_21 = 0` |
| [oda-smooth-polytopes](oda-smooth-polytopes/) | `#164` | Oda's Conjecture (Smooth Polytopes IDP) | **5 Python/shell files** | Smooth resolutions of Reeve simplices, Bott+blowup+flip towers, and Cayley ample pairs in $d=3..6$ (100% IDP) |
| [proofatlas500-screening-probes](proofatlas500-screening-probes/) | `#414`, `#436`, `#453` | Total Coloring, BEC Packing, Gorenstein Betti | **2 Z3/Boij–Söderberg scripts** | Screened #414 (`82/83 SAT`), #436 (`45/45` packed), and found 4 feasible codim-5 Gorenstein Betti profiles with $\beta_2 < 10$ (#453) |
