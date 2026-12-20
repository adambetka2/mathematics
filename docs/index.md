# Repository index (`docs/index.md`)

**Start here.** Compact map of all Lean libraries, proved conjectures, continuum wirings, and standalone (unwired) constructive modules so humans and AI agents never duplicate proved work.

## Fast lookup commands

```sh
# Search every Lean library, package, status, wiring flag, and verify command:
grep -i "<keyword>" docs/catalog.tsv

# Find any Lean declaration, caller, or research note across docs/, ym/, quantum/, conjectures/:
uv run python ym/lookup.py <name>
uv run python ym/lookup.py --uses <name>
uv run python ym/lookup.py --notes <keyword>

# List and run verified audit targets:
./verify.sh list
./verify.sh ym-final
lake build YMMain Conjectures DPColoring
```

## Directory layout

| Path | Contents |
| --- | --- |
| `ym/main/` | **Dead-end-free Yang–Mills proof hub:** [readme.md](../ym/main/readme.md), [local.lean](../ym/main/local.lean), [routes.lean](../ym/main/routes.lean), [wightman.md](../ym/main/wightman.md), standalone Clay spec [v2/final_v2.lean](../ym/main/v2/final_v2.lean) |
| `conjectures/` | **Core Gromov libraries (`42-curved`, `42-nonlinear`, `76-rigidity`, `77-micro`, `77-multiplicity`, `78-metrics`) + 45 literature targets (25 proved, 4 disproved, 13 partial):** De Leo Conjecture 1 (all $k \ge 2$), De Leo formal homotopy classes (all $n \ge 2$), Gromov G13/G15/G22/G24/G25/G28/G33/G38/G39/G42/G45/G46/G54/G55/G58/G59/G60/G73/G74/G75/G77/G81A, Chatterjee center symmetry & 4.1/5.2 disproofs, Oh–Tataru, GR/Burnett — see [conjectures/readme.md](../conjectures/readme.md) |
| `local/`, `lorentz/`, `openness/`, `methods/`, `higher-pde/` | Local & 4D Lorentzian $\mathbb{R}^{10,1}$ embeddings, conformal threshold, localized Nash–Moser, shared adjoint engines, $\Psi_2$, odd-degree Waring, Monge–Ampère/von Kármán |
| `constraints/`, `coloring/` | Einstein augmented constraints, sharp shrinking-ball cost law, Borsuk–Ulam observation obstruction, Yang–Mills prolonged/weak Gauss law, DP coloring counterexample to Kaul–Mudrock Q7 |
| `quantum/`, `ym/` | Quantum rigidity/flexibility, dynamical GTG (`quantum/lean/gromov/quantum/gtg/`), and all 4D Yang–Mills lattice/continuum Lean libraries (`ym/lean/ym_mass_gap/`, `ym/lean/wightman/`) |
| `docs/` | **All research documentation:** `index.md`, `catalog.tsv`, `controls.md`, `ym/`, `quantum/`, `geometry/`, `constraints/`, `plan/`, `conjectures/` |
| `checks/` | Verification scripts (`run.sh`, `openai_continuum.sh`, `targets.tsv`, `paper_claims.py`, `integration.lean`) |

---

## Yang–Mills: what is already wired vs. standalone useful modules

Many high-value YM packages compile cleanly and pass 4-kernel audits without being imported by `ym_mass_gap/final.lean` directly. **All constructive ones are now surfaced together in [ym/main/routes.lean](../ym/main/routes.lean) and indexed in [docs/catalog.tsv](catalog.tsv).**

| Package / module | Wired to continuum? | What it already proves (zero `sorry`, standard axioms) | Verify / entry |
| --- | --- | --- | --- |
| `wightman/shift_closure.lean` + `shift_{stress,edge,gtg,block,register,mean,wave,charge,detector_coupling}` | **Wired** to pinned `OpenAI-YM-20261104` run `Realizes` | Reduces sharp continuum `Edge T γ` for all compact simple groups to ONE stress-pair drop, OR shifted seam, OR odd-slab dGTG packing, OR transverse block, OR moving register, OR harmonic pin capture | `CHECK_SHIFT=closure sh checks/openai_continuum.sh` |
| `ym/main/v2/final_v2.lean` | **Standalone spec** | Self-contained Lean 4.32.0 Clay specification `YangMills.FinalV2.Problem` (Mathlib only) | `cd ym/main/v2 && lake env lean final_v2.lean` |
| `ym_mass_gap.final` + `master_assembly` | **Wired** to local `Final.Problem tables` | Local continuum target, `AtMass`, `from_boxes`, `from_shear`, `from_vacuum`, `from_returns`, `problem_iff_halving`, `sharp_three_times` | `./verify.sh ym-final` |
| `ym_mass_gap.scale_anomaly` | **Wired** to `Final.Problem` & `Shift.Pass` | All-real-$b$ RP $P_k(b)\ge 0$, bulk-cancelled $\Delta\mathcal{C}_k=P_k''$, Haar zero-defect, exact 5-way `↔` gap equivalence, Stage-2 Casimir 4-eigenfunction split, exact non-perturbative Integrated Wilson-Flow (`IWF`) continuity, $z=2$ 50.5% horizontal headroom | `ym/lean/ym_mass_gap/scale_anomaly.lean` |
| `ym_mass_gap.clay_track` | **Wired** to `Final.Problem` | Universal all-compact-simple-group track (incl. centerless $G_2,F_4,E_8$): $\operatorname{Ric}_G=(C_A/4)g_G$, Shearer/LLL disc ($>10^{19}\times$ wider), universal strong-coupling finite-box rigidity | `ym/lean/ym_mass_gap/clay_track.lean` |
| `ym_mass_gap.multiscale_polymer` | **Wired** to `Final.Problem` | Exact $Z$-preserving $2^k$ Balaban blocking, zero-degree complex Kotecký–Preiss, Schwarz exponential defect decay, 4D self-reproducing threshold $\mu\ge c+\log 16$ | `ym/lean/ym_mass_gap/multiscale_polymer.lean` |
| `ym_mass_gap.nonabelian_rigidity` | **Wired** via `multiscale_rg_bridge` | Uniform-in-$\kappa$ $S^3$ Darboux gap, literal 4D $SU(2)$ Otto–Reznikoff gap $\beta < \sqrt{3}/9$ ($\sqrt{3}/7$ temporal gauge), Banks–Zaks & $\mathcal{N}=2$ SW IR-CFT obstructions | `ym/lean/ym_mass_gap/nonabelian_rigidity.lean` |
| `ym_mass_gap.rotation_shear` | **Wired** to `Final.from_shear` & `routes.lean` | Angular Ward binary-tree contraction ($O(3O+D)<1.1\times 10^{-12}$), $B_4$ hypercubic lattice clover shear $T_{3k}^{\mathrm{clover}}$ (gauge-invariant, time-odd, all-$\beta$ vanishing expectation), strong-coupling lattice `Axis.SmallMean`, Källén–Lehmann sum rule, universal 4D IR-CFT shear obstruction | `./verify.sh rotation-shear` |
| `ym_mass_gap.quantum_rigidity` (`unified_flow_rigidity`, `gtg_dynamics`, `stress_odd_slab_revisit`, `detector_coupling`, …) | **Partially wired** (surfaced in `ym/main/routes.lean`) | Weighted Korn–Bochner–Rigidity, scale-$R=\alpha L$ UV-tracking closing $L^2$ shortfall, conditional interior-integration Gram monotonicity, Schur-complement GTG gain, Fourier block diagonalization, literal 4D Barta–Darboux ($\beta<0.2122$), twisted toron gap, 5-vs-4 quaternionic benignity | `./verify.sh gtg-stress-dynamics` · `ym/main/routes.lean` |
| `ym_mass_gap.compensation` | **Wired** to `Final.from_shear` & `routes.lean` | Hellmann–Feynman electric/magnetic split $\mu=K+U$, bi-invariant compact Lie-group geometric strain identity (exact bracket cancellation), covariant dilation $(1-D/2)\|a\|^2$, genuine `SU(2)` Haar $-\Delta P=12P$, exact surviving-fraction $\leftrightarrow$ strain-rate equivalence, weak-coupling Wilson-flow gap propagation from 4D `SU(2)` anchor $\beta_0<\sqrt{3}/9$ to all $\beta\ge\beta_0$ & all compact simple groups | `./verify.sh ym-compensation` |
| `ym_mass_gap.volume_gap` | **Standalone** (surfaced in `ym/main/routes.lean`) | All-$\beta\ge 0$ compact positive simple-vacuum Lüscher transfer operator + exact Mercer trace for genuine 4D $SU(2)$ Wilson integrals; uniform gap on $[0,1/72)$ | `./verify.sh volume-gap` |
| `ym_mass_gap.plaquette_decay` | **Standalone** (surfaced in `ym/main/routes.lean`) | All-$\beta$ periodic link RP, volume-uniform 1-step covariance lower bound, unique spectral measure $\nu$, **refutation of Chatterjee Problem 5.1** | `./verify.sh plaquette-decay` |
| `ym_mass_gap.strings` | **Standalone** (surfaced in `ym/main/routes.lean`) | All-$\beta$ Tomboulis–Yaffe area-law vortex-ratio inequality, sharp constant-1 neutral–flux bridge, Casimir sum-rule countermodels | `./verify.sh strings` |
| `ym_mass_gap.infrared` | **Standalone** (countermodels + bridge) | Unconditional charged-sector gap $\kappa C_A/6$, exact SU(2) virial bound $\le 3b/2$, continuum gauge-reduction floor $1/432$, Greensite & Cornwall refutations | `./verify.sh infrared` |
| `ym_mass_gap.assembly` | **Standalone** (instantiation + audits) | Concrete `su2Gauge`, `su3_simple`, `Reference.span`, `Stress.traceless_impossible`, `Fields.unbounded_edge`, spacing/cubic-Gauss obstructions | `./verify.sh assembly` |
| `ym_mass_gap.{torus,opposite,strip_response,continuum_bridge,derived,lattice,vacuum,thermal}` | **Wired** inside `final.lean` / `scale_anomaly` | One-box-to-all-volumes rigidity (`Torus.one_box`), opposite-slice Hellinger bounds, 4-way corridor equivalences, `RealTimeModel`, `no_survival` | `./verify.sh ym-final` · `./verify.sh ym-thermal` |
| `gromov.quantum.gtg` (`repair`, `collective`, `obstruction`, `dynamics`, `reconstruction`, `scales`, `orbit`, `covariant`, `wilson`) | **Wired** into `gtg_dynamics` / `shift_gtg` | Abstract dynamical GTG: depth-independent nested multi-scale overlap, silent-direction removal, gauge-covariant transfer kernels | `./verify.sh gtg-dynamics` · `./verify.sh gtg-covariant` |

---

## Key documentation maps

- **Negative controls & dead ends (external + internal):** [docs/controls.md](controls.md)
- **YM proof hub (dead-end-free):** [ym/main/readme.md](../ym/main/readme.md)
- **YM live status & latest revisit:** [docs/ym/status.md](ym/status.md) · [docs/ym/abandoned-threads-revisit.md](ym/abandoned-threads-revisit.md) · [docs/ym/analysis/assessment.md](ym/analysis/assessment.md)
- **45-target conjectures index:** [conjectures/readme.md](../conjectures/readme.md) · [docs/plan/targets.md](plan/targets.md)
- **Master program & geometry roadmap:** [docs/plan/program.md](plan/program.md) · [docs/plan/roadmap.md](plan/roadmap.md)
- **Machine-searchable full module table:** [docs/catalog.tsv](catalog.tsv)
