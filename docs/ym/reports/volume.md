# NEON 4 — A Volume-Uniform Mass Gap in Physical Units

## 1. Historical Target vs. Sufficient Thermal Tests

The finite-volume milestone in [Jaffe & Witten, pp. 6–7 and 12](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6) asks, for an independently prescribed running trajectory `(a_space(N), a_time(N), β(N))` and physical spatial torus side `L > 0`, for a **single** `m > 0` bounding `H_L − E_0(L)` from below on `Ω_L^⊥` uniformly for all `L ≥ L_0` **after removal of the regulator** (`a → 0` at fixed `L` first, then `L → ∞`).

In `ym/lean/ym_mass_gap/volume_gap/statement.lean` we formalize this historical target (`VolumeUniformMilestone`) independently of any thermal test, distinguishing:

- **Stronger approximant estimate (`TransferGap`)**: for a positive self-adjoint transfer operator `T` with normalized vacuum `Ω` and largest eigenvalue `λ_0 > 0`,
  $$\|(T/\lambda_0)|_{\Omega^\perp}\| = 0 \quad\lor\quad a_{\mathrm{time}}\,m \le -\log \|(T/\lambda_0)|_{\Omega^\perp}\|,$$
  explicitly handling the zero-restriction branch (e.g. rank-one transfer at `β = 0`), proved equivalent to the quadratic Rayleigh contraction (`transferGap_iff_quadratic`) and implying `YMMassGap.HasTransferGap`.
- **Single-box, selected-sector, and subsequence variants**: `SingleBoxGap`, `SelectedSectorGap` (restriction to one invariant closed sector such as an electric-flux sector `ℋ_e`), and `SubsequenceVolumeGap` (cofinal subsequence `L_k → ∞`) are declared as distinct predicates so no weaker statement is conflated with `VolumeUniformMilestone`.
- **Order of limits (`regulator_limit_preserves_transfer_gap`, `large_volume_limit_preserves_gap`, `continuum_sector_gap_of_uniform_volume_decay`)**:
  1. First take `a_k → 0` at fixed physical box `L` using `os_scaling_limit_transfer_gap_preserves_mass_gap`, obtaining a post-regulator finite-volume semigroup with gap `m`.
  2. Next take `L → ∞` via `os_continuous_limit_preserves_mass_gap`, preserving the same `m > 0` in the infinite-volume limit and yielding `ContinuumTarget.Sector.OpenGap m` on any matched dense probe family.

---

## 2. Genuine 4D `SU(2)` Physical Hilbert Space, Sectors, and Unconditional `Tori`

Working directly with the repository's genuine 4D `SU(2)` Haar integrals (`wilsonPartition4`, `wilsonAction4`, `piHaar`, half-trace convention), `rect_wilson.lean`, `transfer_kernel.lean`, and `transfer_operator.lean` close a major structural gap in the existing codebase (previously `Gromov.Quantum.Thermal.Tori`, `ThermalBridge.Wilson.Matches`, and `ThermalBridge.Wilson.Law` had never been instantiated for `wilsonPartition4`):

1. **Physical Hilbert space & `ℤ_2^3` electric-flux sectors**: on `LatticeL2 a b c = Lp ℝ 2 (spaceHaar a b c)`, the gauge-invariant physical Hilbert space `physSpace a b c` consists of all `L^2` states invariant under every 3D local gauge transformation `g : VertexRect a b c → SU2`. The 8 spatial center twists `centerTwist α` (`α : Fin 3 → Bool`, flipping seam links by `-1 ∈ Z(SU(2))`) commute with all gauge transformations and with the transfer operator, splitting `physSpace` into 8 pairwise-orthogonal electric-flux sectors `fluxSector a b c e` (`e : Fin 3 → Bool`).
2. **Gauge-projected Lüscher transfer operator (`wilsonTransferCLM` / `wilsonPhysTransfer`)**:
   $$K_{a,b,c,\beta}(x, y) = \int_{G} \exp\!\Big(\beta\big[\tfrac12 S_{\mathrm{sp}}(x) + \tfrac12 S_{\mathrm{sp}}(y) + \sum_{e} \langle x_e, (g\cdot y)_e\rangle_{\mathbb{R}^4}\big]\Big)\,dg.$$
   Using `normTrace(u v⁻¹) = SU2.inner u v`, truncating the exponential Taylor series at degree `M` and averaging over left and right gauge orbits writes `wilsonKernelApprox M` as an explicit finite sum of nonnegative-coefficient gauge-invariant rank-1 kernels converging uniformly to `wilsonKernel`. This proves **both** compactness (`isCompactOperator_wilsonTransfer`) and **Lüscher positivity on all of `L^2`** (`wilsonTransferCLM_nonneg`) for every `β ≥ 0` in one stroke.
3. **Vacuum multiplicity = 1 & zero restriction**: strict positivity of the continuous kernel yields via `RigidityStep.Bounds.ground` a strictly positive continuous Perron–Frobenius vacuum `wilsonVac` with top eigenvalue `wilsonTopEig > 0`. The exact quadratic identity of `RigidityStep.comparison` proves `eigenspace T λ_0 = span {Ω}` (`wilsonTopEig_simple`: vacuum multiplicity is strictly `1` on every finite periodic box for all `β ≥ 0`), and `wilsonPhysVac` lies in the neutral sector `e = (false, false, false)`. At `β = 0`, `wilsonPhysTransfer` is rank one, giving the exact zero-restriction `TransferGap` for every `m > 0` (`wilsonPhysTransfer_zero_gap`).
4. **Exact Mercer trace formula for all `t ≥ 2`**: combining `wilsonPartitionRect_eq_kernel_trace` (exact `t`-step periodic convolution trace identity) with Mathlib's compact self-adjoint spectral theorem (`orthogonalComplement_iSup_eigenspaces_eq_bot`, `finite_dimensional_eigenspace`), Bessel countability (`countable_eigIdx`), and `HilbertBasis.hasSum_inner_mul_inner` proves
   $$\sum_{n=0}^\infty r_n^t = \exp\!\big(\log Z(a,b,c,t;\beta) - t\log\lambda_0\big) - 1 \qquad (\forall\,a,b,c\ge 1,\; t\ge 2,\; \beta\ge 0).$$
   This **unconditionally** discharges:
   - `wilsonLogRect_matches`: `ThermalBridge.Wilson.Matches (wilsonLogRect k β) k β` (`∀ k > 0, β : ℝ`),
   - `wilson_tori`: `Nonempty (Gromov.Quantum.Thermal.Tori (wilsonLogRect k β))` (`∀ k > 0, β ≥ 0`),
   - `wilson_law`: `ThermalBridge.Wilson.Law k β` (`∀ k > 0, β ≥ 0`),
   - `wilson_transferGap_of_defect`, `wilson_transferGap_of_pressure`, `wilson_fluxSectorGap_of_defect`: any single defect `rectDefect t β ≤ 1/1000` (or pressure `Wilson.P t β ≤ 3/2000`) immediately implies a volume-uniform `TransferGap` on `wilsonPhysTransfer n n n β` and `SelectedSectorGap` on all 7 non-trivial electric-flux sectors for all `n ≥ 3t`.

---

## 3. Unconditional Strong-Coupling Volume-Uniform Gap (`0 ≤ β < 1/72`)

In `strong_coupling.lean`, periodic translation invariance (`meanRect_eq_wilsonExpect4_originPlaqAvg`) connects both `Wilson.mean` and `meanRect` to the local origin plaquette observable `originPlaqAvg` (radius `R = 1`, `|F| ≤ 1`). Applying the repository's Dobrushin comparison `wilsonPeriodic_cube_comparison` yields for all `0 ≤ x < 1/72` and `2K + 1 ≤ min(L_1, T_1, L_2, T_2)` (`K ≥ 2`):
$$\big|\langle p\rangle_{L_1^3\times T_1, x} - \langle p\rangle_{L_2^3\times T_2, x}\big| \le 4\,|\mathrm{CubeLink}\;1|\,(72x)^{K-1}.$$
Integrating via `rectDefect_identity` and `Wilson.identity` proves **unconditionally** for genuine 4D `SU(2)`:
- `wilson_strong_coupling_defect`: `rectDefect t β ≤ 1/1000` for all `t ≥ t_0(β)`.
- `wilson_strong_coupling_pressure`: `Wilson.P L β ≤ 3/2000` for all `L ≥ L_0(β)`.
- `wilson_strong_coupling_control`: `Wilson.Control L β C v` holds unconditionally for all `0 ≤ β ≤ 1/(72 e^3)` and `L ≥ L_1` (the intermediate window `Ioo (exp (-L)) high` is never entered).
- `wilson_strong_coupling_volume_gap` & `wilson_strong_coupling_fluxSector_gap`: for every `0 ≤ β < 1/72` and `a_time > 0`, there exist `n_0 ≥ 3` and `m > 0` such that `wilsonPhysTransfer n n n β` satisfies `TransferGap` (and `SelectedSectorGap` on all 7 non-trivial electric-flux sectors) uniformly for **all** `n ≥ n_0`.

This holds at fixed bare strong coupling `β < 1/72`; it does **not** cross to the weak-coupling continuum limit `β → ∞`.

---

## 4. Analysis of Both Weak-Coupling Routes & Formalized Stress Tests

### Route 1: Two-Volume Pressure Response (`Wilson.Control` & Clock Budget)

Because `wilson_tori` and `wilsonLogRect_matches` are now unconditional, `wilson_calibrated_of_control` reduces `ThermalBridge.Wilson.Calibrated` for `wilsonRun k β` purely to the independently fixed clock budget `Φ(β_{p,N}) − Φ(0) ≤ log D_N + B` and `Wilson.Control (k·A·D_N) (β_{p,N}) C v`. Crucially, `volume_gap_of_wilson_control` separates this finite-volume transfer step from continuum phase selection: at lattice spacing `a_time = 1/(k D_N)`, those two inequalities alone imply a volume-uniform `TransferGap` on `wilsonPhysTransfer n n n (β_{p,N})` with physical mass `log(125/98)/A` independent of `D_N` and `n` for all `n ≥ 3 k A D_N`.

Inside `spectral_entropy_control_bound`, differentiating a finite excited spectrum `S = ∑ exp(-t E_i)`, `X = log(1 + S)` yields the exact Shannon-entropy identity:
$$X' \le v\,X\,\big(-\log X + H(p)\big) \qquad\text{whenever } E_i \ge 0,\; -E'_i \le v E_i,$$
where `H(p) = −∑ p_i log p_i` is the excited thermal Shannon entropy. Thus `Wilson.Control` demands **both** one-sided RG energy scaling (`−E'_i ≤ v E_i` with leading coefficient strictly `1`, no relative slack) **and** sublinear excited Shannon entropy `H(p) ≤ C √(−log X)` across the entire window `exp(−L) < P_L < 3/2000`.

### Route 2: Direct Rectangular Defect & Opposite-Slab Interpolation

We establish two exact extensive-canceling formulas before taking any absolute values:
1. **Coupling interpolation (`rectDefect_identity`)**:
   $$\mathrm{rectDefect}(t, b) = 324\,t^4 \int_0^b \big(\langle p\rangle_{(3t)^3\times t, x} - \langle p\rangle_{(3t)^3\times 2t, x}\big)\,dx.$$
2. **Opposite-slab Hilbert–Schmidt angle-length bound (`slab_angle_length_bound`, `slab_angle_threshold`)**: formalizing `quantum/notes/wrapping.md` §1 via smooth regularization `θ_ε(s) = arccos((1 − ε) ⟨J, v_s⟩)`, we prove for any `C^1` nonzero curve `B_s` in a real Hilbert space that `C(s) = ‖v'_s‖^2 ≥ 0`, `arccos ⟨J, v_β⟩ ≤ δ + ∫_0^β √C(s) ds`, and `δ + L ≤ 223/10000 ⟹ Ψ ≤ 1/1000`.

### Four Formalized Stress Tests & Obstructions (`route_analysis.lean`)

1. **Fixed relative clock loss (`clock_loss_ruins_physical_mass`, `clock_loss_empties_thermal`)**: relaxing `Wilson.Control` to `P'_L ≤ (1 + ε) v P_L (−log P_L)` with any `ε > 0` admits an exact RG-budgeted trajectory (`Φ(b_N) − Φ(0) = log D_N`) whose physical mass gap collapses as `D_N^{-ε} → 0` and whose `Tori` run has `ThermalBridge.thermal D Z = ∅`.
2. **Vacuum multiplicity (`vacuum_multiplicity_breaks_defect`)**: `vacMultTable d_0` (`d_0 ≥ 2`) is a genuine `Tori` with an infinite gap above the `d_0`-dimensional vacuum subspace, yet forces `defect ≥ log 2 > 1/1000`, `pressure ≥ 80 log 2 > 3/2000`, and `thermal D Z = ∅`.
3. **Extensive spatial degeneracy with simple vacuum and exact uniform gap (`extensive_degeneracy_breaks_defect`, `extensive_degeneracy_breaks_control`)**: the 4-axis-symmetric decoupled 1D chain model `chainTable (exp(-1 / D_N))` is a genuine `Tori` with simple vacuum (`d_0 = 1`) and exact uniform physical gap `m = 1 > 0` at every cutoff `N`, yet `thermal D Z = ∅` **and** its RG-scaled pressure (`108 L^3 (3 log(1+u) - log(1+u^3))`) violates `Wilson.Control` for every finite `C ≥ 0` because the excited entropy grows like `3 log L`. This explicitly proves that a uniform spectral gap does not itself control an extensive thermal trace.
4. **Finite-coupling phase transition (`finite_transition_breaks_control`)**: if `high ≤ Wilson.P L b_c` holds for arbitrarily large `L` at some finite `b_c < ∞` (the 4D `U(1)` / 5D `SU(2)` deconfining/Coulomb transition mechanism), then `Wilson.Control L b_c C v` MUST fail for infinitely many `L` for every `C ≥ 0` and every monotone `Φ` with `Φ' = v`.

---

## 5. Failed Route & Why It Fails

**Failed route**: closing Route 2 (`slab_angle_length_bound`) via perturbative / Gaussian-fluctuation bounds on the opposite-slab connected covariance `C(s) = Cov_{s,s}(W_1, W_2)` (or closing Route 1 by purely kinematic / Abelian-compatible estimates that hold equally in 4D `U(1)` and 5D `SU(2)`).

**Mathematical reason**:
- In Route 2, in 4D weak-coupling perturbation theory the connected plaquette-plaquette covariance decays as `c / (b^2 |x − y|^8)`. Integrating over two opposite slabs of 4-volume `~ t^4` separated by distance `~ t` is **scale-invariant**:
  $$C_{\mathrm{pert}}(s) \sim t^4 \cdot t^4 \cdot \frac{c}{s^2 t^8} = \frac{c}{s^2}, \qquad \mathcal{L}_{\mathrm{pert}} = \int_{s_0}^\beta \sqrt{C_{\mathrm{pert}}(s)}\,ds \sim \sqrt{c}\log(\beta/s_0) \to \infty.$$
  Thus no perturbative upper bound can keep `δ + L ≤ 0.0223` as `β → ∞`; one must prove **non-perturbative exponential suppression below the `1/(s^2 |x−y|^8)` Coulomb tail** at scale `t ∼ D_N`.
- In Route 1, `finite_transition_breaks_control` proves that any method that does not distinguish 4D non-Abelian `SU(2)` from 4D `U(1)` or 5D `SU(2)` (all of which share exact `Tori`, Haar probability measure, and 4-axis symmetry) **cannot** establish `Wilson.Control` for `β → ∞`, because 4D `U(1)` and 5D `SU(2)` cross `high` at a finite `b_c < ∞`.

---

## 6. Cost of Extending from `SU(2)` to General Compact Simple Lie Groups `G`

The entire transfer-operator and thermal architecture extends cleanly to any compact connected simple Lie group `G` (`SU(N)`, `SO(N)`, `Sp(N)`, exceptional groups) at the following well-localized engineering cost:

1. **Action & Haar measure**: replace `SU2` (`S^3 ⊂ ℝ^4`) with a compact simple Lie group `G` equipped with normalized bi-invariant Haar probability measure (`IsProbabilityMeasure`, `IsOpenPosMeasure`) and real normalized character `χ(g) = Re Tr_ρ(g) / dim ρ` in a faithful representation `ρ : G → U(d)`.
2. **Lüscher positivity & compactness**: replace the quaternion inner product `SU2.inner u v` (`4` coordinates) with the real Frobenius matrix inner product `⟨ρ(u), ρ(v)⟩_F / d` (`2 d^2` real matrix coordinates). The exact same gauge-averaged Taylor truncation `wilsonKernelApprox M` proves both compactness and Lüscher positivity for all `β ≥ 0` (`wilsonKernel_psd`, `wilsonTransferCLM_nonneg`, `isCompactOperator_wilsonTransfer`).
3. **Electric-flux sectors**: replace `ℤ_2^3` (`Fin 3 → Bool`) by `Z(G)^3` (e.g. `ℤ_N^3` for `SU(N)`, trivial for `G_2, F_4, E_8`), with `|Z(G)|^3` orthogonal sectors labelled by characters of `Z(G)^3`; the Perron–Frobenius vacuum remains strictly simple (`vacMultiplicity = 1`) and neutral.
4. **Strong-coupling Dobrushin threshold**: the contraction threshold `1/72` scales inversely with `dim(ρ)` / oscillation of `χ` and local plaquette degree, giving an analogous unconditional strong-coupling window `0 ≤ β < β_0(G)`.
5. **Physical clock `Φ`**: the continuum asymptotic-freedom clock `Φ(β) = β / (2 β_0(G)) + ...` depends on the group's first two beta-function coefficients (`β_0(G) = 11 C_2(G) / (48 π^2)`). All structural theorems (`Tori`, `Matches`, `Law`, `TransferGap`, `spectral_entropy_control_bound`, `slab_angle_length_bound`, and the four stress tests) are completely group-independent.

---

## 7. First Missing Dynamical Estimate for the Yang–Mills Team

Everything kinematic, algebraic, measure-theoretic, and operator-theoretic for genuine 4D `SU(2)` Wilson integrals is now unconditionally proved in Lean 4 (`wilson_tori`, `wilsonLogRect_matches`, `wilson_law`, `wilson_transferGap_of_defect`, `volume_gap_of_wilson_control`).

The **first missing dynamical inequality** to prove a volume-uniform mass gap along a weak-coupling continuum trajectory `β_N → ∞` with independently prescribed mesh denominator `D_N` (e.g. `Φ(β_N) − Φ(0) ≤ log D_N + B` for the two-loop `SU(2)` scale `Φ`) is **either** of the following two non-perturbative estimates (both plugged directly into our proved theorems):

- **Route 1 form** (feeds directly into `volume_gap_of_wilson_control` and `continuum_mass_gap_of_wilson_control`): find constants `C ≥ 0`, `B ∈ ℝ`, and `A ≥ 3` (`exp(-A) < 3/2000`, `B < log A − 2 log(√(−log(3/2000)) + C)`) such that for `L_N = k · A · D_N` and all `x ∈ (0, β_N)` with `exp(−L_N) < P_{L_N}(x) < 3/2000`,
  $$486\,L_N^4\,\big(\langle p\rangle_{L_N, x} - \langle p\rangle_{3L_N, x}\big) \;\le\; \Phi'(x)\,P_{L_N}(x)\,\Big(-\log P_{L_N}(x) + C\sqrt{-\log P_{L_N}(x)}\Big).$$
  By `spectral_entropy_control_bound`, a sufficient spectral input is simultaneous control of (a) one-sided RG energy scaling `−ΔE'_i(x) ≤ Φ'(x) ΔE_i(x)` (with unit leading factor) and (b) sublinear excited thermal Shannon entropy `H(p) ≤ C √(−log P)` throughout the window.
- **Route 2 form** (feeds directly into `wilson_transferGap_of_defect` and `continuum_mass_gap_of_rect_defect`): prove that for some single finite `h > 0`, eventually in `p` and frequently in `N`, there exists `3 ≤ t ≤ h D_N` such that either
  $$324\,t^4 \int_0^{\beta_{p,N}} \big(\langle p\rangle_{(3t)^3\times t, x} - \langle p\rangle_{(3t)^3\times 2t, x}\big)\,dx \;\le\; \frac{1}{1000},$$
  or equivalently (via `slab_angle_length_bound` + `slab_angle_threshold`) the opposite-slab connected covariance integral satisfies
  $$\delta(t, w, \beta_{p,N}) + \int_0^{\beta_{p,N}} \sqrt{\operatorname{Cov}_{s,s}(W_1, W_2)}\,ds \;\le\; \frac{223}{10000}.$$

In addition, passing from the finite-volume uniform gap to `Final.AtMass Q m` via `continuum_mass_gap_of_wilson_control` or `continuum_mass_gap_of_rect_defect` requires the independent continuum construction and phase-matching obligation `Periods.Selected Q.sector μ a (Q.sector.center y) h` on a dense probe family `P`.

---

## 8. Verification Record

Base commit verified: `260d7c4f3ed2580ac0a69bee301e6f8541841cdd` (`main`), isolated branch `codex/neon-volume`.
Files owned and modified: `ym/lean/ym_mass_gap/volume_gap.lean`, `ym/lean/ym_mass_gap/volume_gap/*.lean` (`lower_snake_case`), and `ym/notes/reports/volume.md`. No existing definitions, `final.lean`, shared registries, build files, or toolchain were changed.

Commands executed from repo root (using pinned Lean `nightly-2026-12-13` and `./bootstrap.sh +ym_mass_gap.final`):

1. `LEAN_NUM_THREADS=1 lake build +ym_mass_gap.volume_gap`
   - Result: `Build completed successfully (7858 jobs).` Zero errors, zero warnings.
2. `LEAN_NUM_THREADS=1 ./checks/run.sh ym_mass_gap.volume_gap ym/lean/ym_mass_gap/volume_gap here`
   - Result: exit `0`. Both `statement_audit.lean` and `audit.lean` passed with `-DwarningAsError=true`.
   - `Checked 36 theorem roots`; `Uses axioms: propext, Classical.choice, Quot.sound`.
   - Accepted by all four independent kernels:
     - `Lean paranoid kernel accepts the solution`
     - `con-leche: accepted 52294 declarations (--verified)`
     - `con-ron: accepted 52294 declarations (--verified)`
     - `Lean default kernel accepts the solution`
3. `LEAN_NUM_THREADS=1 ./verify.sh ym-final`
   - Result: exit `0`. `Checked 57 theorem roots`; `Uses axioms: propext, Classical.choice, Quot.sound`.
   - Accepted by `Lean paranoid`, `con-leche` (`53042` declarations), `con-ron` (`53042` declarations), and `Lean default` kernels.

