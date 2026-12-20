# Bypassing the $O(L^2)$ Extensive-Susceptibility Wall via the Scale-Anomaly Heat-Capacity Shield & Intensive Strain

20 December 2026 · [Lean package](../../ym/lean/ym_mass_gap/scale_anomaly.lean) · [Axiom audit](../../ym/lean/ym_mass_gap/scale_anomaly/audit.lean) · [Compensation](compensation.md) · [Checks](../../ym/experiments/scale_anomaly_shield_verify.py) · [Log](../../ym/data/scale-anomaly-shield.txt)

## 1. The Common $O(L^2)$ Extensive-Fluctuation Obstacle

Across both the Euclidean two-box / complex-strip program and the Hamiltonian coupling-flow compensation program, the previous volume-independent mechanisms hit the **exact same two-power volume loss ($O(L^2) = O(9^k)$ along triadic blocks $L = 2 \cdot 3^{k+1}$)**:

1. **Complex-Disc Variance Shield ([variance_shield.lean](../../ym/lean/ym_mass_gap/master_assembly/variance_shield.lean))**:
   Bounding $Z_L(z)$ and $Z_{3L}(z)$ separately on a complex coupling disc via $\cos\theta \ge 1 - \theta^2/2$ upgraded the trivial $L^\infty$ disc radius $\rho_k \propto L^{-4}$ to $\rho_k \sim 1/\sqrt{\operatorname{Var}_{3L}(E)} \propto L^{-2}$. Because $\operatorname{Var}_{3L}(E)$ retains the extensive four-dimensional bulk specific heat $81\,c_{\mathrm{bulk}}(b) L^4$, its Cauchy slope bound $P_k'(b) \lesssim \sqrt{\operatorname{Var}_{3L}(E)} \propto L^2 = 9^k$ has summable reciprocals ($\sum_k 9^{-k} < \infty$) and blows up exponentially even at zero coupling $b = 0$ or for a massive free field.
2. **All-Volume Variational Give-Back ([compensation.md §8](compensation.md#8-one-attempt-at-a-bound))**:
   Testing the excited state $\psi_1(\lambda)$ in $W(\lambda \pm d) = \mathcal{E} + (\lambda \pm d)\mathcal{B}$ gave $|f'(\lambda)| \le 2\sqrt{f(\lambda)\,\chi_{\max}}$. Because bulk magnetic susceptibility $\chi_{\max} \propto L^3$ is extensive in three spatial dimensions while $f \propto L^{-1}$ at the threshold, $2\sqrt{f\chi_{\max}} \propto L^1$ loses two powers of $L$ relative to $f$.
3. **Exact Grid-Divisibility in the Shifted Wilson Seam ([shift/calibration.lean](../../ym/lean/ym_mass_gap/shift/calibration.lean))**:
   `Shift.pressure_pass` demanded `pressure ≤ 151/100000` at the literal integer multiple `L * D N`, leaving the triadic `Torus.reading` ladder (`rung m = 3^{m+1}`) disconnected from general mesh denominators $D_N$.

---

## 2. Three Structural Bypasses Proved Unconditionally in Lean 4

### 2.1 Real-Axis Reflection-Positivity Landau–Kolmogorov Shield (`landau_shield.lean`)

Let $P_k(b) = \mathrm{reading}\,A\,\nu\,k\,b = 81 \log Z_L(b) - \log Z_{3L}(b)$ ($L = 2\,\mathrm{rung}\,k$).
- **Universal All-Real-Coupling Nonnegativity (`reading_nonneg_all`)**: For every compact gauge group $G$, inversion-invariant open-positive probability measure $\nu$, action $A : \mathrm{Action}\,G$, rung $k \in \mathbb{N}$, and **every real coupling $b \in \mathbb{R}$ (including $b < 0$)**, reflection positivity of `(A.at b)` gives $P_k(b) \ge 0$.
- **Bulk-Cancelled Scale-Anomaly Heat-Capacity Defect (`scaleHeatDefect`)**:
  $$\Delta\mathcal{C}_k(b) := P_k''(b) = 81\,\operatorname{Var}_L(E)(b) - \operatorname{Var}_{3L}(E)(b).$$
  Any extensive four-dimensional bulk specific heat $c_{\mathrm{bulk}}(b)\,(2n)^4$ cancels **identically to zero** (`scaleHeatDefect_cancels_bulk`).
- **Sharp One-Sided Landau–Kolmogorov Bound (`landau_kolmogorov_one_sided`, `reading_slope_of_scaleHeatDefect`, `corridor_slope_of_scaleHeatDefect`)**:
  Using $P_k(b - h) \ge 0$ at any real backward step $h > 0$ where $\Delta\mathcal{C}_k(x) \le \mathcal{D}$ on $[b - h, b]$ yields
  $$\operatorname{groupResponse}(A, \nu, k, b) = P_k'(b) \le \frac{P_k(b)}{h} + \frac{h}{2}\mathcal{D},$$
  attained with exact equality by $P(x) = \frac{1}{2}\mathcal{D}(x - (b - h))^2$ (`landau_kolmogorov_sharp_witness`). Optimizing $h = \sqrt{3 / (1000\,\mathcal{D})}$ inside the lukewarm corridor $P_k(b) \le 3/2000$ gives
  $$\operatorname{groupResponse}(A, \nu, k, b) \le \sqrt{\frac{3\,\mathcal{D}}{1000}},$$
  requiring **zero complex-coupling zero-free hypotheses and zero bulk-volume subtraction**.

### 2.2 Exact 4D Infinite-Temperature Zero-Defect Cancellation (`haar_zero_defect.lean`)

Using $\mathbb{Z}/(2n)\mathbb{Z}$ translation invariance, a single $4^4 \times 4$ reference link patch, and `Measure.pi` disjoint-support independence for offsets outside $\{-1, 0, 1\}^4$, we prove unconditionally for **every** compact topological group $G$, probability measure $\nu$, action $A : \mathrm{Action}\,G$ (including link/Higgs terms), and $n \ge 2$:
$$\operatorname{energyVar}(A, \nu, n, 0) = (2n)^4\,\mathrm{localHaarVar}(A, \nu), \qquad \Delta\mathcal{C}_k(0) = 0 \quad (\forall\,k \in \mathbb{N})$$
(`energyVar_at_zero_exact_volume_law`, `scaleHeatDefect_at_zero_eq_zero`).

### 2.3 Corridor Endpoints, Falsification, Clay Assembly, and Sub-Scale Shifted Seam (`corridor_endpoints.lean`)

- **Formalized Remaining Corridor Condition (`ScaleAnomalyShield`, `UniformScaleAnomalyShield`)**:
  - Log-quadratic control $\Delta\mathcal{C}_k \le C(k + 1)^2$ in the lukewarm corridor proves $b \in \mathrm{Torus.Passes}\,A\,\nu$ on $[0, B]$ (`passes_of_log_sq_scaleHeatDefect`) and `StripResponse.Reached g A` ($C.b \to +\infty$ and continuum mass gap $m \ge \log(125/98)/\tau$) for every sized action on every compact simple Clay group $g$, including `Torus.Lie.adjoint g` (`clay_adjoint_reached_of_scale_anomaly`) and center-preserving fundamental $SU(2)$ (`su2Fund_reached_of_scale_anomaly`).
  - **Soft-Coupling Falsification (`soft_coupling_forces_scaleHeatDefect_blowup`)**: Any soft coupling $b_0 \notin \mathrm{Torus.Passes}\,A\,\nu$ (such as 4D Abelian $U(1)$ in its Coulomb phase) forces $\Delta\mathcal{C}_k(x) > C(k + 1)^2$ for every $C > 0$ inside the lukewarm corridor.
  - **All-Group Clay Endpoint (`clay_problem_of_scale_anomaly_shield`)**: Uniform `UniformScaleAnomalyShield` ($\mathcal{D}_0 > 0$) gives exponential asymptotic-freedom rung scaling $m > 1000\,b\sqrt{3\mathcal{D}_0/1000}$ (`length_bound_of_uniform_scaleHeatDefect`) and proves `YMMassGap.Final.Problem tables` across all compact simple groups under `Torus.Match`.
  - **Triadic Sub-Scale Physical Wilson Seam (`reading_le_of_le_rung`, `shift_pass_of_subscale_pressure`, `shift_pass_of_rg_scale_anomaly`)**: Propagates `reading ≤ 3/2000` monotonically to all higher rungs $m' \ge m$ and proves `Shift.Pass b.R (b.cost ν) (log(1900/96)/(2L))` from **any** sub-scale integer $2000 \le t \le L \cdot D_N$ (automatically selecting $t = \mathrm{rung}(\max(6, m_{\mathrm{af}}))$ along an RG-compatible running trajectory).

### 2.4 Formalizing `compensation.md` §§3, 8, 9 & Intensive Strain (`strain_compensation.lean`)

Formalizes the previously paper-only theorems of [compensation.md](compensation.md):
- **§8**: `variational_giveback_upper`, `variational_giveback_lower`, `variational_slope_sqrt_susceptibility`, `surviving_fraction_of_susceptibility`.
- **§3**: `StrainFlow`, `strain_hessian_cancellation` ($2\langle G h, D_{\mathrm{grad}} G h\rangle - 2 f \langle h, D h\rangle = -2\langle G h, \Sigma G h\rangle$), `strain_div_free_zero` (flow gauge freedom), and `intensive_strain_gap_survival` (bypassing extensive $\chi_{\max} \propto L^3$ via $\|G h\|^2 = f$).
- **§9**: `heat_gap_rate_identity` and `connected_vacuum_strain_negative` ($\mathcal{V}_{\mathrm{conn}} \le m^2 - k\kappa m < 0$ whenever $0 < m < k\kappa$).

### 2.5 Formal Proof-and-Disproof Verdict on All-Coupling `ScaleAnomalyShield` & `StrainFlow` (`dynamical_verdict.lean`)

1. **Unconditional Positive-Coupling Proof on $[0, B_{\mathrm{strong}}(M)]$ (`scaleAnomalyShield_strong_coupling`, `su2Fund_scaleAnomalyShield_strong_coupling`)**:
   On $0 \le B \le B_{\mathrm{strong}}(M) := \frac{1}{5{,}038{,}848{,}000\,M}$ ($M = 2$ for faithful 4D $SU(2)$ `su2Fund`), `reading A ν k b ≤ 1/2000` holds simultaneously across **all** rungs $k \in \mathbb{N}$, proving `ScaleAnomalyShield A ν B D` unconditionally for every $D_k > 0$ and every compact gauge group $G$.
2. **Post-Crossover `WeakCouplingScaleAnomalyShield` Bypassing Bulk Transitions (`shiftedReadings`, `passes_of_weak_coupling_scale_anomaly`, `length_bound_of_weak_coupling_corridor_shield`)**:
   Anchoring at **any** single post-crossover box $(k_0, \beta_0)$ with `reading A ν k₀ β₀ ≤ 3/2000` bypasses $[0, \beta_0)$ (and any intermediate bulk transition) to propagate `Torus.Passes` and exponential asymptotic-freedom rung scaling across $[\beta_0, B]$ using **only** the lukewarm corridor $1/2000 < P_k \le 3/2000$.
3. **Three Disproof & Method-Obstruction Theorems**:
   - **First-Order Bulk Coexistence Disproof (`bulk_coexistence_disproves_scaleAnomalyShield`, `two_phase_corridor_scaleHeatDefect_exponential_blowup`)**: Any bare compact simple action with Borgs–Kotecký $q$-phase coexistence at $b_* \in [0, B]$ ($q > e^{3/160000}$, e.g. $q \ge 2$ as in bare 4D $SO(3)$ adjoint Wilson action or large-$c$ Bhanot–Creutz `su2Mixed c`) has $P_k(b_*) \to 80\log q > 3/2000$, disproving `[0, B]` `ScaleAnomalyShield` and `UniformScaleAnomalyShield`, with $\Delta\mathcal{C}_k(b_k) \ge \frac{128}{1000}(\Delta e)^2 \cdot 6561^{k+1}$ strictly inside $1/2000 < P_k(b_k) \le 3/2000$.
   - **Local Intensive `StrainFlow` Disproof vs. Nonlocal Permission (`local_strainFlow_impossible_for_suN`, `global_trace_floor_permits_nonlocal_flow`)**: Single-link local continuity `StrainFlow` on 4D $SU(N)$ ($N \ge 2$) forces $\|\Sigma\|_{\mathrm{op}} \ge \frac{12}{N^2-1} > c_N = \frac{12\pi^2}{11 N^2}$, whereas the global 4D lattice trace floor $\frac{3}{N^2-1} < c_N$ leaves nonlocal and mode-averaged Gromov flows unblocked.
   - **Four-Method No-Go (`existing_methods_four_obstructions`)**: Proves why single-link Dobrushin ($\beta \ge 2/9$), Bakry–Émery log-concavity ($\nabla^2\ell \le 0$), finite-order $1/\beta^p$ perturbation theory, and one-sided Migdal–Kadanoff upper bounds ($f_{\mathrm{MK}} > f_{\mathrm{exact}}$) cannot establish `ScaleAnomalyShield` as $b \to \infty$.
4. **Exact 5-Way Equivalence Verdict (`scaleAnomalyShield_iff_passes_interval`, `clay_sized_scaleAnomalyShield_five_way_iff`, `su2Fund_scaleAnomalyShield_five_way_iff`, `uniform_corridor_shield_calibration_linear_growth`)**:
   For every connected compact simple Lie group $g$ and `Torus.Sized` action $A$ (including `su2Fund`), all-coupling `ScaleAnomalyShield` ($D_k = C(B)(k+1)^2$ or $D_k \equiv C(B)$) is **100% logically equivalent (`↔`)** to the all-coupling 4D mass gap `∀ b ≥ 0, b ∈ Torus.Passes A (haar g.G)`, to `Tendsto Cal.b atTop atTop`, and to `StripResponse.Reached g A`.

### 2.6 Audit of Proved & Open Gromov Conjectures for Mode-Averaged `StrainFlow` (`gromov_strain_audit.lean`)

1. **Divergence-Free Eigenmode Invariance vs. All-Mode Collapse & `L²` Repair Equivalence (`gromov_div_free_eigenmode_invariance_and_reduction`, `gromov_all_mode_bound_iff_range_bound`, `div_free_increases_l2_flow_cost`, `gromov_continuity_repair_iff_poincare_gap`)**:
   Adding a $\nu$-divergence-free `StrainFlow` $W$ changes the eigenmode pairing by zero while enabling one-sided horizontal reduction $F.\mathrm{strain} + W.\mathrm{strain} \le c$ on $\operatorname{range} G$; however, $W$ strictly increases $\|G u + w\|_{L^2}^2 = \|G u\|_{L^2}^2 + \|w\|_{L^2}^2$, and approximate $L^2$ continuity repairs $\|s - G^* v\| \le \varepsilon\|s\|$ with $\sqrt{f_0}\|v\| \le (1-\varepsilon)\|s\|$ are **equivalent (`↔`)** to already having the Poincaré spectral gap $f_0$.
2. **Two-Stage `Gromov.Physics` + Lüscher Casimir–Wilson Split (`two_stage_casimir_wilson_strain_split`)**:
   When $-\Delta P = 4 c_F P$, the parameter-free local Stage-1 flow $v_0 = \frac{1}{4 c_F}\nabla P$ satisfies the exact Schwinger–Dyson identity $4 c_F \langle P\rangle_\beta = \beta \langle |\nabla P|^2\rangle_\beta$ and reduces $-\operatorname{div}_{\nu_\beta}(v) = P - \langle P\rangle_\beta$ to a Stage-2 IR repair of the force-balance fluctuation $\frac{\beta}{4 c_F}(|\nabla P|^2 - \langle |\nabla P|^2\rangle_\beta)$.
3. **Extrinsic vs. Intrinsic Dimension Deficit & Constant-Kernel Obstruction (`intrinsic_strain_cartan_rigid_deficit`, `constant_kernel_blocks_local_right_inverse`)**:
   Intrinsic tangent fields have $D < \frac{D(D+1)}{2}$ (Cartan-rigid side $q < s$, opposite to extrinsic Gromov 77 / 42 $q > s$), and $1 \in \ker \nabla$ blocks local finite-order differential right inverses of $-\operatorname{div}_{\nu_\beta}$.
4. **Horizontal Trace Concentration & the `< 0.94%` 4D $SU(2)$ Razor Margin (`equivariant_horizontal_trace_floor`, `suN_horizontal_trace_enhancement`, `su2_horizontal_floor_razor_margin`)**:
   Zero vertical strain on pure-gauge Killing orbits concentrates $\Delta P = 12 L^4$ onto $D_{\mathrm{hor}} = (N^2-1)(3 L^4 + 1)$ horizontal directions ($\lambda_{\mathrm{hor}} \ge \frac{4}{N^2-1}$ as $L \to \infty$), placing the 4D $SU(2)$ horizontal gap-decay floor $2\lambda_{\mathrm{hor}} \to \frac{8}{3} = 2.6666\dots$ strictly below yet within $3/100$ ($0.93\%$) of $c_2 = \frac{12\pi^2}{44} \approx 2.69171$.

---

## 3. Honest Status of the Clay Millennium Problem

All 69 theorem roots in `ym_mass_gap.scale_anomaly` are proved with zero `sorry`, standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, and four-kernel paranoid replay (`paranoid`, `con-leche`, `con-ron`, `default`). **The unconditional 4D Yang–Mills Millennium Prize Problem remains open**: while `ScaleAnomalyShield` is proved unconditionally on $[0, B_{\mathrm{strong}}(M)]$ ($B_{\mathrm{strong}} > 0$), disproved on $[0, \infty)$ for actions with intermediate first-order bulk phase coexistence, and proved equivalent (`↔`) on center-faithful actions like `su2Fund` (or post-crossover $[\beta_0, \infty)$ via `WeakCouplingScaleAnomalyShield`) to the non-perturbative all-coupling 4D mass gap and diverging continuum calibration, proving it as $B \to \infty$ requires new non-perturbative 4D crossover mathematics beyond single-link Dobrushin, log-concavity, local `StrainFlow`, finite-order perturbation theory, and one-sided Migdal–Kadanoff bounds.
