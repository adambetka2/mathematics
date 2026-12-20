> Historical integration record. Use the [current catalogue](../../../ym/README.md) and [check registry](../../../checks/targets.tsv) for active paths and commands.

# PR Contract: `ym_mass_gap.continuum_bridge`

## 1. Registry Entry (`checks/targets.tsv`)

When merging into `main`, add the following single tab-separated line to `checks/targets.tsv`:

```tsv
continuum-bridge	ym_mass_gap.continuum_bridge	ym/lean/ym_mass_gap/continuum_bridge	here
```

*(Untouched in this PR per strict parallel-campaign ownership rules.)*

## 2. Owned Files

- `ym/lean/ym_mass_gap/continuum_bridge.lean` (public root entry point)
- `ym/lean/ym_mass_gap/continuum_bridge/os_spectral.lean`
- `ym/lean/ym_mass_gap/continuum_bridge/os_input.lean`
- `ym/lean/ym_mass_gap/continuum_bridge/periodic_bridge.lean`
- `ym/lean/ym_mass_gap/continuum_bridge/phase_selection.lean`
- `ym/lean/ym_mass_gap/continuum_bridge/nonvacuity.lean`
- `ym/lean/ym_mass_gap/continuum_bridge/statement_audit.lean`
- `ym/lean/ym_mass_gap/continuum_bridge/audit.lean`
- `ym/notes/history/continuum-bridge.md`

## 3. Exact Public Theorem Signatures

### A. Positive-Time Laplace Continuation & Hamiltonian PVM Bridge (`os_spectral.lean`)

```lean
theorem YMMassGap.ContinuumBridge.measure_ext_of_laplace_nat
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ E ∂μ, 0 ≤ E) (hν : ∀ᵐ E ∂ν, 0 ≤ E)
    (heq : ∀ n : ℕ, (∫ E, Real.exp (-(n : ℝ) * E) ∂μ) = ∫ E, Real.exp (-(n : ℝ) * E) ∂ν) :
    μ = ν

theorem YMMassGap.ContinuumBridge.fourier_eq_of_laplace_eq
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ E ∂μ, 0 ≤ E) (hν : ∀ᵐ E ∂ν, 0 ≤ E)
    (heq : ∀ u : ℝ, 0 ≤ u → (∫ E, Real.exp (-u * E) ∂μ) = ∫ E, Real.exp (-u * E) ∂ν) (t : ℝ) :
    (∫ E, Complex.exp (Complex.I * ((t * E : ℝ) : ℂ)) ∂μ) =
      ∫ E, Complex.exp (Complex.I * ((t * E : ℝ) : ℂ)) ∂ν

theorem YMMassGap.ContinuumBridge.tendsto_laplace_atTop_atom_zero
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ E ∂μ, 0 ≤ E) :
    Tendsto (fun u : ℝ => ∫ E, Real.exp (-u * E) ∂μ) atTop (𝓝 (μ.real {0}))

theorem YMMassGap.ContinuumBridge.atMass_iff_hamiltonian_spec_of_euclidean
    {g : Gauge} {R : Reference g} (Q : Theory R)
    {ℋ : Type} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (P : PreHamiltonianPVM ℋ) {ι : Type*} (x : ι → Q.H) (y : ι → ℋ)
    (hx : Dense (Submodule.span ℂ (range x) : Set Q.H))
    (hy : Dense (Submodule.span ℂ (range y) : Set ℋ))
    (he : ∀ i, ∀ u : ℝ, 0 ≤ u →
      (inner ℂ (x i) (Q.sector.T u (x i))).re = ∫ E, Real.exp (-u * E) ∂P.law (y i))
    {Δ : ℝ} (hΔ : 0 < Δ) :
    P.HasSpecGap Δ ↔ ∃ m : ℝ, Δ ≤ m ∧ YMMassGap.Final.AtMass Q m

theorem YMMassGap.ContinuumBridge.atMass_iff_hamiltonian_spec_of_compact_words
    {g : Gauge} {R : Reference g} (Q : Theory R)
    {ℋ : Type} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (P : PreHamiltonianPVM ℋ)
    (y : AxisContinuum.compactStates Q.fields → ℋ)
    (hy : Dense (Submodule.span ℂ (range y) : Set ℋ))
    (he : ∀ w : AxisContinuum.compactStates Q.fields, ∀ u : ℝ, 0 ≤ u →
      (inner ℂ (w : Q.H) (Q.sector.T u (w : Q.H))).re = ∫ E, Real.exp (-u * E) ∂P.law (y w))
    {Δ : ℝ} (hΔ : 0 < Δ) :
    P.HasSpecGap Δ ↔ ∃ m : ℝ, Δ ≤ m ∧ YMMassGap.Final.AtMass Q m
```

### B. CYM / Osterwalder–Schrader Continuum Input → `ContinuumTarget.Theory R` (`os_input.lean`)

```lean
def YMMassGap.ContinuumBridge.mkReference (g : Gauge)
    (correlation : (n : ℕ) → (Fin n → g.Label) → (Fin n → Test) → Series)
    (wilson : (n : ℕ) → (Fin n → g.Label) → (Fin n → Test) →
      (d : ℕ) → Fin (canonicalCount g d) → Series) : Reference g

def YMMassGap.ContinuumBridge.OSContinuumInput.toTheory
    {g : Gauge} (I : OSContinuumInput g) : Theory I.toReference

theorem YMMassGap.ContinuumBridge.OSContinuumInput.hamiltonian_spec_iff_atMass
    {g : Gauge} (I : OSContinuumInput g) {Δ : ℝ} (hΔ : 0 < Δ) :
    I.HamiltonianSpecGap Δ ↔ ∃ m : ℝ, Δ ≤ m ∧ YMMassGap.Final.AtMass I.toTheory m

theorem YMMassGap.ContinuumBridge.OSContinuumInput.atMass_iff_hamiltonian_lub
    {g : Gauge} (I : OSContinuumInput g) (m : ℝ) :
    YMMassGap.Final.AtMass I.toTheory m ↔
      0 < m ∧ IsLUB {d : ℝ | 0 < d ∧ I.HamiltonianSpecGap d} m

theorem YMMassGap.ContinuumBridge.OSContinuumInput.problem_of_os_inputs
    (tables : (g : Gauge) → Reference g)
    (build : ∀ g : Gauge, ∃ (I : OSContinuumInput g) (_ : I.ref = tables g) (Δ : ℝ),
      0 < Δ ∧ I.HamiltonianSpecGap Δ) :
    YMMassGap.Final.Problem tables
```

### C. Symmetric-Torus & Slab Schwinger Bridge → `Torus.Cubes` & `Torus.Match` (`periodic_bridge.lean`)

```lean
def YMMassGap.ContinuumBridge.mkSymmetricPlan (M t step s : ℕ)
    (ht : 3 ≤ t) (hstep : t ≤ step) (hs : 0 < s) (hfit : s + 2 * step < M) : Torus.Plan

theorem YMMassGap.ContinuumBridge.Insertion.fourfold_add_le
    {N : ℕ} (A : Torus.Action G) (B₁ B₂ : Torus.Insertion G N) {s : ℕ} (hs : 0 < s) (a : ℕ) :
    (Insertion.add B₁ B₂).fourfold ν A s a ≤
      8 * B₁.fourfold ν A s a + 8 * B₂.fourfold ν A s a

theorem YMMassGap.ContinuumBridge.from_word_schwinger_cubes
    {g : Gauge} {R : Reference g} (Q : Theory R) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    (A : ℕ → Torus.Action g.G) (p : ℕ → Torus.Plan)
    (test : ∀ i, Test (Torus.table (A i) (Torus.haar g.G)) (p i).t)
    (large : Tendsto (fun i => ((p i).N : ℝ) / (6 * ((p i).t : ℝ))) atTop atTop)
    (B₀ : Q.H → ∀ i, Torus.Insertion g.G (p i).N)
    (hfour : ∀ w ∈ AxisContinuum.compactStates Q.fields, ∃ M : ℝ, ∀ i k, k ≤ 2 →
      (B₀ w i).fourfold (Torus.haar g.G) (A i) ((p i).s + k * (p i).step) ((p i).a k) ≤ M)
    (hconv : ∀ k : ℕ, k ≤ 2 →
      ∀ w₁ ∈ AxisContinuum.compactStates Q.fields, ∀ w₂ ∈ AxisContinuum.compactStates Q.fields,
        Tendsto (fun i => Insertion.reading₂ (Torus.haar g.G) (A i) (B₀ w₁ i) (B₀ w₂ i)
          ((p i).s + k * (p i).step) ((p i).E - k * (p i).step))
          atTop (𝓝 (inner ℂ w₁ (Q.sector.T (s + (k : ℝ) * h) w₂)))) :
    ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ Real.log (125 / 98) / h ≤ m

theorem YMMassGap.ContinuumBridge.from_word_schwinger_boxes
    {g : Gauge} {R : Reference g} (Q : Theory R)
    (C : ℕ → Torus.Cutoff (Torus.haar g.G)) {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ)
    (hdur : Tendsto (fun i => (C i).a * (2 * ((C i).t : ℝ))) atTop (𝓝 τ))
    (B₀ : Q.H → ∀ i, (C i).Probe)
    (hconv : ∀ j : ℕ, j ≤ 2 →
      ∀ w₁ ∈ AxisContinuum.compactStates Q.fields, ∀ w₂ ∈ AxisContinuum.compactStates Q.fields,
        Tendsto (fun i => Probe.read₂ (B₀ w₁ i) (B₀ w₂ i) j)
          atTop (𝓝 (inner ℂ w₁ (Q.sector.T (s + (j : ℝ) * (2 * τ)) w₂)))) :
    ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ Real.log (125 / 98) / τ ≤ m
```

### D. Subsequence & Unique-Vacuum Phase Selection (`phase_selection.lean`)

```lean
theorem YMMassGap.ContinuumBridge.clustering_unique_phase_selection
    {μ : Measure A} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {ι : Type*}
    (S : A → Sector H) (x : ι → A → H) ... :
    ∀ a b : A, a = b

theorem YMMassGap.ContinuumBridge.subsequence_selects_same_phase
    (S : Sector H) (G : ℕ → H → ℝ → ℝ)
    (hbdd : ∀ y t, ∃ C : ℝ, ∀ k, ‖G k y t‖ ≤ C)
    (hunique_phase : ∀ y t φ L', StrictMono φ →
      Tendsto (fun k => G (φ k) y t) atTop (𝓝 L') → L' = SelfRotor.diag S y t) :
    (∀ y t φ L', StrictMono φ → Tendsto (fun k => G (φ k) y t) atTop (𝓝 L') →
      L' = SelfRotor.diag S y t) ∧
    (∀ y t, Tendsto (fun k => G k y t) atTop (𝓝 (SelfRotor.diag S y t)))

theorem YMMassGap.ContinuumBridge.thermal_floor_of_unique_vacuum
    {g : Gauge} {R : Reference g} (Q : Theory R)
    {P : Set Q.H} (hd : Dense (Submodule.span ℂ P : Set Q.H))
    {D : ℕ → ℕ} {Z : ℕ → ℕ → RigidityStep.Table}
    (good : (YMMassGap.Final.thermalSteps D Z).Nonempty)
    (hlink : ∀ h ∈ YMMassGap.Final.thermalSteps D Z, ∀ y ∈ P,
      ∃ s : ℝ, 0 ≤ s ∧ ∃ᶠ n : ℕ in atTop,
        YMMassGap.Periods.Linked
          (YMMassGap.Periods.loss Q.sector y h (s + (n : ℝ) * h))
          (YMMassGap.Periods.loss Q.sector y h (s + ((n + 1 : ℕ) : ℝ) * h))) :
    0 < sInf (YMMassGap.Final.thermalSteps D Z) ∧
      ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧
        Real.log (125 / 98) / sInf (YMMassGap.Final.thermalSteps D Z) ≤ m
```

## 4. How Agents 1, 2, 3, 4, and 7 Plug Into This Bridge

| Agent / Route | What That Agent Supplies | Exact Plug-In Target in `continuum_bridge` | Discharged Downstream Endpoint |
|---|---|---|---|
| **Agent 1 / Thermal & Box Estimates** (`torus/`, `plaquette_decay/`, `volume_gap/`) | Passed boxes `test : ∀ i, Test (Torus.table (A i) (Torus.haar g.G)) (t i)` along refining lattices (via `gap_of_plaquettes`, `from_one_box`, `from_paths`, `from_scaling`, `from_strip`, or `from_calibration`) | Pass `(A, t, M, a)` into `eventually_symmetric_plan` → `p : ℕ → Torus.Plan`, then supply individual-word insertions `B₀` to `from_word_schwinger_cubes` (or slab probes to `from_word_schwinger_boxes`) | Automatically populates `Torus.Cubes` / `Torus.Match` on ALL of `Final.tests Q` (including complex linear combinations and their fourfold bounds) and invokes `Final.from_cubes` / `Final.from_boxes` |
| **Agent 2 / Continuum Construction (CYM / OS)** (`continuum_target/`, `assembly/`) | OS reflection-positive continuum data (`OSEuclideanData` + local fields + asymptotic trace anomaly + perturbative UV/OPE series) | Build `Reference g` via `mkReference` (using `Assembly.exists_finite_label_span`), stress tensor via `belinfante_stress_axioms`, and construct `I : OSContinuumInput g` → `I.toTheory : Theory I.toReference` | Automatically proves `vac_kernel` and `Sector.atom` from OS clustering, discharges `Cutoff` and `Stress.TraceLaw`, and proves `I.HamiltonianSpecGap Δ ↔ ∃ m ≥ Δ, Final.AtMass I.toTheory m` |
| **Agent 3 / Wilson Trajectory & Periodic Limits** (`thermal_bridge/`, `periodic_phase.lean`) | `ThermalBridge.Wilson.Calibrated` or nonempty `Final.thermalSteps D Z` together with subsequential periodic limits on individual words `AxisContinuum.compactStates Q.fields` | Invoke `selected_of_unique_phase_linked` / `selected_of_unique_phase_cubes` → `thermal_floor_of_unique_vacuum` or `from_thermal_of_unique_vacuum` (or `selected_of_mixture_cubes` for multi-phase mixtures) | Automatically discharges the single-phase matching obligation (`Periods.Selected`) across all `h ∈ thermalSteps D Z`, invoking `Final.thermal_floor` / `Final.from_thermal` |
| **Agent 4 / Spectral & Vacuum Routes** (`vacuum/`, `bending/`, `self_rotor/`) | Positive-time Euclidean autocorrelation bounds or Hamiltonian PVM `PreHamiltonianPVM ℋ` on a dense span of smeared field words | Invoke `atMass_iff_hamiltonian_spec_of_compact_words` or `atMass_iff_hamiltonian_spec_of_euclidean` | Equivalently translates any OS Hamiltonian spectral gap `spec(H) ⊂ {0} ∪ [Δ, ∞)` to `Final.AtMass Q m` (`m ≥ Δ`) and vice versa without external Wightman imports |
| **Agent 7 / Integration & Campaign Assembly** | Combines gauge presentations `g`, continuum `OSContinuumInput g` (or `Theory (tables g)`), and any one infrared gap route (Box / Cubes / Thermal Floor / Hamiltonian PVM) | Invoke `OSContinuumInput.problem_of_os_inputs` (or combine `I.toTheory` with `from_word_schwinger_cubes` / `from_word_schwinger_boxes` / `thermal_floor_of_unique_vacuum`) | Closes `Final.Problem tables` (`ContinuumTarget.AllGroups tables`) cleanly with zero merge conflicts |

## 5. Non-Vacuity Witnesses (`nonvacuity.lean`)

- **`massiveOSModel K m hm`** (`0 < m`): explicit `(K + 2)`-level reflection-positive Euclidean OS model with spectrum `{0, m, 2m, ..., (K + 1)m}`, proving exact 1-particle Euclidean decay `e^{-m u}`, Minkowski continuation `e^{i t m}`, `HasSpecGap Δ ↔ Δ ≤ m`, `OpenGap Δ ↔ Δ ≤ m`, and sharp spectral edge at `m`.
- **`massiveTori` & `massiveOSModel_unique_vacuum_periodic_nonvacuous`**: explicit 4-axis permutation-symmetric transfer table `massiveZ q` passing `RigidityStep.Test` at `t = 3`, `q = e^{-8}`, instantiating `Periods.Sample`, `Periods.Linked`, and `Periods.Selected` via `selected_of_unique_phase_linked`, and recovering `log (125 / 98) / (24 / m) ≤ m`.
- **`su2StrongCouplingCutoff`, `su2StrongCouplingCubes`, `su2StrongCouplingMatch`, `su2_algebraic_components_nonvacuous`**: genuine `SU(2)` Haar-integral `Torus.Cutoff`, `Torus.Plan`, `Torus.Cubes`, `Torus.Match`, plus `su2Gauge`, canonical label basis, Belinfante + trace anomaly stress labels, `standardCutoff`, and nonzero leading trace integral.

## 6. Verification Gate

Verified from repo root on base commit `2ff9a74b2937d5c0d9568afd03dc26e5ec6252b1` with:

```sh
LEAN_NUM_THREADS=1 ./checks/run.sh ym_mass_gap.continuum_bridge ym/lean/ym_mass_gap/continuum_bridge here
```

Observed output (exit code `0`):
- `lake build +ym_mass_gap.continuum_bridge`: completed cleanly (`8120` jobs, `0` warnings in `continuum_bridge` files).
- `statement_audit.lean` and `audit.lean` (`-DwarningAsError=true`): passed cleanly.
- `Checked 55 theorem roots`
- `Uses axioms: propext, Classical.choice, Quot.sound`
- `Lean paranoid kernel accepts the solution`
- `con-leche: accepted 55641 declarations (--verified)` — `con-leche kernel accepts the solution`
- `con-ron: accepted 55641 declarations (--verified)` — `con-ron kernel accepts the solution`
- `Lean default kernel accepts the solution`

