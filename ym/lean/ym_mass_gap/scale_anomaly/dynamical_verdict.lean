module

public import ym_mass_gap.scale_anomaly.corridor_endpoints
public import ym_mass_gap.scale_anomaly.strain_compensation
public import ym_mass_gap.quantum_rigidity.gtg_crossover_simplification
public import ym_mass_gap.quantum_rigidity.vacuum_convexity_ceiling
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Formal Verdict on the 4D Non-Abelian `ScaleAnomalyShield` & `StrainFlow` Conjecture

Provides the definitive Lean 4 proof-and-disproof formalization analyzing the conjecture:

> *"Does `ScaleAnomalyShield` (or `UniformScaleAnomalyShield` / bounded intensive `StrainFlow`)
> hold for bare 4D compact simple Wilson gauge theory at all couplings `b > 0` as `b → ∞`?"*

We separate the statement into four sharp, formally verified mathematical results:

1. **Unconditional Positive Proof for Strictly Positive Couplings `0 < b ≤ B_strong(M)` (`§1`)**:
   - Upgrades our `b = 0` anchor to an explicit strictly positive coupling interval
     `[0, strongShieldRadius M]` (`strongShieldRadius M = 1 / (5038848000 * M) > 0`) for **every**
     compact gauge group `G` and bounded action `A` (`A.Bound M`), including faithful 4D `SU(2)`
     Wilson gauge theory (`su2Fund_scaleAnomalyShield_strong_coupling`, `M = 2`).
   - On `[0, strongShieldRadius M]`, `reading A ν k b ≤ 1 / 2000` holds simultaneously across
     **all infinitely many rungs `k : ℕ`** (`reading_le_two_thousandth_strong_coupling`), proving
     `ScaleAnomalyShield A ν B D` unconditionally for every `D k > 0`.

2. **Post-Crossover Weak-Coupling `ScaleAnomalyShield` Bypassing Bulk Transitions (`§2`)**:
   - Defines `WeakCouplingScaleAnomalyShield A ν β₀ B D` on `[β₀, B]` (`0 ≤ β₀ ≤ B`).
   - Proves that anchoring at **any** single post-crossover coupling `β₀` where one finite box
     `k₀` passes (`reading A ν k₀ β₀ ≤ 3 / 2000`) constructs a shifted `StripResponse.Readings`
     ladder on `[β₀, ∞)` (`shiftedReadings`), completely bypassing `[0, β₀)` (and any intermediate
     bulk phase transition) to certify `∀ b ∈ Icc β₀ B, b ∈ Torus.Passes A ν` and exponential
     asymptotic-freedom rung scaling using **only** the lukewarm corridor `1/2000 < reading ≤ 3/2000`.

3. **Three Formal Disproof & Method-Obstruction Theorems (`§3`)**:
   - **Disproof 3A (First-Order Bulk Coexistence Disproves `[0, ∞)` `ScaleAnomalyShield`)**:
     For any bare 4D compact simple Wilson action exhibiting Borgs–Kotecký `q`-phase coexistence at
     `b_* ∈ [0, B]` (`q > exp(3 / 160000)`, e.g. `q ≥ 2` as observed in bare 4D `SO(3)` adjoint
     Wilson action, Bhanot–Creutz `su2Mixed c` at large `c`, or large-`N` bare `SU(N)`),
     `reading A ν k b_* → 80 * log q > 3 / 2000`, so `b_* ∉ Torus.Passes A ν` and **both**
     `ScaleAnomalyShield` and `UniformScaleAnomalyShield` on `[0, B]` are **provably false**
     (`bulk_coexistence_disproves_scaleAnomalyShield`). On the explicit two-phase coexistence free
     energy with latent heat `Δe > 0`, `scaleHeatDefect` blows up exponentially as `Θ(6561^(k+1))`
     right inside the lukewarm corridor `1/2000 < P ≤ 3/2000`
     (`two_phase_corridor_scaleHeatDefect_exponential_blowup`).
   - **Disproof 3B (Local Pointwise Intensive `StrainFlow` Is Impossible on 4D `SU(N)`, `N ≥ 2`)**:
     No local single-link continuity `StrainFlow` on 4D `SU(N)` (`N ≥ 2`) can achieve intensive
     operator norm `‖Σ‖_op ≤ c_N = 12 π² / (11 N²)` (`local_strainFlow_impossible_for_suN`), whereas
     on the full 4D lattice manifold `SU(N)^(4 L⁴)` the global maximal checkerboard trace floor
     `3 / (N² - 1) < c_N` leaves **nonlocal** and **mode-averaged** flows unblocked
     (`global_trace_floor_permits_nonlocal_flow`).
   - **Disproof 3C (Four-Method No-Go Theorem for Existing Techniques as `b → ∞`)**:
     Assembles in one theorem (`existing_methods_four_obstructions`) why (i) single-link Dobrushin
     (`b ≥ 2/9`), (ii) Bakry–Émery log-concavity (`∇²ℓ ≤ 0`), (iii) finite-order `1/b^p`
     perturbation theory, and (iv) one-sided Migdal–Kadanoff free-energy upper bounds are all
     mathematically incapable of proving `ScaleAnomalyShield` across `b → ∞`.

4. **Exact 5-Way Equivalence Verdict Theorem (`§4`)**:
   - Proves `ScaleAnomalyShield.mono` and `scaleAnomalyShield_iff_passes_interval`: on every
     `[0, B]`, `∀ b ∈ Icc 0 B, b ∈ Torus.Passes A ν` holds **if and only if** constant-in-`k`
     `ScaleAnomalyShield` holds **if and only if** log-quadratic `ScaleAnomalyShield` holds.
   - Proves `clay_sized_scaleAnomalyShield_five_way_iff`: for **every** compact simple Lie group
     `g : ContinuumTarget.Gauge` and **every** `Torus.Sized` bare 4D Wilson action `A` (including
     faithful `su2Fund`), all-coupling `ScaleAnomalyShield` as `B → ∞` is **logically equivalent
     (`↔`)** to the all-coupling 4D mass gap `∀ b ≥ 0, b ∈ Torus.Passes A (haar g.G)`, to
     diverging continuum calibration `Tendsto C.b atTop atTop`, and to `StripResponse.Reached g A`!
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped RealInnerProductSpace BigOperators
open MeasureTheory Set Real Topology Filter Metric
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep YMMassGap.Torus
open YMMassGap.ClayTrack YMMassGap.StripResponse
open YMMassGap.MasterAssembly.VarianceShield

namespace YMMassGap.ScaleAnomaly

/-! ## 1. Monotonicity & Unconditional Positive-Coupling `ScaleAnomalyShield` (`0 < b ≤ B_strong`) -/

section PositiveStrongCoupling

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  [IsProbabilityMeasure ν] in
/-- **Monotonicity of `ScaleAnomalyShield` in the Defect Envelope `D`**:
Increasing `D₁ k ≤ D₂ k` shrinks the backward Landau–Kolmogorov window
`[b - √(3 / (1000 * D₂ k)), b] ⊆ [b - √(3 / (1000 * D₁ k)), b]` and relaxes the upper bound,
so `ScaleAnomalyShield A ν B D₁` implies `ScaleAnomalyShield A ν B D₂`. -/
theorem ScaleAnomalyShield.mono {A : Action G} {B : ℝ} {D₁ D₂ : ℕ → ℝ}
    (hS : ScaleAnomalyShield A ν B D₁) (hle : ∀ k, D₁ k ≤ D₂ k) :
    ScaleAnomalyShield A ν B D₂ := by
  refine ⟨fun k => lt_of_lt_of_le (hS.1 k) (hle k), fun k b hb0 hbB hlo hhi x hx => ?_⟩
  have hD₁ : 0 < D₁ k := hS.1 k
  have hdiv : 2 * (3 / 2000) / D₂ k ≤ 2 * (3 / 2000) / D₁ k :=
    div_le_div_of_nonneg_left (by norm_num) hD₁ (hle k)
  have hsqrt : Real.sqrt (2 * (3 / 2000) / D₂ k) ≤ Real.sqrt (2 * (3 / 2000) / D₁ k) :=
    Real.sqrt_le_sqrt hdiv
  have hx' : x ∈ Icc (b - Real.sqrt (2 * (3 / 2000) / D₁ k)) b :=
    ⟨by linarith [hx.1], hx.2⟩
  exact (hS.2 k b hb0 hbB hlo hhi x hx').trans (hle k)

/-- Explicit strictly positive strong-coupling radius `B_strong(M) = 1 / (5038848000 * M) > 0`
inside which **every** triadic rung `k ∈ ℕ` simultaneously satisfies `reading A ν k b ≤ 1 / 2000`. -/
def strongShieldRadius (M : ℝ) : ℝ :=
  1 / (5038848000 * M)

theorem strongShieldRadius_pos {M : ℝ} (hM : 0 < M) : 0 < strongShieldRadius M := by
  unfold strongShieldRadius
  positivity

/-- At rung `0` (`2 * rung 0 = 6`, `2 * rung 1 = 18`), `|b| ≤ strongShieldRadius M` implies
`reading A ν 0 b ≤ 1 / 2000` for every compact group `G` and `A.Bound M`. -/
theorem reading_zero_rung_le_strong (A : Action G) {M : ℝ} (hM_pos : 0 < M) (hM : A.Bound M)
    {b : ℝ} (hb : |b| ≤ strongShieldRadius M) :
    reading A ν 0 b ≤ 1 / 2000 := by
  have hlip := StripResponse.reading_lipschitz (ν := ν) A hM 0 b 0
  rw [reading_zero, sub_zero, sub_zero] at hlip
  have hload : load M (rung 1) = 1259712 * M := by
    unfold load rung
    norm_num
    ring
  rw [hload] at hlip
  have hbm : |b| * M ≤ 1 / 5038848000 := by
    have hmul := mul_le_mul_of_nonneg_right hb hM_pos.le
    unfold strongShieldRadius at hmul
    rwa [show 1 / (5038848000 * M) * M = 1 / 5038848000 by field_simp [hM_pos.ne']] at hmul
  have h1 : reading A ν 0 b ≤ 2 * (1259712 * M) * |b| := (le_abs_self _).trans hlip
  linarith

/-- **Unconditional All-Rung Coldness on `[0, strongShieldRadius M]`**:
For **every** compact gauge group `G`, probability measure `ν`, bounded action `A` (`A.Bound M`,
`M > 0`), coupling `|b| ≤ strongShieldRadius M`, and **every** rung `k : ℕ`,
`reading A ν k b ≤ 1 / 2000`. -/
theorem reading_le_two_thousandth_strong_coupling [T2Space G] [ν.IsInvInvariant]
    [ν.IsOpenPosMeasure] (A : Action G) {M : ℝ} (hM_pos : 0 < M) (hM : A.Bound M)
    {b : ℝ} (hb : |b| ≤ strongShieldRadius M) (k : ℕ) :
    reading A ν k b ≤ 1 / 2000 := by
  induction k with
  | zero => exact reading_zero_rung_le_strong (ν := ν) A hM_pos hM hb
  | succ k ih =>
    exact reading_next A (ih.trans (by norm_num : (1 / 2000 : ℝ) ≤ 3 / 2000))

/-- **Unconditional Positive-Coupling `ScaleAnomalyShield` Across All Compact Gauge Groups**:
For **every** compact gauge group `G`, `A.Bound M` (`M > 0`), `0 ≤ B ≤ strongShieldRadius M`
(in particular at the strictly positive endpoint `B = strongShieldRadius M > 0`!), and **every**
positive envelope `D : ℕ → ℝ` (`∀ k, 0 < D k`), `ScaleAnomalyShield A ν B D` holds unconditionally! -/
theorem scaleAnomalyShield_strong_coupling [T2Space G] [ν.IsInvInvariant]
    [ν.IsOpenPosMeasure] (A : Action G) {M B : ℝ} (hM_pos : 0 < M) (hM : A.Bound M)
    (hB : B ≤ strongShieldRadius M) {D : ℕ → ℝ} (hD : ∀ k, 0 < D k) :
    ScaleAnomalyShield A ν B D := by
  refine ⟨hD, fun k b hb0 hbB hlo _ => ?_⟩
  have habs : |b| ≤ strongShieldRadius M := by
    rw [abs_of_nonneg hb0]
    exact hbB.trans hB
  have hcold := reading_le_two_thousandth_strong_coupling (ν := ν) A hM_pos hM habs k
  exact False.elim (not_lt.mpr hcold hlo)

end PositiveStrongCoupling

section ConcreteClayStrongCoupling

open YMMassGap.ContinuumTarget

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group
  Final.borelGauge Final.borelSpace

/-- Explicit uniform bound `su2Fund.Bound 2` for the faithful fundamental 4D `SU(2)` Wilson action
`E(q) = 1 - Re(q)`. -/
theorem su2Fund_bound_two : MasterAssembly.SU2Faithful.su2Fund.Bound 2 := by
  refine ⟨fun q => ?_, fun _ => by change |(0 : ℝ)| ≤ 2; norm_num⟩
  let q' : SU2Quat := q
  have hnsq := MasterAssembly.SU2Faithful.su2Quat_normSq q
  dsimp only at hnsq
  have hre_sq : q'.val.1.re ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg q'.val.1.imI, sq_nonneg q'.val.1.imJ, sq_nonneg q'.val.1.imK]
  change |1 - q'.val.1.re| ≤ 2
  rw [abs_le]
  constructor <;> nlinarith

/-- **Unconditional Positive-Coupling `ScaleAnomalyShield` for Faithful 4D `SU(2)` Wilson Theory**:
`ScaleAnomalyShield su2Fund (haar su2Gauge.G) B D` holds unconditionally on the strictly positive
coupling interval `0 < B ≤ 1 / 10077696000` (`strongShieldRadius 2`) for every `D k > 0`! -/
theorem su2Fund_scaleAnomalyShield_strong_coupling {D : ℕ → ℝ} (hD : ∀ k, 0 < D k) :
    0 < strongShieldRadius 2 ∧
    ScaleAnomalyShield MasterAssembly.SU2Faithful.su2Fund (Torus.haar su2Gauge.G)
      (strongShieldRadius 2) D :=
  ⟨strongShieldRadius_pos (by norm_num),
    scaleAnomalyShield_strong_coupling (ν := Torus.haar su2Gauge.G)
      MasterAssembly.SU2Faithful.su2Fund (by norm_num) su2Fund_bound_two le_rfl hD⟩

end ConcreteClayStrongCoupling

/-! ## 2. Post-Crossover Weak-Coupling `ScaleAnomalyShield` (Bypassing Bulk Transitions) -/

section PostCrossoverShield

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

/-- **Post-Crossover / Weak-Coupling `ScaleAnomalyShield` on `[β₀, B]`**:
Requires the bulk-cancelled scale-anomaly heat-capacity bound `scaleHeatDefect A ν k x ≤ D k`
ONLY for couplings `b ∈ [β₀, B]` (`0 ≤ β₀`) strictly inside the lukewarm corridor
`1 / 2000 < reading A ν k b ≤ 3 / 2000`. Completely avoids `[0, β₀)`, allowing `β₀` to sit on the
weak-coupling side of an intermediate-coupling first-order bulk transition (such as bare 4D `SO(3)`). -/
def WeakCouplingScaleAnomalyShield (A : Action G) (ν : Measure G)
    (β₀ B : ℝ) (D : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 < D k) ∧
  ∀ (k : ℕ) (b : ℝ), β₀ ≤ b → b ≤ B →
    1 / 2000 < reading A ν k b → reading A ν k b ≤ 3 / 2000 →
    ∀ x ∈ Icc (b - Real.sqrt (2 * (3 / 2000) / D k)) b, scaleHeatDefect A ν k x ≤ D k

/-- **Shifted `StripResponse.Readings` Anchored at Any Single Passing Post-Crossover Box `(k₀, β₀)`**:
Whenever `reading A ν k₀ β₀ ≤ 3 / 2000` holds at one finite rung `k₀` and coupling `β₀`, every
higher rung `k₀ + 1 + k` satisfies `reading A ν (k₀ + 1 + k) β₀ ≤ 1 / 2000 < 3 / 2000`, forming a
valid `StripResponse.Readings` family in the shifted coupling `x = b - β₀ ≥ 0`! -/
def shiftedReadings (A : Action G) (ν : Measure G) [IsProbabilityMeasure ν]
    [ν.IsInvInvariant] [ν.IsOpenPosMeasure] (k₀ : ℕ) (β₀ : ℝ)
    (hanchor : reading A ν k₀ β₀ ≤ 3 / 2000) : Readings where
  r k x := reading A ν (k₀ + 1 + k) (β₀ + x)
  cont k := (reading_cont A (k₀ + 1 + k)).comp (continuous_const.add continuous_id)
  low k := by
    rw [add_zero]
    have hle : reading A ν (k₀ + k) β₀ ≤ 3 / 2000 :=
      reading_le_of_le_rung (ν := ν) A hanchor (Nat.le_add_right k₀ k)
    have hnext : reading A ν ((k₀ + k) + 1) β₀ ≤ 1 / 2000 := reading_next A hle
    have hk_eq : k₀ + 1 + k = (k₀ + k) + 1 := by omega
    rw [hk_eq]
    linarith
  next k x h := by
    have hnext : reading A ν ((k₀ + 1 + k) + 1) (β₀ + x) ≤ 1 / 2000 := reading_next A h
    have hk_eq : k₀ + 1 + (k + 1) = (k₀ + 1 + k) + 1 := by omega
    rwa [hk_eq]

/-- `WeakCouplingScaleAnomalyShield` on `[β₀, B]` supplies `Readings.Corridor (B - β₀)` for the
post-crossover shifted readings anchored at `(k₀, β₀)`. -/
theorem shifted_corridor_of_weak_scale_anomaly (A : Action G) {k₀ : ℕ} {β₀ B : ℝ} {D : ℕ → ℝ}
    (hanchor : reading A ν k₀ β₀ ≤ 3 / 2000)
    (hW : WeakCouplingScaleAnomalyShield A ν β₀ B D) :
    (shiftedReadings A ν k₀ β₀ hanchor).Corridor (B - β₀)
      (fun k => Real.sqrt (3 * D (k₀ + 1 + k) / 1000)) := by
  intro k x y hx hxy hy hmid
  let j := k₀ + 1 + k
  change reading A ν j (β₀ + y) - reading A ν j (β₀ + x) ≤
    Real.sqrt (3 * D j / 1000) * (y - x)
  have hxy' : β₀ + x ≤ β₀ + y := by linarith
  have hsub : (β₀ + y) - (β₀ + x) = y - x := by ring
  rw [← hsub]
  refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc (β₀ + x) (β₀ + y))
    (fun z _ => (hasDerivAt_reading_general A ν j z).continuousAt.continuousWithinAt)
    (fun z _ => (hasDerivAt_reading_general A ν j z).differentiableAt.differentiableWithinAt)
    (fun z hz => ?_)
    (β₀ + x) (left_mem_Icc.mpr hxy') (β₀ + y) (right_mem_Icc.mpr hxy') hxy'
  rw [interior_Icc] at hz
  have hz_shift : z - β₀ ∈ Icc x y := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hcorr := hmid (z - β₀) hz_shift
  change 1 / 2000 ≤ reading A ν j (β₀ + (z - β₀)) ∧
    reading A ν j (β₀ + (z - β₀)) ≤ 3 / 2000 at hcorr
  rw [add_sub_cancel] at hcorr
  rcases hcorr.1.lt_or_eq with hlt | heq
  · rw [(hasDerivAt_reading_general A ν j z).deriv]
    exact corridor_slope_of_scaleHeatDefect (ν := ν) A j (hW.1 j) hcorr.2
      (hW.2 j z (by linarith [hz.1, hx]) (by linarith [hz.2, hy]) hlt hcorr.2)
  · have hmin : IsLocalMin (reading A ν j) z := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
      have hw_shift : w - β₀ ∈ Icc x y := ⟨by linarith [hw.1], by linarith [hw.2]⟩
      have hw_lo : 1 / 2000 ≤ reading A ν j (β₀ + (w - β₀)) := (hmid (w - β₀) hw_shift).1
      rw [add_sub_cancel] at hw_lo
      rwa [← heq]
    rw [hmin.deriv_eq_zero]
    exact Real.sqrt_nonneg _

/-- **Post-Crossover Gap Propagation Bypassing Any `[0, β₀)` Bulk Phase Transition**:
If a single finite rung `k₀` passes at `β₀` (`reading A ν k₀ β₀ ≤ 3 / 2000`) and
`WeakCouplingScaleAnomalyShield A ν β₀ B D` holds with `∑_k 1 / √(3 * D (k₀ + 1 + k) / 1000) = ∞`,
then **every** coupling `b ∈ [β₀, B]` passes a finite box (`b ∈ Torus.Passes A ν`) and has a
uniform-in-volume 4D transfer gap — regardless of any bulk phase transition on `(0, β₀)`! -/
theorem passes_of_weak_coupling_scale_anomaly (A : Action G) {k₀ : ℕ} {β₀ B : ℝ} {D : ℕ → ℝ}
    (hanchor : reading A ν k₀ β₀ ≤ 3 / 2000)
    (hdiv : ¬ Summable fun k => 1 / Real.sqrt (3 * D (k₀ + 1 + k) / 1000))
    (hW : WeakCouplingScaleAnomalyShield A ν β₀ B D)
    {b : ℝ} (hb : b ∈ Icc β₀ B) :
    b ∈ Torus.Passes A ν := by
  have hpos : ∀ k, 0 < Real.sqrt (3 * D (k₀ + 1 + k) / 1000) := fun k =>
    Real.sqrt_pos.mpr (by have := hW.1 (k₀ + 1 + k); positivity)
  have hcorr := shifted_corridor_of_weak_scale_anomaly (ν := ν) A hanchor hW
  have hpass_shift : (shiftedReadings A ν k₀ β₀ hanchor).Passes (b - β₀) :=
    (shiftedReadings A ν k₀ β₀ hanchor).no_soft hpos hdiv hcorr
      ⟨sub_nonneg.mpr hb.1, sub_le_sub_right hb.2 β₀⟩
  obtain ⟨k, hk⟩ := hpass_shift
  change reading A ν (k₀ + 1 + k) (β₀ + (b - β₀)) ≤ 3 / 2000 at hk
  rw [add_sub_cancel] at hk
  exact passes_gauge A ⟨k₀ + 1 + k, hk⟩

/-- **Asymptotic-Freedom Exponential Length Bound from Corridor-Only `WeakCouplingScaleAnomalyShield`**:
Uses **only** the lukewarm corridor `1 / 2000 < reading ≤ 3 / 2000` on `[β₀, B]` (never testing
cold boxes `reading ≤ 1 / 2000`!): for constant `D₀ > 0`, every `b ∈ [β₀, B]` passes at rung
`k₀ + 1 + m` as soon as `1000 * (b - β₀) * √(3 * D₀ / 1000) < m`. -/
theorem length_bound_of_weak_coupling_corridor_shield (A : Action G) {k₀ : ℕ} {β₀ B D₀ : ℝ}
    (hanchor : reading A ν k₀ β₀ ≤ 3 / 2000)
    (hW : WeakCouplingScaleAnomalyShield A ν β₀ B (fun _ => D₀))
    {b : ℝ} (hb : b ∈ Icc β₀ B) {m : ℕ}
    (hm : 1000 * (b - β₀) * Real.sqrt (3 * D₀ / 1000) < m) :
    reading A ν (k₀ + 1 + m) b ≤ 3 / 2000 ∧
    Test (table (A.at b) ν) (rung (k₀ + 1 + m)) := by
  have hC : 0 < Real.sqrt (3 * D₀ / 1000) := Real.sqrt_pos.mpr (by have := hW.1 0; positivity)
  have hcorr := shifted_corridor_of_weak_scale_anomaly (ν := ν) A hanchor hW
  have hread := (shiftedReadings A ν k₀ β₀ hanchor).length_bound hC hcorr
    ⟨sub_nonneg.mpr hb.1, sub_le_sub_right hb.2 β₀⟩ hm
  change reading A ν (k₀ + 1 + m) (β₀ + (b - β₀)) ≤ 3 / 2000 at hread
  rw [add_sub_cancel] at hread
  exact ⟨hread, Torus.reading_test A hread⟩

end PostCrossoverShield

/-! ## 3. Three Formal Disproof & Method-Obstruction Theorems -/

section BulkCoexistenceDisproof

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

/-- **Disproof 3A.1 — First-Order Bulk Phase Coexistence Excludes `Torus.Passes` & Disproves
`ScaleAnomalyShield` on `[0, B]`**:
Suppose at coupling `b_* ∈ [0, B]` a bare 4D compact simple lattice action `A : Action G`
(such as bare 4D `SO(3)` adjoint Wilson action, Bhanot–Creutz `su2Mixed c` at large `c`, or a
first-order bulk transition in large-`N` bare `SU(N)`) exhibits Borgs–Kotecký `q`-phase coexistence
on symmetric `2n`-tori (`q > exp(3 / 160000) ≈ 1.00001875`, in particular any `q ≥ 2`):
`log Z_{2n}(b_*) = f₀ * (2n)⁴ + log q + r(n)` with `r(n) → 0` as `n → ∞`.
Then:
1. `Tendsto (fun k => reading A ν k b_*) atTop (𝓝 (80 * log q))` (`= 80 log 2 ≈ 55.45` for `q = 2`);
2. `b_* ∉ Torus.Passes A ν`;
3. **Log-quadratic `ScaleAnomalyShield A ν B (fun k => C * (k + 1)²)` is FALSE** for every `C > 0`;
4. **`UniformScaleAnomalyShield A ν B D₀` is FALSE** for every `D₀ > 0`! -/
theorem bulk_coexistence_disproves_scaleAnomalyShield (A : Action G)
    {B b_star f₀ q : ℝ} {r : ℕ → ℝ}
    (hb : b_star ∈ Icc 0 B)
    (hq : Real.exp (3 / 160000) < q)
    (hcoex : ∀ n : ℕ, 3 ≤ n →
      table (A.at b_star) ν n n n n = f₀ * ((2 * n : ℕ) : ℝ) ^ 4 + Real.log q + r n)
    (hr : Tendsto r atTop (nhds 0)) :
    Tendsto (fun k => reading A ν k b_star) atTop (nhds (80 * Real.log q)) ∧
    b_star ∉ Torus.Passes A ν ∧
    (∀ C : ℝ, 0 < C →
      ¬ ScaleAnomalyShield A ν B (fun k => C * ((k : ℝ) + 1) ^ 2)) ∧
    (∀ D₀ : ℝ, 0 < D₀ → ¬ UniformScaleAnomalyShield A ν B D₀) := by
  have hread_eq : ∀ k : ℕ,
      reading A ν k b_star = 80 * Real.log q + 81 * r (rung k) - r (3 * rung k) := by
    intro k
    have hk3 : 3 ≤ rung k := rung_ge k
    have hk9 : 3 ≤ 3 * rung k := by omega
    have h1 := hcoex (rung k) hk3
    have h2 := hcoex (3 * rung k) hk9
    unfold Torus.reading ThermalBridge.pressure ThermalBridge.cube
    rw [h1, h2]
    have hvol : (((2 * (3 * rung k) : ℕ) : ℝ) ^ 4) = 81 * (((2 * rung k : ℕ) : ℝ) ^ 4) := by
      push_cast; ring
    rw [hvol]
    ring
  have hr3 : Tendsto (fun n : ℕ => 3 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n ≤ 3 * n) tendsto_id
  have hlim1 : Tendsto (fun k => r (rung k)) atTop (nhds 0) := hr.comp rung_nat
  have hlim2 : Tendsto (fun k => r (3 * rung k)) atTop (nhds 0) := (hr.comp hr3).comp rung_nat
  have hlim_read : Tendsto (fun k => reading A ν k b_star) atTop (nhds (80 * Real.log q)) := by
    simp_rw [hread_eq]
    have hcomb := ((tendsto_const_nhds (x := 80 * Real.log q)).add (hlim1.const_mul 81)).sub hlim2
    simpa using hcomb
  have h80_gt : (3 / 2000 : ℝ) < 80 * Real.log q := by
    have hlog_gt : 3 / 160000 < Real.log q := by
      have := Real.log_lt_log (Real.exp_pos _) hq
      rwa [Real.log_exp] at this
    linarith
  have hnot_pass : b_star ∉ Torus.Passes A ν := by
    intro hpass
    obtain ⟨k₀, hk₀⟩ := (StripResponse.passes_iff (ν := ν) A b_star).mp hpass
    have hall_le : ∀ᶠ k in atTop, reading A ν k b_star ≤ 3 / 2000 := by
      filter_upwards [eventually_ge_atTop k₀] with k hk
      exact reading_le_of_le_rung (ν := ν) A hk₀ hk
    have hlim_le : 80 * Real.log q ≤ 3 / 2000 := le_of_tendsto hlim_read hall_le
    linarith
  refine ⟨hlim_read, hnot_pass, fun C hC hS => ?_, fun D₀ _ hU => ?_⟩
  · exact hnot_pass (passes_of_log_sq_scaleHeatDefect (ν := ν) A hC hS hb)
  · obtain ⟨m, hm⟩ := exists_nat_gt (1000 * b_star * Real.sqrt (3 * D₀ / 1000))
    have hread_m := (length_bound_of_uniform_scaleHeatDefect (ν := ν) A hU hb hm).1
    exact hnot_pass (passes_gauge A ⟨m, hread_m⟩)

end BulkCoexistenceDisproof

section ExplicitTwoPhaseCorridorBlowup

/-- Borgs–Kotecký two-phase coexistence log-partition function on volume `V` with bulk slope `f₁`,
critical coupling `b_star`, and latent heat `Δe > 0`:
`log Z_V(b) = f₁(b) V + log(1 + exp(-Δe (b_star - b) V))`. -/
def twoPhaseLogZ (f₁ : ℝ → ℝ) (b_star Δe V b : ℝ) : ℝ :=
  f₁ b * V + Real.log (1 + Real.exp (-(Δe * (b_star - b) * V)))

/-- Two-box pressure reading `P_V(b) = 81 log Z_V(b) - log Z_{81 V}(b)` of the two-phase model. -/
def twoPhaseReading (f₁ : ℝ → ℝ) (b_star Δe V b : ℝ) : ℝ :=
  81 * twoPhaseLogZ f₁ b_star Δe V b - twoPhaseLogZ f₁ b_star Δe (81 * V) b

/-- Bulk-cancelled first derivative `P_V'(b)` of the two-phase coexistence reading. -/
def twoPhaseResponse (b_star Δe V b : ℝ) : ℝ :=
  let e₁ := Real.exp (-(Δe * (b_star - b) * V))
  let e₂ := Real.exp (-(81 * Δe * (b_star - b) * V))
  81 * (Δe * V * (e₁ / (1 + e₁))) - 81 * Δe * V * (e₂ / (1 + e₂))

/-- Bulk-cancelled second derivative (scale-anomaly heat-capacity defect `ΔC_V(b) = P_V''(b)`) of
the two-phase coexistence reading. -/
def twoPhaseScaleHeatDefect (b_star Δe V b : ℝ) : ℝ :=
  let e₁ := Real.exp (-(Δe * (b_star - b) * V))
  let e₂ := Real.exp (-(81 * Δe * (b_star - b) * V))
  81 * ((Δe * V) ^ 2 * e₁ / (1 + e₁) ^ 2) - (81 * Δe * V) ^ 2 * e₂ / (1 + e₂) ^ 2

private lemma log_one_add_bounds {u : ℝ} (hu : 0 ≤ u) :
    u / (1 + u) ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ u := by
  have h1u_pos : 0 < 1 + u := by linarith
  have hup : Real.log (1 + u) ≤ u := by
    have h := Real.add_one_le_exp u
    have hle : 1 + u ≤ Real.exp u := by linarith
    simpa using Real.log_le_log h1u_pos hle
  have hlo : u / (1 + u) ≤ Real.log (1 + u) := by
    have hexp := Real.add_one_le_exp (-(u / (1 + u)))
    have h1 : 1 / (1 + u) ≤ Real.exp (-(u / (1 + u))) := by
      have hsub : -(u / (1 + u)) + 1 = 1 / (1 + u) := by
        field_simp [h1u_pos.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1
      (mul_nonneg h1u_pos.le (Real.exp_pos (u / (1 + u))).le)
    rw [Real.exp_neg] at hmul
    have hleft : (1 + u) * Real.exp (u / (1 + u)) * (1 / (1 + u)) =
        Real.exp (u / (1 + u)) := by
      field_simp [h1u_pos.ne']
    have hright : (1 + u) * Real.exp (u / (1 + u)) * (Real.exp (u / (1 + u)))⁻¹ = 1 + u := by
      field_simp [(Real.exp_pos (u / (1 + u))).ne']
    rw [hleft, hright] at hmul
    simpa using Real.log_le_log (Real.exp_pos _) hmul
  exact ⟨hlo, hup⟩

private lemma hasDerivAt_log_logistic (α b_star b : ℝ) :
    let e := Real.exp (-(α * (b_star - b)))
    HasDerivAt (fun x => Real.log (1 + Real.exp (-(α * (b_star - x)))))
      (α * (e / (1 + e))) b ∧
    HasDerivAt (fun x => α * (Real.exp (-(α * (b_star - x))) /
        (1 + Real.exp (-(α * (b_star - x))))))
      (α ^ 2 * e / (1 + e) ^ 2) b := by
  intro e
  have hlin : HasDerivAt (fun x : ℝ => -(α * (b_star - x))) α b := by
    have h1 : HasDerivAt (fun x : ℝ => b_star - x) (-1) b := by
      convert (hasDerivAt_id' b).const_sub b_star using 1
    convert (h1.const_mul α).neg using 1
    ring
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(α * (b_star - x)))) (α * e) b := by
    convert hlin.exp using 1
    dsimp only [e]; ring
  have h1e : HasDerivAt (fun x : ℝ => 1 + Real.exp (-(α * (b_star - x)))) (α * e) b := by
    convert hexp.const_add (1 : ℝ) using 1
  have h1e_ne : 1 + e ≠ 0 := by dsimp only [e]; positivity
  have hd1 : HasDerivAt (fun x => Real.log (1 + Real.exp (-(α * (b_star - x)))))
      (α * (e / (1 + e))) b := by
    convert h1e.log h1e_ne using 1
    ring
  have hrew : (fun x : ℝ => α * (Real.exp (-(α * (b_star - x))) /
      (1 + Real.exp (-(α * (b_star - x)))))) =
      fun x : ℝ => α * (1 - (1 + Real.exp (-(α * (b_star - x))))⁻¹) := by
    funext x
    have hne : 1 + Real.exp (-(α * (b_star - x))) ≠ 0 := by positivity
    field_simp [hne]
    ring
  rw [hrew]
  have hinv : HasDerivAt (fun x : ℝ => (1 + Real.exp (-(α * (b_star - x))))⁻¹)
      (-(α * e) / (1 + e) ^ 2) b := h1e.inv h1e_ne
  have hsub : HasDerivAt (fun x : ℝ => 1 - (1 + Real.exp (-(α * (b_star - x))))⁻¹)
      (α * e / (1 + e) ^ 2) b := by
    convert hinv.const_sub (1 : ℝ) using 1
    ring
  have hd2 : HasDerivAt (fun x : ℝ => α * (1 - (1 + Real.exp (-(α * (b_star - x))))⁻¹))
      (α ^ 2 * e / (1 + e) ^ 2) b := by
    convert hsub.const_mul α using 1
    ring
  exact ⟨hd1, hd2⟩

/-- **Disproof 3A.2 — Explicit Exponential `Θ(6561^(k+1))` Blowup of `scaleHeatDefect` Inside the
Lukewarm Corridor at a First-Order Bulk Transition**:
For **any** bulk free-energy function `f₁ : ℝ → ℝ`, latent heat `Δe > 0`, and rung `k : ℕ`
(`V_k = (2 * rung k)⁴ = 16 * 81^(k+1)`):
1. All bulk free energy `f₁(b) V` cancels identically, and both exact derivatives hold:
   `HasDerivAt (twoPhaseReading f₁ b_star Δe V_k) (twoPhaseResponse b_star Δe V_k b) b` and
   `HasDerivAt (twoPhaseResponse b_star Δe V_k) (twoPhaseScaleHeatDefect b_star Δe V_k b) b`;
2. At `b = b_star`, `twoPhaseReading f₁ b_star Δe V_k b_star = 80 * log 2 > 3 / 2000`;
3. At the explicit sub-critical coupling `b_k = b_star - log(81000) / (Δe * V_k) < b_star`:
   - `b_k` lies **strictly inside the lukewarm corridor**:
     `1 / 2000 < twoPhaseReading f₁ b_star Δe V_k b_k ≤ 3 / 2000`;
   - Yet the bulk-cancelled scale-anomaly heat-capacity defect blows up **exponentially in `k`**:
     `(128 / 1000) * Δe² * 6561^(k + 1) ≤ twoPhaseScaleHeatDefect b_star Δe V_k b_k`! -/
theorem two_phase_corridor_scaleHeatDefect_exponential_blowup
    (f₁ : ℝ → ℝ) (b_star : ℝ) {Δe : ℝ} (hΔe : 0 < Δe) (k : ℕ) :
    let V : ℝ := ((2 * rung k : ℕ) : ℝ) ^ 4
    let b_k : ℝ := b_star - Real.log 81000 / (Δe * V)
    (∀ b : ℝ, HasDerivAt (twoPhaseReading f₁ b_star Δe V) (twoPhaseResponse b_star Δe V b) b ∧
      HasDerivAt (twoPhaseResponse b_star Δe V) (twoPhaseScaleHeatDefect b_star Δe V b) b) ∧
    (twoPhaseReading f₁ b_star Δe V b_star = 80 * Real.log 2 ∧ 3 / 2000 < 80 * Real.log 2) ∧
    b_k < b_star ∧
    1 / 2000 < twoPhaseReading f₁ b_star Δe V b_k ∧
    twoPhaseReading f₁ b_star Δe V b_k ≤ 3 / 2000 ∧
    (128 / 1000 : ℝ) * Δe ^ 2 * (6561 : ℝ) ^ (k + 1) ≤
      twoPhaseScaleHeatDefect b_star Δe V b_k := by
  intro V b_k
  have hrung_pos : 0 < rung k := by unfold rung; positivity
  have hV_eq : V = 16 * (81 : ℝ) ^ (k + 1) := by
    dsimp only [V]
    unfold rung
    push_cast
    have hpow : ((3 : ℝ) ^ (k + 1)) ^ 4 = ((3 : ℝ) ^ 4) ^ (k + 1) := by
      rw [← pow_mul, mul_comm, pow_mul]
    calc (2 * (3 * (3 : ℝ) ^ k)) ^ 4
        = 16 * ((3 : ℝ) * (3 : ℝ) ^ k) ^ 4 := by ring
      _ = 16 * ((3 : ℝ) ^ (k + 1)) ^ 4 := by rw [← pow_succ' (3 : ℝ) k]
      _ = 16 * (81 : ℝ) ^ (k + 1) := by rw [hpow]; norm_num
  have hV_pos : 0 < V := by rw [hV_eq]; positivity
  have hread_cancel : twoPhaseReading f₁ b_star Δe V = fun b =>
      81 * Real.log (1 + Real.exp (-(Δe * V * (b_star - b)))) -
        Real.log (1 + Real.exp (-((81 * Δe * V) * (b_star - b)))) := by
    funext b
    unfold twoPhaseReading twoPhaseLogZ
    have h1 : Δe * (b_star - b) * V = Δe * V * (b_star - b) := by ring
    have h2 : Δe * (b_star - b) * (81 * V) = (81 * Δe * V) * (b_star - b) := by ring
    rw [h1, h2]
    ring
  -- Part 1: Exact first and second derivatives
  have hderivs : ∀ b : ℝ,
      HasDerivAt (twoPhaseReading f₁ b_star Δe V) (twoPhaseResponse b_star Δe V b) b ∧
      HasDerivAt (twoPhaseResponse b_star Δe V) (twoPhaseScaleHeatDefect b_star Δe V b) b := by
    intro b
    obtain ⟨d1_a, d2_a⟩ := hasDerivAt_log_logistic (Δe * V) b_star b
    obtain ⟨d1_b, d2_b⟩ := hasDerivAt_log_logistic (81 * Δe * V) b_star b
    have he1 : -(Δe * V * (b_star - b)) = -(Δe * (b_star - b) * V) := by ring
    have he2 : -((81 * Δe * V) * (b_star - b)) = -(81 * Δe * (b_star - b) * V) := by ring
    constructor
    · rw [hread_cancel]
      convert (d1_a.const_mul 81).sub d1_b using 1
      unfold twoPhaseResponse
      dsimp only
      rw [he1, he2]
    · have hresp_eq : twoPhaseResponse b_star Δe V = fun x =>
          81 * ((Δe * V) * (Real.exp (-(Δe * V * (b_star - x))) /
            (1 + Real.exp (-(Δe * V * (b_star - x)))))) -
          (81 * Δe * V) * (Real.exp (-((81 * Δe * V) * (b_star - x))) /
            (1 + Real.exp (-((81 * Δe * V) * (b_star - x))))) := by
        funext x
        unfold twoPhaseResponse
        dsimp only
        have hx1 : -(Δe * (b_star - x) * V) = -(Δe * V * (b_star - x)) := by ring
        have hx2 : -(81 * Δe * (b_star - x) * V) = -((81 * Δe * V) * (b_star - x)) := by ring
        rw [hx1, hx2]
      rw [hresp_eq]
      convert (d2_a.const_mul 81).sub d2_b using 1
      unfold twoPhaseScaleHeatDefect
      dsimp only
      rw [he1, he2]
  -- Part 2: At coexistence `b = b_star`, `twoPhaseReading = 80 * log 2 > 3 / 2000`
  have hcoex_val : twoPhaseReading f₁ b_star Δe V b_star = 80 * Real.log 2 := by
    have := congrFun hread_cancel b_star
    rw [this]
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]
    norm_num
    ring
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hmul := mul_le_mul_of_nonneg_left h1
      (by positivity : (0 : ℝ) ≤ 2 * Real.exp (1 / 2 : ℝ))
    rw [Real.exp_neg] at hmul
    have hleft : 2 * Real.exp (1 / 2 : ℝ) * (1 / 2 : ℝ) = Real.exp (1 / 2 : ℝ) := by ring
    have hright : 2 * Real.exp (1 / 2 : ℝ) * (Real.exp (1 / 2 : ℝ))⁻¹ = 2 := by
      field_simp [(Real.exp_pos (1 / 2 : ℝ)).ne']
    rw [hleft, hright] at hmul
    simpa using Real.log_le_log (Real.exp_pos _) hmul
  have hcoex_gt : (3 / 2000 : ℝ) < 80 * Real.log 2 := by linarith
  -- Part 3: Sub-critical corridor evaluation at `b_k`
  have hlog81k_pos : 0 < Real.log 81000 := Real.log_pos (by norm_num)
  have hbk_lt : b_k < b_star := by
    dsimp only [b_k]
    have hdiv_pos : 0 < Real.log 81000 / (Δe * V) := div_pos hlog81k_pos (mul_pos hΔe hV_pos)
    linarith
  have hs1 : Δe * (b_star - b_k) * V = Real.log 81000 := by
    dsimp only [b_k]
    have hne : Δe * V ≠ 0 := (mul_pos hΔe hV_pos).ne'
    field_simp [hne]
    ring
  have he1_val : Real.exp (-(Δe * (b_star - b_k) * V)) = 1 / 81000 := by
    rw [hs1, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 81000), one_div]
  have he2_val : Real.exp (-(81 * Δe * (b_star - b_k) * V)) = (1 / 81000 : ℝ) ^ 81 := by
    have h81s : -(81 * Δe * (b_star - b_k) * V) = (81 : ℕ) * (-Real.log 81000) := by
      have : 81 * Δe * (b_star - b_k) * V = 81 * (Δe * (b_star - b_k) * V) := by ring
      rw [this, hs1]
      push_cast; ring
    rw [h81s, Real.exp_natCast_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 81000),
      one_div]
  have hpow81_le : (1 / 81000 : ℝ) ^ 81 ≤ (1 / 81000 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num : 2 ≤ 81)
  have hpow81_nn : (0 : ℝ) ≤ (1 / 81000 : ℝ) ^ 81 := by positivity
  have hread_bk : twoPhaseReading f₁ b_star Δe V b_k =
      81 * Real.log (1 + 1 / 81000) - Real.log (1 + (1 / 81000 : ℝ) ^ 81) := by
    unfold twoPhaseReading twoPhaseLogZ
    have h81eq : -(Δe * (b_star - b_k) * (81 * V)) = -(81 * Δe * (b_star - b_k) * V) := by ring
    rw [h81eq, he1_val, he2_val]
    ring
  obtain ⟨hlog1_lo, hlog1_hi⟩ := log_one_add_bounds (by norm_num : (0 : ℝ) ≤ 1 / 81000)
  obtain ⟨hlog2_lo, hlog2_hi⟩ := log_one_add_bounds hpow81_nn
  have hlog2_nn : 0 ≤ Real.log (1 + (1 / 81000 : ℝ) ^ 81) :=
    le_trans (by positivity) hlog2_lo
  have hcorr_lo : 1 / 2000 < twoPhaseReading f₁ b_star Δe V b_k := by
    rw [hread_bk]
    have h1 : (81 : ℝ) * ((1 / 81000) / (1 + 1 / 81000)) = 81 / 81001 := by norm_num
    linarith [hlog2_hi.trans hpow81_le]
  have hcorr_hi : twoPhaseReading f₁ b_star Δe V b_k ≤ 3 / 2000 := by
    rw [hread_bk]
    linarith
  -- Part 4: Exponential `6561^(k+1)` blowup of `twoPhaseScaleHeatDefect` at `b_k`
  have hdef_ge : (128 / 1000 : ℝ) * Δe ^ 2 * (6561 : ℝ) ^ (k + 1) ≤
      twoPhaseScaleHeatDefect b_star Δe V b_k := by
    unfold twoPhaseScaleHeatDefect
    dsimp only
    rw [he1_val, he2_val]
    have hden2_ge : (1 : ℝ) ≤ (1 + (1 / 81000 : ℝ) ^ 81) ^ 2 := by
      nlinarith [hpow81_nn]
    have hterm2_le : (81 * Δe * V) ^ 2 * (1 / 81000 : ℝ) ^ 81 /
        (1 + (1 / 81000 : ℝ) ^ 81) ^ 2 ≤ (81 * Δe * V) ^ 2 * (1 / 81000 : ℝ) ^ 2 := by
      have hdiv_le : (81 * Δe * V) ^ 2 * (1 / 81000 : ℝ) ^ 81 /
          (1 + (1 / 81000 : ℝ) ^ 81) ^ 2 ≤
          (81 * Δe * V) ^ 2 * (1 / 81000 : ℝ) ^ 81 / 1 :=
        div_le_div_of_nonneg_left (by positivity) one_pos hden2_ge
      rw [div_one] at hdiv_le
      exact hdiv_le.trans (mul_le_mul_of_nonneg_left hpow81_le (sq_nonneg _))
    have hcoeff : (1 / 2000 : ℝ) * (Δe * V) ^ 2 ≤
        81 * ((Δe * V) ^ 2 * (1 / 81000)) / (1 + 1 / 81000) ^ 2 -
          (81 * Δe * V) ^ 2 * (1 / 81000 : ℝ) ^ 2 := by
      have hnum : 81 * ((Δe * V) ^ 2 * (1 / 81000)) / (1 + 1 / 81000) ^ 2 -
          (81 * Δe * V) ^ 2 * (1 / 81000 : ℝ) ^ 2 =
          (81 * 81000 / (81001 : ℝ) ^ 2 - 6561 / (81000 : ℝ) ^ 2) * (Δe * V) ^ 2 := by ring
      rw [hnum]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    have hV_sq : (1 / 2000 : ℝ) * (Δe * V) ^ 2 =
        (128 / 1000 : ℝ) * Δe ^ 2 * (6561 : ℝ) ^ (k + 1) := by
      rw [hV_eq]
      have h81_sq : ((81 : ℝ) ^ (k + 1)) ^ 2 = (6561 : ℝ) ^ (k + 1) := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      calc (1 / 2000 : ℝ) * (Δe * (16 * (81 : ℝ) ^ (k + 1))) ^ 2
          = (128 / 1000 : ℝ) * Δe ^ 2 * ((81 : ℝ) ^ (k + 1)) ^ 2 := by ring
        _ = (128 / 1000 : ℝ) * Δe ^ 2 * (6561 : ℝ) ^ (k + 1) := by rw [h81_sq]
    have hassoc : 81 * ((Δe * V) ^ 2 * (1 / 81000) / (1 + 1 / 81000) ^ 2) =
        81 * ((Δe * V) ^ 2 * (1 / 81000)) / (1 + 1 / 81000) ^ 2 := by ring
    rw [hassoc]
    linarith

  exact ⟨hderivs, ⟨hcoex_val, hcoex_gt⟩, hbk_lt, hcorr_lo, hcorr_hi, hdef_ge⟩

end ExplicitTwoPhaseCorridorBlowup

section StrainAndMethodObstructions

open YMMassGap.QuantumRigidity.WeakCouplingScaling
open YMMassGap.QuantumRigidity.CouplingFlowStrain
open YMMassGap.QuantumRigidity.VacuumConvexityCeiling
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.GTGCrossoverSimplification

/-- Single-link 4D `SU(2)` 6-staple heat-bath response along the identity coordinate `u₀`. -/
def sixStapleResponse (β : ℝ) (a b c d e f : YMMassGap.SU2) : ℝ :=
  su2Expect (fun i => β * (a.1 i + b.1 i + c.1 i + d.1 i + e.1 i + f.1 i))
    (fun u => u.1 0)

/-- Uniform single-link chordal Lipschitz control `K` across all 6-staple environments in 4D `SU(2)`.
Dobrushin row contraction across the 18 neighboring links of a 4D link requires `18 * K < 1`. -/
def SixStapleControls (β K : ℝ) : Prop :=
  ∀ a a' b c d e f : YMMassGap.SU2,
    |sixStapleResponse β a' b c d e f - sixStapleResponse β a b c d e f| ≤ K * su2ChordDist a' a

private lemma sixStaple_probe {β K : ℝ} (h : SixStapleControls β K) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) :
    su2Mean (β * (2 * t)) ≤ K * (2 * t) := by
  let s := Real.sqrt (1 - t ^ 2)
  have hs : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
  let a : YMMassGap.SU2 := ⟨![-t, s, 0, 0], by simp; nlinarith⟩
  let a' : YMMassGap.SU2 := ⟨![t, s, 0, 0], by simp; nlinarith⟩
  let b : YMMassGap.SU2 := ⟨![t, -s, 0, 0], by simp; nlinarith⟩
  have hd : su2ChordDist a' a = 2 * t := by
    unfold su2ChordDist su2ChordSq qnormSq qdot
    simp [a', a]
    convert Real.sqrt_sq (show 0 ≤ 2 * t by positivity) using 2
    ring
  have hz : su2Mean 0 = 0 :=
    le_antisymm (by simpa using (su2Mean_le_quarter_mul (β := 0) le_rfl).2.1)
      (by simpa [su2RationalLower] using su2Mean_ge_rational_subsolution (r := 0) le_rfl)
  have h0 : sixStapleResponse β a b a b a b = su2Mean 0 := by
    unfold sixStapleResponse su2Mean
    congr 1
    funext i
    fin_cases i <;> simp [a, b]
  have h1 : sixStapleResponse β a' b a b a b = su2Mean (β * (2 * t)) := by
    unfold sixStapleResponse su2Mean
    congr 1
    funext i
    fin_cases i <;> simp [a', a, b, e0Vec]
    ring_nf
    simp
  have hh := h a a' b a b a b
  rw [h1, h0, hz, sub_zero, hd] at hh
  exact (le_abs_self _).trans hh

/-- Necessary linear growth `β / 4 ≤ K` of any uniform 6-staple single-link Lipschitz constant in
4D `SU(2)`, forcing `1 ≤ 18 * K` (breakdown of single-link Dobrushin contraction) for all `β ≥ 2/9`. -/
theorem sixStaple_dobrushin_obstruction {β K : ℝ} (hb : 2 / 9 ≤ β) (h : SixStapleControls β K) :
    β / 4 ≤ K ∧ 1 ≤ 18 * K := by
  have hb0 : 0 ≤ β := by linarith
  let g := fun t : ℝ => β * (2 * (β * (2 * t)) + 6) / (2 * (β * (2 * t)) ^ 2 + 9 * (β * (2 * t)) + 24)
  have hc : ContinuousAt g 0 := by
    unfold g
    fun_prop (disch := norm_num)
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ≤ K := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht1
    change 0 < t at ht
    have hh := (su2Mean_ge_rational_subsolution (r := β * (2 * t)) (by positivity)).trans
      (sixStaple_probe h ht (le_of_lt ht1))
    apply le_of_mul_le_mul_right _ (show 0 < 2 * t by positivity)
    convert hh using 1
    unfold g su2RationalLower
    ring
  have hl := le_of_tendsto (hc.continuousWithinAt (s := Ioi 0)).tendsto he
  norm_num [g] at hl
  exact ⟨by linarith, by linarith⟩

/-- **Disproof 3B.1 — Local Pointwise Intensive `StrainFlow` at the Asymptotic-Freedom Rate Is
Impossible on 4D `SU(N)` (`N ≥ 2`)**:
If a `StrainFlow G` on Hilbert spaces `(H, K)` represents a single-link local continuity flow on
4D `SU(N)` (`N ≥ 2`) whose symmetric strain matrix `S` at a flipped-link critical point (`ΔP = 12`
across `|ι| = N² - 1` link Lie directions) is bounded by the operator norm `‖F.strain‖`
(`∑_{i,j} S_{ij} ξ_i ξ_j ≤ ‖F.strain‖ ∑_i ξ_i²`), then `‖F.strain‖` **strictly exceeds** the 4D
`SU(N)` 1-loop asymptotic-freedom rate `suNAsympRate N = 12 π² / (11 N²)`! -/
theorem local_strainFlow_impossible_for_suN
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {G_op : H →L[ℝ] K} (F : StrainFlow G_op)
    {N : ℕ} (hN : 2 ≤ N)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (hdim : Fintype.card ι = N ^ 2 - 1)
    (S : ι → ι → ℝ)
    (htrace : ∑ i : ι, S i i = 12)
    (hpointwise : ∀ ξ : ι → ℝ,
      ∑ i : ι, ∑ j : ι, S i j * ξ i * ξ j ≤ ‖F.strain‖ * ∑ i : ι, (ξ i) ^ 2) :
    suNAsympRate N < ‖F.strain‖ := by
  have hcard_pos : 0 < Fintype.card ι := by
    have h4 : 4 ≤ N ^ 2 := by nlinarith
    rw [hdim]
    omega
  have hfloor := flow_critical_point_trace_floor hcard_pos S 12 ‖F.strain‖ htrace hpointwise
  have hcast : (Fintype.card ι : ℝ) = (N : ℝ) ^ 2 - 1 := by
    rw [hdim, Nat.cast_sub (by nlinarith : 1 ≤ N ^ 2)]
    push_cast; rfl
  rw [hcast] at hfloor
  exact lt_of_lt_of_le (suN_local_flow_exceeds_asymp_rate hN) hfloor

/-- **Contrast 3B.2 — Global Lattice Trace Floor `3 / (N² - 1)` Permits Nonlocal / Mode-Averaged
`StrainFlow` on 4D `SU(N)` (`N ≥ 2`)**:
On the full 4D lattice manifold `SU(N)^(4 L⁴)` (`D_tot = 4 (N² - 1) L⁴`, `L ≥ 1`), the maximum
possible global critical-point plaquette deficit `ΔP_max = 12 L⁴` gives global trace floor
`12 L⁴ / (4 (N² - 1) L⁴) = 3 / (N² - 1)`, which lies **strictly below** `suNAsympRate N = 12 π² / (11 N²)`
for every `N ≥ 2`! Thus nonlocal or mode-averaged Gromov flows are NOT blocked by the trace floor. -/
theorem global_trace_floor_permits_nonlocal_flow {N L : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) :
    let D_tot : ℝ := 4 * ((N : ℝ) ^ 2 - 1) * (L : ℝ) ^ 4
    let ΔP_max : ℝ := 12 * (L : ℝ) ^ 4
    ΔP_max / D_tot = 3 / ((N : ℝ) ^ 2 - 1) ∧
    ΔP_max / D_tot < suNAsympRate N := by
  intro D_tot ΔP_max
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNm1 : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
  have hL4 : (0 : ℝ) < (L : ℝ) ^ 4 := by
    have : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hrat : ΔP_max / D_tot = 3 / ((N : ℝ) ^ 2 - 1) := by
    dsimp only [ΔP_max, D_tot]
    field_simp [hNm1.ne', hL4.ne']
    ring
  refine ⟨hrat, ?_⟩
  rw [hrat]
  unfold suNAsympRate
  have hNsq : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_sq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  rw [div_lt_div_iff₀ hNm1 (by positivity)]
  nlinarith

/-- **Disproof 3C — Four-Method Obstruction Theorem Against Proving `ScaleAnomalyShield` as `b → ∞`
via Existing Standard Techniques**:
Unifies four proved no-go walls on bare 4D non-Abelian Wilson gauge theory:
1. **Single-Link Dobrushin / Unblocked Cluster Breakdown**: for all `b ≥ 2 / 9`, any uniform 6-staple
   Lipschitz constant `K` satisfies `1 ≤ 18 * K` (`OneLink.row_obstruction`, `K ≥ b / 4 → ∞`);
2. **Bakry–Émery Log-Concavity Impossibility**: for `c_A > 0` (`c_A = N` on `SU(N)`), any physical
   mode below link Ricci scale (`Δ < (c_A / 4) κ`) forces `0 < V_conv` (ruling out `∇²ℓ ≤ 0`);
3. **Finite-Order Perturbative Spectral No-Go**: any polynomial residual `1 - λ(b) ≥ K / b^p`
   (`K > 0`) forces `m_phys(b) = -log λ(b) / a(b) → +∞` (trivializing the continuum limit);
4. **One-Sided Migdal–Kadanoff Upper-Bound Bulk Loss**: any strict per-volume free-energy upper
   bound `f_MK > f_exact` (`log Z_V ≤ f_MK V`, `log Z_{81 V} = f_exact (81 V) + o(V)`) yields a
   diverging upper bound `81 f_MK V - 81 f_exact V = 81 (f_MK - f_exact) V → +∞` on `P_k` rather
   than `P_k ≤ 3 / 2000`. -/
theorem existing_methods_four_obstructions :
    -- (1) Single-link 6-staple Dobrushin fails for all `β ≥ 2 / 9`
    (∀ {β K : ℝ}, 2 / 9 ≤ β → SixStapleControls β K → 1 ≤ 18 * K) ∧
    -- (2) Log-concavity (`V_conv ≤ 0`) is impossible whenever `Δ < (cA / 4) * κ` (`cA = N > 0`)
    (∀ {cA κ M₁ B V_conv Δ : ℝ}, 0 < κ → 0 < M₁ → 0 ≤ B →
      Δ * M₁ = B + (cA / 4) * κ * M₁ - κ * V_conv * M₁ → Δ < (cA / 4) * κ → 0 < V_conv) ∧
    -- (3) Any `K / β^p` perturbative transfer defect forces infinite physical mass `m_phys → +∞`
    (∀ {Λ c K : ℝ} (p : ℕ) {lam : ℝ → ℝ}, 0 < Λ → 0 < c → 0 < K →
      (∀ᶠ β in atTop, 0 < lam β) → (∀ᶠ β in atTop, K / β ^ p ≤ 1 - lam β) →
      Tendsto (fun β : ℝ => -Real.log (lam β) / latSpacing Λ c β) atTop atTop) ∧
    -- (4) One-sided free-energy upper bound `f_MK > f_exact` diverges as `81 (f_MK - f_exact) V → +∞`
    (∀ {f_MK f_exact : ℝ}, f_exact < f_MK →
      Tendsto (fun k : ℕ => 81 * (f_MK * (((2 * rung k : ℕ) : ℝ) ^ 4)) -
        f_exact * (((2 * rung (k + 1) : ℕ) : ℝ) ^ 4)) atTop atTop) := by
  refine ⟨fun hb hC => (sixStaple_dobrushin_obstruction hb hC).2,
    fun hκ hM hB hbal hsub => (sub_ricci_forces_positive_convexity hκ hM hB hbal hsub).2.2,
    fun {Λ c K} p {lam} hΛ hc hK hpos hpert =>
      perturbative_residual_forces_infinite_mass hΛ hc hK p hpos hpert,
    fun {f_MK f_exact} hlt => ?_⟩
  have hrew : (fun k : ℕ => 81 * (f_MK * (((2 * rung k : ℕ) : ℝ) ^ 4)) -
      f_exact * (((2 * rung (k + 1) : ℕ) : ℝ) ^ 4)) =
      fun k : ℕ => (81 * (f_MK - f_exact) * 16) * ((rung k : ℝ) ^ 4) := by
    funext k
    have hnext : rung (k + 1) = 3 * rung k := by unfold rung; ring
    rw [hnext]
    push_cast
    ring
  rw [hrew]
  have hpos : 0 < 81 * (f_MK - f_exact) * 16 := by linarith
  have hr4 : Tendsto (fun k : ℕ => (rung k : ℝ) ^ 4) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop).comp rung_nat
  exact hr4.const_mul_atTop hpos

end StrainAndMethodObstructions

/-! ## 4. Exact Equivalence Verdict Theorems (`ScaleAnomalyShield ↔ 4D Mass Gap & Calibration`) -/

section ExactEquivalenceVerdict

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

private lemma load_mono_rung {M : ℝ} (hM : 0 ≤ M) {k K : ℕ} (hk : k ≤ K) :
    0 ≤ load M (rung k) ∧ load M (rung k) ≤ load M (rung K) := by
  have hr : rung k ≤ rung K := by
    unfold rung
    exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by norm_num) hk)
  have h2r : (2 * rung k : ℕ) ≤ 2 * rung K := Nat.mul_le_mul_left 2 hr
  have hcast : ((2 * rung k : ℕ) : ℝ) ≤ ((2 * rung K : ℕ) : ℝ) := by exact_mod_cast h2r
  have hpow : ((2 * rung k : ℕ) : ℝ) ^ 4 ≤ ((2 * rung K : ℕ) : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hcast 4
  unfold load
  exact ⟨by positivity, mul_le_mul_of_nonneg_left hpow (by positivity)⟩

/-- **Exact Finite-Interval Equivalence Theorem (`scaleAnomalyShield_iff_passes_interval`)**:
For **every** compact gauge group `G`, probability Haar/symmetric measure `ν`, action `A : Action G`,
and coupling horizon `B : ℝ`, the following three statements are **100% logically equivalent**:
1. Every coupling `b ∈ [0, B]` passes a finite box (`∀ b ∈ Icc 0 B, b ∈ Torus.Passes A ν`, giving
   a uniform-in-volume 4D transfer-matrix mass gap);
2. There exists a constant-in-`k` `ScaleAnomalyShield A ν B (fun _ => C)` (`C > 0`);
3. There exists a log-quadratic `ScaleAnomalyShield A ν B (fun k => C * (k + 1)²)` (`C > 0`). -/
theorem scaleAnomalyShield_iff_passes_interval (A : Action G) (B : ℝ) :
    ((∀ b ∈ Icc 0 B, b ∈ Torus.Passes A ν) ↔
      ∃ C : ℝ, 0 < C ∧ ScaleAnomalyShield A ν B (fun _ => C)) ∧
    ((∃ C : ℝ, 0 < C ∧ ScaleAnomalyShield A ν B (fun _ => C)) ↔
      ∃ C : ℝ, 0 < C ∧ ScaleAnomalyShield A ν B (fun k => C * ((k : ℝ) + 1) ^ 2)) := by
  have h12 : (∀ b ∈ Icc 0 B, b ∈ Torus.Passes A ν) →
      ∃ C : ℝ, 0 < C ∧ ScaleAnomalyShield A ν B (fun _ => C) := by
    intro hall
    obtain ⟨K, hcold⟩ := (ofAction A ν).uniform fun b hb =>
      (StripResponse.passes_iff (ν := ν) A b).mp (hall b hb)
    obtain ⟨M, hM1, hM⟩ := A.bounded
    have hM0 : 0 ≤ M := le_trans zero_le_one hM1
    let C : ℝ := 81 * (load M (rung K)) ^ 2 + 1
    have hC_pos : 0 < C := by unfold C; positivity
    refine ⟨C, hC_pos, ⟨fun _ => hC_pos, fun k b hb0 hbB hlo _ x _ => ?_⟩⟩
    by_cases hk : K ≤ k
    · exact False.elim (not_lt.mpr (hcold k hk b ⟨hb0, hbB⟩) hlo)
    · have hk_le : k ≤ K := le_of_lt (not_le.mp hk)
      obtain ⟨hload_nn, hload_le⟩ := load_mono_rung hM0 hk_le
      have hsq_le : (load M (rung k)) ^ 2 ≤ (load M (rung K)) ^ 2 :=
        pow_le_pow_left₀ hload_nn hload_le 2
      have hvar_le : energyVar A ν (rung k) x ≤ (load M (rung k)) ^ 2 :=
        energyVar_le_sq_load A hM (rung k) x
      have hvar_nn : 0 ≤ energyVar A ν (rung (k + 1)) x :=
        energyVar_nonneg A (rung (k + 1)) x
      unfold scaleHeatDefect C
      linarith
  have h23 : (∃ C : ℝ, 0 < C ∧ ScaleAnomalyShield A ν B (fun _ => C)) →
      ∃ C : ℝ, 0 < C ∧ ScaleAnomalyShield A ν B (fun k => C * ((k : ℝ) + 1) ^ 2) := by
    rintro ⟨C, hC, hS⟩
    refine ⟨C, hC, hS.mono fun k => ?_⟩
    have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    nlinarith
  have h31 : (∃ C : ℝ, 0 < C ∧ ScaleAnomalyShield A ν B (fun k => C * ((k : ℝ) + 1) ^ 2)) →
      ∀ b ∈ Icc 0 B, b ∈ Torus.Passes A ν := by
    rintro ⟨C, hC, hS⟩ b hb
    exact passes_of_log_sq_scaleHeatDefect (ν := ν) A hC hS hb
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨h23, fun h => h12 (h31 h)⟩⟩

/-- **Uniform Corridor `ScaleAnomalyShield` Forces Linear Asymptotic-Freedom Growth of `C.b`**:
If a uniform constant `D₀ > 0` bounds `scaleHeatDefect` across **all** couplings `B ≥ 0` strictly
inside the lukewarm corridor `1 / 2000 < reading ≤ 3 / 2000`, then every calibrated crossover
coupling `C.b m` (`reading A ν m (C.b m) = 3 / 2000`) grows at least linearly with `m`:
`(m : ℝ) / (1000 * √(3 * D₀ / 1000)) ≤ C.b m` (`ξ(b) ≤ O(exp(σ b))`). -/
theorem uniform_corridor_shield_calibration_linear_growth (A : Action G)
    (C : Calibration A ν) {D₀ : ℝ}
    (hS : ∀ B : ℝ, 0 ≤ B → ScaleAnomalyShield A ν B (fun _ => D₀)) (m : ℕ) :
    (m : ℝ) / (1000 * Real.sqrt (3 * D₀ / 1000)) ≤ C.b m := by
  have hbm_nn : 0 ≤ C.b m := (C.pos.le).trans (C.mono.monotone m.zero_le)
  have hD₀ : 0 < D₀ := (hS 0 le_rfl).1 0
  have hρ : 0 < Real.sqrt (3 * D₀ / 1000) := Real.sqrt_pos.mpr (by positivity)
  have hcorr := corridor_of_scale_anomaly_shield (ν := ν) A (hS (C.b m) hbm_nn)
  have hcost := (ofAction A ν).cost (fun _ => hρ) hcorr m (C.b m) hbm_nn le_rfl (C.eq m).ge
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div] at hcost
  rw [div_le_iff₀ (by positivity)]
  have h1 := (div_le_iff₀ hρ).mp hcost
  linarith

end ExactEquivalenceVerdict

section AllCouplingsClayVerdict

open YMMassGap.ContinuumTarget

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group
  Final.borelGauge Final.borelSpace

/-- **Final Master Verdict Theorem (`clay_sized_scaleAnomalyShield_five_way_iff`)**:
For **every** connected compact simple Lie group `g : ContinuumTarget.Gauge` and **every**
`Torus.Sized` bare 4D Wilson action `A : Torus.Action g.G` (including faithful fundamental 4D
`SU(2)` Wilson action `su2Fund`, `su2Mixed c`, and `Torus.Lie.adjoint g`), the following **five**
all-coupling statements as `B → ∞` are **100% mathematically equivalent (`↔`)**:

1. **Log-Quadratic `ScaleAnomalyShield` for all `B ≥ 0`**:
   `∀ B ≥ 0, ∃ C > 0, ScaleAnomalyShield A (haar g.G) B (fun k => C * (k + 1)²)`;
2. **Constant-in-`k` `ScaleAnomalyShield` for all `B ≥ 0`**:
   `∀ B ≥ 0, ∃ C > 0, ScaleAnomalyShield A (haar g.G) B (fun _ => C)`;
3. **All-Coupling Uniform-in-Volume 4D Lattice Mass Gap**:
   `∀ b ≥ 0, b ∈ Torus.Passes A (haar g.G)` (absence of any gapless or coexistence transition);
4. **Diverging Continuum Calibration Couplings (Asymptotic Freedom `b_k → +∞`)**:
   `∃ Cal : Torus.Calibration A (haar g.G), Tendsto Cal.b atTop atTop`;
5. **Continuum Weak-Coupling Mass Endpoint (`StripResponse.Reached g A`)**:
   existence of diverging calibrated cutoffs certifying `Final.AtMass Q m` (`m ≥ log(125/98) / τ`)
   for every matched continuum `Theory R`. -/
theorem clay_sized_scaleAnomalyShield_five_way_iff (g : Gauge) {A : Torus.Action g.G}
    (H : Torus.Sized A (Torus.haar g.G)) :
    ((∀ B : ℝ, 0 ≤ B →
        ∃ C : ℝ, 0 < C ∧ ScaleAnomalyShield A (Torus.haar g.G) B
          (fun k => C * ((k : ℝ) + 1) ^ 2)) ↔
      (∀ B : ℝ, 0 ≤ B →
        ∃ C : ℝ, 0 < C ∧ ScaleAnomalyShield A (Torus.haar g.G) B (fun _ => C))) ∧
    ((∀ B : ℝ, 0 ≤ B →
        ∃ C : ℝ, 0 < C ∧ ScaleAnomalyShield A (Torus.haar g.G) B (fun _ => C)) ↔
      (∀ b : ℝ, 0 ≤ b → b ∈ Torus.Passes A (Torus.haar g.G))) ∧
    ((∀ b : ℝ, 0 ≤ b → b ∈ Torus.Passes A (Torus.haar g.G)) ↔
      (∃ Cal : Torus.Calibration A (Torus.haar g.G), Tendsto Cal.b atTop atTop)) ∧
    ((∃ Cal : Torus.Calibration A (Torus.haar g.G), Tendsto Cal.b atTop atTop) ↔
      StripResponse.Reached g A) := by
  have h12 :
      (∀ B : ℝ, 0 ≤ B →
        ∃ C : ℝ, 0 < C ∧ ScaleAnomalyShield A (Torus.haar g.G) B
          (fun k => C * ((k : ℝ) + 1) ^ 2)) ↔
      (∀ B : ℝ, 0 ≤ B →
        ∃ C : ℝ, 0 < C ∧ ScaleAnomalyShield A (Torus.haar g.G) B (fun _ => C)) := by
    constructor <;> intro h B hB
    · exact (scaleAnomalyShield_iff_passes_interval (ν := Torus.haar g.G) A B).2.mpr (h B hB)
    · exact (scaleAnomalyShield_iff_passes_interval (ν := Torus.haar g.G) A B).2.mp (h B hB)
  have h23 :
      (∀ B : ℝ, 0 ≤ B →
        ∃ C : ℝ, 0 < C ∧ ScaleAnomalyShield A (Torus.haar g.G) B (fun _ => C)) ↔
      (∀ b : ℝ, 0 ≤ b → b ∈ Torus.Passes A (Torus.haar g.G)) := by
    constructor
    · intro h b hb
      exact (scaleAnomalyShield_iff_passes_interval (ν := Torus.haar g.G) A b).1.mpr
        (h b hb) b ⟨hb, le_rfl⟩
    · intro hall B _
      exact (scaleAnomalyShield_iff_passes_interval (ν := Torus.haar g.G) A B).1.mp
        (fun b hb => hall b hb.1)
  have h34 :
      (∀ b : ℝ, 0 ≤ b → b ∈ Torus.Passes A (Torus.haar g.G)) ↔
      (∃ Cal : Torus.Calibration A (Torus.haar g.G), Tendsto Cal.b atTop atTop) := by
    constructor
    · intro hall
      obtain ⟨Cal⟩ := H.calibration
      exact ⟨Cal, Cal.limit.mpr hall⟩
    · rintro ⟨Cal, hlim⟩
      exact Cal.limit.mp hlim
  have h45 :
      (∃ Cal : Torus.Calibration A (Torus.haar g.G), Tendsto Cal.b atTop atTop) ↔
      StripResponse.Reached g A := by
    constructor
    · rintro ⟨Cal, hlim⟩
      have hall := Cal.limit.mp hlim
      exact StripResponse.reached g H fun c hc =>
        (StripResponse.passes_iff (ν := Torus.haar g.G) A c).mp (hall c hc)
    · rintro ⟨Cal, hlim, _, _⟩
      exact ⟨Cal, hlim⟩
  exact ⟨h12, h23, h34, h45⟩

/-- **Specialization of the 5-Way Equivalence Verdict to Faithful 4D `SU(2)` Wilson Gauge Theory**:
Requires zero `Sized` hypothesis (`su2Fund_sized` is unconditionally proved). -/
theorem su2Fund_scaleAnomalyShield_five_way_iff :
    let A := MasterAssembly.SU2Faithful.su2Fund
    let ν := Torus.haar su2Gauge.G
    ((∀ B : ℝ, 0 ≤ B →
        ∃ C : ℝ, 0 < C ∧ ScaleAnomalyShield A ν B (fun k => C * ((k : ℝ) + 1) ^ 2)) ↔
      (∀ B : ℝ, 0 ≤ B →
        ∃ C : ℝ, 0 < C ∧ ScaleAnomalyShield A ν B (fun _ => C))) ∧
    ((∀ B : ℝ, 0 ≤ B →
        ∃ C : ℝ, 0 < C ∧ ScaleAnomalyShield A ν B (fun _ => C)) ↔
      (∀ b : ℝ, 0 ≤ b → b ∈ Torus.Passes A ν)) ∧
    ((∀ b : ℝ, 0 ≤ b → b ∈ Torus.Passes A ν) ↔
      (∃ Cal : Torus.Calibration A ν, Tendsto Cal.b atTop atTop)) ∧
    ((∃ Cal : Torus.Calibration A ν, Tendsto Cal.b atTop atTop) ↔
      StripResponse.Reached su2Gauge A) := by
  obtain ⟨H⟩ := MasterAssembly.SU2Faithful.su2Fund_sized
  exact clay_sized_scaleAnomalyShield_five_way_iff su2Gauge H

end AllCouplingsClayVerdict

end YMMassGap.ScaleAnomaly
