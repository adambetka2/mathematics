module

public import ym_mass_gap.rotation_shear.lattice_shear_reduction
public import ym_mass_gap.rotation_shear.lattice_hypercubic_geometry
public import ym_mass_gap.rotation_shear.noncircular_bridge
public import ym_mass_gap.rotation_shear.falsification
public import ym_mass_gap.nonabelian_rigidity.multiscale_rg_bridge
public import ym_mass_gap.master_assembly.contracts
public import ym_mass_gap.master_assembly.wall_contraction
public import ym_mass_gap.continuum_bridge.os_input

/-!
# Concrete 4D $SU(2)$ Lattice Clover Shear & Unified Campaign Bridges

Connects `ym_mass_gap.rotation_shear` (and its lattice generalizations in
`lattice_shear_reduction.lean` and `lattice_hypercubic_geometry.lean`) to the genuine
4D $SU(2)$ Wilson lattice model (`lattice/wilson4_d.lean`) and the full campaign machinery
(`NonabelianRigidity`, `MasterAssembly`, `ContinuumBridge`, `Final`):

1. **Concrete 4D $SU(2)$ Lattice Clover Field Strength & Shear Stress Tensor (`§1`)**:
   - Constructs the exact 4-leaf CCW lattice clover holonomies `cloverLeafPP`, `cloverLeafNP`,
     `cloverLeafNN`, `cloverLeafPN` on `Config4 L T`, the Lie-algebra (`su(2) ≅ ℝ³`) clover
     field strength `cloverField U x μ ν`, the off-diagonal **lattice clover shear stress
     tensor** `su2CloverShear U x k` (`T_{3k}^{\mathrm{clover}}(x)`), and the **lattice clover
     diagonal difference** `su2CloverDiagDiff U x μ ν` (`D_{μν}^{\mathrm{clover}}(x)`).
   - Proves **exact local $SU(2)$ gauge invariance** (`su2CloverShear_gauge_invariant`,
     `su2CloverDiagDiff_gauge_invariant`).
   - Proves **exact uniform pointwise bounds** (`abs_su2CloverShear_le_one : |T_{3k}| ≤ 1`,
     `abs_su2CloverDiagDiff_le : |D_{μν}| ≤ 3 / 2`).
   - Proves **exact odd parity under site-centered time reflection** (`su2CloverShear_timeReflect_odd`)
     via `wilson4_d.lean`'s `linkTimeReflect`, and deduces the **exact all-$\beta$, all-volume
     vanishing Wilson expectation** (`wilson4D_cloverShear_expect_zero`):
     `wilsonExpect4 L T β (fun U => su2CloverShear U x k) = 0` for ALL `L, T ≥ 1` and ALL `β : ℝ`!

2. **4D $SU(2)$ Otto–Reznikoff Strong-Coupling Lattice Shear Decay (`§2`)**:
   - `su2_strong_coupling_lattice_shear_smallMean`: wires localized lattice shear observables
     into `NonabelianRigidity.wilson4D_su2_cov_decay` throughout `0 < β < √3 / 9 ≈ 0.19245`,
     proving exponential decay `L^8 |S.cov F_0 G_k| → 0` and discharging `Axis.SmallMean`!
   - `birkhoff_projDiam_lattice_shear_smallMean`: for ANY compact gauge group `G`, vanishing
     slab projective diameters `D_k → 0` (decaying faster than `k^{-8}`) discharge `Axis.SmallMean`
     for centered lattice shear correlations via `MasterAssembly.measure_centered_corr_of_projDiam`.

3. **Universal 4D IR-CFT Shear Obstruction (`§3`)**:
   - Unifies PR #26's Maxwell/scalar falsification with `NonabelianRigidity.IRCFTObstruction`
     (Banks–Zaks + `N = 2` Seiberg–Witten): ANY 4D IR CFT with `c_IR > 0` (`c_IR / L^8 ≤ |S(L)|`)
     forces the scale-invariant shear floor `u(L) ≥ √c_IR > 0`, defeating `u(L₀ 2^k) → 0`,
     `Axis.SmallMean` (for `√c_IR > 1/10^25`), and `contractionConst < 1`!
   - `seiberg_witten_escapes_rotation_shear`: directly pairs `IRCFTObstruction.swD2`
     (`48 ε t^{-8}`) with the rotation-shear floor `u(L) ≥ √(48 ε) > 0` for every `ε > 0`.

4. **Unified `MasterAssembly` & `ContinuumBridge` Route-2 + Lattice Adapters (`§4`)**:
   - `route2ShearContract_of_rotationShearSystem`, `route2ShearContract_of_semigroup_character_tree`,
     and `route2ShearContract_of_lattice_16cell_shear`: construct `MasterAssembly.Route2ShearContract`
     directly from continuum rotation-shear, character-tree, and compact-group 16-cell lattice inputs.
   - `route2FlexibilityContract_of_gauss_vacuum_control` &
     `route2FlexibilityContract_of_local_magnetic_floor`: construct `MasterAssembly.Route2FlexibilityContract`
     directly from non-circular equal-time discharges (`noncircular_bridge.lean`).
   - `os_continuum_gap_implies_padded_shear_smallMean` & `multiscale_rg_implies_padded_shear_smallMean`:
     closes the full campaign loop between `ContinuumBridge.OSContinuumInput`,
     `NonabelianRigidity.multiscale_rg_continuum_mass_gap`, and `RotationShear.gapped_paddedOp_tendsto_zero`.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Real Topology Filter Finset
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.MasterAssembly
open YMMassGap.NonabelianRigidity YMMassGap.ContinuumBridge
open YMMassGap.Bending YMMassGap.Response YMMassGap.Vacuum YMMassGap.Vacuum.Assembly YMMassGap.Vacuum.Magnetic
open scoped YMMassGap.AxisContinuum RealInnerProductSpace

namespace YMMassGap.RotationShear

/-! ## 1. Concrete 4D $SU(2)$ lattice clover field strength & shear stress tensor -/

section SU2CloverShear

/-- Pure imaginary quaternion (`su(2) ≅ ℝ³`) projection of an element of `SU(2) ≅ S³`. -/
def su2Im (g : SU2) : Fin 3 → ℝ :=
  fun a => g.1 a.succ

/-- Euclidean dot product on `su(2) ≅ ℝ³`. -/
def vec3Dot (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

lemma su2Im_inv (g : SU2) : su2Im g⁻¹ = fun a => -su2Im g a := by
  funext a
  change SU2.qconj g.1 a.succ = -g.1 a.succ
  fin_cases a <;> rfl

lemma vec3Dot_add_left (u₁ u₂ v : Fin 3 → ℝ) :
    vec3Dot (fun a => u₁ a + u₂ a) v = vec3Dot u₁ v + vec3Dot u₂ v := by
  unfold vec3Dot; ring

lemma vec3Dot_add_right (u v₁ v₂ : Fin 3 → ℝ) :
    vec3Dot u (fun a => v₁ a + v₂ a) = vec3Dot u v₁ + vec3Dot u v₂ := by
  unfold vec3Dot; ring

lemma vec3Dot_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    vec3Dot (fun a => c * u a) v = c * vec3Dot u v := by
  unfold vec3Dot; ring

lemma vec3Dot_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    vec3Dot u (fun a => c * v a) = c * vec3Dot u v := by
  unfold vec3Dot; ring

lemma vec3Dot_neg_left (u v : Fin 3 → ℝ) :
    vec3Dot (fun a => -u a) v = -vec3Dot u v := by
  unfold vec3Dot; ring

lemma su2_inner_mul_left (h q₁ q₂ : SU2) :
    SU2.inner (h * q₁) (h * q₂) = SU2.inner q₁ q₂ := by
  have hh := h.2
  change SU2.qmul h.1 q₁.1 0 * SU2.qmul h.1 q₂.1 0 +
      SU2.qmul h.1 q₁.1 1 * SU2.qmul h.1 q₂.1 1 +
      SU2.qmul h.1 q₁.1 2 * SU2.qmul h.1 q₂.1 2 +
      SU2.qmul h.1 q₁.1 3 * SU2.qmul h.1 q₂.1 3 =
      q₁.1 0 * q₂.1 0 + q₁.1 1 * q₂.1 1 + q₁.1 2 * q₂.1 2 + q₁.1 3 * q₂.1 3
  simp only [SU2.qmul]
  linear_combination (q₁.1 0 * q₂.1 0 + q₁.1 1 * q₂.1 1 + q₁.1 2 * q₂.1 2 + q₁.1 3 * q₂.1 3) * hh

lemma su2_inner_mul_right (q₁ q₂ h : SU2) :
    SU2.inner (q₁ * h) (q₂ * h) = SU2.inner q₁ q₂ := by
  have hh := h.2
  change SU2.qmul q₁.1 h.1 0 * SU2.qmul q₂.1 h.1 0 +
      SU2.qmul q₁.1 h.1 1 * SU2.qmul q₂.1 h.1 1 +
      SU2.qmul q₁.1 h.1 2 * SU2.qmul q₂.1 h.1 2 +
      SU2.qmul q₁.1 h.1 3 * SU2.qmul q₂.1 h.1 3 =
      q₁.1 0 * q₂.1 0 + q₁.1 1 * q₂.1 1 + q₁.1 2 * q₂.1 2 + q₁.1 3 * q₂.1 3
  simp only [SU2.qmul]
  linear_combination (q₁.1 0 * q₂.1 0 + q₁.1 1 * q₂.1 1 + q₁.1 2 * q₂.1 2 + q₁.1 3 * q₂.1 3) * hh

/-- Adjoint `SU(2)` conjugation acts by an orthogonal `SO(3)` rotation on `su2Im`,
preserving `vec3Dot` identically! -/
theorem vec3Dot_su2Im_conj (h q₁ q₂ : SU2) :
    vec3Dot (su2Im (h * q₁ * h⁻¹)) (su2Im (h * q₂ * h⁻¹)) =
      vec3Dot (su2Im q₁) (su2Im q₂) := by
  have hrel : ∀ a b : SU2,
      vec3Dot (su2Im a) (su2Im b) = SU2.inner a b - SU2.normTrace a * SU2.normTrace b := by
    intro a b
    change a.1 1 * b.1 1 + a.1 2 * b.1 2 + a.1 3 * b.1 3 =
      (a.1 0 * b.1 0 + a.1 1 * b.1 1 + a.1 2 * b.1 2 + a.1 3 * b.1 3) - a.1 0 * b.1 0
    ring
  rw [hrel, hrel, su2_inner_mul_right, su2_inner_mul_left, SU2.normTrace_conj, SU2.normTrace_conj]

/-- Pointwise bound on `su(2)` inner products of unit quaternions: `|vec3Dot (su2Im q₁) (su2Im q₂)| ≤ 1`. -/
lemma abs_vec3Dot_su2Im_le_one (q₁ q₂ : SU2) :
    |vec3Dot (su2Im q₁) (su2Im q₂)| ≤ 1 := by
  have h1 : (su2Im q₁ 0) ^ 2 + (su2Im q₁ 1) ^ 2 + (su2Im q₁ 2) ^ 2 ≤ 1 := by
    have hq : q₁.1 0 ^ 2 + q₁.1 1 ^ 2 + q₁.1 2 ^ 2 + q₁.1 3 ^ 2 = 1 := q₁.2
    change q₁.1 1 ^ 2 + q₁.1 2 ^ 2 + q₁.1 3 ^ 2 ≤ 1
    nlinarith [sq_nonneg (q₁.1 0)]
  have h2 : (su2Im q₂ 0) ^ 2 + (su2Im q₂ 1) ^ 2 + (su2Im q₂ 2) ^ 2 ≤ 1 := by
    have hq : q₂.1 0 ^ 2 + q₂.1 1 ^ 2 + q₂.1 2 ^ 2 + q₂.1 3 ^ 2 = 1 := q₂.2
    change q₂.1 1 ^ 2 + q₂.1 2 ^ 2 + q₂.1 3 ^ 2 ≤ 1
    nlinarith [sq_nonneg (q₂.1 0)]
  have hcs : (vec3Dot (su2Im q₁) (su2Im q₂)) ^ 2 ≤
      ((su2Im q₁ 0) ^ 2 + (su2Im q₁ 1) ^ 2 + (su2Im q₁ 2) ^ 2) *
      ((su2Im q₂ 0) ^ 2 + (su2Im q₂ 1) ^ 2 + (su2Im q₂ 2) ^ 2) := by
    unfold vec3Dot
    nlinarith [sq_nonneg (su2Im q₁ 0 * su2Im q₂ 1 - su2Im q₁ 1 * su2Im q₂ 0),
      sq_nonneg (su2Im q₁ 0 * su2Im q₂ 2 - su2Im q₁ 2 * su2Im q₂ 0),
      sq_nonneg (su2Im q₁ 1 * su2Im q₂ 2 - su2Im q₁ 2 * su2Im q₂ 1)]
  have hsq : (vec3Dot (su2Im q₁) (su2Im q₂)) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (su2Im q₁ 0), sq_nonneg (su2Im q₁ 1), sq_nonneg (su2Im q₁ 2),
      sq_nonneg (su2Im q₂ 0), sq_nonneg (su2Im q₂ 1), sq_nonneg (su2Im q₂ 2)]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-! ### 1A. Four-leaf lattice clover paths, holonomies, and time-reflection algebra -/

/-- The 4 CCW clover leaf step-lists in the `(μ, ν)` coordinate plane starting & ending at `x`. -/
def cloverPathPP (μ ν : Fin 4) : List (Fin 4 × Bool) :=
  [(μ, true), (ν, true), (μ, false), (ν, false)]

def cloverPathNP (μ ν : Fin 4) : List (Fin 4 × Bool) :=
  [(ν, true), (μ, false), (ν, false), (μ, true)]

def cloverPathNN (μ ν : Fin 4) : List (Fin 4 × Bool) :=
  [(μ, false), (ν, false), (μ, true), (ν, true)]

def cloverPathPN (μ ν : Fin 4) : List (Fin 4 × Bool) :=
  [(ν, false), (μ, true), (ν, true), (μ, false)]

lemma backSite4_comm {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (μ ν : Fin 4) :
    backSite4 (backSite4 x μ) ν = backSite4 (backSite4 x ν) μ := by
  fin_cases μ <;> fin_cases ν <;> rfl

lemma stepSite4_backSite4_comm {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T)
    {μ ν : Fin 4} (hμν : μ ≠ ν) :
    stepSite4 (backSite4 x μ) ν = backSite4 (stepSite4 x ν) μ := by
  fin_cases μ <;> fin_cases ν <;> first | exact absurd rfl hμν | rfl

lemma cloverPaths_closed {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (μ ν : Fin 4) :
    pathEnd4 x (cloverPathPP μ ν) = x ∧
    pathEnd4 x (cloverPathNP μ ν) = x ∧
    pathEnd4 x (cloverPathNN μ ν) = x ∧
    pathEnd4 x (cloverPathPN μ ν) = x := by
  by_cases h : μ = ν
  · subst h
    simp [pathEnd4, stepDir4, cloverPathPP, cloverPathNP, cloverPathNN, cloverPathPN,
      backSite4_stepSite4, stepSite4_backSite4]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [pathEnd4, stepDir4, cloverPathPP, ↓reduceIte, Bool.false_eq_true]
      rw [stepSite4_comm x μ ν, backSite4_stepSite4, backSite4_stepSite4]
    · simp only [pathEnd4, stepDir4, cloverPathNP, ↓reduceIte, Bool.false_eq_true]
      rw [← stepSite4_backSite4_comm x h, backSite4_stepSite4, stepSite4_backSite4]
    · simp only [pathEnd4, stepDir4, cloverPathNN, ↓reduceIte, Bool.false_eq_true]
      rw [backSite4_comm x μ ν, stepSite4_backSite4, stepSite4_backSite4]
    · simp only [pathEnd4, stepDir4, cloverPathPN, ↓reduceIte, Bool.false_eq_true]
      rw [stepSite4_comm _ μ ν, stepSite4_backSite4, backSite4_stepSite4]

/-- The 4-leaf `su(2)`-valued lattice clover field strength tensor at site `x` in plane `(μ, ν)`:
`B_{μν}^{\mathrm{clover}}(U, x) = (1/4) (Im Q_{++} + Im Q_{-+} + Im Q_{--} + Im Q_{+-}) ∈ ℝ³`. -/
def cloverField {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (μ ν : Fin 4) : Fin 3 → ℝ :=
  fun a => (1 / 4 : ℝ) * (
    su2Im (wilsonLoopHol4 U x (cloverPathPP μ ν)) a +
    su2Im (wilsonLoopHol4 U x (cloverPathNP μ ν)) a +
    su2Im (wilsonLoopHol4 U x (cloverPathNN μ ν)) a +
    su2Im (wilsonLoopHol4 U x (cloverPathPN μ ν)) a)

/-- Exact local gauge invariance of the dot product of any two lattice clover fields at site `x`. -/
theorem vec3Dot_cloverField_gauge_invariant {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 L T → SU2) (U : Config4 L T) (x : Site4 L T) (μ₁ ν₁ μ₂ ν₂ : Fin 4) :
    vec3Dot (cloverField (gaugeTransform4 g U) x μ₁ ν₁)
        (cloverField (gaugeTransform4 g U) x μ₂ ν₂) =
      vec3Dot (cloverField U x μ₁ ν₁) (cloverField U x μ₂ ν₂) := by
  obtain ⟨c1, c2, c3, c4⟩ := cloverPaths_closed x μ₁ ν₁
  obtain ⟨d1, d2, d3, d4⟩ := cloverPaths_closed x μ₂ ν₂
  have hconj : ∀ (p q : List (Fin 4 × Bool)),
      pathEnd4 x p = x → pathEnd4 x q = x →
      vec3Dot (su2Im (wilsonLoopHol4 (gaugeTransform4 g U) x p))
          (su2Im (wilsonLoopHol4 (gaugeTransform4 g U) x q)) =
        vec3Dot (su2Im (wilsonLoopHol4 U x p)) (su2Im (wilsonLoopHol4 U x q)) := by
    intro p q hp hq
    rw [wilsonLoopHol4_gaugeTransform, wilsonLoopHol4_gaugeTransform, hp, hq]
    exact vec3Dot_su2Im_conj (g x) _ _
  unfold cloverField
  simp only [vec3Dot_smul_left, vec3Dot_smul_right, vec3Dot_add_left, vec3Dot_add_right]
  rw [hconj _ _ c1 d1, hconj _ _ c1 d2, hconj _ _ c1 d3, hconj _ _ c1 d4,
    hconj _ _ c2 d1, hconj _ _ c2 d2, hconj _ _ c2 d3, hconj _ _ c2 d4,
    hconj _ _ c3 d1, hconj _ _ c3 d2, hconj _ _ c3 d3, hconj _ _ c3 d4,
    hconj _ _ c4 d1, hconj _ _ c4 d2, hconj _ _ c4 d3, hconj _ _ c4 d4]

/-- Uniform pointwise bound `|vec3Dot (cloverField U x μ₁ ν₁) (cloverField U x μ₂ ν₂)| ≤ 1`. -/
theorem abs_vec3Dot_cloverField_le_one {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (μ₁ ν₁ μ₂ ν₂ : Fin 4) :
    |vec3Dot (cloverField U x μ₁ ν₁) (cloverField U x μ₂ ν₂)| ≤ 1 := by
  have h4l : ∀ (a b c d v : Fin 3 → ℝ),
      |vec3Dot a v| ≤ 1 → |vec3Dot b v| ≤ 1 → |vec3Dot c v| ≤ 1 → |vec3Dot d v| ≤ 1 →
      |vec3Dot (fun i => (1 / 4 : ℝ) * (a i + b i + c i + d i)) v| ≤ 1 := by
    intro a b c d v ha hb hc hd
    simp only [vec3Dot_smul_left, vec3Dot_add_left]
    rw [abs_le] at *
    constructor <;> linarith
  have h4r : ∀ (u a b c d : Fin 3 → ℝ),
      |vec3Dot u a| ≤ 1 → |vec3Dot u b| ≤ 1 → |vec3Dot u c| ≤ 1 → |vec3Dot u d| ≤ 1 →
      |vec3Dot u (fun i => (1 / 4 : ℝ) * (a i + b i + c i + d i))| ≤ 1 := by
    intro u a b c d ha hb hc hd
    simp only [vec3Dot_smul_right, vec3Dot_add_right]
    rw [abs_le] at *
    constructor <;> linarith
  unfold cloverField
  refine h4l _ _ _ _ _ ?_ ?_ ?_ ?_ <;>
    exact h4r _ _ _ _ _ (abs_vec3Dot_su2Im_le_one _ _) (abs_vec3Dot_su2Im_le_one _ _)
      (abs_vec3Dot_su2Im_le_one _ _) (abs_vec3Dot_su2Im_le_one _ _)

/-- **4D $SU(2)$ Lattice Clover Off-Diagonal Shear Observable** `T_{3k}^{\mathrm{clover}}(U, x)`
for spatial direction `k ∈ {0, 1, 2}` (`k ≠ 3`):
`T_{3k}^{\mathrm{clover}}(U, x) = (1 / 2) ∑_{λ ≠ 3, λ ≠ k} B_{3λ}(U, x) · B_{kλ}(U, x)`. -/
def su2CloverShear {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (k : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ lam : Fin 4,
    if lam ≠ 3 ∧ lam ≠ k then vec3Dot (cloverField U x 3 lam) (cloverField U x k lam) else 0

/-- **4D $SU(2)$ Lattice Clover Diagonal Stress Difference**
`D_{μν}^{\mathrm{clover}}(U, x) = (1 / 2) (∑_{λ ≠ μ} |B_{μλ}|² - ∑_{λ ≠ ν} |B_{νλ}|²)`. -/
def su2CloverDiagDiff {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) *
    ((∑ lam : Fin 4, if lam ≠ μ then vec3Dot (cloverField U x μ lam) (cloverField U x μ lam) else 0) -
     (∑ lam : Fin 4, if lam ≠ ν then vec3Dot (cloverField U x ν lam) (cloverField U x ν lam) else 0))

/-- Exact local gauge invariance of the 4D $SU(2)$ lattice clover shear `su2CloverShear`. -/
theorem su2CloverShear_gauge_invariant {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 L T → SU2) (U : Config4 L T) (x : Site4 L T) (k : Fin 4) :
    su2CloverShear (gaugeTransform4 g U) x k = su2CloverShear U x k := by
  unfold su2CloverShear
  congr 1
  refine Finset.sum_congr rfl fun lam _ => ?_
  split_ifs
  · exact vec3Dot_cloverField_gauge_invariant g U x 3 lam k lam
  · rfl

/-- Exact local gauge invariance of the 4D $SU(2)$ lattice clover diagonal difference. -/
theorem su2CloverDiagDiff_gauge_invariant {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 L T → SU2) (U : Config4 L T) (x : Site4 L T) (μ ν : Fin 4) :
    su2CloverDiagDiff (gaugeTransform4 g U) x μ ν = su2CloverDiagDiff U x μ ν := by
  unfold su2CloverDiagDiff
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun lam _ => ?_
    split_ifs
    · exact vec3Dot_cloverField_gauge_invariant g U x μ lam μ lam
    · rfl
  · refine Finset.sum_congr rfl fun lam _ => ?_
    split_ifs
    · exact vec3Dot_cloverField_gauge_invariant g U x ν lam ν lam
    · rfl

/-- Uniform pointwise bound on the lattice clover shear: `|su2CloverShear U x k| ≤ 1` for
every spatial direction `k ≠ 3`. -/
theorem abs_su2CloverShear_le_one {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) {k : Fin 4} (hk : k ≠ 3) :
    |su2CloverShear U x k| ≤ 1 := by
  unfold su2CloverShear
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hsum_le : |∑ lam : Fin 4,
      if lam ≠ 3 ∧ lam ≠ k then vec3Dot (cloverField U x 3 lam) (cloverField U x k lam) else 0| ≤ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ lam : Fin 4,
        |if lam ≠ 3 ∧ lam ≠ k then vec3Dot (cloverField U x 3 lam) (cloverField U x k lam) else 0| ≤
          if lam ≠ 3 ∧ lam ≠ k then (1 : ℝ) else 0 := fun lam => by
      split_ifs
      · exact abs_vec3Dot_cloverField_le_one U x 3 lam k lam
      · simp
    refine (Finset.sum_le_sum fun lam _ => hpt lam).trans ?_
    fin_cases k
    · rw [Fin.sum_univ_four]; simp; norm_num
    · rw [Fin.sum_univ_four]; simp; norm_num
    · rw [Fin.sum_univ_four]; simp; norm_num
    · exact absurd rfl hk
  linarith

/-- Uniform pointwise bound on the lattice clover diagonal difference: `|su2CloverDiagDiff U x μ ν| ≤ 3 / 2`. -/
theorem abs_su2CloverDiagDiff_le {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (μ ν : Fin 4) :
    |su2CloverDiagDiff U x μ ν| ≤ 3 / 2 := by
  have hdiag_bounds : ∀ α : Fin 4,
      0 ≤ ∑ lam : Fin 4, (if lam ≠ α then vec3Dot (cloverField U x α lam) (cloverField U x α lam) else 0) ∧
      (∑ lam : Fin 4, if lam ≠ α then vec3Dot (cloverField U x α lam) (cloverField U x α lam) else 0) ≤ 3 := by
    intro α
    constructor
    · refine Finset.sum_nonneg fun lam _ => ?_
      split_ifs
      · unfold vec3Dot; nlinarith [sq_nonneg (cloverField U x α lam 0),
          sq_nonneg (cloverField U x α lam 1), sq_nonneg (cloverField U x α lam 2)]
      · exact le_rfl
    · have hpt : ∀ lam : Fin 4,
          (if lam ≠ α then vec3Dot (cloverField U x α lam) (cloverField U x α lam) else 0) ≤
            if lam ≠ α then (1 : ℝ) else 0 := fun lam => by
        split_ifs
        · exact (le_abs_self _).trans (abs_vec3Dot_cloverField_le_one U x α lam α lam)
        · exact le_rfl
      refine (Finset.sum_le_sum fun lam _ => hpt lam).trans ?_
      fin_cases α <;> simp [Fin.sum_univ_four] <;> norm_num
  obtain ⟨hμ0, hμ3⟩ := hdiag_bounds μ
  obtain ⟨hν0, hν3⟩ := hdiag_bounds ν
  unfold su2CloverDiagDiff
  rw [abs_le]
  constructor <;> linarith

/-! ### 1B. Site-centered time reflection & exact all-`β` vanishing Wilson expectation -/

/-- Site-centered time reflection `t ↦ (2 t₀ - t) mod T` on `Fin T`, fixing `t₀`. -/
def siteCenterReflect {T : ℕ} [NeZero T] (t₀ : Fin T) (t : Fin T) : Fin T :=
  ⟨(2 * t₀.val + (T - t.val)) % T, Nat.mod_lt _ (NeZero.pos T)⟩

lemma siteCenterReflect_self {T : ℕ} [NeZero T] (t₀ : Fin T) :
    siteCenterReflect t₀ t₀ = t₀ := by
  apply Fin.ext
  have ht := t₀.isLt
  have hsum : 2 * t₀.val + (T - t₀.val) = t₀.val + T := by omega
  simp only [siteCenterReflect, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ht]

lemma siteCenterReflect_involutive {T : ℕ} [NeZero T] (t₀ t : Fin T) :
    siteCenterReflect t₀ (siteCenterReflect t₀ t) = t := by
  apply Fin.ext
  have ht := t.isLt
  set r : ℕ := (2 * t₀.val + (T - t.val)) % T
  have hr_lt : r < T := Nat.mod_lt _ (NeZero.pos T)
  have hmod_r : r ≡ 2 * t₀.val + (T - t.val) [MOD T] := Nat.mod_modEq _ T
  have h1 : (2 * t₀.val + (T - r)) + r = 2 * t₀.val + T := by omega
  have h2 : (2 * t₀.val + (T - t.val)) + t.val = 2 * t₀.val + T := by omega
  have hcong : (2 * t₀.val + (T - r)) + (2 * t₀.val + (T - t.val)) ≡
      t.val + (2 * t₀.val + (T - t.val)) [MOD T] := by
    calc
      (2 * t₀.val + (T - r)) + (2 * t₀.val + (T - t.val))
          ≡ (2 * t₀.val + (T - r)) + r [MOD T] := hmod_r.symm.add_left _
      _ = 2 * t₀.val + T := h1
      _ = t.val + (2 * t₀.val + (T - t.val)) := by omega
  have hcancel : 2 * t₀.val + (T - r) ≡ t.val [MOD T] := Nat.ModEq.add_right_cancel' _ hcong
  simpa [siteCenterReflect, r, Nat.ModEq, Nat.mod_eq_of_lt ht] using hcancel

lemma siteCenterReflect_step {T : ℕ} [NeZero T] (t₀ t : Fin T) :
    finSuccMod (siteCenterReflect t₀ (finSuccMod t)) = siteCenterReflect t₀ t := by
  apply Fin.ext
  have ht := t.isLt
  set u : ℕ := (t.val + 1) % T
  have hu_lt : u < T := Nat.mod_lt _ (NeZero.pos T)
  have hu_mod : u ≡ t.val + 1 [MOD T] := Nat.mod_modEq _ T
  set v : ℕ := (2 * t₀.val + (T - u)) % T
  have hv_lt : v < T := Nat.mod_lt _ (NeZero.pos T)
  have hv_mod : v ≡ 2 * t₀.val + (T - u) [MOD T] := Nat.mod_modEq _ T
  set w : ℕ := (2 * t₀.val + (T - t.val)) % T
  have hw_lt : w < T := Nat.mod_lt _ (NeZero.pos T)
  have hw_mod : w ≡ 2 * t₀.val + (T - t.val) [MOD T] := Nat.mod_modEq _ T
  have hcong : (v + 1) + t.val ≡ w + t.val [MOD T] := by
    calc
      (v + 1) + t.val = v + (t.val + 1) := by omega
      _ ≡ (2 * t₀.val + (T - u)) + u [MOD T] := hv_mod.add hu_mod.symm
      _ = 2 * t₀.val + T := by omega
      _ = (2 * t₀.val + (T - t.val)) + t.val := by omega
      _ ≡ w + t.val [MOD T] := hw_mod.symm.add_right _
  have hcancel : v + 1 ≡ w [MOD T] := Nat.ModEq.add_right_cancel' _ hcong
  simpa [finSuccMod, siteCenterReflect, u, v, w, Nat.ModEq, Nat.mod_eq_of_lt hw_lt] using hcancel

/-- Flip time-step orientation along a lattice path. -/
def pathReflectTime (ds : List (Fin 4 × Bool)) : List (Fin 4 × Bool) :=
  ds.map fun d => if d.1 = 3 then (3, !d.2) else d

lemma pathReflectTime_cons (d : Fin 4 × Bool) (ds : List (Fin 4 × Bool)) :
    pathReflectTime (d :: ds) = (if d.1 = 3 then (3, !d.2) else d) :: pathReflectTime ds := rfl

/-- Reverse a lattice path and invert every step orientation. -/
def pathReverse (ds : List (Fin 4 × Bool)) : List (Fin 4 × Bool) :=
  ds.reverse.map fun d => (d.1, !d.2)

lemma pathReverse_cons (d : Fin 4 × Bool) (ds : List (Fin 4 × Bool)) :
    pathReverse (d :: ds) = pathReverse ds ++ [(d.1, !d.2)] := by
  simp [pathReverse]

lemma stepDir4_siteTimeReflect {L T : ℕ} [NeZero L] [NeZero T]
    {θ : Fin T → Fin T} (hstep : ∀ t, finSuccMod (θ (finSuccMod t)) = θ t)
    (y : Site4 L T) (d : Fin 4 × Bool) :
    siteTimeReflect θ (stepDir4 y d) =
      stepDir4 (siteTimeReflect θ y) (if d.1 = 3 then (3, !d.2) else d) := by
  have hback : ∀ t : Fin T, θ (finSuccMod t) = finPredMod (θ t) := fun t => by
    rw [← hstep t, finPredMod_finSuccMod]
  have hfwd : ∀ t : Fin T, θ (finPredMod t) = finSuccMod (θ t) := fun t => by
    have h1 := hstep (finPredMod t)
    rw [finSuccMod_finPredMod] at h1
    exact h1.symm
  rcases y with ⟨y0, y1, y2, y3⟩
  rcases d with ⟨μ, b⟩
  fin_cases μ <;> cases b <;>
    simp [siteTimeReflect, stepDir4, stepSite4, backSite4, hback, hfwd]

lemma stepHol4_linkTimeReflect {L T : ℕ} [NeZero L] [NeZero T]
    {θ : Fin T → Fin T} (hstep : ∀ t, finSuccMod (θ (finSuccMod t)) = θ t)
    (U : Config4 L T) (y : Site4 L T) (d : Fin 4 × Bool) :
    stepHol4 (linkTimeReflect θ U) y d =
      stepHol4 U (siteTimeReflect θ y) (if d.1 = 3 then (3, !d.2) else d) := by
  have hback : ∀ t : Fin T, θ (finSuccMod t) = finPredMod (θ t) := fun t => by
    rw [← hstep t, finPredMod_finSuccMod]
  rcases y with ⟨y0, y1, y2, y3⟩
  rcases d with ⟨μ, b⟩
  fin_cases μ <;> cases b <;>
    simp [stepHol4, linkTimeReflect, siteTimeReflect, stepSite4, backSite4,
      hback, finSuccMod_finPredMod]

/-- Exact transformation of ANY lattice Wilson path holonomy under time reflection `linkTimeReflect θ`. -/
theorem wilsonLoopHol4_linkTimeReflect {L T : ℕ} [NeZero L] [NeZero T]
    {θ : Fin T → Fin T} (hstep : ∀ t, finSuccMod (θ (finSuccMod t)) = θ t)
    (U : Config4 L T) (ds : List (Fin 4 × Bool)) (y : Site4 L T) :
    wilsonLoopHol4 (linkTimeReflect θ U) y ds =
      wilsonLoopHol4 U (siteTimeReflect θ y) (pathReflectTime ds) := by
  induction ds generalizing y with
  | nil => rfl
  | cons d ds ih =>
    rw [pathReflectTime_cons]
    simp only [wilsonLoopHol4]
    rw [stepHol4_linkTimeReflect hstep, ih, stepDir4_siteTimeReflect hstep]

lemma pathEnd4_append {L T : ℕ} [NeZero L] [NeZero T]
    (y : Site4 L T) (l₁ l₂ : List (Fin 4 × Bool)) :
    pathEnd4 y (l₁ ++ l₂) = pathEnd4 (pathEnd4 y l₁) l₂ := by
  induction l₁ generalizing y with
  | nil => rfl
  | cons d ds ih => exact ih (stepDir4 y d)

lemma wilsonLoopHol4_append {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (y : Site4 L T) (l₁ l₂ : List (Fin 4 × Bool)) :
    wilsonLoopHol4 U y (l₁ ++ l₂) =
      wilsonLoopHol4 U y l₁ * wilsonLoopHol4 U (pathEnd4 y l₁) l₂ := by
  induction l₁ generalizing y with
  | nil => simp [wilsonLoopHol4, pathEnd4]
  | cons d ds ih =>
    simp only [List.cons_append, wilsonLoopHol4, pathEnd4, ih, mul_assoc]

lemma stepDir4_rev {L T : ℕ} [NeZero L] [NeZero T] (y : Site4 L T) (d : Fin 4 × Bool) :
    stepDir4 (stepDir4 y d) (d.1, !d.2) = y := by
  rcases d with ⟨μ, b⟩
  cases b <;> simp [stepDir4, stepSite4_backSite4, backSite4_stepSite4]

lemma stepHol4_rev {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (y : Site4 L T) (d : Fin 4 × Bool) :
    stepHol4 U (stepDir4 y d) (d.1, !d.2) = (stepHol4 U y d)⁻¹ := by
  rcases d with ⟨μ, b⟩
  cases b
  · simp [stepHol4, stepDir4]
  · simp [stepHol4, stepDir4, backSite4_stepSite4]

lemma pathEnd4_reverse {L T : ℕ} [NeZero L] [NeZero T]
    (ds : List (Fin 4 × Bool)) (y : Site4 L T) :
    pathEnd4 (pathEnd4 y ds) (pathReverse ds) = y := by
  induction ds generalizing y with
  | nil => rfl
  | cons d ds ih =>
    rw [pathEnd4, pathReverse_cons, pathEnd4_append, ih, pathEnd4, pathEnd4, stepDir4_rev]

/-- Reversing a lattice path inverts its `SU(2)` holonomy. -/
theorem wilsonLoopHol4_reverse {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (ds : List (Fin 4 × Bool)) (y : Site4 L T) :
    wilsonLoopHol4 U (pathEnd4 y ds) (pathReverse ds) = (wilsonLoopHol4 U y ds)⁻¹ := by
  induction ds generalizing y with
  | nil => simp [wilsonLoopHol4, pathReverse]
  | cons d ds ih =>
    rw [pathEnd4, pathReverse_cons, wilsonLoopHol4_append, ih, pathEnd4_reverse]
    simp only [wilsonLoopHol4, mul_one, stepHol4_rev, mul_inv_rev]

/-- Spatial-spatial clover fields are **EVEN** under site-centered time reflection at `x`. -/
theorem cloverField_spatial_timeReflect_even {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) {μ ν : Fin 4} (hμ : μ ≠ 3) (hν : ν ≠ 3) :
    cloverField (linkTimeReflect (siteCenterReflect x.2.2.2) U) x μ ν = cloverField U x μ ν := by
  have hfix : siteTimeReflect (siteCenterReflect x.2.2.2) x = x := by
    rcases x with ⟨x0, x1, x2, x3⟩
    simp [siteTimeReflect, siteCenterReflect_self]
  have hstep := siteCenterReflect_step (T := T) x.2.2.2
  have hfix_path : ∀ p : List (Fin 4 × Bool), (∀ d ∈ p, d.1 ≠ 3) → pathReflectTime p = p := by
    intro p
    induction p with
    | nil => intro _; rfl
    | cons d ds ih =>
      intro hp
      rw [pathReflectTime_cons, ih (fun e he => hp e (by simp [he]))]
      simp [hp d (by simp)]
  have hpp : pathReflectTime (cloverPathPP μ ν) = cloverPathPP μ ν :=
    hfix_path _ (by simp [cloverPathPP, hμ, hν])
  have hnp : pathReflectTime (cloverPathNP μ ν) = cloverPathNP μ ν :=
    hfix_path _ (by simp [cloverPathNP, hμ, hν])
  have hnn : pathReflectTime (cloverPathNN μ ν) = cloverPathNN μ ν :=
    hfix_path _ (by simp [cloverPathNN, hμ, hν])
  have hpn : pathReflectTime (cloverPathPN μ ν) = cloverPathPN μ ν :=
    hfix_path _ (by simp [cloverPathPN, hμ, hν])
  funext a
  unfold cloverField
  rw [wilsonLoopHol4_linkTimeReflect hstep, wilsonLoopHol4_linkTimeReflect hstep,
    wilsonLoopHol4_linkTimeReflect hstep, wilsonLoopHol4_linkTimeReflect hstep,
    hfix, hpp, hnp, hnn, hpn]

/-- Temporal-spatial clover fields (`B_{3k}`) are **ODD** under site-centered time reflection at `x`. -/
theorem cloverField_temporal_timeReflect_odd {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) {k : Fin 4} (hk : k ≠ 3) :
    cloverField (linkTimeReflect (siteCenterReflect x.2.2.2) U) x 3 k =
      fun a => -cloverField U x 3 k a := by
  have hfix : siteTimeReflect (siteCenterReflect x.2.2.2) x = x := by
    rcases x with ⟨x0, x1, x2, x3⟩
    simp [siteTimeReflect, siteCenterReflect_self]
  have hstep := siteCenterReflect_step (T := T) x.2.2.2
  obtain ⟨c1, c2, c3, c4⟩ := cloverPaths_closed x 3 k
  have hpp : pathReflectTime (cloverPathPP 3 k) = pathReverse (cloverPathNP 3 k) := by
    simp [pathReflectTime, pathReverse, cloverPathPP, cloverPathNP, hk]
  have hnp : pathReflectTime (cloverPathNP 3 k) = pathReverse (cloverPathPP 3 k) := by
    simp [pathReflectTime, pathReverse, cloverPathPP, cloverPathNP, hk]
  have hnn : pathReflectTime (cloverPathNN 3 k) = pathReverse (cloverPathPN 3 k) := by
    simp [pathReflectTime, pathReverse, cloverPathNN, cloverPathPN, hk]
  have hpn : pathReflectTime (cloverPathPN 3 k) = pathReverse (cloverPathNN 3 k) := by
    simp [pathReflectTime, pathReverse, cloverPathNN, cloverPathPN, hk]
  have h1 : wilsonLoopHol4 (linkTimeReflect (siteCenterReflect x.2.2.2) U) x (cloverPathPP 3 k) =
      (wilsonLoopHol4 U x (cloverPathNP 3 k))⁻¹ := by
    rw [wilsonLoopHol4_linkTimeReflect hstep, hfix, hpp]
    simpa [c2] using wilsonLoopHol4_reverse U (cloverPathNP 3 k) x
  have h2 : wilsonLoopHol4 (linkTimeReflect (siteCenterReflect x.2.2.2) U) x (cloverPathNP 3 k) =
      (wilsonLoopHol4 U x (cloverPathPP 3 k))⁻¹ := by
    rw [wilsonLoopHol4_linkTimeReflect hstep, hfix, hnp]
    simpa [c1] using wilsonLoopHol4_reverse U (cloverPathPP 3 k) x
  have h3 : wilsonLoopHol4 (linkTimeReflect (siteCenterReflect x.2.2.2) U) x (cloverPathNN 3 k) =
      (wilsonLoopHol4 U x (cloverPathPN 3 k))⁻¹ := by
    rw [wilsonLoopHol4_linkTimeReflect hstep, hfix, hnn]
    simpa [c4] using wilsonLoopHol4_reverse U (cloverPathPN 3 k) x
  have h4 : wilsonLoopHol4 (linkTimeReflect (siteCenterReflect x.2.2.2) U) x (cloverPathPN 3 k) =
      (wilsonLoopHol4 U x (cloverPathNN 3 k))⁻¹ := by
    rw [wilsonLoopHol4_linkTimeReflect hstep, hfix, hpn]
    simpa [c3] using wilsonLoopHol4_reverse U (cloverPathNN 3 k) x
  funext a
  unfold cloverField
  rw [h1, h2, h3, h4, su2Im_inv, su2Im_inv, su2Im_inv, su2Im_inv]
  ring

/-- **Exact Odd Parity of 4D $SU(2)$ Lattice Clover Shear Under Site-Centered Time Reflection**:
`su2CloverShear (linkTimeReflect (siteCenterReflect x_3) U) x k = -su2CloverShear U x k`
for EVERY configuration `U : Config4 L T`, EVERY site `x`, and EVERY spatial axis `k ≠ 3`. -/
theorem su2CloverShear_timeReflect_odd {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) {k : Fin 4} (hk : k ≠ 3) :
    su2CloverShear (linkTimeReflect (siteCenterReflect x.2.2.2) U) x k =
      -su2CloverShear U x k := by
  unfold su2CloverShear
  have hsum : (∑ lam : Fin 4,
        if lam ≠ 3 ∧ lam ≠ k then
          vec3Dot (cloverField (linkTimeReflect (siteCenterReflect x.2.2.2) U) x 3 lam)
            (cloverField (linkTimeReflect (siteCenterReflect x.2.2.2) U) x k lam)
        else 0) =
      -(∑ lam : Fin 4,
        if lam ≠ 3 ∧ lam ≠ k then
          vec3Dot (cloverField U x 3 lam) (cloverField U x k lam)
        else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => ?_
    split_ifs with h
    · rw [cloverField_temporal_timeReflect_odd U x h.1,
        cloverField_spatial_timeReflect_even U x hk h.1, vec3Dot_neg_left]
    · simp
  rw [hsum]
  ring

/-- **Exact All-$\beta$, All-Volume Vanishing Expectation of 4D $SU(2)$ Lattice Clover Shear**:
for EVERY finite 4D periodic lattice `L × L × L × T`, EVERY coupling `β : ℝ` (strong or weak!),
EVERY site `x : Site4 L T`, and EVERY spatial direction `k ≠ 3`, the genuine 4D $SU(2)$ Wilson
expectation of the gauge-invariant lattice clover shear vanishes identically:
`wilsonExpect4 L T β (fun U => su2CloverShear U x k) = 0`. -/
theorem wilson4D_cloverShear_expect_zero (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ)
    (x : Site4 L T) {k : Fin 4} (hk : k ≠ 3) :
    wilsonExpect4 L T β (fun U => su2CloverShear U x k) = 0 := by
  let θ := siteCenterReflect (T := T) x.2.2.2
  have hinv := siteCenterReflect_involutive (T := T) x.2.2.2
  have hstep := siteCenterReflect_step (T := T) x.2.2.2
  have hmp := measurePreserving_linkTimeReflect (L := L) (T := T) θ hinv hstep
  have h1 := hmp.integral_comp'
    (fun U : Config4 L T => su2CloverShear U x k * wilsonWeight4 β U)
  have h2 : ∫ U : Config4 L T,
        su2CloverShear (linkTimeReflectEquiv θ hinv hstep U) x k *
          wilsonWeight4 β (linkTimeReflectEquiv θ hinv hstep U) ∂configHaar4 L T =
      -(∫ U : Config4 L T, su2CloverShear U x k * wilsonWeight4 β U ∂configHaar4 L T) := by
    have hpt : (fun U : Config4 L T =>
          su2CloverShear (linkTimeReflectEquiv θ hinv hstep U) x k *
            wilsonWeight4 β (linkTimeReflectEquiv θ hinv hstep U)) =
        fun U => -(su2CloverShear U x k * wilsonWeight4 β U) := by
      funext U
      change su2CloverShear (linkTimeReflect θ U) x k * Real.exp (wilsonAction4 β (linkTimeReflect θ U)) =
        -(su2CloverShear U x k * Real.exp (wilsonAction4 β U))
      rw [su2CloverShear_timeReflect_odd U x hk, wilsonAction4_linkTimeReflect hinv hstep β U]
      ring
    rw [hpt, integral_neg]
  have hint0 : ∫ U : Config4 L T, su2CloverShear U x k * wilsonWeight4 β U ∂configHaar4 L T = 0 := by
    linarith
  unfold wilsonExpect4
  rw [hint0, mul_zero]

end SU2CloverShear

/-! ## 2. 4D $SU(2)$ Otto–Reznikoff strong-coupling & Birkhoff projective lattice shear decay -/

/-- **4D $SU(2)$ Otto–Reznikoff Lattice Shear Decay & `Axis.SmallMean` (`0 < β < √3 / 9`)**:
throughout our proved non-abelian `S³` Otto–Reznikoff strong-coupling regime
`0 < β < √3 / 9 ≈ 0.19245`, for ANY sequence of 4D `SU(2)` Glauber systems and localized
lattice shear observables separated by `k` time slices (with uniformly bounded local `L²`
gradient sum `≤ M_F` and variance `≤ M_G`), the dimensionful `k^8`-rescaled shear covariance
decays exponentially to `0` (`k^8 |Cov(F_0, G_k)| ≤ C · k^8 · exp(-su2Rate4D β * k) → 0`),
and its square root `u(k) = √(k^8 |Cov(F_0, G_k)|)` automatically discharges `Axis.SmallMean`! -/
theorem su2_strong_coupling_lattice_shear_smallMean
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < Real.sqrt 3 / 9)
    {R : ℕ} {M_F M_G : ℝ} (hMF : 0 ≤ M_F) (hMG : 0 ≤ M_G)
    {L T : ℕ → ℕ} [∀ k, NeZero (L k)] [∀ k, NeZero (T k)]
    {H : ℕ → Type*} [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
    (S : ∀ k, GlauberL2System (Link4 (L k) (T k)) (H k))
    (hρ : ∀ k, (S k).ρ = 3)
    (hC : ∀ k e f, (S k).C e f = wilson4DMatrix (su2Coeff β / 4) e f)
    (A B : ∀ k, Finset (Link4 (L k) (T k)))
    (ha : ∀ k, ∀ e ∈ A k, Feedback.dist e.1.2.2.2 ≤ R)
    (hd : ∀ k, ∀ e ∈ B k, k ≤ Feedback.dist e.1.2.2.2)
    (F G : ∀ k, H k)
    (hF_supp : ∀ k e, e ∉ A k → (S k).gNorm e (F k) = 0)
    (hG_dep : ∀ k e, e ∉ B k → (S k).cond e (G k) = G k)
    (hF_bd : ∀ k, ∑ e ∈ A k, (S k).gNorm e (F k) ≤ M_F)
    (hG_bd : ∀ k, ‖(S k).center (G k)‖ ≤ M_G) :
    let C_β := (Feedback.cap (su2Coeff β) R / Real.sqrt (su2PoincareGap4D β)) * M_F * M_G
    (∀ k : ℕ, (k : ℝ) ^ 8 * |(S k).cov (F k) (G k)| ≤
      C_β * ((k : ℝ) ^ 8 * Real.exp (-(su2Rate4D β) * (k : ℝ)))) ∧
    Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) ^ 8 * |(S k).cov (F k) (G k)|)) atTop (𝓝 0) ∧
    Axis.SmallMean (fun k : ℕ => Real.sqrt ((k : ℝ) ^ 8 * |(S k).cov (F k) (G k)|)) := by
  dsimp only
  set C_β : ℝ := (Feedback.cap (su2Coeff β) R / Real.sqrt (su2PoincareGap4D β)) * M_F * M_G
  have hrate : 0 < su2Rate4D β := su2Rate4D_pos hβ0 hβ1
  have hgood : Feedback.Good (su2Coeff β) := (su2Coeff_good_iff β).mpr ⟨hβ0, hβ1⟩
  have hcap_nn : 0 ≤ Feedback.cap (su2Coeff β) R := by
    have h0 := Feedback.weight_pos hgood (L := L 0) (T := T 0)
      (((0, 0, 0, 0), 0) : Link4 (L 0) (T 0))
    have hle : Feedback.weight (su2Coeff β) (((0, 0, 0, 0), 0) : Link4 (L 0) (T 0)) ≤
        Feedback.cap (su2Coeff β) R :=
      Feedback.upper hgood (by simp [Feedback.dist])
    exact h0.le.trans hle
  have hgap_pos : 0 < su2PoincareGap4D β := su2PoincareGap4D_pos hβ1
  have hC_nn : 0 ≤ C_β := by dsimp [C_β]; positivity
  have hbound : ∀ k : ℕ, (k : ℝ) ^ 8 * |(S k).cov (F k) (G k)| ≤
      C_β * ((k : ℝ) ^ 8 * Real.exp (-(su2Rate4D β) * (k : ℝ))) := by
    intro k
    have hdec := wilson4D_su2_cov_decay hβ0 hβ1 (S k) (hρ k) (hC k) (A k) (B k)
      (ha k) (hd k) (F k) (G k) (hF_supp k) (hG_dep k)
    have hsum_nn : 0 ≤ ∑ e ∈ A k, (S k).gNorm e (F k) :=
      Finset.sum_nonneg fun e _ => (S k).gNorm_nonneg e (F k)
    have hcoeff : (Feedback.cap (su2Coeff β) R / Real.sqrt (su2PoincareGap4D β)) *
        (∑ e ∈ A k, (S k).gNorm e (F k)) * ‖(S k).center (G k)‖ ≤ C_β := by
      dsimp only [C_β]
      have h1 : (Feedback.cap (su2Coeff β) R / Real.sqrt (su2PoincareGap4D β)) *
          (∑ e ∈ A k, (S k).gNorm e (F k)) ≤
          (Feedback.cap (su2Coeff β) R / Real.sqrt (su2PoincareGap4D β)) * M_F :=
        mul_le_mul_of_nonneg_left (hF_bd k) (by positivity)
      exact mul_le_mul h1 (hG_bd k) (norm_nonneg _) (by positivity)
    have hcov_le : |(S k).cov (F k) (G k)| ≤ C_β * Real.exp (-(su2Rate4D β) * (k : ℝ)) :=
      hdec.trans (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le)
    calc
      (k : ℝ) ^ 8 * |(S k).cov (F k) (G k)|
          ≤ (k : ℝ) ^ 8 * (C_β * Real.exp (-(su2Rate4D β) * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hcov_le (by positivity)
      _ = C_β * ((k : ℝ) ^ 8 * Real.exp (-(su2Rate4D β) * (k : ℝ))) := by ring
  have hexp_zero : Tendsto (fun k : ℕ => (k : ℝ) ^ 8 * Real.exp (-(su2Rate4D β) * (k : ℝ)))
      atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8
    have hmul : Tendsto (fun k : ℕ => su2Rate4D β * (k : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hrate tendsto_natCast_atTop_atTop
    have hcomp := (h1.comp hmul).div_const (su2Rate4D β ^ 8)
    rw [zero_div] at hcomp
    refine hcomp.congr' ?_
    filter_upwards with k
    simp only [Function.comp_def, mul_pow, neg_mul]
    field_simp [hrate.ne']
  have hrhs_zero : Tendsto (fun k : ℕ =>
      Real.sqrt (C_β * ((k : ℝ) ^ 8 * Real.exp (-(su2Rate4D β) * (k : ℝ))))) atTop (𝓝 0) := by
    have hprod : Tendsto (fun k : ℕ => C_β * ((k : ℝ) ^ 8 * Real.exp (-(su2Rate4D β) * (k : ℝ))))
        atTop (𝓝 0) := by simpa using hexp_zero.const_mul C_β
    simpa [Real.sqrt_zero] using hprod.sqrt
  have htend : Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) ^ 8 * |(S k).cov (F k) (G k)|))
      atTop (𝓝 0) :=
    squeeze_zero (fun _ => Real.sqrt_nonneg _)
      (fun k => Real.sqrt_le_sqrt (hbound k)) hrhs_zero
  exact ⟨hbound, htend, smallMean_of_tendsto_zero (fun _ => Real.sqrt_nonneg _) htend⟩

/-- **General-Group Birkhoff Projective-Diameter Lattice Shear Decay**:
for ANY compact probability spaces `(X_k, μ_k)`, `(Y_k, ν_k)` with normalized wall density
`q_k` of Hilbert projective diameter `≤ D_k` (`HasProjDiam`), centered continuous shear
observables `f_k, g_k` (`Var ≤ M`) obey `|Cov(f_k, g_k)| ≤ (exp D_k - 1) * M`.
Hence whenever `k^8 (exp D_k - 1) → 0`, the rescaled shear amplitude `√(k^8 |Cov|)`
tends to `0` and discharges `Axis.SmallMean` for EVERY compact gauge group `G`! -/
theorem birkhoff_projDiam_lattice_shear_smallMean
    {X Y : ℕ → Type}
    [∀ k, TopologicalSpace (X k)] [∀ k, CompactSpace (X k)]
    [∀ k, SecondCountableTopology (X k)] [∀ k, MeasurableSpace (X k)] [∀ k, BorelSpace (X k)]
    [∀ k, TopologicalSpace (Y k)] [∀ k, CompactSpace (Y k)]
    [∀ k, SecondCountableTopology (Y k)] [∀ k, MeasurableSpace (Y k)] [∀ k, BorelSpace (Y k)]
    (μ : ∀ k, Measure (X k)) [∀ k, IsProbabilityMeasure (μ k)]
    (ν : ∀ k, Measure (Y k)) [∀ k, IsProbabilityMeasure (ν k)]
    (q : ∀ k, X k → Y k → ℝ) (D : ℕ → ℝ) (f : ∀ k, X k → ℝ) (g : ∀ k, Y k → ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (hq_cont : ∀ k, Continuous (fun p : X k × Y k => q k p.1 p.2))
    (hq_pos : ∀ k x y, 0 < q k x y)
    (hq_sum : ∀ k, ∫ x, ∫ y, q k x y ∂(ν k) ∂(μ k) = 1)
    (hD : ∀ k, HasProjDiam (q k) (D k))
    (hf_cont : ∀ k, Continuous (f k)) (hg_cont : ∀ k, Continuous (g k))
    (hf_zero : ∀ k, ∫ x, f k x * (∫ y, q k x y ∂(ν k)) ∂(μ k) = 0)
    (hf_var : ∀ k, ∫ x, (f k x) ^ 2 * (∫ y, q k x y ∂(ν k)) ∂(μ k) ≤ M)
    (hg_var : ∀ k, ∫ y, (g k y) ^ 2 * (∫ x, q k x y ∂(μ k)) ∂(ν k) ≤ M)
    (hD_decay : Tendsto (fun k : ℕ => (k : ℝ) ^ 8 * (Real.exp (D k) - 1)) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ =>
      Real.sqrt ((k : ℝ) ^ 8 * |∫ x, ∫ y, f k x * g k y * q k x y ∂(ν k) ∂(μ k)|)) atTop (𝓝 0) ∧
    Axis.SmallMean (fun k : ℕ =>
      Real.sqrt ((k : ℝ) ^ 8 * |∫ x, ∫ y, f k x * g k y * q k x y ∂(ν k) ∂(μ k)|)) := by
  have hbd : ∀ k : ℕ, (k : ℝ) ^ 8 * |∫ x, ∫ y, f k x * g k y * q k x y ∂(ν k) ∂(μ k)| ≤
      M * ((k : ℝ) ^ 8 * (Real.exp (D k) - 1)) := by
    intro k
    have hc := measure_centered_corr_of_projDiam (hq_cont k) (hq_pos k) (hq_sum k) (hD k)
      (hf_cont k) (hg_cont k) (hf_zero k)
    have hD_nn : 0 ≤ Real.exp (D k) - 1 := by linarith [Real.one_le_exp (hD k).1]
    have h1 : Real.sqrt (∫ x, (f k x) ^ 2 * (∫ y, q k x y ∂(ν k)) ∂(μ k)) ≤ Real.sqrt M :=
      Real.sqrt_le_sqrt (hf_var k)
    have h2 : Real.sqrt (∫ y, (g k y) ^ 2 * (∫ x, q k x y ∂(μ k)) ∂(ν k)) ≤ Real.sqrt M :=
      Real.sqrt_le_sqrt (hg_var k)
    have hprod : Real.sqrt (∫ x, (f k x) ^ 2 * (∫ y, q k x y ∂(ν k)) ∂(μ k)) *
        Real.sqrt (∫ y, (g k y) ^ 2 * (∫ x, q k x y ∂(μ k)) ∂(ν k)) ≤ M := by
      have hm := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rwa [Real.mul_self_sqrt hM] at hm
    have hcov : |∫ x, ∫ y, f k x * g k y * q k x y ∂(ν k) ∂(μ k)| ≤ (Real.exp (D k) - 1) * M := by
      calc
        |∫ x, ∫ y, f k x * g k y * q k x y ∂(ν k) ∂(μ k)|
            ≤ (Real.exp (D k) - 1) *
              Real.sqrt (∫ x, (f k x) ^ 2 * (∫ y, q k x y ∂(ν k)) ∂(μ k)) *
              Real.sqrt (∫ y, (g k y) ^ 2 * (∫ x, q k x y ∂(μ k)) ∂(ν k)) := hc
        _ = (Real.exp (D k) - 1) *
              (Real.sqrt (∫ x, (f k x) ^ 2 * (∫ y, q k x y ∂(ν k)) ∂(μ k)) *
               Real.sqrt (∫ y, (g k y) ^ 2 * (∫ x, q k x y ∂(μ k)) ∂(ν k))) := by ring
        _ ≤ (Real.exp (D k) - 1) * M := mul_le_mul_of_nonneg_left hprod hD_nn
    calc
      (k : ℝ) ^ 8 * |∫ x, ∫ y, f k x * g k y * q k x y ∂(ν k) ∂(μ k)|
          ≤ (k : ℝ) ^ 8 * ((Real.exp (D k) - 1) * M) :=
            mul_le_mul_of_nonneg_left hcov (by positivity)
      _ = M * ((k : ℝ) ^ 8 * (Real.exp (D k) - 1)) := by ring
  have hrhs_zero : Tendsto (fun k : ℕ =>
      Real.sqrt (M * ((k : ℝ) ^ 8 * (Real.exp (D k) - 1)))) atTop (𝓝 0) := by
    have hprod : Tendsto (fun k : ℕ => M * ((k : ℝ) ^ 8 * (Real.exp (D k) - 1))) atTop (𝓝 0) := by
      simpa using hD_decay.const_mul M
    simpa [Real.sqrt_zero] using hprod.sqrt
  have htend := squeeze_zero (fun _ => Real.sqrt_nonneg _)
    (fun k => Real.sqrt_le_sqrt (hbd k)) hrhs_zero
  exact ⟨htend, smallMean_of_tendsto_zero (fun _ => Real.sqrt_nonneg _) htend⟩

/-! ## 3. Universal 4D IR-CFT shear obstruction (Banks–Zaks & `N = 2` Seiberg–Witten) -/

/-- **Universal 4D IR-CFT Obstruction to Rotation-Shear Contraction**:
unifies PR #26's Maxwell/scalar falsification with `NonabelianRigidity.IRCFTObstruction`
(Banks–Zaks & `N = 2` Seiberg–Witten):
for ANY 4D theory with a nontrivial IR CFT central charge `c_IR > 0` producing a scale-invariant
spin-2 stress-tensor tail `c_IR / L^8 ≤ |S_shear(L)|`, ANY nonnegative shear amplitude `u(L)`
obeying the OS reflection bound `|S_shear(L)| ≤ u(L)^2 / L^8` obeys:
1. Universal scale-invariant floor `√c_IR ≤ u(L)` for all `L > 0`;
2. `¬ Tendsto (fun k => u (L₀ * 2^k)) atTop (𝓝 0)` for every `L₀ > 0`;
3. Whenever `1 / 10^25 < √c_IR`, `¬ Axis.SmallMean (fun k => u (L₀ * 2^k))`;
4. `1 ≤ contractionConst A O D` for every compatible dyadic rotation-shear system! -/
theorem universal_ir_cft_escapes_rotation_shear {c_IR L₀ : ℝ}
    (hc : 0 < c_IR) (hL₀ : 0 < L₀)
    {S_shear u : ℝ → ℝ} (hu_nn : ∀ L > 0, 0 ≤ u L)
    (hIR : ∀ L > 0, c_IR / L ^ 8 ≤ |S_shear L|)
    (hOS : ∀ L > 0, |S_shear L| ≤ u L ^ 2 / L ^ 8) :
    (∀ L > 0, Real.sqrt c_IR ≤ u L) ∧
    (¬ Tendsto (fun k : ℕ => u (L₀ * (2 : ℝ) ^ k)) atTop (𝓝 0)) ∧
    (1 / (10 : ℝ) ^ 25 < Real.sqrt c_IR → ¬ Axis.SmallMean (fun k : ℕ => u (L₀ * (2 : ℝ) ^ k))) ∧
    (∀ {ℓ A O D : ℝ}, 0 < ℓ → 0 ≤ A →
      u (dyadicScale ℓ 0) ≤ K_rot⁻¹ * contractionConst A O D →
      (∀ j, u (dyadicScale ℓ (j + 1)) ≤ K_rot * (u (dyadicScale ℓ j)) ^ 2) →
      (∀ {L₁ L₂}, 0 < L₁ → L₁ ≤ L₂ → u L₂ ≤ (L₂ / L₁) ^ 4 * u L₁) →
      1 ≤ contractionConst A O D) := by
  have hfloor : ∀ L > 0, Real.sqrt c_IR ≤ u L := by
    intro L hL
    have hL8 : 0 < L ^ 8 := pow_pos hL 8
    have hle : c_IR / L ^ 8 ≤ u L ^ 2 / L ^ 8 := (hIR L hL).trans (hOS L hL)
    have hsq : c_IR ≤ u L ^ 2 := (div_le_div_iff_of_pos_right hL8).mp hle
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (hu_nn L hL)] at hrt
  have hsqrt_pos : 0 < Real.sqrt c_IR := Real.sqrt_pos.mpr hc
  have hno_tend : ¬ Tendsto (fun k : ℕ => u (L₀ * (2 : ℝ) ^ k)) atTop (𝓝 0) := by
    intro htend
    have hlim_ge : Real.sqrt c_IR ≤ 0 :=
      ge_of_tendsto htend (Eventually.of_forall fun k => hfloor _ (by positivity))
    linarith
  have hno_mean : 1 / (10 : ℝ) ^ 25 < Real.sqrt c_IR →
      ¬ Axis.SmallMean (fun k : ℕ => u (L₀ * (2 : ℝ) ^ k)) := by
    intro hthresh hmean
    obtain ⟨n, hn1, hsum⟩ := frequently_atTop.mp hmean 1
    have hlow : (n : ℝ) * Real.sqrt c_IR ≤ ∑ k ∈ Finset.range n, u (L₀ * (2 : ℝ) ^ k) := by
      calc
        (n : ℝ) * Real.sqrt c_IR = ∑ _k ∈ Finset.range n, Real.sqrt c_IR := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range n, u (L₀ * (2 : ℝ) ^ k) :=
          Finset.sum_le_sum fun k _ => hfloor _ (by positivity)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hstrict : (n : ℝ) / (10 : ℝ) ^ 25 < (n : ℝ) * Real.sqrt c_IR := by
      have hm := mul_lt_mul_of_pos_left hthresh hn_pos
      linarith [hm, show (n : ℝ) * (1 / (10 : ℝ) ^ 25) = (n : ℝ) / (10 : ℝ) ^ 25 by ring]
    linarith
  have hno_contr : ∀ {ℓ A O D : ℝ}, 0 < ℓ → 0 ≤ A →
      u (dyadicScale ℓ 0) ≤ K_rot⁻¹ * contractionConst A O D →
      (∀ j, u (dyadicScale ℓ (j + 1)) ≤ K_rot * (u (dyadicScale ℓ j)) ^ 2) →
      (∀ {L₁ L₂}, 0 < L₁ → L₁ ≤ L₂ → u L₂ ≤ (L₂ / L₁) ^ 4 * u L₁) →
      1 ≤ contractionConst A O D := by
    intro ℓ A O D hℓ hA hbase hstep hpad
    by_contra! hlt
    exact hno_tend (tendsto_zero_of_contraction_lt_one hℓ hL₀ (contractionConst_nonneg hA) hlt
      hu_nn hbase hstep hpad)
  exact ⟨hfloor, hno_tend, hno_mean, hno_contr⟩

/-- **Exact `N = 2` Seiberg–Witten Separation (`IRCFTObstruction.swD2` vs Rotation-Shear)**:
in the exact closed-form `N = 2` Seiberg–Witten model (`nonabelian_rigidity/ir_cft_obstruction.lean`),
even though arbitrarily small photon coupling `ε > 0` traps the 2-point trace feedback `A(t)` on
any finite window `[T₁, T₂]`, the massless photon spin-2 continuum `swD2 ε L = 48 ε L^{-8}`
enforces the exact positive rotation-shear floor `u(L) ≥ √(48 ε) > 0` for all `L > 0`,
escaping `u(L₀ 2^k) → 0` and `contractionConst < 1`! -/
theorem seiberg_witten_escapes_rotation_shear {ε L₀ : ℝ} (hε : 0 < ε) (hL₀ : 0 < L₀)
    {u : ℝ → ℝ} (hu_nn : ∀ L > 0, 0 ≤ u L)
    (hOS : ∀ L > 0, IRCFTObstruction.swD2 ε L ≤ u L ^ 2 / L ^ 8) :
    (∀ L > 0, Real.sqrt (48 * ε) ≤ u L) ∧
    (¬ Tendsto (fun k : ℕ => u (L₀ * (2 : ℝ) ^ k)) atTop (𝓝 0)) := by
  have hrew : ∀ L > 0, (48 * ε) / L ^ 8 = IRCFTObstruction.swD2 ε L := fun L _ => by
    unfold IRCFTObstruction.swD2
    change (48 * ε) / L ^ 8 = 48 * ε * L ^ (-(8 : ℕ) : ℤ)
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
  have hIR : ∀ L > 0, (48 * ε) / L ^ 8 ≤ |IRCFTObstruction.swD2 ε L| := fun L hL => by
    rw [hrew L hL]; exact le_abs_self _
  have hOS' : ∀ L > 0, |IRCFTObstruction.swD2 ε L| ≤ u L ^ 2 / L ^ 8 := fun L hL => by
    have hnn : 0 ≤ IRCFTObstruction.swD2 ε L := by
      rw [← hrew L hL]; positivity
    rw [abs_of_nonneg hnn]
    exact hOS L hL
  obtain ⟨h1, h2, _, _⟩ := universal_ir_cft_escapes_rotation_shear (by positivity : 0 < 48 * ε)
    hL₀ hu_nn hIR hOS'
  exact ⟨h1, h2⟩

/-! ## 4. Unified `MasterAssembly` & `ContinuumBridge` Route-2 + lattice adapters -/

/-- Adapter: any `RotationShearSystem Q` with `contractionConst < 1` directly populates
`MasterAssembly.Route2ShearContract g R`. -/
def route2ShearContract_of_rotationShearSystem {g : Gauge} {R : Reference g} (Q : Theory R)
    (S : RotationShearSystem Q) (hb : contractionConst S.A S.O S.D < 1) :
    Route2ShearContract g R where
  Q := Q
  F := S.F
  d := fun j => S.u (S.L₀ * (2 : ℝ) ^ j)
  hd := fun j => S.u_nonneg _ (mul_pos S.hL₀ (by positivity))
  test := S.shear_seen
  mean := smallMean_of_tendsto_zero (fun j => S.u_nonneg _ (mul_pos S.hL₀ (by positivity)))
    (tendsto_zero_of_contraction_lt_one S.hℓ S.hL₀ (contractionConst_nonneg S.hA) hb
      S.u_nonneg S.base_bound S.split_step S.pad_mono)

/-- Adapter: Step 1's compact-group lattice 16-cell shear reduction directly populates
`MasterAssembly.Route2ShearContract g R`! -/
def route2ShearContract_of_lattice_16cell_shear
    {g : Gauge} {R : Reference g} (Q : Theory R)
    (F : AxisContinuum.Family Q)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (A : ℕ → Torus.Action G)
    (L : ℕ → ℕ → ℕ)
    (hL : ∀ j m_cut, 3 ≤ L j m_cut)
    (Z_F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ)
    (hD : ∀ j r m_cut, 1 ≤ r → DecoratedFourAxisStep (Z_F j m_cut) (2 * L j m_cut) r)
    (hP : ∀ j, Axis.Periodic (F.K j) (fun q : ℕ × ℕ =>
      (Z_F j q.2 (4 * q.1 * L j q.2) (4 * q.1 * L j q.2) (4 * q.1 * L j q.2) (4 * q.1 * L j q.2) /
        Torus.torus (A q.2) ν (4 * q.1 * L j q.2) (4 * q.1 * L j q.2) (4 * q.1 * L j q.2)
          (4 * q.1 * L j q.2)) ^ (1 / (16 * (q.1 : ℝ) ^ 4))))
    (hmean : ∃ᶠ n : ℕ in atTop, ∃ᶠ m_cut : ℕ in atTop,
      ∑ j ∈ Finset.range n,
        ((Z_F j m_cut (4 * L j m_cut) (4 * L j m_cut) (4 * L j m_cut) (4 * L j m_cut) /
          Torus.torus (A m_cut) ν (4 * L j m_cut) (4 * L j m_cut) (4 * L j m_cut) (4 * L j m_cut)) *
          Real.exp (15 * latticeThermalDefect (Torus.table (A m_cut) ν) (L j m_cut))) ^ (1 / 16 : ℝ)
        ≤ (n : ℝ) / 10 ^ 25) :
    Route2ShearContract g R where
  Q := Q
  F := F
  d := fun j => ‖F.K j‖
  hd := fun j => norm_nonneg (F.K j)
  test := fun j => seen_of_opNorm_le (le_refl ‖F.K j‖)
  mean := by
    have hdom : ∀ j, ∀ᶠ r in atTop, ∀ᶠ m_cut in atTop,
        (Z_F j m_cut (4 * r * L j m_cut) (4 * r * L j m_cut) (4 * r * L j m_cut) (4 * r * L j m_cut) /
          Torus.torus (A m_cut) ν (4 * r * L j m_cut) (4 * r * L j m_cut) (4 * r * L j m_cut)
            (4 * r * L j m_cut)) ^ (1 / (16 * (r : ℝ) ^ 4)) ≤
        ((Z_F j m_cut (4 * L j m_cut) (4 * L j m_cut) (4 * L j m_cut) (4 * L j m_cut) /
          Torus.torus (A m_cut) ν (4 * L j m_cut) (4 * L j m_cut) (4 * L j m_cut) (4 * L j m_cut)) *
          Real.exp (15 * latticeThermalDefect (Torus.table (A m_cut) ν) (L j m_cut))) ^ (1 / 16 : ℝ) := by
      intro j
      filter_upwards [eventually_ge_atTop 1] with r hr
      filter_upwards with m_cut
      obtain ⟨_, h1, h2⟩ := lattice_shear_16cell_bound (ν := ν) (A m_cut)
        (hL j m_cut) hr (hD j r m_cut hr)
      exact h1.trans h2
    exact (lattice_16cell_cutoffMean_to_smallMean hP hdom hmean).2

/-- Helper: dynamical surplus in the quadratic semigroup critical window directly proves
`F.PredictionTest p.toPredictions spacing δ`. -/
theorem predictionTest_of_dynamical_surplus_semigroup_window
    {g : Gauge} {R : Reference g} (Q : Theory R)
    (F : Vacuum.Family Q.sector) (p : SemigroupPredictions F)
    {spacing : ℕ → ℝ} {δ α C_dyn : ℝ}
    (_hδ : 0 < δ) (_hα_nn : 0 ≤ α)
    (hk : Tendsto F.κ atTop atTop)
    (hpos : ∀ᶠ n in atTop, 0 < spacing n ∧ δ ≤ F.κ n / 2)
    (hquad : Tendsto (fun n => F.κ n * spacing n ^ 2) atTop (𝓝 α))
    (hsurplus : ∀ x, ∀ hx : x ∈ F.probes, ∀ h : Q.sector.center x ≠ 0,
      ∃ᶠ t : ℝ in atTop, 0 < t ∧
        δ + (α / 6) * (third (detector Q.sector h) t / (detector Q.sector h).N t) < C_dyn ∧
        ∃ᶠ n in atTop,
          let E := F.read x hx h
          (C_dyn - F.κ n / 2) * (E.cutoff n).M t ≤ E.split.bend n t + E.split.vacuum n t) :
    F.PredictionTest p.toPredictions spacing δ := by
  have hh0 : Tendsto spacing atTop (𝓝 0) := by
    have hsq0 : Tendsto (fun n => spacing n ^ 2) atTop (𝓝 0) := by
      have hdiv := hquad.div_atTop hk
      refine hdiv.congr' ?_
      filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hkn
      field_simp [hkn.ne']
    have habs : Tendsto (fun n => |spacing n|) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr' (Eventually.of_forall fun n => Real.sqrt_sq_eq_abs (spacing n))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using habs)
  refine ⟨hpos, fun x hx h => ?_⟩
  let E := F.read x hx h
  refine (hsurplus x hx h).mono ?_
  rintro t ⟨ht, hmargin, hfreq_n⟩
  refine ⟨ht, ?_⟩
  have hct : (detector Q.sector h).cut < t := ht
  have hD : 0 < (detector Q.sector h).D t := (detector Q.sector h).pos hct
  have hN : 0 < (detector Q.sector h).N t :=
    (detector Q.sector h).moment_pos (excited Q.sector h) hct
  have hM : 0 < (detector Q.sector h).M t := div_pos hN hD
  obtain ⟨B4, _, hB4⟩ := fourth_ratio_eventually_bdd E.refinement hct
  have hcoeff_quad : Tendsto (fun n => (F.κ n / 2 - δ) * (spacing n ^ 2 / 3)) atTop (𝓝 (α / 6)) := by
    have h1 : Tendsto (fun n => F.κ n * spacing n ^ 2 / 6 - δ * spacing n ^ 2 / 3)
        atTop (𝓝 (α / 6 - 0)) := by
      refine (hquad.div_const 6).sub ?_
      simpa using ((hh0.pow 2).const_mul δ).div_const 3
    rw [sub_zero] at h1
    exact h1.congr fun n => by ring
  have hcoeff_cube : Tendsto (fun n => (F.κ n / 2 - δ) * (spacing n ^ 3 / 2) * B4) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (F.κ n * spacing n ^ 2) * spacing n / 4 -
        δ * spacing n ^ 3 / 2) atTop (𝓝 (α * 0 / 4 - 0)) := by
      refine ((hquad.mul hh0).div_const 4).sub ?_
      simpa using ((hh0.pow 3).const_mul δ).div_const 2
    simp only [mul_zero, zero_div, sub_self] at h1
    have h2 := h1.mul_const B4
    rw [zero_mul] at h2
    exact h2.congr fun n => by ring
  have hhead_lim : Tendsto (fun n => (C_dyn - δ) * (E.cutoff n).M t) atTop
      (𝓝 ((C_dyn - δ) * (detector Q.sector h).M t)) :=
    (mean_convergence E.refinement hct).const_mul (C_dyn - δ)
  have herr_lim : Tendsto (fun n =>
      (F.κ n / 2 - δ) * (spacing n ^ 2 / 3) * (third (E.cutoff n) t / (E.cutoff n).D t) +
      (F.κ n / 2 - δ) * (spacing n ^ 3 / 2) * B4) atTop
      (𝓝 ((α / 6) * (third (detector Q.sector h) t / (detector Q.sector h).D t))) := by
    simpa only [add_zero] using
      ((hcoeff_quad.mul (third_ratio_convergence E.refinement hct)).add hcoeff_cube)
  have hstrict : (α / 6) * (third (detector Q.sector h) t / (detector Q.sector h).D t) <
      (C_dyn - δ) * (detector Q.sector h).M t := by
    have hmul := mul_lt_mul_of_pos_right hmargin hM
    have h3 : third (detector Q.sector h) t / (detector Q.sector h).N t * (detector Q.sector h).M t =
        third (detector Q.sector h) t / (detector Q.sector h).D t := by
      unfold Spectrum.M; field_simp [hD.ne', hN.ne']
    rw [add_mul, mul_assoc, h3] at hmul
    linarith
  have hev_cmp : ∀ᶠ n in atTop,
      (F.κ n / 2 - δ) * (spacing n ^ 2 / 3) * (third (E.cutoff n) t / (E.cutoff n).D t) +
        (F.κ n / 2 - δ) * (spacing n ^ 3 / 2) * B4 <
      (C_dyn - δ) * (E.cutoff n).M t := by
    filter_upwards [(hhead_lim.sub herr_lim).eventually_const_lt (sub_pos.mpr hstrict)] with n hn
    linarith
  refine (hfreq_n.and_eventually (hpos.and (hB4.and hev_cmp))).mono ?_
  rintro n ⟨hsurp, ⟨hhn, hδκ⟩, hB4n, hlt⟩
  have hcnt : (E.cutoff n).cut < t := (E.refinement.cut n).trans_lt hct
  have hq := (p x hx h n t ht).gap_upper_quadratic hcnt hhn
  have h4le : (spacing n ^ 3 / 2) * (fourth (E.cutoff n) t / (E.cutoff n).D t) ≤
      (spacing n ^ 3 / 2) * B4 :=
    mul_le_mul_of_nonneg_left hB4n (by positivity)
  have hloss : (F.κ n / 2 - δ) * ((E.cutoff n).M t - (p.toPredictions x hx h n t ht).rate (spacing n)) ≤
      (F.κ n / 2 - δ) * (spacing n ^ 2 / 3) * (third (E.cutoff n) t / (E.cutoff n).D t) +
        (F.κ n / 2 - δ) * (spacing n ^ 3 / 2) * B4 := by
    have h0 : (E.cutoff n).M t - (p.toPredictions x hx h n t ht).rate (spacing n) ≤
        (spacing n ^ 2 / 3) * (third (E.cutoff n) t / (E.cutoff n).D t) +
          (spacing n ^ 3 / 2) * B4 := by
      dsimp only [E, SemigroupPredictions.toPredictions] at h4le ⊢
      linarith [hq, h4le]
    have h1 := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hδκ)
    linarith
  dsimp only [E] at hsurp hloss hlt ⊢
  linarith

/-- Adapter: PR #26's non-circular cubic `SU(2)` Gauss/Bochner discharge (`GaussVacuumControl`)
directly populates `MasterAssembly.Route2FlexibilityContract g R`. -/
def route2FlexibilityContract_of_gauss_vacuum_control
    {g : Gauge} {R : Reference g} (Q : Theory R)
    (F : Vacuum.Family Q.sector) (G : F.Blocks) (p : SemigroupPredictions F)
    {spacing : ℕ → ℝ} {δ α C_dyn : ℝ}
    (hδ : 0 < δ) (hα_nn : 0 ≤ α)
    (hk : Tendsto F.κ atTop atTop)
    (hpos : ∀ᶠ n in atTop, 0 < spacing n ∧ δ ≤ F.κ n / 2)
    (hquad : Tendsto (fun n => F.κ n * spacing n ^ 2) atTop (𝓝 α))
    (hctrl : ∀ x, ∀ hx : x ∈ F.probes, ∀ h : Q.sector.center x ≠ 0,
      ∃ᶠ t : ℝ in atTop, 0 < t ∧
        δ + (α / 6) * (third (detector Q.sector h) t / (detector Q.sector h).N t) < C_dyn ∧
        ∃ᶠ n in atTop, GaussVacuumControl (G x hx h) n t C_dyn) :
    Route2FlexibilityContract g R where
  Q := Q
  F := F
  p := p.toPredictions
  spacing := spacing
  δ := δ
  hδ := hδ
  test := by
    refine predictionTest_of_dynamical_surplus_semigroup_window (C_dyn := C_dyn)
      Q F p hδ hα_nn hk hpos hquad ?_
    intro x hx h
    refine (hctrl x hx h).mono ?_
    rintro t ⟨ht, hmargin, hfreq_n⟩
    refine ⟨ht, hmargin, hfreq_n.mono fun n hn => ?_⟩
    have hsurp := surplus_of_gaussVacuumControl (G x hx h) (show (detector Q.sector h).cut < t from ht) hn
    rwa [congrFun (F.common x hx h) n] at hsurp

/-- Adapter: PR #26's volume-independent localized magnetic floor (`LocalMagneticPass`)
directly populates `MasterAssembly.Route2FlexibilityContract g R`. -/
def route2FlexibilityContract_of_local_magnetic_floor
    {g : Gauge} {R : Reference g} (Q : Theory R)
    {P : Set Q.H} (total : Dense (Submodule.span ℂ P : Set Q.H))
    {B : ℕ → Vacuum.Magnetic.Box} [∀ n, DecidableEq (Vacuum.Magnetic.Axis (B n).Link)]
    (Nbr : ∀ n, Vacuum.Magnetic.Axis (B n).Link → Finset (Vacuum.Magnetic.Axis (B n).Link))
    (read : ∀ x ∈ P, ∀ h : Q.sector.center x ≠ 0,
      Vacuum.Magnetic.Match B (Vacuum.detector Q.sector h))
    (p : SemigroupPredictions (magneticFamily Q total B read))
    {spacing : ℕ → ℝ} {δ α C_dyn : ℝ}
    (hδ : 0 < δ) (hα_nn : 0 ≤ α)
    (hk : Tendsto (fun n => (B n).κ) atTop atTop)
    (hpos : ∀ᶠ n in atTop, 0 < spacing n ∧ δ ≤ (B n).κ / 2)
    (hquad : Tendsto (fun n => (B n).κ * spacing n ^ 2) atTop (𝓝 α))
    (hlocal : ∀ x, ∀ hx : x ∈ P, ∀ h : Q.sector.center x ≠ 0,
      ∃ᶠ t : ℝ in atTop, 0 < t ∧
        δ + (α / 6) * (third (detector Q.sector h) t / (detector Q.sector h).N t) < C_dyn ∧
        ∃ᶠ n in atTop, LocalMagneticPass ((read x hx h).probe n) (Nbr n) t C_dyn) :
    Route2FlexibilityContract g R where
  Q := Q
  F := magneticFamily Q total B read
  p := p.toPredictions
  spacing := spacing
  δ := δ
  hδ := hδ
  test := by
    refine predictionTest_of_dynamical_surplus_semigroup_window (C_dyn := C_dyn)
      Q (magneticFamily Q total B read) p hδ hα_nn hk hpos hquad ?_
    intro x hx h
    refine (hlocal x hx h).mono ?_
    rintro t ⟨ht, hmargin, hfreq_n⟩
    refine ⟨ht, hmargin, hfreq_n.mono fun n hn => ?_⟩
    have hlow := localMagneticPass_net_lower ((read x hx h).probe n) (Nbr n)
      (by rw [((read x hx h).probe n).zero]; exact ht) hn
    dsimp only [magneticFamily, Vacuum.Magnetic.Match.experiment]
    linarith

/-- **Full Campaign Closure (`ContinuumBridge.OSContinuumInput` → `RotationShear` Converse)**:
any `I : ContinuumBridge.OSContinuumInput g` with a positive OS Hamiltonian spectral gap
`I.HamiltonianSpecGap Δ` (`Δ > 0`) has `I.toTheory.Massive`, unique mass `m ≥ Δ`, and
automatically forces EVERY centered slab operator `S₀` to satisfy
`‖paddedOpComplex I.toTheory.sector.T S₀ (L₀ * 2^j)‖ → 0` and `Axis.SmallMean`! -/
theorem os_continuum_gap_implies_padded_shear_smallMean
    {g : Gauge} (I : OSContinuumInput g) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : I.HamiltonianSpecGap Δ)
    (S₀ : I.toTheory.H →L[ℂ] I.toTheory.H)
    (hvac_r : S₀ I.toTheory.sector.Ω = 0)
    (hvac_l : ∀ x : I.toTheory.H, inner ℂ I.toTheory.sector.Ω (S₀ x) = 0)
    {L₀ : ℝ} (hL₀ : 0 < L₀) :
    (∃ m : ℝ, Δ ≤ m ∧ Final.AtMass I.toTheory m) ∧
    Tendsto (fun j : ℕ => ‖paddedOpComplex I.toTheory.sector.T S₀ (L₀ * (2 : ℝ) ^ j)‖) atTop (𝓝 0) ∧
    Axis.SmallMean (fun j : ℕ => ‖paddedOpComplex I.toTheory.sector.T S₀ (L₀ * (2 : ℝ) ^ j)‖) := by
  obtain ⟨m, hΔm, hm⟩ := (I.hamiltonian_spec_iff_atMass hΔ).mp hgap
  have hmass : I.toTheory.Massive :=
    I.toTheory.massive_iff.mpr ⟨m, I.toTheory.sector.gap_iff_open.mpr ⟨hm.1, hm.2.1⟩⟩
  obtain ⟨htend, hsm⟩ := gapped_theory_padded_shear_smallMean I.toTheory hmass S₀ hvac_r hvac_l hL₀
  exact ⟨⟨m, hΔm, hm⟩, htend, hsm⟩

/-- **Multiscale RG Basin → Padded Shear Contraction Bridge**:
combines `NonabelianRigidity.multiscale_rg_continuum_mass_gap` with `RotationShear.paddedOpReal`:
if a lattice scaling limit `Survival.Scaling S D a` enters the 4D `SU(2)` Otto–Reznikoff basin
`0 < β_eff k ≤ β_target < √3 / 9` at dyadic blocking scale `2^(r k) * a k ≤ ℓ_*`, then on the
reconstructed real OS Hilbert space `OSContHilbert S`, EVERY vacuum-killing bounded slab
operator `S₀` satisfies `‖paddedOpReal (osContSemigroup S) S₀ L‖ ≤ L⁴ exp(-δ L) ‖S₀‖ → 0`
(with `δ = su2Rate4D β_target / ℓ_* > 0`) and discharges `Axis.SmallMean`! -/
theorem multiscale_rg_implies_padded_shear_smallMean
    {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a : ℕ → ℝ}
    (hScale : Survival.Scaling S D a)
    {r : ℕ → ℕ} {β_eff : ℕ → ℝ} {β_target ℓ_star : ℝ}
    (hβt_pos : 0 < β_target) (hβt_lt : β_target < Real.sqrt 3 / 9)
    (hℓ_pos : 0 < ℓ_star)
    (hβ_pos : ∀ k, 0 < β_eff k)
    (hβ_le : ∀ k, β_eff k ≤ β_target)
    (hPhysScale : ∀ k, ((2 : ℝ) ^ (r k)) * a k ≤ ℓ_star)
    (hBlockedGap : ∀ k, ∀ x : OSHilbert (D k), ⟪x, osVac (D k)⟫ = 0 →
      ⟪x, (osTransfer (D k))^[2 ^ (r k)] x⟫ ≤
        Real.exp (-(su2Rate4D (β_eff k))) * ‖x‖ ^ 2)
    (S₀ : OSContHilbert S →L[ℝ] OSContHilbert S)
    (hvac_r : S₀ (osContVac S) = 0)
    (hvac_l : ∀ x : OSContHilbert S, ⟪osContVac S, S₀ x⟫ = 0)
    {L₀ : ℝ} (hL₀ : 0 < L₀) :
    let δ := su2Rate4D β_target / ℓ_star
    0 < δ ∧
    (∀ L > 0, ‖paddedOpReal (osContSemigroup S) S₀ L‖ ≤ L ^ 4 * Real.exp (-δ * L) * ‖S₀‖) ∧
    Tendsto (fun j : ℕ => ‖paddedOpReal (osContSemigroup S) S₀ (L₀ * (2 : ℝ) ^ j)‖) atTop (𝓝 0) ∧
    Axis.SmallMean (fun j : ℕ => ‖paddedOpReal (osContSemigroup S) S₀ (L₀ * (2 : ℝ) ^ j)‖) := by
  dsimp only
  obtain ⟨hδ_pos, hgap⟩ := multiscale_rg_continuum_mass_gap hScale hβt_pos hβt_lt hℓ_pos
    hβ_pos hβ_le hPhysScale hBlockedGap
  obtain ⟨_, hvac_norm, _, hadd, hvac, hsymm, _, _, hgap_bd⟩ := hgap
  set δ : ℝ := su2Rate4D β_target / ℓ_star
  have hdecay_vec : ∀ (t : ℝ), 0 ≤ t → ∀ v : OSContHilbert S, ⟪v, osContVac S⟫ = 0 →
      ‖osContSemigroup S t v‖ ≤ Real.exp (-δ * t) * ‖v‖ := by
    intro t ht v hv
    have hsq : ‖osContSemigroup S t v‖ ^ 2 ≤ (Real.exp (-δ * t) * ‖v‖) ^ 2 := by
      have hnorm : ‖osContSemigroup S t v‖ ^ 2 = ⟪osContSemigroup S t v, osContSemigroup S t v⟫ :=
        (real_inner_self_eq_norm_sq _).symm
      have hsym : ⟪osContSemigroup S t v, osContSemigroup S t v⟫ =
          ⟪v, osContSemigroup S (t + t) v⟫ := by
        rw [hsymm ht, hadd ht ht, ContinuousLinearMap.comp_apply]
      rw [hnorm, hsym]
      have hd := hgap_bd (add_nonneg ht ht) v hv
      have hexp : Real.exp (-δ * (t + t)) = Real.exp (-δ * t) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hexp] at hd
      rw [mul_pow]
      exact hd
    exact le_of_sq_le_sq hsq (by positivity)
  have hnorm_bd : ∀ L > 0, ‖paddedOpReal (osContSemigroup S) S₀ L‖ ≤
      L ^ 4 * Real.exp (-δ * L) * ‖S₀‖ := by
    intro L hL
    have hhalf : 0 ≤ L / 2 := by linarith
    have hcore : ‖(osContSemigroup S (L / 2)).comp (S₀.comp (osContSemigroup S (L / 2)))‖ ≤
        Real.exp (-δ * L) * ‖S₀‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      let xc : OSContHilbert S := x - ⟪x, osContVac S⟫ • osContVac S
      have hxc_orth : ⟪xc, osContVac S⟫ = 0 := by
        dsimp only [xc]
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          hvac_norm, one_pow, mul_one, sub_self]
      have hx_split : x = xc + ⟪x, osContVac S⟫ • osContVac S := by
        dsimp only [xc]; abel
      have hTx : osContSemigroup S (L / 2) x =
          osContSemigroup S (L / 2) xc + ⟪x, osContVac S⟫ • osContVac S := by
        conv_lhs => rw [hx_split]
        rw [map_add, map_smul, hvac hhalf]
      have hS0_Tx : S₀ (osContSemigroup S (L / 2) x) = S₀ (osContSemigroup S (L / 2) xc) := by
        rw [hTx, map_add, map_smul, hvac_r, smul_zero, add_zero]
      simp only [ContinuousLinearMap.comp_apply, hS0_Tx]
      have h1 := hdecay_vec (L / 2) hhalf (S₀ (osContSemigroup S (L / 2) xc))
        (by rw [real_inner_comm]; exact hvac_l _)
      have h2 := S₀.le_opNorm (osContSemigroup S (L / 2) xc)
      have h3 := hdecay_vec (L / 2) hhalf xc hxc_orth
      have hxc_le : ‖xc‖ ≤ ‖x‖ := by
        have hsq : ‖xc‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          have hpyth : ‖x‖ ^ 2 = ‖xc‖ ^ 2 + ‖⟪x, osContVac S⟫ • osContVac S‖ ^ 2 := by
            have horth : ⟪xc, ⟪x, osContVac S⟫ • osContVac S⟫ = 0 := by
              rw [real_inner_smul_right, hxc_orth, mul_zero]
            conv_lhs => rw [hx_split]
            rw [norm_add_sq_real, horth]; ring
          linarith [sq_nonneg ‖⟪x, osContVac S⟫ • osContVac S‖]
        exact le_of_sq_le_sq hsq (norm_nonneg x)
      have hexp_mul : Real.exp (-δ * (L / 2)) * Real.exp (-δ * (L / 2)) = Real.exp (-δ * L) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        ‖osContSemigroup S (L / 2) (S₀ (osContSemigroup S (L / 2) xc))‖
            ≤ Real.exp (-δ * (L / 2)) * ‖S₀ (osContSemigroup S (L / 2) xc)‖ := h1
        _ ≤ Real.exp (-δ * (L / 2)) * (‖S₀‖ * ‖osContSemigroup S (L / 2) xc‖) :=
              mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ ≤ Real.exp (-δ * (L / 2)) * (‖S₀‖ * (Real.exp (-δ * (L / 2)) * ‖xc‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (norm_nonneg S₀))
                (Real.exp_pos _).le
        _ = (Real.exp (-δ * (L / 2)) * Real.exp (-δ * (L / 2))) * ‖S₀‖ * ‖xc‖ := by ring
        _ = Real.exp (-δ * L) * ‖S₀‖ * ‖xc‖ := by rw [hexp_mul]
        _ ≤ Real.exp (-δ * L) * ‖S₀‖ * ‖x‖ := mul_le_mul_of_nonneg_left hxc_le (by positivity)
    unfold paddedOpReal
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      L ^ 4 * ‖(osContSemigroup S (L / 2)).comp (S₀.comp (osContSemigroup S (L / 2)))‖
          ≤ L ^ 4 * (Real.exp (-δ * L) * ‖S₀‖) := mul_le_mul_of_nonneg_left hcore (by positivity)
      _ = L ^ 4 * Real.exp (-δ * L) * ‖S₀‖ := by ring
  have hL_tend : Tendsto (fun L : ℝ => ‖paddedOpReal (osContSemigroup S) S₀ L‖) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
    have hmul : Tendsto (fun L : ℝ => δ * L) atTop atTop :=
      Tendsto.const_mul_atTop hδ_pos tendsto_id
    have hcomp := (h1.comp hmul).div_const (δ ^ 4)
    rw [zero_div] at hcomp
    have hbound_zero : Tendsto (fun L : ℝ => L ^ 4 * Real.exp (-δ * L) * ‖S₀‖) atTop (𝓝 0) := by
      have hrew : Tendsto (fun L : ℝ => L ^ 4 * Real.exp (-δ * L)) atTop (𝓝 0) := by
        refine hcomp.congr' ?_
        filter_upwards with L
        simp only [Function.comp_def, mul_pow, neg_mul]
        field_simp [hδ_pos.ne']
      simpa using hrew.mul_const ‖S₀‖
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact hnorm_bd L hL
  have hscale : Tendsto (fun j : ℕ => L₀ * (2 : ℝ) ^ j) atTop atTop :=
    Tendsto.const_mul_atTop hL₀ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have htend := hL_tend.comp hscale
  exact ⟨hδ_pos, hnorm_bd, htend, smallMean_of_tendsto_zero (fun _ => norm_nonneg _) htend⟩

end YMMassGap.RotationShear
