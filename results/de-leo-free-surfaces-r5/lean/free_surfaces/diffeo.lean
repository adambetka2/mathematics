module
public import free_surfaces.models
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold NNReal
open Filter Topology Set Module Real
local notation "I" => 𝓘(ℝ, Plane)

/-! ### 1. Euclidean radius and 2×2 linear equivalences on `Plane` -/

/-- Squared Euclidean radius on `Plane = ℝ × ℝ`. -/
def radSq (z : Plane) : ℝ := z.1 ^ 2 + z.2 ^ 2

@[simp] lemma radSq_zero : radSq 0 = 0 := by simp [radSq]

lemma radSq_nonneg (z : Plane) : 0 ≤ radSq z := by
  unfold radSq; positivity

lemma radSq_smul (c : ℝ) (z : Plane) : radSq (c • z) = c ^ 2 * radSq z := by
  simp only [radSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma radSq_flip (z : Plane) : radSq (z.1, -z.2) = radSq z := by
  simp [radSq]

lemma radSq_contDiff : ContDiff ℝ ∞ radSq := by
  unfold radSq; fun_prop

lemma norm_le_of_radSq_le {z : Plane} {r : ℝ} (hr : 0 ≤ r) (h : radSq z ≤ r ^ 2) :
    ‖z‖ ≤ r := by
  rw [Prod.norm_def, max_le_iff]
  unfold radSq at h
  constructor
  · rw [Real.norm_eq_abs]; exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg z.2]) hr
  · rw [Real.norm_eq_abs]; exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg z.1]) hr

lemma radSq_le_of_norm_le {z : Plane} {r : ℝ} (h : ‖z‖ ≤ r) :
    radSq z ≤ 2 * r ^ 2 := by
  rw [Prod.norm_def, max_le_iff] at h
  have h1 : z.1 ^ 2 ≤ r ^ 2 := by
    have := h.1; rw [Real.norm_eq_abs] at this
    nlinarith [abs_nonneg z.1, sq_abs z.1]
  have h2 : z.2 ^ 2 ≤ r ^ 2 := by
    have := h.2; rw [Real.norm_eq_abs] at this
    nlinarith [abs_nonneg z.2, sq_abs z.2]
  unfold radSq; linarith

lemma radSq_eq_zero_iff {z : Plane} : radSq z = 0 ↔ z = 0 := by
  constructor
  · intro h
    unfold radSq at h
    apply Prod.ext <;> dsimp <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  · rintro rfl; exact radSq_zero

/-- Explicit 2×2 linear map `(x, y) ↦ (a x + b y, c x + d y)` on `Plane`. -/
def planeLinear (a b c d : ℝ) : Plane →L[ℝ] Plane :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] lemma planeLinear_apply (a b c d : ℝ) (z : Plane) :
    planeLinear a b c d z = (a * z.1 + b * z.2, c * z.1 + d * z.2) := rfl

/-- Explicit 2×2 continuous linear equivalence on `Plane` when `a d - b c ≠ 0`. -/
def planeEquiv (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) : Plane ≃L[ℝ] Plane :=
  let Δ := a * d - b * c
  ContinuousLinearEquiv.ofContinuousLinearMap
    (planeLinear a b c d)
    (planeLinear (d / Δ) (-b / Δ) (-c / Δ) (a / Δ))
    (by
      apply ContinuousLinearMap.ext; intro z
      ext <;> simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        planeLinear_apply] <;> field_simp [Δ, hdet] <;> ring)
    (by
      apply ContinuousLinearMap.ext; intro z
      ext <;> simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        planeLinear_apply] <;> field_simp [Δ, hdet] <;> ring)

/-- Determinant of a continuous linear endomorphism of `Plane`. -/
def detPlane (L : Plane →L[ℝ] Plane) : ℝ :=
  (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2

lemma planeLinear_of_clm (L : Plane →L[ℝ] Plane) :
    L = planeLinear (L (1, 0)).1 (L (0, 1)).1 (L (1, 0)).2 (L (0, 1)).2 := by
  apply ContinuousLinearMap.ext; intro z
  have hz : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hz, map_add, map_smul, map_smul]
  ext <;> simp [planeLinear_apply] <;> ring

lemma detPlane_id : detPlane (ContinuousLinearMap.id ℝ Plane) = 1 := by
  simp [detPlane]

lemma detPlane_comp (L₁ L₂ : Plane →L[ℝ] Plane) :
    detPlane (L₁.comp L₂) = detPlane L₁ * detPlane L₂ := by
  have h1 := planeLinear_of_clm L₁
  have h2 := planeLinear_of_clm L₂
  set a₁ := (L₁ (1, 0)).1; set b₁ := (L₁ (0, 1)).1
  set c₁ := (L₁ (1, 0)).2; set d₁ := (L₁ (0, 1)).2
  set a₂ := (L₂ (1, 0)).1; set b₂ := (L₂ (0, 1)).1
  set c₂ := (L₂ (1, 0)).2; set d₂ := (L₂ (0, 1)).2
  have heq1 : L₁ (L₂ (1, 0)) = (a₁ * a₂ + b₁ * c₂, c₁ * a₂ + d₁ * c₂) := by
    conv_lhs => rw [h1]
    simp [planeLinear_apply, a₂, c₂]
  have heq2 : L₁ (L₂ (0, 1)) = (a₁ * b₂ + b₁ * d₂, c₁ * b₂ + d₁ * d₂) := by
    conv_lhs => rw [h1]
    simp [planeLinear_apply, b₂, d₂]
  unfold detPlane
  simp only [ContinuousLinearMap.comp_apply, heq1, heq2]
  ring

lemma detPlane_ne_zero_of_equiv (L : Plane ≃L[ℝ] Plane) :
    detPlane (L : Plane →L[ℝ] Plane) ≠ 0 := by
  intro h0
  have h1 := detPlane_comp (L.symm : Plane →L[ℝ] Plane) (L : Plane →L[ℝ] Plane)
  have hid : (L.symm : Plane →L[ℝ] Plane).comp (L : Plane →L[ℝ] Plane) =
      ContinuousLinearMap.id ℝ Plane := by
    apply ContinuousLinearMap.ext; intro z; simp
  rw [hid, detPlane_id, h0, mul_zero] at h1
  norm_num at h1

def flipLinear : Plane ≃L[ℝ] Plane :=
  planeEquiv 1 0 0 (-1) (by norm_num)

@[simp] lemma flipLinear_apply (z : Plane) : flipLinear z = (z.1, -z.2) := by
  ext <;> simp [flipLinear, planeEquiv, planeLinear_apply]

lemma detPlane_flipLinear : detPlane (flipLinear : Plane →L[ℝ] Plane) = -1 := by
  simp [detPlane, flipLinear_apply]

lemma norm_planeLinear_le (a b c d : ℝ) :
    ‖planeLinear a b c d‖ ≤ max (|a| + |b|) (|c| + |d|) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_trans (by positivity) (le_max_left _ _)) fun z => ?_
  rw [Prod.norm_def, Prod.norm_def]
  simp only [planeLinear_apply, Real.norm_eq_abs, max_le_iff]
  have hz1 : |z.1| ≤ max |z.1| |z.2| := le_max_left _ _
  have hz2 : |z.2| ≤ max |z.1| |z.2| := le_max_right _ _
  constructor
  · calc |a * z.1 + b * z.2| ≤ |a * z.1| + |b * z.2| := abs_add_le _ _
      _ = |a| * |z.1| + |b| * |z.2| := by rw [abs_mul, abs_mul]
      _ ≤ |a| * max |z.1| |z.2| + |b| * max |z.1| |z.2| := by gcongr
      _ = (|a| + |b|) * max |z.1| |z.2| := by ring
      _ ≤ max (|a| + |b|) (|c| + |d|) * max |z.1| |z.2| := by
        gcongr; exact le_max_left _ _
  · calc |c * z.1 + d * z.2| ≤ |c * z.1| + |d * z.2| := abs_add_le _ _
      _ = |c| * |z.1| + |d| * |z.2| := by rw [abs_mul, abs_mul]
      _ ≤ |c| * max |z.1| |z.2| + |d| * max |z.1| |z.2| := by gcongr
      _ = (|c| + |d|) * max |z.1| |z.2| := by ring
      _ ≤ max (|a| + |b|) (|c| + |d|) * max |z.1| |z.2| := by
        gcongr; exact le_max_right _ _

/-- If `‖L‖ ≤ 1/4`, then `id + L` is a continuous linear equivalence on `Plane`. -/
def planeIdAddEquiv (L : Plane →L[ℝ] Plane) (hL : ‖L‖ ≤ 1 / 4) : Plane ≃L[ℝ] Plane :=
  let a := (L (1, 0)).1
  let b := (L (0, 1)).1
  let c := (L (1, 0)).2
  let d := (L (0, 1)).2
  have ha : |a| ≤ 1 / 4 := by
    have h1 : ‖L (1, 0)‖ ≤ 1 / 4 := by
      calc ‖L (1, 0)‖ ≤ ‖L‖ * ‖((1 : ℝ), (0 : ℝ))‖ := L.le_opNorm _
        _ = ‖L‖ := by simp [Prod.norm_def]
        _ ≤ 1 / 4 := hL
    exact (le_max_left _ _).trans (by simpa [Prod.norm_def, Real.norm_eq_abs] using h1)
  have hc : |c| ≤ 1 / 4 := by
    have h1 : ‖L (1, 0)‖ ≤ 1 / 4 := by
      calc ‖L (1, 0)‖ ≤ ‖L‖ * ‖((1 : ℝ), (0 : ℝ))‖ := L.le_opNorm _
        _ = ‖L‖ := by simp [Prod.norm_def]
        _ ≤ 1 / 4 := hL
    exact (le_max_right _ _).trans (by simpa [Prod.norm_def, Real.norm_eq_abs] using h1)
  have hb : |b| ≤ 1 / 4 := by
    have h1 : ‖L (0, 1)‖ ≤ 1 / 4 := by
      calc ‖L (0, 1)‖ ≤ ‖L‖ * ‖((0 : ℝ), (1 : ℝ))‖ := L.le_opNorm _
        _ = ‖L‖ := by simp [Prod.norm_def]
        _ ≤ 1 / 4 := hL
    exact (le_max_left _ _).trans (by simpa [Prod.norm_def, Real.norm_eq_abs] using h1)
  have hd : |d| ≤ 1 / 4 := by
    have h1 : ‖L (0, 1)‖ ≤ 1 / 4 := by
      calc ‖L (0, 1)‖ ≤ ‖L‖ * ‖((0 : ℝ), (1 : ℝ))‖ := L.le_opNorm _
        _ = ‖L‖ := by simp [Prod.norm_def]
        _ ≤ 1 / 4 := hL
    exact (le_max_right _ _).trans (by simpa [Prod.norm_def, Real.norm_eq_abs] using h1)
  have hdet : (1 + a) * (1 + d) - b * c ≠ 0 := by
    have ha' := abs_le.mp ha
    have hb' := abs_le.mp hb
    have hc' := abs_le.mp hc
    have hd' := abs_le.mp hd
    have hbc : b * c ≤ 1 / 16 := by
      calc b * c ≤ |b * c| := le_abs_self _
        _ = |b| * |c| := abs_mul b c
        _ ≤ (1 / 4) * (1 / 4) := mul_le_mul hb hc (abs_nonneg c) (by norm_num)
        _ = 1 / 16 := by norm_num
    nlinarith
  planeEquiv (1 + a) b c (1 + d) hdet

lemma planeIdAddEquiv_coe (L : Plane →L[ℝ] Plane) (hL : ‖L‖ ≤ 1 / 4) :
    (planeIdAddEquiv L hL : Plane →L[ℝ] Plane) = ContinuousLinearMap.id ℝ Plane + L := by
  have h := planeLinear_of_clm L
  apply ContinuousLinearMap.ext; intro z
  change planeLinear (1 + (L (1, 0)).1) (L (0, 1)).1 (L (1, 0)).2 (1 + (L (0, 1)).2) z = z + L z
  conv_rhs => rw [h]
  ext <;> simp [planeLinear_apply] <;> ring

/-! ### 2. Global contraction-perturbation diffeomorphism on `Plane` -/

/-- If `h : Plane → Plane` is `C^∞` with `‖Dh(z)‖ ≤ 1/4` everywhere, then `z ↦ z + h z`
is a global `C^∞` diffeomorphism of `Plane`. -/
def planeDiffeoOfLip {h : Plane → Plane} (hh : ContDiff ℝ ∞ h)
    (hlip : ∀ z, ‖fderiv ℝ h z‖ ≤ 1 / 4) : SmoothDiffeo Plane Plane :=
  let K : ℝ≥0 := ⟨1 / 4, by norm_num⟩
  have hL : LipschitzWith K h :=
    lipschitzWith_of_nnNorm_fderiv_le (hh.differentiable (by simp))
      (fun z => by change ‖fderiv ℝ h z‖ ≤ 1 / 4; exact hlip z)
  have hcontr : ∀ w : Plane, ContractingWith K (fun z => w - h z) := fun w => by
    refine ⟨by rw [← NNReal.coe_lt_coe]; change (1 / 4 : ℝ) < 1; norm_num, ?_⟩
    exact LipschitzWith.of_dist_le_mul fun x y => by
      simpa [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] using hL.dist_le_mul x y
  let f : Plane → Plane := fun z => z + h z
  let g : Plane → Plane := fun w => (hcontr w).fixedPoint (fun z => w - h z)
  have hfg : ∀ w, f (g w) = w := fun w => by
    have hfix : w - h (g w) = g w := (hcontr w).fixedPoint_isFixedPt
    have := congrArg (· + h (g w)) hfix
    simpa [f, sub_add_cancel] using this.symm
  have hgf : ∀ z, g (f z) = z := fun z => by
    have hfix : Function.IsFixedPt (fun u => f z - h u) z := by
      change z + h z - h z = z
      simp
    exact ((hcontr (f z)).fixedPoint_unique hfix).symm
  have hf_smooth : ContDiff ℝ ∞ f := contDiff_id.add hh
  have hg_smooth : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro w
    set z := g w
    have hfz : f z = w := hfg w
    have hderiv : HasFDerivAt f ((planeIdAddEquiv (fderiv ℝ h z) (hlip z) : Plane ≃L[ℝ] Plane) :
        Plane →L[ℝ] Plane) z := by
      rw [planeIdAddEquiv_coe]
      exact (hasFDerivAt_id z).add (hh.differentiable (by simp) z).hasFDerivAt
    let e := (hf_smooth.contDiffAt (x := z)).toOpenPartialHomeomorph f hderiv (by simp)
    have hw_tgt : w ∈ e.target := by
      rw [← hfz]
      exact (hf_smooth.contDiffAt (x := z)).image_mem_toOpenPartialHomeomorph_target hderiv (by simp)
    have hloc : ContDiffAt ℝ ∞ e.symm w := by
      rw [← hfz]
      exact (hf_smooth.contDiffAt (x := z)).to_localInverse hderiv (by simp)
    refine hloc.congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds hw_tgt] with y hy
    have h1 : f (e.symm y) = y := e.right_inv hy
    calc g y = g (f (e.symm y)) := by rw [h1]
      _ = e.symm y := hgf _
  { toEquiv := ⟨f, g, hgf, hfg⟩
    smooth_toFun := hf_smooth.contMDiff
    smooth_invFun := hg_smooth.contMDiff }

@[simp] lemma planeDiffeoOfLip_apply {h : Plane → Plane} (hh : ContDiff ℝ ∞ h)
    (hlip : ∀ z, ‖fderiv ℝ h z‖ ≤ 1 / 4) (z : Plane) :
    planeDiffeoOfLip hh hlip z = z + h z := rfl

lemma planeDiffeoOfLip_eq_self {h : Plane → Plane} (hh : ContDiff ℝ ∞ h)
    (hlip : ∀ z, ‖fderiv ℝ h z‖ ≤ 1 / 4) {z : Plane} (hz : h z = 0) :
    planeDiffeoOfLip hh hlip z = z := by
  simp [planeDiffeoOfLip_apply, hz]

lemma planeDiffeoOfLip_symm_eq_self {h : Plane → Plane} (hh : ContDiff ℝ ∞ h)
    (hlip : ∀ z, ‖fderiv ℝ h z‖ ≤ 1 / 4) {z : Plane} (hz : h z = 0) :
    (planeDiffeoOfLip hh hlip).symm z = z := by
  have h1 := planeDiffeoOfLip_eq_self hh hlip hz
  conv_lhs => rw [← h1]
  exact (planeDiffeoOfLip hh hlip).symm_apply_apply z

/-! ### 3. Extending compactly supported `Plane` diffeomorphisms to a surface `M` -/

lemma closedDisk_isCompact (r : ℝ) : IsCompact {z : Plane | radSq z ≤ r ^ 2} := by
  have hclosed : IsClosed {z : Plane | radSq z ≤ r ^ 2} :=
    isClosed_le radSq_contDiff.continuous continuous_const
  have hsub : {z : Plane | radSq z ≤ r ^ 2} ⊆ Metric.closedBall (0 : Plane) |r| := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_of_radSq_le (abs_nonneg r) (by simpa [sq_abs] using hz)
  exact (isCompact_closedBall (0 : Plane) |r|).of_isClosed_subset hclosed hsub

lemma Spot.map_coords {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
    (p : Spot M) {x : M} (hx : x ∈ p.chart.source) :
    p.map (p.coords x) = x := by
  simp [Spot.map, Spot.coords, p.chart.left_inv hx]

lemma Spot.coords_map {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
    (p : Spot M) {z : Plane} (hz : p.center + z ∈ p.chart.target) :
    p.coords (p.map z) = z := by
  simp [Spot.map, Spot.coords, p.chart.right_inv hz]

lemma Spot.map_mem_source {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
    (p : Spot M) {z : Plane} (hz : p.center + z ∈ p.chart.target) :
    p.map z ∈ p.chart.source :=
  p.chart.map_target hz

lemma Spot.exists_disk_radius {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
    (p : Spot M) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : Plane, radSq z ≤ R ^ 2 → p.center + z ∈ p.chart.target := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp p.chart.open_target p.center p.inside
  refine ⟨r / 2, by positivity, fun z hz => hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  have hle := norm_le_of_radSq_le (by positivity : (0 : ℝ) ≤ r / 2) hz
  linarith

section ExtendDiffeo
open Classical

/-- Extend a `Plane` diffeomorphism supported inside `radSq < (R/2)^2` to a global `C^∞`
diffeomorphism of a Hausdorff smooth surface `M`, acting as the identity outside the compact
disk `p.map '' {radSq ≤ (R/2)^2}`. -/
def extendDiffeoToManifold {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Plane M] [IsManifold I ∞ M]
    (p : Spot M) {R : ℝ} (hRpos : 0 < R)
    (hR : ∀ z : Plane, radSq z ≤ R ^ 2 → p.center + z ∈ p.chart.target)
    (φ : SmoothDiffeo Plane Plane)
    (hsupp : ∀ z : Plane, (R / 2) ^ 2 ≤ radSq z → φ z = z) : SmoothDiffeo M M :=
  have hsupp_symm : ∀ z : Plane, (R / 2) ^ 2 ≤ radSq z → φ.symm z = z := fun z hz => by
    conv_lhs => rw [← hsupp z hz]
    exact φ.symm_apply_apply z
  have hlt_iff : ∀ z : Plane, radSq (φ z) < R ^ 2 ↔ radSq z < R ^ 2 := fun z => by
    constructor
    · intro h
      by_contra! hge
      have hge2 : (R / 2) ^ 2 ≤ radSq z := by nlinarith
      rw [hsupp z hge2] at h
      linarith
    · intro h
      by_contra! hge
      have hge2 : (R / 2) ^ 2 ≤ radSq (φ z) := by nlinarith
      have h1 := hsupp_symm (φ z) hge2
      rw [φ.symm_apply_apply] at h1
      rw [← h1] at hge
      linarith
  have hlt_iff_symm : ∀ z : Plane, radSq (φ.symm z) < R ^ 2 ↔ radSq z < R ^ 2 := fun z => by
    simpa [φ.apply_symm_apply] using (hlt_iff (φ.symm z)).symm
  let U : Set M := {x : M | x ∈ p.chart.source ∧ radSq (p.coords x) < R ^ 2}
  let K : Set M := p.map '' {z : Plane | radSq z ≤ (R / 2) ^ 2}
  have hU_open : IsOpen U := by
    have hcont : ContinuousOn (fun x : M => radSq (p.coords x)) p.chart.source :=
      radSq_contDiff.continuous.comp_continuousOn
        (p.chart.continuousOn.sub continuousOn_const)
    exact (continuousOn_open_iff p.chart.open_source).mp hcont (Iio (R ^ 2)) isOpen_Iio
  have hK_compact : IsCompact K := by
    refine (closedDisk_isCompact (R / 2)).image_of_continuousOn ?_
    refine p.chart.symm.continuousOn.comp (continuous_const.add continuous_id).continuousOn ?_
    intro z hz
    change radSq z ≤ (R / 2) ^ 2 at hz
    exact hR z (by nlinarith)
  have hK_closed : IsClosed K := hK_compact.isClosed
  let f : M → M := fun x => if x ∈ U then p.map (φ (p.coords x)) else x
  let g : M → M := fun x => if x ∈ U then p.map (φ.symm (p.coords x)) else x
  have hf_mem : ∀ x ∈ U, f x ∈ U ∧ p.coords (f x) = φ (p.coords x) := fun x hx => by
    have hrad : radSq (φ (p.coords x)) < R ^ 2 := (hlt_iff _).mpr hx.2
    have htgt : p.center + φ (p.coords x) ∈ p.chart.target := hR _ hrad.le
    have hfx : f x = p.map (φ (p.coords x)) := by simp [f, hx]
    rw [hfx]
    refine ⟨⟨p.map_mem_source htgt, ?_⟩, p.coords_map htgt⟩
    rwa [p.coords_map htgt]
  have hg_mem : ∀ x ∈ U, g x ∈ U ∧ p.coords (g x) = φ.symm (p.coords x) := fun x hx => by
    have hrad : radSq (φ.symm (p.coords x)) < R ^ 2 := (hlt_iff_symm _).mpr hx.2
    have htgt : p.center + φ.symm (p.coords x) ∈ p.chart.target := hR _ hrad.le
    have hgx : g x = p.map (φ.symm (p.coords x)) := by simp [g, hx]
    rw [hgx]
    refine ⟨⟨p.map_mem_source htgt, ?_⟩, p.coords_map htgt⟩
    rwa [p.coords_map htgt]
  have hgf : ∀ x, g (f x) = x := fun x => by
    by_cases hx : x ∈ U
    · obtain ⟨hfxU, hcoords⟩ := hf_mem x hx
      simp only [g, hfxU, ↓reduceIte, hcoords, φ.symm_apply_apply]
      exact p.map_coords hx.1
    · simp only [f, g, hx, ↓reduceIte]
  have hfg : ∀ x, f (g x) = x := fun x => by
    by_cases hx : x ∈ U
    · obtain ⟨hgxU, hcoords⟩ := hg_mem x hx
      simp only [f, hgxU, ↓reduceIte, hcoords, φ.apply_symm_apply]
      exact p.map_coords hx.1
    · simp only [f, g, hx, ↓reduceIte]
  have hsmooth_aux : ∀ (ψ : SmoothDiffeo Plane Plane)
      (hψ : ∀ z : Plane, (R / 2) ^ 2 ≤ radSq z → ψ z = z)
      (hψ_lt : ∀ z : Plane, radSq (ψ z) < R ^ 2 ↔ radSq z < R ^ 2),
      ContMDiff I I ∞ (fun x : M => if x ∈ U then p.map (ψ (p.coords x)) else x) := by
    intro ψ hψ hψ_lt x
    by_cases hxU : x ∈ U
    · have h1 : ContMDiffAt I I ∞ (fun y : M => p.coords y) x :=
        ((contDiff_id.sub contDiff_const).contMDiff.contMDiffAt).comp x
          (contMDiffAt_of_mem_maximalAtlas p.smooth hxU.1)
      have h2 : ContMDiffAt I I ∞ (fun y : M => p.center + ψ (p.coords y)) x :=
        ((contDiff_const.add contDiff_id).contMDiff.contMDiffAt).comp x
          ((ψ.smooth_toFun (p.coords x)).comp x h1)
      have htgt : p.center + ψ (p.coords x) ∈ p.chart.target :=
        hR _ ((hψ_lt _).mpr hxU.2).le
      have h3 : ContMDiffAt I I ∞ (fun y : M => p.map (ψ (p.coords y))) x :=
        (contMDiffAt_symm_of_mem_maximalAtlas p.smooth htgt).comp x h2
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [hU_open.mem_nhds hxU] with y hy
      simp [hy]
    · have hxK : x ∉ K := by
        rintro ⟨z, hz, rfl⟩
        change radSq z ≤ (R / 2) ^ 2 at hz
        apply hxU
        have htgt : p.center + z ∈ p.chart.target := hR z (by nlinarith)
        refine ⟨p.map_mem_source htgt, ?_⟩
        rw [p.coords_map htgt]
        nlinarith
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hK_closed.isOpen_compl.mem_nhds hxK] with y hy
      by_cases hyU : y ∈ U
      · have hge : (R / 2) ^ 2 ≤ radSq (p.coords y) := by
          by_contra! hlt
          apply hy
          exact ⟨p.coords y, hlt.le, p.map_coords hyU.1⟩
        simp only [hyU, ↓reduceIte, hψ _ hge, p.map_coords hyU.1, id_eq]
      · simp [hyU]
  { toEquiv := ⟨f, g, hgf, hfg⟩
    smooth_toFun := hsmooth_aux φ hsupp hlt_iff
    smooth_invFun := hsmooth_aux φ.symm hsupp_symm hlt_iff_symm }

lemma extendDiffeoToManifold_map {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Plane M] [IsManifold I ∞ M]
    (p : Spot M) {R : ℝ} (hRpos : 0 < R)
    (hR : ∀ z : Plane, radSq z ≤ R ^ 2 → p.center + z ∈ p.chart.target)
    (φ : SmoothDiffeo Plane Plane)
    (hsupp : ∀ z : Plane, (R / 2) ^ 2 ≤ radSq z → φ z = z)
    {z : Plane} (hz : radSq z < R ^ 2) :
    extendDiffeoToManifold p hRpos hR φ hsupp (p.map z) = p.map (φ z) := by
  have htgt : p.center + z ∈ p.chart.target := hR z hz.le
  have hmem : p.map z ∈ {x : M | x ∈ p.chart.source ∧ radSq (p.coords x) < R ^ 2} :=
    ⟨p.map_mem_source htgt, by rwa [p.coords_map htgt]⟩
  change (if p.map z ∈ {x : M | x ∈ p.chart.source ∧ radSq (p.coords x) < R ^ 2} then
    p.map (φ (p.coords (p.map z))) else p.map z) = p.map (φ z)
  simp only [hmem, ↓reduceIte, p.coords_map htgt]

end ExtendDiffeo

/-! ### 4. Smooth bump function, 1D global inverse, and explicit radial scaling -/

/-- Smooth radial bump function: `1` on `radSq ≤ 1/8`, `0` on `radSq ≥ 1/4`. -/
def bump (z : Plane) : ℝ := Real.smoothTransition (2 - 8 * radSq z)

lemma bump_contDiff : ContDiff ℝ ∞ bump := by
  unfold bump
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul radSq_contDiff))

lemma bump_nonneg (z : Plane) : 0 ≤ bump z := Real.smoothTransition.nonneg _
lemma bump_le_one (z : Plane) : bump z ≤ 1 := Real.smoothTransition.le_one _

lemma bump_eq_one {z : Plane} (h : radSq z ≤ 1 / 8) : bump z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma bump_eq_zero {z : Plane} (h : 1 / 4 ≤ radSq z) : bump z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma exists_bump_fderiv_bound : ∃ C : ℝ, 0 < C ∧ ∀ z : Plane, ‖fderiv ℝ bump z‖ ≤ C := by
  have hcont : Continuous (fun z : Plane => ‖fderiv ℝ bump z‖) :=
    (bump_contDiff.continuous_fderiv (by simp)).norm
  obtain ⟨z₀, _, hmax⟩ := (isCompact_closedBall (0 : Plane) 1).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr zero_le_one) hcont.continuousOn
  refine ⟨max ‖fderiv ℝ bump z₀‖ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z => ?_⟩
  by_cases hz : z ∈ Metric.closedBall (0 : Plane) 1
  · exact (hmax hz).trans (le_max_left _ _)
  · have hrad : 1 < radSq z := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
      by_contra! hle
      have := norm_le_of_radSq_le zero_le_one (by simpa using hle)
      linarith
    have hev : bump =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {w : Plane | 1 / 4 < radSq w} :=
        isOpen_Ioi.preimage radSq_contDiff.continuous
      filter_upwards [hopen.mem_nhds (by linarith : (1 / 4 : ℝ) < radSq z)] with w hw
      exact bump_eq_zero hw.le
    rw [hev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) z).fderiv, norm_zero]
    positivity

lemma deriv_nonneg_of_monotone {f : ℝ → ℝ} (hf : Monotone f) (x : ℝ) : 0 ≤ deriv f x := by
  by_cases hd : DifferentiableAt ℝ f x
  · have htend : Tendsto (fun t : ℝ => (f (x + t) - f x) / t) (𝓝[>] 0) (𝓝 (deriv f x)) := by
      have h1 := hd.hasDerivAt.tendsto_slope_zero_right
      simpa [smul_eq_mul, div_eq_inv_mul] using h1
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    exact div_nonneg (sub_nonneg.mpr (hf (by linarith))) ht.le
  · rw [deriv_zero_of_not_differentiableAt hd]

/-- Global 1D `C^∞` inverse for any smooth function `g : ℝ → ℝ` with derivative bounded below
by a positive constant `c > 0`. -/
lemma exists_real_smooth_inv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {c : ℝ} (hc : 0 < c)
    (hderiv : ∀ s : ℝ, c ≤ deriv g s) :
    ∃ g_inv : ℝ → ℝ, ContDiff ℝ ∞ g_inv ∧ (∀ s, g_inv (g s) = s) ∧ (∀ t, g (g_inv t) = t) := by
  have hmono : StrictMono g :=
    strictMono_of_deriv_pos fun s => lt_of_lt_of_le hc (hderiv s)
  have hsurj : Function.Surjective g := by
    intro y
    have hhi : ∃ b : ℝ, y ≤ g b := by
      let b : ℝ := max 0 ((y - g 0) / c + 1)
      have hb0 : 0 ≤ b := le_max_left _ _
      by_cases hbe : b = 0
      · refine ⟨0, ?_⟩
        have : (y - g 0) / c + 1 ≤ 0 := by
          have := le_max_right (0 : ℝ) ((y - g 0) / c + 1)
          linarith
        have h1 : (y - g 0) / c ≤ -1 := by linarith
        have h2 : y - g 0 ≤ (-1) * c := (div_le_iff₀ hc).mp h1
        linarith
      · have hbpos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbe)
        obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope g hbpos hg.continuous.continuousOn
          (hg.differentiable (by simp)).differentiableOn
        have hslope : c ≤ (g b - g 0) / (b - 0) := by rw [← hξ]; exact hderiv ξ
        have hgb : g 0 + c * b ≤ g b := by
          have := (le_div_iff₀ (by linarith : 0 < b - 0)).mp hslope
          linarith
        have hle : (y - g 0) / c + 1 ≤ b := le_max_right _ _
        have hcy : y - g 0 + c ≤ c * b := by
          have := mul_le_mul_of_nonneg_left hle hc.le
          have hmul : c * ((y - g 0) / c + 1) = y - g 0 + c := by field_simp [hc.ne']
          linarith
        exact ⟨b, by linarith⟩
    have hlo : ∃ a : ℝ, g a ≤ y := by
      let a : ℝ := min 0 ((y - g 0) / c - 1)
      have ha0 : a ≤ 0 := min_le_left _ _
      by_cases hae : a = 0
      · refine ⟨0, ?_⟩
        have : 0 ≤ (y - g 0) / c - 1 := by
          have := min_le_right (0 : ℝ) ((y - g 0) / c - 1)
          linarith
        have h1 : 1 ≤ (y - g 0) / c := by linarith
        have h2 : 1 * c ≤ y - g 0 := (le_div_iff₀ hc).mp h1
        linarith
      · have haneg : a < 0 := lt_of_le_of_ne ha0 hae
        obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope g haneg hg.continuous.continuousOn
          (hg.differentiable (by simp)).differentiableOn
        have hslope : c ≤ (g 0 - g a) / (0 - a) := by rw [← hξ]; exact hderiv ξ
        have hga : g a ≤ g 0 + c * a := by
          have := (le_div_iff₀ (by linarith : 0 < 0 - a)).mp hslope
          linarith
        have hle : a ≤ (y - g 0) / c - 1 := min_le_right _ _
        have hcy : c * a ≤ y - g 0 - c := by
          have := mul_le_mul_of_nonneg_left hle hc.le
          have hmul : c * ((y - g 0) / c - 1) = y - g 0 - c := by field_simp [hc.ne']
          linarith
        exact ⟨a, by linarith⟩
    obtain ⟨a, ha⟩ := hlo
    obtain ⟨b, hb⟩ := hhi
    exact intermediate_value_univ a b hg.continuous ⟨ha, hb⟩
  let e := Equiv.ofBijective g ⟨hmono.injective, hsurj⟩
  refine ⟨e.symm, ?_, fun s => e.symm_apply_apply s, fun t => e.apply_symm_apply t⟩
  rw [contDiff_iff_contDiffAt]
  intro t
  set s := e.symm t
  have hgs : g s = t := e.apply_symm_apply t
  have hdne : deriv g s ≠ 0 := (lt_of_lt_of_le hc (hderiv s)).ne'
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofContinuousLinearMap
    (deriv g s • ContinuousLinearMap.id ℝ ℝ)
    ((deriv g s)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (by ext; simp [hdne])
    (by ext; simp [hdne])
  have hfd : HasFDerivAt g (L : ℝ →L[ℝ] ℝ) s := by
    have h1 := (hg.differentiable (by simp) s).hasDerivAt.hasFDerivAt
    convert h1 using 1
    apply ContinuousLinearMap.ext; intro x
    simp [L, mul_comm]
  let loc := (hg.contDiffAt (x := s)).toOpenPartialHomeomorph g hfd (by simp)
  have ht_tgt : t ∈ loc.target := by
    rw [← hgs]
    exact (hg.contDiffAt (x := s)).image_mem_toOpenPartialHomeomorph_target hfd (by simp)
  have hloc : ContDiffAt ℝ ∞ loc.symm t := by
    rw [← hgs]
    exact (hg.contDiffAt (x := s)).to_localInverse hfd (by simp)
  refine hloc.congr_of_eventuallyEq ?_
  filter_upwards [loc.open_target.mem_nhds ht_tgt] with u hu
  have h1 : g (loc.symm u) = u := loc.right_inv hu
  calc e.symm u = e.symm (g (loc.symm u)) := by rw [h1]
    _ = loc.symm u := e.symm_apply_apply _

/-- Explicit smooth radial scaling diffeomorphism of `Plane`:
equals `c • z` on `radSq z ≤ a^2`, equals `z` on `radSq z ≥ R^2`, and commutes with reflection. -/
def radialScaleDiffeo {a R c : ℝ} (ha : 0 < a) (haR : a < R) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    SmoothDiffeo Plane Plane :=
  have hdenom : 0 < R ^ 2 - a ^ 2 := by nlinarith
  let lam : ℝ → ℝ := fun s => c + (1 - c) * Real.smoothTransition ((s - a ^ 2) / (R ^ 2 - a ^ 2))
  have hlam_cd : ContDiff ℝ ∞ lam := by
    dsimp only [lam]
    exact contDiff_const.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  have hlam_ge : ∀ s, c ≤ lam s := fun s => by
    have h1 : 0 ≤ (1 - c) * Real.smoothTransition ((s - a ^ 2) / (R ^ 2 - a ^ 2)) :=
      mul_nonneg (sub_nonneg.mpr hc1) (Real.smoothTransition.nonneg _)
    dsimp only [lam]; linarith
  have hlam_pos : ∀ s, 0 < lam s := fun s => lt_of_lt_of_le hc0 (hlam_ge s)
  have hlam_mono : Monotone lam := fun s₁ s₂ hle => by
    dsimp only [lam]
    have hst : Real.smoothTransition ((s₁ - a ^ 2) / (R ^ 2 - a ^ 2)) ≤
        Real.smoothTransition ((s₂ - a ^ 2) / (R ^ 2 - a ^ 2)) :=
      Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hdenom.le)
    have := mul_le_mul_of_nonneg_left hst (sub_nonneg.mpr hc1)
    linarith
  let g : ℝ → ℝ := fun s => lam s ^ 2 * s
  have hg_cd : ContDiff ℝ ∞ g := (hlam_cd.pow 2).mul contDiff_id
  have hg_deriv : ∀ s, c ^ 2 ≤ deriv g s := fun s => by
    have hlam_d : HasDerivAt lam (deriv lam s) s := (hlam_cd.differentiable (by simp) s).hasDerivAt
    have h1 : HasDerivAt (fun t => lam t ^ 2) (2 * lam s * deriv lam s) s := by
      have hsq : HasDerivAt (fun t => lam t * lam t) (deriv lam s * lam s + lam s * deriv lam s) s :=
        hlam_d.mul hlam_d
      convert hsq using 1
      · funext t; ring
      · ring
    have h2 : HasDerivAt g (2 * lam s * deriv lam s * s + lam s ^ 2) s := by
      have hm := h1.mul (hasDerivAt_id s)
      convert hm using 1
      · funext t; rfl
      · simp
    rw [h2.deriv]
    by_cases hs : s < a ^ 2
    · have hev : lam =ᶠ[𝓝 s] fun _ => c := by
        filter_upwards [isOpen_Iio.mem_nhds hs] with t ht
        change t < a ^ 2 at ht
        dsimp only [lam]
        rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hdenom.le)]
        ring
      have hdl : deriv lam s = 0 := by rw [hev.deriv_eq]; simp
      have hls : lam s = c := hev.eq_of_nhds
      rw [hdl, hls]; ring_nf; exact le_rfl
    · push Not at hs
      have hs0 : 0 ≤ s := le_trans (sq_nonneg a) hs
      have hdl : 0 ≤ deriv lam s := deriv_nonneg_of_monotone hlam_mono s
      have hterm : 0 ≤ 2 * lam s * deriv lam s * s := by
        have := (hlam_pos s).le; positivity
      have hsq : c ^ 2 ≤ lam s ^ 2 := by nlinarith [hlam_ge s]
      linarith
  have hinv_ex := exists_real_smooth_inv hg_cd (pow_pos hc0 2) hg_deriv
  let g_inv : ℝ → ℝ := Classical.choose hinv_ex
  have hg_inv_cd : ContDiff ℝ ∞ g_inv := (Classical.choose_spec hinv_ex).1
  have hg_left : ∀ s, g_inv (g s) = s := (Classical.choose_spec hinv_ex).2.1
  have hg_right : ∀ t, g (g_inv t) = t := (Classical.choose_spec hinv_ex).2.2
  let f : Plane → Plane := fun z => lam (radSq z) • z
  let finv : Plane → Plane := fun w => (lam (g_inv (radSq w)))⁻¹ • w
  have hf_cd : ContDiff ℝ ∞ f := (hlam_cd.comp radSq_contDiff).smul contDiff_id
  have hfinv_cd : ContDiff ℝ ∞ finv :=
    ((hlam_cd.comp (hg_inv_cd.comp radSq_contDiff)).inv
      (fun w => (hlam_pos _).ne')).smul contDiff_id
  have hleft : ∀ z, finv (f z) = z := fun z => by
    have hrad : radSq (f z) = g (radSq z) := by
      change radSq (lam (radSq z) • z) = lam (radSq z) ^ 2 * radSq z
      exact radSq_smul _ _
    change (lam (g_inv (radSq (f z))))⁻¹ • (lam (radSq z) • z) = z
    rw [hrad, hg_left, inv_smul_smul₀ (hlam_pos _).ne']
  have hright : ∀ w, f (finv w) = w := fun w => by
    set s := g_inv (radSq w)
    have hgs : lam s ^ 2 * s = radSq w := hg_right (radSq w)
    have hrad : radSq (finv w) = s := by
      change radSq ((lam s)⁻¹ • w) = s
      rw [radSq_smul, ← hgs]
      have hne : lam s ≠ 0 := (hlam_pos s).ne'
      field_simp [hne]
    change lam (radSq (finv w)) • ((lam s)⁻¹ • w) = w
    rw [hrad, smul_inv_smul₀ (hlam_pos s).ne']
  { toEquiv := ⟨f, finv, hleft, hright⟩
    smooth_toFun := hf_cd.contMDiff
    smooth_invFun := hfinv_cd.contMDiff }

lemma radialScaleDiffeo_in {a R c : ℝ} (ha : 0 < a) (haR : a < R) (hc0 : 0 < c) (hc1 : c ≤ 1)
    {z : Plane} (hz : radSq z ≤ a ^ 2) :
    radialScaleDiffeo ha haR hc0 hc1 z = c • z := by
  have hdenom : 0 < R ^ 2 - a ^ 2 := by nlinarith
  change (c + (1 - c) * Real.smoothTransition ((radSq z - a ^ 2) / (R ^ 2 - a ^ 2))) • z = c • z
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hdenom.le)]
  simp

lemma radialScaleDiffeo_out {a R c : ℝ} (ha : 0 < a) (haR : a < R) (hc0 : 0 < c) (hc1 : c ≤ 1)
    {z : Plane} (hz : R ^ 2 ≤ radSq z) :
    radialScaleDiffeo ha haR hc0 hc1 z = z := by
  have hdenom : 0 < R ^ 2 - a ^ 2 := by nlinarith
  change (c + (1 - c) * Real.smoothTransition ((radSq z - a ^ 2) / (R ^ 2 - a ^ 2))) • z = z
  have hge1 : 1 ≤ (radSq z - a ^ 2) / (R ^ 2 - a ^ 2) := (one_le_div hdenom).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le hge1]
  simp

/-! ### 5. Transitivity of `Diff(M)`, linearization, and `GL⁺(2, ℝ)` matching -/

/-- Any two points of a connected Hausdorff smooth surface are mapped to each other
by a global `C^∞` self-diffeomorphism. -/
theorem exists_diffeo_map_point {M : Type} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [ChartedSpace Plane M] [IsManifold I ∞ M] (x₀ x₁ : M) :
    ∃ φ : SmoothDiffeo M M, φ x₀ = x₁ := by
  obtain ⟨C, hCpos, hC⟩ := exists_bump_fderiv_bound
  have hloc : ∀ y : M, ∃ U : Set M, IsOpen U ∧ y ∈ U ∧
      ∀ z ∈ U, ∃ ψ : SmoothDiffeo M M, ψ y = z := by
    intro y
    let p : Spot M := ⟨chartAt Plane y, IsManifold.subset_maximalAtlas (chart_mem_atlas Plane y),
      chartAt Plane y y, (chartAt Plane y).map_source (mem_chart_source Plane y)⟩
    obtain ⟨R, hRpos, hR⟩ := p.exists_disk_radius
    let δ : ℝ := min (R / (4 * C)) (R / 4)
    have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
    let U : Set M := {z : M | z ∈ p.chart.source ∧ ‖p.coords z‖ < δ}
    have hU_open : IsOpen U := by
      have hcont : ContinuousOn (fun z : M => ‖p.coords z‖) p.chart.source :=
        (p.chart.continuousOn.sub continuousOn_const).norm
      exact (continuousOn_open_iff p.chart.open_source).mp hcont (Iio δ) isOpen_Iio
    have hyU : y ∈ U := ⟨mem_chart_source Plane y, by simp [p, Spot.coords, hδpos]⟩
    refine ⟨U, hU_open, hyU, fun z hzU => ?_⟩
    set v := p.coords z
    have hv_norm : ‖v‖ < δ := hzU.2
    have hRne : R ≠ 0 := hRpos.ne'
    let sc : Plane →L[ℝ] Plane := R⁻¹ • ContinuousLinearMap.id ℝ Plane
    let h : Plane → Plane := fun w => bump (sc w) • v
    have hh_cd : ContDiff ℝ ∞ h :=
      (bump_contDiff.comp sc.contDiff).smul contDiff_const
    have hh_lip : ∀ w, ‖fderiv ℝ h w‖ ≤ 1 / 4 := fun w => by
      have hsc_norm : ‖sc‖ ≤ R⁻¹ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hRpos.le) fun u => ?_
        simp [sc, norm_smul, abs_of_pos hRpos]
      have h1 : HasFDerivAt (fun u => bump (sc u)) ((fderiv ℝ bump (sc w)).comp sc) w :=
        (bump_contDiff.differentiable (by simp) (sc w)).hasFDerivAt.comp w sc.hasFDerivAt
      have h2 : HasFDerivAt h (((fderiv ℝ bump (sc w)).comp sc).smulRight v) w :=
        h1.smul_const v
      rw [h2.fderiv]
      have hnorm : ‖((fderiv ℝ bump (sc w)).comp sc).smulRight v‖ ≤
          ‖fderiv ℝ bump (sc w)‖ * ‖sc‖ * ‖v‖ := by
        calc ‖((fderiv ℝ bump (sc w)).comp sc).smulRight v‖
            = ‖(fderiv ℝ bump (sc w)).comp sc‖ * ‖v‖ := ContinuousLinearMap.norm_smulRight_apply _ _
          _ ≤ (‖fderiv ℝ bump (sc w)‖ * ‖sc‖) * ‖v‖ := by
            gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      have hvC : ‖v‖ ≤ R / (4 * C) := (hv_norm.le).trans (min_le_left _ _)
      calc ‖((fderiv ℝ bump (sc w)).comp sc).smulRight v‖
          ≤ ‖fderiv ℝ bump (sc w)‖ * ‖sc‖ * ‖v‖ := hnorm
        _ ≤ C * R⁻¹ * (R / (4 * C)) := by
          gcongr
          · exact hC _
        _ = 1 / 4 := by field_simp [hRne, hCpos.ne']
    have hh_supp : ∀ w, (R / 2) ^ 2 ≤ radSq w → planeDiffeoOfLip hh_cd hh_lip w = w := fun w hw => by
      apply planeDiffeoOfLip_eq_self
      have hrad : 1 / 4 ≤ radSq (sc w) := by
        change 1 / 4 ≤ radSq (R⁻¹ • w)
        rw [radSq_smul, inv_pow]
        have hR2 : 0 < R ^ 2 := pow_pos hRpos 2
        have : (1 / 4 : ℝ) * R ^ 2 ≤ radSq w := by nlinarith
        exact (le_inv_mul_iff₀ hR2).mpr (by linarith)
      simp [h, bump_eq_zero hrad]
    refine ⟨extendDiffeoToManifold p hRpos hR (planeDiffeoOfLip hh_cd hh_lip) hh_supp, ?_⟩
    have hy_map : y = p.map 0 := by
      simp [p, Spot.map, (chartAt Plane y).left_inv (mem_chart_source Plane y)]
    rw [hy_map, extendDiffeoToManifold_map p hRpos hR _ hh_supp (by simp [pow_pos hRpos])]
    have h0 : planeDiffeoOfLip hh_cd hh_lip 0 = v := by
      simp [planeDiffeoOfLip_apply, h, sc, bump_eq_one (z := 0) (by norm_num [radSq])]
    rw [h0]
    exact p.map_coords hzU.1
  let S : Set M := {y : M | ∃ φ : SmoothDiffeo M M, φ x₀ = y}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨φ, hφ⟩
    obtain ⟨U, hU_open, hyU, hU⟩ := hloc y
    refine ⟨U, fun z hzU => ?_, hU_open, hyU⟩
    obtain ⟨ψ, hψ⟩ := hU z hzU
    exact ⟨φ.trans ψ, by simp [hφ, hψ]⟩
  have hSc_open : IsOpen Sᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨U, hU_open, hyU, hU⟩ := hloc y
    refine ⟨U, fun z hzU hzS => ?_, hU_open, hyU⟩
    obtain ⟨φ, hφ⟩ := hzS
    obtain ⟨ψ, hψ⟩ := hU z hzU
    apply hy
    refine ⟨φ.trans ψ.symm, ?_⟩
    simp [hφ, ← hψ]
  have hclopen : IsClopen S := ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩
  have hne : S.Nonempty := ⟨x₀, SmoothDiffeo.refl M, rfl⟩
  have huniv : S = Set.univ := (isClopen_iff.mp hclopen).resolve_left hne.ne_empty
  have : x₁ ∈ S := by rw [huniv]; trivial
  exact this

/-- Compactly supported smooth diffeomorphism of `Plane` matching a linear map `A` close to `id`
near `0`. -/
lemma exists_diffeo_linear_close {R : ℝ} (hRpos : 0 < R)
    (A : Plane →L[ℝ] Plane)
    {C : ℝ} (hCpos : 0 < C) (hC : ∀ z, ‖fderiv ℝ bump z‖ ≤ C)
    (hA : ‖A - ContinuousLinearMap.id ℝ Plane‖ ≤ 1 / (4 * (C / 2 + 1))) :
    ∃ φ : SmoothDiffeo Plane Plane,
      (∀ z, (R / 2) ^ 2 ≤ radSq z → φ z = z) ∧
      ∀ᶠ z in 𝓝 (0 : Plane), φ z = A z := by
  have hRne : R ≠ 0 := hRpos.ne'
  let sc : Plane →L[ℝ] Plane := R⁻¹ • ContinuousLinearMap.id ℝ Plane
  let D : Plane →L[ℝ] Plane := A - ContinuousLinearMap.id ℝ Plane
  let h : Plane → Plane := fun z => bump (sc z) • D z
  have hh_cd : ContDiff ℝ ∞ h :=
    (bump_contDiff.comp sc.contDiff).smul D.contDiff
  have hh_lip : ∀ z, ‖fderiv ℝ h z‖ ≤ 1 / 4 := fun z => by
    by_cases hz : (R / 2) ^ 2 < radSq z
    · have hopen : IsOpen {w : Plane | (R / 2) ^ 2 < radSq w} :=
        isOpen_Ioi.preimage radSq_contDiff.continuous
      have hev : h =ᶠ[𝓝 z] fun _ => (0 : Plane) := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        have hrad : 1 / 4 ≤ radSq (sc w) := by
          change 1 / 4 ≤ radSq (R⁻¹ • w)
          rw [radSq_smul, inv_pow]
          have hR2 : 0 < R ^ 2 := pow_pos hRpos 2
          exact (le_inv_mul_iff₀ hR2).mpr (by nlinarith)
        simp [h, bump_eq_zero hrad]
      rw [hev.fderiv_eq, (hasFDerivAt_const (0 : Plane) z).fderiv, norm_zero]
      norm_num
    · push Not at hz
      have hznorm : ‖z‖ ≤ R / 2 := norm_le_of_radSq_le (by positivity) hz
      have hsc_norm : ‖sc‖ ≤ R⁻¹ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hRpos.le) fun u => ?_
        simp [sc, norm_smul, abs_of_pos hRpos]
      have hβ : HasFDerivAt (fun u => bump (sc u)) ((fderiv ℝ bump (sc z)).comp sc) z :=
        (bump_contDiff.differentiable (by simp) (sc z)).hasFDerivAt.comp z sc.hasFDerivAt
      have hh_fd : HasFDerivAt h
          (bump (sc z) • D + ((fderiv ℝ bump (sc z)).comp sc).smulRight (D z)) z :=
        hβ.smul D.hasFDerivAt
      rw [hh_fd.fderiv]
      have h1 : ‖bump (sc z) • D‖ ≤ ‖D‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (bump_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg D) (bump_le_one _)
      have h2 : ‖((fderiv ℝ bump (sc z)).comp sc).smulRight (D z)‖ ≤ (C / 2) * ‖D‖ := by
        calc ‖((fderiv ℝ bump (sc z)).comp sc).smulRight (D z)‖
            = ‖(fderiv ℝ bump (sc z)).comp sc‖ * ‖D z‖ := ContinuousLinearMap.norm_smulRight_apply _ _
          _ ≤ (‖fderiv ℝ bump (sc z)‖ * ‖sc‖) * (‖D‖ * ‖z‖) := by
            gcongr
            · exact ContinuousLinearMap.opNorm_comp_le _ _
            · exact D.le_opNorm z
          _ ≤ (C * R⁻¹) * (‖D‖ * (R / 2)) := by
            gcongr
            exact hC _
          _ = (C / 2) * ‖D‖ := by field_simp [hRne]
      have hden : 0 < C / 2 + 1 := by linarith
      calc ‖bump (sc z) • D + ((fderiv ℝ bump (sc z)).comp sc).smulRight (D z)‖
          ≤ ‖bump (sc z) • D‖ + ‖((fderiv ℝ bump (sc z)).comp sc).smulRight (D z)‖ :=
            norm_add_le _ _
        _ ≤ ‖D‖ + (C / 2) * ‖D‖ := add_le_add h1 h2
        _ = (C / 2 + 1) * ‖D‖ := by ring
        _ ≤ (C / 2 + 1) * (1 / (4 * (C / 2 + 1))) := by gcongr
        _ = 1 / 4 := by field_simp [hden.ne']
  refine ⟨planeDiffeoOfLip hh_cd hh_lip, fun z hz => ?_, ?_⟩
  · apply planeDiffeoOfLip_eq_self
    have hrad : 1 / 4 ≤ radSq (sc z) := by
      change 1 / 4 ≤ radSq (R⁻¹ • z)
      rw [radSq_smul, inv_pow]
      have hR2 : 0 < R ^ 2 := pow_pos hRpos 2
      exact (le_inv_mul_iff₀ hR2).mpr (by nlinarith)
    simp [h, bump_eq_zero hrad]
  · have hopen : IsOpen {z : Plane | radSq z < R ^ 2 / 8} :=
      isOpen_Iio.preimage radSq_contDiff.continuous
    filter_upwards [hopen.mem_nhds (by simp [pow_pos hRpos])] with z hz
    have hrad : radSq (sc z) ≤ 1 / 8 := by
      change radSq (R⁻¹ • z) ≤ 1 / 8
      rw [radSq_smul, inv_pow]
      have hR2 : 0 < R ^ 2 := pow_pos hRpos 2
      exact (inv_mul_le_iff₀ hR2).mpr (by linarith)
    simp [planeDiffeoOfLip_apply, h, bump_eq_one hrad, D]

lemma exists_diffeo_linear_comp {R : ℝ} {A₁ A₂ : Plane →L[ℝ] Plane}
    (h₁ : ∃ φ : SmoothDiffeo Plane Plane, (∀ z, (R / 2) ^ 2 ≤ radSq z → φ z = z) ∧
      ∀ᶠ z in 𝓝 (0 : Plane), φ z = A₁ z)
    (h₂ : ∃ φ : SmoothDiffeo Plane Plane, (∀ z, (R / 2) ^ 2 ≤ radSq z → φ z = z) ∧
      ∀ᶠ z in 𝓝 (0 : Plane), φ z = A₂ z) :
    ∃ φ : SmoothDiffeo Plane Plane, (∀ z, (R / 2) ^ 2 ≤ radSq z → φ z = z) ∧
      ∀ᶠ z in 𝓝 (0 : Plane), φ z = (A₂.comp A₁) z := by
  obtain ⟨φ₁, hs₁, hg₁⟩ := h₁
  obtain ⟨φ₂, hs₂, hg₂⟩ := h₂
  refine ⟨φ₁.trans φ₂, fun z hz => by simp [hs₁ z hz, hs₂ z hz], ?_⟩
  have ht : Tendsto A₁ (𝓝 (0 : Plane)) (𝓝 (0 : Plane)) := by
    have := (A₁.continuous.continuousAt (x := (0 : Plane))).tendsto
    simpa only [map_zero] using this
  filter_upwards [hg₁, ht.eventually hg₂] with z h1 h2
  simp [h1, h2]

lemma exists_diffeo_linear_pow {R : ℝ} (A : Plane →L[ℝ] Plane)
    (hA : ∃ φ : SmoothDiffeo Plane Plane, (∀ z, (R / 2) ^ 2 ≤ radSq z → φ z = z) ∧
      ∀ᶠ z in 𝓝 (0 : Plane), φ z = A z) :
    ∀ n : ℕ, ∃ φ : SmoothDiffeo Plane Plane, (∀ z, (R / 2) ^ 2 ≤ radSq z → φ z = z) ∧
      ∀ᶠ z in 𝓝 (0 : Plane), φ z = (A ^ n) z := by
  intro n
  induction n with
  | zero =>
    exact ⟨SmoothDiffeo.refl Plane, fun _ _ => rfl, Filter.Eventually.of_forall fun _ => rfl⟩
  | succ k ih =>
    have hpow : (A ^ (k + 1)) = (A ^ k).comp A := by
      rw [pow_succ]; rfl
    rw [hpow]
    exact exists_diffeo_linear_comp hA ih

lemma planeLinear_pow_rot (α : ℝ) (n : ℕ) :
    (planeLinear (cos α) (-sin α) (sin α) (cos α)) ^ n =
      planeLinear (cos (n * α)) (-sin (n * α)) (sin (n * α)) (cos (n * α)) := by
  induction n with
  | zero =>
    apply ContinuousLinearMap.ext; intro z; ext <;> simp [planeLinear_apply]
  | succ k ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ih]
    apply ContinuousLinearMap.ext; intro z
    push_cast
    have hadd : ((k : ℝ) + 1) * α = k * α + α := by ring
    rw [hadd]
    ext <;> simp [planeLinear_apply, Real.cos_add, Real.sin_add] <;> ring

lemma planeLinear_pow_diag (u v : ℝ) (n : ℕ) :
    (planeLinear u 0 0 v) ^ n = planeLinear (u ^ n) 0 0 (v ^ n) := by
  induction n with
  | zero =>
    apply ContinuousLinearMap.ext; intro z; ext <;> simp [planeLinear_apply]
  | succ k ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ih]
    apply ContinuousLinearMap.ext; intro z
    ext <;> simp [planeLinear_apply, pow_succ] <;> ring

lemma planeLinear_pow_shear (s : ℝ) (n : ℕ) :
    (planeLinear 1 s 0 1) ^ n = planeLinear 1 (n * s) 0 1 := by
  induction n with
  | zero =>
    apply ContinuousLinearMap.ext; intro z; ext <;> simp [planeLinear_apply]
  | succ k ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ih]
    apply ContinuousLinearMap.ext; intro z
    refine Prod.ext ?_ (by simp [planeLinear_apply])
    simp [planeLinear_apply]; ring

/-- Every orientation-preserving `L ∈ GL⁺(2, ℝ)` is realized near `0` by a `C^∞` diffeomorphism
of `Plane` supported inside `radSq < (R/2)^2`. -/
theorem exists_diffeo_gl_pos {R : ℝ} (hRpos : 0 < R) (L : Plane →L[ℝ] Plane)
    (hdet : 0 < detPlane L) :
    ∃ φ : SmoothDiffeo Plane Plane,
      (∀ z, (R / 2) ^ 2 ≤ radSq z → φ z = z) ∧
      ∀ᶠ z in 𝓝 (0 : Plane), φ z = L z := by
  obtain ⟨C, hCpos, hC⟩ := exists_bump_fderiv_bound
  set ε : ℝ := 1 / (4 * (C / 2 + 1))
  have hεpos : 0 < ε := by positivity
  -- Helper: any rotation R(θ) is realized
  have hrot : ∀ θ : ℝ, ∃ φ : SmoothDiffeo Plane Plane,
      (∀ z, (R / 2) ^ 2 ≤ radSq z → φ z = z) ∧
      ∀ᶠ z in 𝓝 (0 : Plane), φ z = planeLinear (cos θ) (-sin θ) (sin θ) (cos θ) z := by
    intro θ
    have htend : Tendsto (fun n : ℕ => |cos (θ / (n + 1 : ℝ)) - 1| + |sin (θ / (n + 1 : ℝ))|)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => θ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hc : Continuous (fun α : ℝ => |cos α - 1| + |sin α|) := by fun_prop
      have hcomp : Tendsto (fun n : ℕ => |cos (θ / ((n : ℝ) + 1)) - 1| + |sin (θ / ((n : ℝ) + 1))|)
          atTop (𝓝 (|cos 0 - 1| + |sin 0|)) := (hc.tendsto 0).comp h0
      simpa using hcomp
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hεpos)).exists
    let N : ℕ := n + 1
    have hN : (N : ℝ) ≠ 0 := by positivity
    let A := planeLinear (cos (θ / N)) (-sin (θ / N)) (sin (θ / N)) (cos (θ / N))
    have hAnorm : ‖A - ContinuousLinearMap.id ℝ Plane‖ ≤ ε := by
      have hdiff : A - ContinuousLinearMap.id ℝ Plane =
          planeLinear (cos (θ / N) - 1) (-sin (θ / N)) (sin (θ / N)) (cos (θ / N) - 1) := by
        apply ContinuousLinearMap.ext; intro z; ext <;> simp [A, planeLinear_apply] <;> ring
      rw [hdiff]
      refine (norm_planeLinear_le _ _ _ _).trans ?_
      rw [abs_neg, add_comm |sin (θ / N)| _, max_self]
      have hEq : (N : ℝ) = (n : ℝ) + 1 := by simp [N]
      rw [hEq]
      exact hn.le
    have hstep := exists_diffeo_linear_close hRpos A hCpos hC hAnorm
    obtain ⟨φ, hsupp, hgerm⟩ := exists_diffeo_linear_pow A hstep N
    refine ⟨φ, hsupp, ?_⟩
    rw [planeLinear_pow_rot] at hgerm
    have hmul : (N : ℝ) * (θ / N) = θ := mul_div_cancel₀ θ hN
    simpa [hmul] using hgerm
  -- Helper: any positive diagonal diag(u, v) is realized
  have hdiag : ∀ u v : ℝ, 0 < u → 0 < v → ∃ φ : SmoothDiffeo Plane Plane,
      (∀ z, (R / 2) ^ 2 ≤ radSq z → φ z = z) ∧
      ∀ᶠ z in 𝓝 (0 : Plane), φ z = planeLinear u 0 0 v z := by
    intro u v hu hv
    have htend : Tendsto (fun n : ℕ =>
        max |Real.exp (Real.log u / (n + 1 : ℝ)) - 1| |Real.exp (Real.log v / (n + 1 : ℝ)) - 1|)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => Real.log u / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun n : ℕ => Real.log v / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hc : Continuous (fun p : ℝ × ℝ => max |Real.exp p.1 - 1| |Real.exp p.2 - 1|) := by
        fun_prop
      have hcomp : Tendsto (fun n : ℕ =>
          max |Real.exp (Real.log u / ((n : ℝ) + 1)) - 1| |Real.exp (Real.log v / ((n : ℝ) + 1)) - 1|)
          atTop (𝓝 (max |Real.exp 0 - 1| |Real.exp 0 - 1|)) :=
        (hc.tendsto (0, 0)).comp (h1.prodMk_nhds h2)
      simpa using hcomp
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hεpos)).exists
    let N : ℕ := n + 1
    have hN : (N : ℝ) ≠ 0 := by positivity
    let u₁ := Real.exp (Real.log u / N)
    let v₁ := Real.exp (Real.log v / N)
    let A := planeLinear u₁ 0 0 v₁
    have hAnorm : ‖A - ContinuousLinearMap.id ℝ Plane‖ ≤ ε := by
      have hdiff : A - ContinuousLinearMap.id ℝ Plane = planeLinear (u₁ - 1) 0 0 (v₁ - 1) := by
        apply ContinuousLinearMap.ext; intro z; ext <;> simp [A, planeLinear_apply] <;> ring
      rw [hdiff]
      refine (norm_planeLinear_le _ _ _ _).trans ?_
      simp only [abs_zero, add_zero, zero_add]
      have hEq : (N : ℝ) = (n : ℝ) + 1 := by simp [N]
      simpa [u₁, v₁, hEq] using hn.le
    have hstep := exists_diffeo_linear_close hRpos A hCpos hC hAnorm
    obtain ⟨φ, hsupp, hgerm⟩ := exists_diffeo_linear_pow A hstep N
    refine ⟨φ, hsupp, ?_⟩
    rw [planeLinear_pow_diag] at hgerm
    have huN : u₁ ^ N = u := by
      dsimp only [u₁]
      rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hN, Real.exp_log hu]
    have hvN : v₁ ^ N = v := by
      dsimp only [v₁]
      rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hN, Real.exp_log hv]
    simpa [huN, hvN] using hgerm
  -- Helper: any shear (1, s; 0, 1) is realized
  have hshear : ∀ s : ℝ, ∃ φ : SmoothDiffeo Plane Plane,
      (∀ z, (R / 2) ^ 2 ≤ radSq z → φ z = z) ∧
      ∀ᶠ z in 𝓝 (0 : Plane), φ z = planeLinear 1 s 0 1 z := by
    intro s
    have htend : Tendsto (fun n : ℕ => |s / ((n : ℝ) + 1)|) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => s / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using h0.abs
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hεpos)).exists
    let N : ℕ := n + 1
    have hN : (N : ℝ) ≠ 0 := by positivity
    let A := planeLinear 1 (s / N) 0 1
    have hAnorm : ‖A - ContinuousLinearMap.id ℝ Plane‖ ≤ ε := by
      have hdiff : A - ContinuousLinearMap.id ℝ Plane = planeLinear 0 (s / N) 0 0 := by
        apply ContinuousLinearMap.ext; intro z; ext <;> simp [A, planeLinear_apply]
      rw [hdiff]
      refine (norm_planeLinear_le _ _ _ _).trans ?_
      simp only [abs_zero, zero_add]
      have hEq : (N : ℝ) = (n : ℝ) + 1 := by simp [N]
      rw [hEq]
      exact max_le hn.le hεpos.le
    have hstep := exists_diffeo_linear_close hRpos A hCpos hC hAnorm
    obtain ⟨φ, hsupp, hgerm⟩ := exists_diffeo_linear_pow A hstep N
    refine ⟨φ, hsupp, ?_⟩
    rw [planeLinear_pow_shear] at hgerm
    have hmul : (N : ℝ) * (s / N) = s := mul_div_cancel₀ s hN
    simpa [hmul] using hgerm
  -- QR factorization of L into R(θ) ∘ diag(r, t) ∘ shear(s / r)
  set a := (L (1, 0)).1
  set b := (L (0, 1)).1
  set c := (L (1, 0)).2
  set d := (L (0, 1)).2
  have hdet' : 0 < a * d - b * c := hdet
  have hrpos : 0 < Real.sqrt (a ^ 2 + c ^ 2) := by
    apply Real.sqrt_pos.mpr
    by_contra! hle
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
    have hc0 : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
    rw [ha0, hc0] at hdet'
    norm_num at hdet'
  set r := Real.sqrt (a ^ 2 + c ^ 2)
  let w : ℂ := ⟨a, c⟩
  have hw_norm : ‖w‖ = r := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (a * a + c * c) = Real.sqrt (a ^ 2 + c ^ 2)
    ring_nf
  set θ := Complex.arg w
  have ha_eq : r * cos θ = a := by
    have := Complex.norm_mul_cos_arg w
    rwa [hw_norm] at this
  have hc_eq : r * sin θ = c := by
    have := Complex.norm_mul_sin_arg w
    rwa [hw_norm] at this
  set s := cos θ * b + sin θ * d
  set t := -sin θ * b + cos θ * d
  have hrt : r * t = a * d - b * c := by
    calc r * t = -(r * sin θ) * b + (r * cos θ) * d := by dsimp only [t]; ring
      _ = a * d - b * c := by rw [ha_eq, hc_eq]; ring
  have htpos : 0 < t := pos_of_mul_pos_right (by linarith) hrpos.le
  have hL_eq : L = (planeLinear (cos θ) (-sin θ) (sin θ) (cos θ)).comp
      ((planeLinear r 0 0 t).comp (planeLinear 1 (s / r) 0 1)) := by
    rw [planeLinear_of_clm L]
    apply ContinuousLinearMap.ext; intro z
    have hcs : cos θ ^ 2 + sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hrne : r ≠ 0 := hrpos.ne'
    have h1 : cos θ * (r * (s / r)) - sin θ * t = b := by
      have hsr : r * (s / r) = s := mul_div_cancel₀ s hrne
      rw [hsr]; dsimp only [s, t]
      linear_combination b * hcs
    have h2 : sin θ * (r * (s / r)) + cos θ * t = d := by
      have hsr : r * (s / r) = s := mul_div_cancel₀ s hrne
      rw [hsr]; dsimp only [s, t]
      linear_combination d * hcs
    ext
    · simp only [ContinuousLinearMap.comp_apply, planeLinear_apply, add_zero, zero_mul,
        zero_add, one_mul]
      calc a * z.1 + b * z.2
          = (r * cos θ) * z.1 + (cos θ * (r * (s / r)) - sin θ * t) * z.2 := by rw [ha_eq, h1]
        _ = cos θ * (r * (z.1 + s / r * z.2)) + -sin θ * (t * z.2) := by ring
    · simp only [ContinuousLinearMap.comp_apply, planeLinear_apply, add_zero, zero_mul,
        zero_add, one_mul]
      calc c * z.1 + d * z.2
          = (r * sin θ) * z.1 + (sin θ * (r * (s / r)) + cos θ * t) * z.2 := by rw [hc_eq, h2]
        _ = sin θ * (r * (z.1 + s / r * z.2)) + cos θ * (t * z.2) := by ring
  rw [hL_eq]
  exact exists_diffeo_linear_comp
    (exists_diffeo_linear_comp (hshear (s / r)) (hdiag r t hrpos htpos)) (hrot θ)

/-- Smooth linearization of a local diffeomorphism fixing `0` into its derivative at `0`,
supported in an arbitrarily small disk. -/
theorem exists_diffeo_linearize {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Plane M] [IsManifold I ∞ M]
    (p₁ p₂ : Spot M) (hpt : p₁.map 0 = p₂.map 0) :
    ∃ (φ : SmoothDiffeo M M) (L : Plane ≃L[ℝ] Plane),
      ∀ᶠ z in 𝓝 (0 : Plane), φ (p₁.map z) = p₂.map (L z) := by
  obtain ⟨C, hCpos, hC⟩ := exists_bump_fderiv_bound
  let F : Plane → Plane := fun z => p₂.coords (p₁.map z)
  let G : Plane → Plane := fun w => p₁.coords (p₂.map w)
  have hF0 : F 0 = 0 := by
    simp [F, hpt, p₂.coords_map (z := 0) (by simpa using p₂.inside)]
  have hG0 : G 0 = 0 := by
    simp [G, ← hpt, p₁.coords_map (z := 0) (by simpa using p₁.inside)]
  have hF_cd : ContDiffAt ℝ ∞ F 0 := by
    have h1 : ContMDiffAt I I ∞ (fun z : Plane => p₁.map z) 0 :=
      (contMDiffAt_symm_of_mem_maximalAtlas p₁.smooth (by simpa using p₁.inside)).comp (0 : Plane)
        ((contDiff_const.add contDiff_id).contMDiff.contMDiffAt)
    have h2 : ContMDiffAt I I ∞ F 0 :=
      ((contDiff_id.sub contDiff_const).contMDiff.contMDiffAt).comp (0 : Plane)
        ((contMDiffAt_of_mem_maximalAtlas p₂.smooth
          (by rw [hpt]; exact p₂.map_mem_source (by simpa using p₂.inside))).comp (0 : Plane) h1)
    exact contMDiffAt_iff_contDiffAt.mp h2
  have hG_cd : ContDiffAt ℝ ∞ G 0 := by
    have h1 : ContMDiffAt I I ∞ (fun w : Plane => p₂.map w) 0 :=
      (contMDiffAt_symm_of_mem_maximalAtlas p₂.smooth (by simpa using p₂.inside)).comp (0 : Plane)
        ((contDiff_const.add contDiff_id).contMDiff.contMDiffAt)
    have h2 : ContMDiffAt I I ∞ G 0 :=
      ((contDiff_id.sub contDiff_const).contMDiff.contMDiffAt).comp (0 : Plane)
        ((contMDiffAt_of_mem_maximalAtlas p₁.smooth
          (by rw [← hpt]; exact p₁.map_mem_source (by simpa using p₁.inside))).comp (0 : Plane) h1)
    exact contMDiffAt_iff_contDiffAt.mp h2
  have hFG : G ∘ F =ᶠ[𝓝 (0 : Plane)] id := by
    have hcont : ContinuousAt (fun z : Plane => p₁.map z) (0 : Plane) :=
      (p₁.chart.symm.continuousAt (by simpa using p₁.inside)).comp
        (continuous_const.add continuous_id).continuousAt
    have h1 : ∀ᶠ z in 𝓝 (0 : Plane), p₁.center + z ∈ p₁.chart.target :=
      (continuous_const.add continuous_id).continuousAt.eventually
        (p₁.chart.open_target.mem_nhds (by simpa using p₁.inside))
    have h2 : ∀ᶠ z in 𝓝 (0 : Plane), p₁.map z ∈ p₂.chart.source :=
      hcont.eventually (p₂.chart.open_source.mem_nhds
        (by dsimp only; rw [hpt]; exact p₂.map_mem_source (by simpa using p₂.inside)))
    filter_upwards [h1, h2] with z hz1 hz2
    simp only [Function.comp_apply, G, F, id_eq]
    rw [p₂.map_coords hz2, p₁.coords_map hz1]
  have hGF : F ∘ G =ᶠ[𝓝 (0 : Plane)] id := by
    have hcont : ContinuousAt (fun w : Plane => p₂.map w) (0 : Plane) :=
      (p₂.chart.symm.continuousAt (by simpa using p₂.inside)).comp
        (continuous_const.add continuous_id).continuousAt
    have h1 : ∀ᶠ w in 𝓝 (0 : Plane), p₂.center + w ∈ p₂.chart.target :=
      (continuous_const.add continuous_id).continuousAt.eventually
        (p₂.chart.open_target.mem_nhds (by simpa using p₂.inside))
    have h2 : ∀ᶠ w in 𝓝 (0 : Plane), p₂.map w ∈ p₁.chart.source :=
      hcont.eventually (p₁.chart.open_source.mem_nhds
        (by dsimp only; rw [← hpt]; exact p₁.map_mem_source (by simpa using p₁.inside)))
    filter_upwards [h1, h2] with w hw1 hw2
    simp only [Function.comp_apply, G, F, id_eq]
    rw [p₁.map_coords hw2, p₂.coords_map hw1]
  let L : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.ofContinuousLinearMap
    (fderiv ℝ F 0) (fderiv ℝ G 0)
    (by
      have hF' : HasFDerivAt F (fderiv ℝ F (G (0 : Plane))) (G (0 : Plane)) := by
        rw [hG0]; exact (hF_cd.differentiableAt (by simp)).hasFDerivAt
      have hG' : HasFDerivAt G (fderiv ℝ G (0 : Plane)) (0 : Plane) :=
        (hG_cd.differentiableAt (by simp)).hasFDerivAt
      have h := (hF'.comp (0 : Plane) hG').fderiv
      rw [hG0, hGF.fderiv_eq, fderiv_id] at h
      exact h.symm)
    (by
      have hG' : HasFDerivAt G (fderiv ℝ G (F (0 : Plane))) (F (0 : Plane)) := by
        rw [hF0]; exact (hG_cd.differentiableAt (by simp)).hasFDerivAt
      have hF' : HasFDerivAt F (fderiv ℝ F (0 : Plane)) (0 : Plane) :=
        (hF_cd.differentiableAt (by simp)).hasFDerivAt
      have h := (hG'.comp (0 : Plane) hF').fderiv
      rw [hF0, hFG.fderiv_eq, fderiv_id] at h
      exact h.symm)
  -- Define K(w) = F(L⁻¹ w) - w, which has K(0) = 0 and DK(0) = 0
  let K : Plane → Plane := fun w => F (L.symm w) - w
  have hK_cd : ContDiffAt ℝ ∞ K (0 : Plane) := by
    have hL0 : L.symm (0 : Plane) = 0 := map_zero L.symm
    have h1 : ContDiffAt ℝ ∞ (fun w : Plane => F (L.symm w)) (0 : Plane) := by
      have hF' : ContDiffAt ℝ ∞ F (L.symm (0 : Plane)) := by rwa [hL0]
      exact hF'.comp (0 : Plane) L.symm.contDiff.contDiffAt
    exact h1.sub contDiffAt_id
  have hK0 : K 0 = 0 := by simp [K, hF0]
  have hDK0 : fderiv ℝ K (0 : Plane) = 0 := by
    have hL0 : L.symm (0 : Plane) = 0 := map_zero L.symm
    have hF' : HasFDerivAt F (fderiv ℝ F (L.symm (0 : Plane))) (L.symm (0 : Plane)) := by
      rw [hL0]; exact (hF_cd.differentiableAt (by simp)).hasFDerivAt
    have h1 : HasFDerivAt (fun w : Plane => F (L.symm w))
        ((fderiv ℝ F 0).comp (L.symm : Plane →L[ℝ] Plane)) (0 : Plane) := by
      have := hF'.comp (0 : Plane) L.symm.hasFDerivAt
      rwa [hL0] at this
    have h2 : HasFDerivAt K
        ((fderiv ℝ F 0).comp (L.symm : Plane →L[ℝ] Plane) - ContinuousLinearMap.id ℝ Plane) (0 : Plane) :=
      h1.sub (hasFDerivAt_id (0 : Plane))
    rw [h2.fderiv]
    apply ContinuousLinearMap.ext; intro z
    change L (L.symm z) - z = 0
    simp
  obtain ⟨R₀, hR₀pos, hR₀⟩ := p₂.exists_disk_radius
  set η : ℝ := 1 / (4 * (C / 2 + 1))
  have hηpos : 0 < η := by positivity
  -- Find ε ∈ (0, R₀) such that K is smooth on ball 0 ε and ‖DK w‖ ≤ η on ball 0 ε
  have hK_ev_cd : ∀ᶠ w in 𝓝 (0 : Plane), ContDiffAt ℝ ∞ K w := by
    have hL_tend : Tendsto (fun w : Plane => p₁.center + L.symm w) (𝓝 (0 : Plane)) (𝓝 p₁.center) := by
      have hc : Continuous (fun w : Plane => p₁.center + L.symm w) :=
        continuous_const.add L.symm.continuous
      simpa using (hc.continuousAt (x := (0 : Plane))).tendsto
    have hmap_tend : Tendsto (fun w : Plane => p₁.map (L.symm w)) (𝓝 (0 : Plane)) (𝓝 (p₂.map 0)) := by
      rw [← hpt]
      have hcomp := (p₁.chart.symm.continuousAt p₁.inside).tendsto.comp hL_tend
      have hp0 : p₁.map 0 = p₁.chart.symm p₁.center := by simp [Spot.map]
      rw [hp0]
      exact hcomp
    have h1 : ∀ᶠ w in 𝓝 (0 : Plane), p₁.center + L.symm w ∈ p₁.chart.target :=
      hL_tend.eventually (p₁.chart.open_target.mem_nhds p₁.inside)
    have h2 : ∀ᶠ w in 𝓝 (0 : Plane), p₁.map (L.symm w) ∈ p₂.chart.source :=
      hmap_tend.eventually (p₂.chart.open_source.mem_nhds (p₂.map_mem_source (by simpa using p₂.inside)))
    filter_upwards [h1, h2] with w hw1 hw2
    have hm1 : ContMDiffAt I I ∞ (fun u : Plane => p₁.map (L.symm u)) w :=
      (contMDiffAt_symm_of_mem_maximalAtlas p₁.smooth hw1).comp w
        ((contDiff_const.add L.symm.contDiff).contMDiff.contMDiffAt)
    have hm2 : ContMDiffAt I I ∞ (fun u : Plane => F (L.symm u)) w :=
      ((contDiff_id.sub contDiff_const).contMDiff.contMDiffAt).comp w
        ((contMDiffAt_of_mem_maximalAtlas p₂.smooth hw2).comp w hm1)
    exact (contMDiffAt_iff_contDiffAt.mp hm2).sub contDiffAt_id
  have hDK_cont : ContinuousAt (fderiv ℝ K) 0 :=
    (hK_cd.fderiv_right (m := 1) (by simp)).continuousAt
  have hDK_ev : ∀ᶠ w in 𝓝 (0 : Plane), ‖fderiv ℝ K w‖ ≤ η := by
    have h0 : ‖fderiv ℝ K 0‖ < η := by rw [hDK0, norm_zero]; exact hηpos
    filter_upwards [(hDK_cont.norm).eventually (gt_mem_nhds h0)] with w hw
    exact hw.le
  obtain ⟨r₁, hr₁pos, hr₁⟩ := Metric.eventually_nhds_iff.mp (hK_ev_cd.and hDK_ev)
  set ε : ℝ := min (r₁ / 2) R₀
  have hεpos : 0 < ε := lt_min (by positivity) hR₀pos
  have hεne : ε ≠ 0 := hεpos.ne'
  have hball_sub : ∀ w : Plane, radSq w ≤ ε ^ 2 → dist w 0 < r₁ := fun w hw => by
    rw [dist_zero_right]
    have := norm_le_of_radSq_le hεpos.le hw
    have : ε ≤ r₁ / 2 := min_le_left _ _
    linarith
  have hK_cd_on : ∀ w : Plane, radSq w ≤ ε ^ 2 → ContDiffAt ℝ ∞ K w :=
    fun w hw => (hr₁ (hball_sub w hw)).1
  have hDK_on : ∀ w : Plane, radSq w ≤ ε ^ 2 → ‖fderiv ℝ K w‖ ≤ η :=
    fun w hw => (hr₁ (hball_sub w hw)).2
  have hK_bound : ∀ w : Plane, radSq w ≤ (ε / 2) ^ 2 → ‖K w‖ ≤ η * (ε / 2) := fun w hw => by
    have hznorm : ‖w‖ ≤ ε / 2 := norm_le_of_radSq_le (by positivity) hw
    have hsub : Metric.closedBall (0 : Plane) (ε / 2) ⊆ {u | radSq u ≤ ε ^ 2} := fun u hu => by
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      have := radSq_le_of_norm_le hu
      show radSq u ≤ ε ^ 2
      nlinarith
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (s := Metric.closedBall (0 : Plane) (ε / 2)) (f := K)
      (fun u hu => (hK_cd_on u (hsub hu)).differentiableAt (by simp))
      (fun u hu => hDK_on u (hsub hu))
      (convex_closedBall _ _)
      (Metric.mem_closedBall_self (by positivity))
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hznorm)
    rw [hK0, sub_zero, sub_zero] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left hznorm hηpos.le)
  let sc : Plane →L[ℝ] Plane := ε⁻¹ • ContinuousLinearMap.id ℝ Plane
  open Classical in
  let h : Plane → Plane := fun w => if radSq w < ε ^ 2 then bump (sc w) • K w else 0
  have hh_cd : ContDiff ℝ ∞ h := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : radSq w < ε ^ 2
    · have hopen : IsOpen {u : Plane | radSq u < ε ^ 2} :=
        isOpen_Iio.preimage radSq_contDiff.continuous
      have hcd : ContDiffAt ℝ ∞ (fun u => bump (sc u) • K u) w :=
        ((bump_contDiff.comp sc.contDiff).contDiffAt).smul (hK_cd_on w hw.le)
      refine hcd.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hw] with u hu
      simp [h, hu]
    · have hgt : (ε / 2) ^ 2 < radSq w := by nlinarith
      have hopen : IsOpen {u : Plane | (ε / 2) ^ 2 < radSq u} :=
        isOpen_Ioi.preimage radSq_contDiff.continuous
      refine (contDiffAt_const (c := (0 : Plane))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hgt] with u hu
      have hrad : 1 / 4 ≤ radSq (sc u) := by
        change 1 / 4 ≤ radSq (ε⁻¹ • u)
        rw [radSq_smul, inv_pow]
        have hε2 : 0 < ε ^ 2 := pow_pos hεpos 2
        exact (le_inv_mul_iff₀ hε2).mpr (by nlinarith)
      by_cases hu' : radSq u < ε ^ 2
      · simp [h, hu', bump_eq_zero hrad]
      · simp [h, hu']
  have hh_lip : ∀ w, ‖fderiv ℝ h w‖ ≤ 1 / 4 := fun w => by
    by_cases hw : (ε / 2) ^ 2 < radSq w
    · have hopen : IsOpen {u : Plane | (ε / 2) ^ 2 < radSq u} :=
        isOpen_Ioi.preimage radSq_contDiff.continuous
      have hev : h =ᶠ[𝓝 w] fun _ => (0 : Plane) := by
        filter_upwards [hopen.mem_nhds hw] with u hu
        have hrad : 1 / 4 ≤ radSq (sc u) := by
          change 1 / 4 ≤ radSq (ε⁻¹ • u)
          rw [radSq_smul, inv_pow]
          have hε2 : 0 < ε ^ 2 := pow_pos hεpos 2
          exact (le_inv_mul_iff₀ hε2).mpr (by nlinarith)
        by_cases hu' : radSq u < ε ^ 2
        · simp [h, hu', bump_eq_zero hrad]
        · simp [h, hu']
      rw [hev.fderiv_eq, (hasFDerivAt_const (0 : Plane) w).fderiv, norm_zero]
      norm_num
    · push Not at hw
      have hw_lt : radSq w < ε ^ 2 := by nlinarith
      have hopen : IsOpen {u : Plane | radSq u < ε ^ 2} :=
        isOpen_Iio.preimage radSq_contDiff.continuous
      have hev : h =ᶠ[𝓝 w] fun u => bump (sc u) • K u := by
        filter_upwards [hopen.mem_nhds hw_lt] with u hu
        simp [h, hu]
      rw [hev.fderiv_eq]
      have hsc_norm : ‖sc‖ ≤ ε⁻¹ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hεpos.le) fun u => ?_
        simp [sc, norm_smul, abs_of_pos hεpos]
      have hβ : HasFDerivAt (fun u => bump (sc u)) ((fderiv ℝ bump (sc w)).comp sc) w :=
        (bump_contDiff.differentiable (by simp) (sc w)).hasFDerivAt.comp w sc.hasFDerivAt
      have hK_fd : HasFDerivAt K (fderiv ℝ K w) w :=
        ((hK_cd_on w hw_lt.le).differentiableAt (by simp)).hasFDerivAt
      erw [(hβ.smul hK_fd).fderiv]
      have h1 : ‖bump (sc w) • fderiv ℝ K w‖ ≤ η := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (bump_nonneg _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (bump_le_one _)).trans (hDK_on w hw_lt.le)
      have h2 : ‖((fderiv ℝ bump (sc w)).comp sc).smulRight (K w)‖ ≤ (C / 2) * η := by
        calc ‖((fderiv ℝ bump (sc w)).comp sc).smulRight (K w)‖
            = ‖(fderiv ℝ bump (sc w)).comp sc‖ * ‖K w‖ := ContinuousLinearMap.norm_smulRight_apply _ _
          _ ≤ (‖fderiv ℝ bump (sc w)‖ * ‖sc‖) * (η * (ε / 2)) := by
            gcongr
            · exact ContinuousLinearMap.opNorm_comp_le _ _
            · exact hK_bound w hw
          _ ≤ (C * ε⁻¹) * (η * (ε / 2)) := by
            gcongr
            exact hC _
          _ = (C / 2) * η := by field_simp [hεne]
      have hden : 0 < C / 2 + 1 := by linarith
      calc ‖bump (sc w) • fderiv ℝ K w + ((fderiv ℝ bump (sc w)).comp sc).smulRight (K w)‖
          ≤ ‖bump (sc w) • fderiv ℝ K w‖ + ‖((fderiv ℝ bump (sc w)).comp sc).smulRight (K w)‖ :=
            norm_add_le _ _
        _ ≤ η + (C / 2) * η := add_le_add h1 h2
        _ = (C / 2 + 1) * η := by ring
        _ = 1 / 4 := by dsimp only [η]; field_simp [hden.ne']
  have hsupp : ∀ w, (ε / 2) ^ 2 ≤ radSq w → planeDiffeoOfLip hh_cd hh_lip w = w := fun w hw => by
    apply planeDiffeoOfLip_eq_self
    have hrad : 1 / 4 ≤ radSq (sc w) := by
      change 1 / 4 ≤ radSq (ε⁻¹ • w)
      rw [radSq_smul, inv_pow]
      have hε2 : 0 < ε ^ 2 := pow_pos hεpos 2
      exact (le_inv_mul_iff₀ hε2).mpr (by nlinarith)
    by_cases hw' : radSq w < ε ^ 2
    · simp [h, hw', bump_eq_zero hrad]
    · simp [h, hw']
  have hεR₀ : ∀ w : Plane, radSq w ≤ ε ^ 2 → p₂.center + w ∈ p₂.chart.target := fun w hw => by
    have : ε ≤ R₀ := min_le_right _ _
    exact hR₀ w (by nlinarith)
  let Ψ := extendDiffeoToManifold p₂ hεpos hεR₀ (planeDiffeoOfLip hh_cd hh_lip) hsupp
  refine ⟨Ψ.symm, L, ?_⟩
  have hcont_p1 : ContinuousAt (fun z : Plane => p₁.map z) (0 : Plane) :=
    (p₁.chart.symm.continuousAt (by simpa using p₁.inside)).comp
      (continuous_const.add continuous_id).continuousAt
  have hmem_src : ∀ᶠ z in 𝓝 (0 : Plane), p₁.map z ∈ p₂.chart.source :=
    hcont_p1.eventually (p₂.chart.open_source.mem_nhds
      (by dsimp only; rw [hpt]; exact p₂.map_mem_source (by simpa using p₂.inside)))
  have hLsmall : ∀ᶠ z in 𝓝 (0 : Plane), radSq (L z) < ε ^ 2 / 8 := by
    have hopen : IsOpen {w : Plane | radSq w < ε ^ 2 / 8} :=
      isOpen_Iio.preimage radSq_contDiff.continuous
    have hc : ContinuousAt (fun z : Plane => L z) (0 : Plane) := L.continuous.continuousAt
    exact hc.eventually (hopen.mem_nhds (by simp [pow_pos hεpos]))
  filter_upwards [hmem_src, hLsmall] with z hz_src hz_L
  have hrad_lt : radSq (L z) < ε ^ 2 := by nlinarith [radSq_nonneg (L z)]
  have hbump1 : bump (sc (L z)) = 1 := by
    apply bump_eq_one
    change radSq (ε⁻¹ • L z) ≤ 1 / 8
    rw [radSq_smul, inv_pow]
    have hε2 : 0 < ε ^ 2 := pow_pos hεpos 2
    exact (inv_mul_le_iff₀ hε2).mpr (by linarith)
  have hstep : planeDiffeoOfLip hh_cd hh_lip (L z) = F z := by
    simp [planeDiffeoOfLip_apply, h, hrad_lt, hbump1, K]
  have hΨ : Ψ (p₂.map (L z)) = p₁.map z := by
    rw [extendDiffeoToManifold_map p₂ hεpos hεR₀ _ hsupp hrad_lt, hstep]
    exact p₂.map_coords hz_src
  rw [← hΨ, Ψ.symm_apply_apply]

/-- Smooth disk-matching theorem: on any connected Hausdorff smooth surface `M`, any two spots
can be matched near `0` up to a possible reflection of the second coordinate. -/
theorem disk_match {M : Type} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [ChartedSpace Plane M] [IsManifold I ∞ M]
    (p₁ p₂ : Spot M) :
    ∃ φ : SmoothDiffeo M M,
      (∀ᶠ z in 𝓝 (0 : Plane), φ (p₁.map z) = p₂.map z) ∨
      (∀ᶠ z in 𝓝 (0 : Plane), φ (p₁.map z) = p₂.map (z.1, -z.2)) := by
  obtain ⟨φ₀, hφ₀⟩ := exists_diffeo_map_point (p₁.map 0) (p₂.map 0)
  let p₁' : Spot M :=
    { chart := φ₀.symm.pullChart p₁.chart
      smooth := φ₀.symm.pullChart_mem_maximalAtlas p₁.smooth
      center := p₁.center
      inside := by simpa using p₁.inside }
  have hp₁'_map : ∀ z, p₁'.map z = φ₀ (p₁.map z) := fun z => by
    simp [p₁', Spot.map, SmoothDiffeo.symm]
  have hpt : p₁'.map 0 = p₂.map 0 := by rw [hp₁'_map, hφ₀]
  obtain ⟨φ₁, L, hL⟩ := exists_diffeo_linearize p₁' p₂ hpt
  obtain ⟨R, hRpos, hR⟩ := p₂.exists_disk_radius
  rcases lt_or_gt_of_ne (detPlane_ne_zero_of_equiv L) with hneg | hpos
  · let L' : Plane →L[ℝ] Plane := (flipLinear : Plane →L[ℝ] Plane).comp (L.symm : Plane →L[ℝ] Plane)
    have hdet' : 0 < detPlane L' := by
      have hcomp := detPlane_comp (L.symm : Plane →L[ℝ] Plane) (L : Plane →L[ℝ] Plane)
      have hid : (L.symm : Plane →L[ℝ] Plane).comp (L : Plane →L[ℝ] Plane) =
          ContinuousLinearMap.id ℝ Plane := by
        apply ContinuousLinearMap.ext; intro z; simp
      rw [hid, detPlane_id] at hcomp
      have hsymm_neg : detPlane (L.symm : Plane →L[ℝ] Plane) < 0 := by
        by_contra! hge
        have : detPlane (L.symm : Plane →L[ℝ] Plane) * detPlane (L : Plane →L[ℝ] Plane) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hge hneg.le
        linarith
      rw [detPlane_comp, detPlane_flipLinear]
      linarith
    obtain ⟨ψ, hsupp, hgerm⟩ := exists_diffeo_gl_pos hRpos L' hdet'
    let Ψ := extendDiffeoToManifold p₂ hRpos hR ψ hsupp
    refine ⟨φ₀.trans (φ₁.trans Ψ), Or.inr ?_⟩
    have hopen : IsOpen {w : Plane | radSq w < R ^ 2} :=
      isOpen_Iio.preimage radSq_contDiff.continuous
    have hc : Tendsto (fun z : Plane => L z) (𝓝 (0 : Plane)) (𝓝 (0 : Plane)) := by
      simpa only [map_zero] using (L.continuous.continuousAt (x := (0 : Plane))).tendsto
    have hrad : ∀ᶠ z in 𝓝 (0 : Plane), radSq (L z) < R ^ 2 :=
      hc.eventually (hopen.mem_nhds (by simp [pow_pos hRpos]))
    have hLgerm : ∀ᶠ z in 𝓝 (0 : Plane), ψ (L z) = L' (L z) :=
      hc.eventually hgerm
    filter_upwards [hL, hrad, hLgerm] with z hz1 hz2 hz3
    simp only [SmoothDiffeo.trans_apply]
    rw [← hp₁'_map, hz1, extendDiffeoToManifold_map p₂ hRpos hR ψ hsupp hz2, hz3]
    simp [L']
  · have hdet_symm : 0 < detPlane (L.symm : Plane →L[ℝ] Plane) := by
      have hcomp := detPlane_comp (L.symm : Plane →L[ℝ] Plane) (L : Plane →L[ℝ] Plane)
      have hid : (L.symm : Plane →L[ℝ] Plane).comp (L : Plane →L[ℝ] Plane) =
          ContinuousLinearMap.id ℝ Plane := by
        apply ContinuousLinearMap.ext; intro z; simp
      rw [hid, detPlane_id] at hcomp
      exact pos_of_mul_pos_left (by linarith) hpos.le
    obtain ⟨ψ, hsupp, hgerm⟩ := exists_diffeo_gl_pos hRpos (L.symm : Plane →L[ℝ] Plane) hdet_symm
    let Ψ := extendDiffeoToManifold p₂ hRpos hR ψ hsupp
    refine ⟨φ₀.trans (φ₁.trans Ψ), Or.inl ?_⟩
    have hopen : IsOpen {w : Plane | radSq w < R ^ 2} :=
      isOpen_Iio.preimage radSq_contDiff.continuous
    have hc : Tendsto (fun z : Plane => L z) (𝓝 (0 : Plane)) (𝓝 (0 : Plane)) := by
      simpa only [map_zero] using (L.continuous.continuousAt (x := (0 : Plane))).tendsto
    have hrad : ∀ᶠ z in 𝓝 (0 : Plane), radSq (L z) < R ^ 2 :=
      hc.eventually (hopen.mem_nhds (by simp [pow_pos hRpos]))
    have hLgerm : ∀ᶠ z in 𝓝 (0 : Plane), ψ (L z) = L.symm (L z) :=
      hc.eventually hgerm
    filter_upwards [hL, hrad, hLgerm] with z hz1 hz2 hz3
    simp only [SmoothDiffeo.trans_apply]
    rw [← hp₁'_map, hz1, extendDiffeoToManifold_map p₂ hRpos hR ψ hsupp hz2, hz3, L.symm_apply_apply]

/-- On any connected Hausdorff smooth surface with `HasFlip`, any two spots can be matched
exactly near `0` by a global `C^∞` self-diffeomorphism. -/
theorem spot_match {M : Type} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [ChartedSpace Plane M] [IsManifold I ∞ M] [HasFlip M]
    (p₁ p₂ : Spot M) :
    ∃ φ : SmoothDiffeo M M, ∀ᶠ z in 𝓝 (0 : Plane), φ (p₁.map z) = p₂.map z := by
  obtain ⟨τ, p₀, hτ⟩ := HasFlip.exists_flip (M := M)
  have hflip_tend : Tendsto (fun z : Plane => (z.1, -z.2)) (𝓝 (0 : Plane)) (𝓝 (0 : Plane)) := by
    have hc : Continuous (fun z : Plane => (z.1, -z.2)) := by fun_prop
    have h0 : ((0 : Plane).1, -(0 : Plane).2) = (0 : Plane) := by ext <;> simp
    have ht := (hc.continuousAt (x := (0 : Plane))).tendsto
    rwa [h0] at ht
  have h1 : ∃ φ₁ : SmoothDiffeo M M, ∀ᶠ z in 𝓝 (0 : Plane), φ₁ (p₁.map z) = p₀.map z := by
    obtain ⟨φ₁, hpos | hneg⟩ := disk_match p₁ p₀
    · exact ⟨φ₁, hpos⟩
    · refine ⟨φ₁.trans τ, ?_⟩
      have hτ' : ∀ᶠ z in 𝓝 (0 : Plane), τ (p₀.map (z.1, -z.2)) = p₀.map (z.1, -(-z.2)) :=
        hflip_tend.eventually hτ
      filter_upwards [hneg, hτ'] with z hz1 hz2
      simp only [SmoothDiffeo.trans_apply, hz1, hz2, neg_neg]
  have h2 : ∃ φ₂ : SmoothDiffeo M M, ∀ᶠ z in 𝓝 (0 : Plane), φ₂ (p₀.map z) = p₂.map z := by
    obtain ⟨φ₂, hpos | hneg⟩ := disk_match p₀ p₂
    · exact ⟨φ₂, hpos⟩
    · refine ⟨τ.trans φ₂, ?_⟩
      have hneg' : ∀ᶠ z in 𝓝 (0 : Plane), φ₂ (p₀.map (z.1, -z.2)) = p₂.map (z.1, -(-z.2)) :=
        hflip_tend.eventually hneg
      filter_upwards [hτ, hneg'] with z hz1 hz2
      simp only [SmoothDiffeo.trans_apply, hz1, hz2, neg_neg]
  obtain ⟨φ₁, hφ₁⟩ := h1
  obtain ⟨φ₂, hφ₂⟩ := h2
  refine ⟨φ₁.trans φ₂, ?_⟩
  filter_upwards [hφ₁, hφ₂] with z hz1 hz2
  simp [hz1, hz2]

/-- On any connected Hausdorff smooth surface with `HasFlip`, for any spot `p` and disk
`radSq ≤ a^2` inside `radSq ≤ (2*R)^2 ⊆ p.chart.target`, there is a global `C^∞`
self-diffeomorphism acting as `(x, y) ↦ (x, -y)` on the entire disk `radSq ≤ a^2`. -/
theorem exists_flip_on_disk {M : Type} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [ChartedSpace Plane M] [IsManifold I ∞ M] [HasFlip M]
    (p : Spot M) {a R : ℝ} (ha : 0 < a) (haR : a < R)
    (h2R : ∀ z : Plane, radSq z ≤ (2 * R) ^ 2 → p.center + z ∈ p.chart.target) :
    ∃ τ : SmoothDiffeo M M,
      ∀ z : Plane, radSq z ≤ a ^ 2 → τ (p.map z) = p.map (z.1, -z.2) := by
  obtain ⟨τ₀, p₀, hτ₀⟩ := HasFlip.exists_flip (M := M)
  obtain ⟨φ, hφ⟩ := spot_match p p₀
  have hflip_tend : Tendsto (fun z : Plane => (z.1, -z.2)) (𝓝 (0 : Plane)) (𝓝 (0 : Plane)) := by
    have hc : Continuous (fun z : Plane => (z.1, -z.2)) := by fun_prop
    have h0 : ((0 : Plane).1, -(0 : Plane).2) = (0 : Plane) := by ext <;> simp
    have ht := (hc.continuousAt (x := (0 : Plane))).tendsto
    rwa [h0] at ht
  have hφ_flip : ∀ᶠ z in 𝓝 (0 : Plane), φ (p.map (z.1, -z.2)) = p₀.map (z.1, -z.2) :=
    hflip_tend.eventually hφ
  let τ₁ : SmoothDiffeo M M := φ.trans (τ₀.trans φ.symm)
  have hτ₁ : ∀ᶠ z in 𝓝 (0 : Plane), τ₁ (p.map z) = p.map (z.1, -z.2) := by
    filter_upwards [hφ, hτ₀, hφ_flip] with z hz1 hz2 hz3
    simp only [τ₁, SmoothDiffeo.trans_apply, hz1, hz2, ← hz3, φ.symm_apply_apply]
  obtain ⟨r₁, hr₁pos, hr₁⟩ := Metric.eventually_nhds_iff.mp hτ₁
  set ε : ℝ := min (r₁ / 2) a
  have hεpos : 0 < ε := lt_min (by positivity) ha
  have hεa : ε ≤ a := min_le_right _ _
  have hτ₁_disk : ∀ z : Plane, radSq z ≤ ε ^ 2 → τ₁ (p.map z) = p.map (z.1, -z.2) := fun z hz => by
    apply hr₁
    rw [dist_zero_right]
    have hle := norm_le_of_radSq_le hεpos.le hz
    have : ε ≤ r₁ / 2 := min_le_left _ _
    linarith
  set c : ℝ := ε / a
  have hc0 : 0 < c := div_pos hεpos ha
  have hc1 : c ≤ 1 := (div_le_one ha).mpr hεa
  let σ : SmoothDiffeo Plane Plane := radialScaleDiffeo ha haR hc0 hc1
  have h2Rpos : 0 < 2 * R := by linarith
  have hsupp : ∀ z : Plane, ((2 * R) / 2) ^ 2 ≤ radSq z → σ z = z := fun z hz => by
    have hz' : R ^ 2 ≤ radSq z := by ring_nf at hz ⊢; exact hz
    exact radialScaleDiffeo_out ha haR hc0 hc1 hz'
  let S : SmoothDiffeo M M := extendDiffeoToManifold p h2Rpos h2R σ hsupp
  refine ⟨S.trans (τ₁.trans S.symm), fun z hz => ?_⟩
  have hz_lt : radSq z < (2 * R) ^ 2 := by nlinarith
  have hz_flip_lt : radSq (z.1, -z.2) < (2 * R) ^ 2 := by rwa [radSq_flip]
  have hSz : S (p.map z) = p.map (c • z) := by
    rw [extendDiffeoToManifold_map p h2Rpos h2R σ hsupp hz_lt, radialScaleDiffeo_in ha haR hc0 hc1 hz]
  have hSflip : S (p.map (z.1, -z.2)) = p.map (c • (z.1, -z.2)) := by
    rw [extendDiffeoToManifold_map p h2Rpos h2R σ hsupp hz_flip_lt,
      radialScaleDiffeo_in ha haR hc0 hc1 (by rwa [radSq_flip])]
  have hcz_rad : radSq (c • z) ≤ ε ^ 2 := by
    rw [radSq_smul]
    have hca : c * a = ε := div_mul_cancel₀ ε ha.ne'
    have hca2 : c ^ 2 * a ^ 2 = ε ^ 2 := by rw [← mul_pow, hca]
    nlinarith [sq_nonneg c]
  have hsmul_flip : ((c • z).1, -(c • z).2) = c • (z.1, -z.2) := by
    ext <;> simp [smul_eq_mul]
  simp only [SmoothDiffeo.trans_apply, hSz, hτ₁_disk (c • z) hcz_rad, hsmul_flip, ← hSflip,
    S.symm_apply_apply]

end Wave3.FreeSurfaces
