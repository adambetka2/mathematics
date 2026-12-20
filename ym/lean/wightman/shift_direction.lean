import ShiftEnergy

/-!
# Analytic change of the direction of differentiation

The circle gives a time derivative in each instantaneous rest frame.
The center tests the positive spectral law of a spatial derivative.
Only the energy density implements the time derivatives used here.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace YMMassGap.Shift.OpenAI.Ward

open TubeWave Charge


variable {H : HilbertSpace} {L : FieldLabels} (A : WightmanTheory H L)

def read (u : H.carrier) (x : Spacetime) :=
  ⟪u,A.translations.operator x u⟫_ℂ

theorem read_boost (u : H.carrier) (x : Spacetime) (b : ℝ) :
    read A u (boostVec b x) = read A (V A (-b) u) x := by
  have iso := (LinearMap.norm_map_iff_inner_map_map
    (V A (-b))).mp (A.poincare.unitary (transform A (-b)))
  have eq := semidirect A (-b) (boostVec b x) u
  rw [cancel] at eq
  rw [read,read,eq,iso]

theorem read_combine (X Y : H.carrier) (x : Spacetime) (a : ℝ) :
    ↑a^2*read A X x + read A Y x +
      ↑a*(read A (X+Y) x - read A X x - read A Y x) = read A (a • X + Y) x := by
  simp only [read,← Complex.coe_smul a X,map_add,map_smul,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  ring

def scan (u : H.carrier) := disk (A.energyMomentum.diagonal u) time (fun p => p 0)

theorem scan_good (u : H.carrier) : Good (scan A u) :=
  disk_good _ ct (PiLp.continuous_apply 2 _ 0)

def locus (n : ℕ) (z : ℂ) := space (-2*n/z.im) + clock ((-2*n/z.im)*z.re)

theorem scan_edge (h : A.W0) (u : H.carrier) (n : ℕ)
    {z : ℂ} (hz : ‖z‖ = 1) (hi : z.im ≠ 0) :
    scan A u n z = (1-z^2)*read A u (locus n z) := by
  rw [scan,disk_circle (axial A h u) n hz hi,read,← h.spectralRepresentation,charFun_apply]
  refine congrArg (fun w : ℂ => (1-z^2)*w) ?_
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  simp only [locus,space,clock,inner_add_right,EuclideanSpace.inner_single_right,
    starRingEnd_apply,star_trivial,time]
  push_cast
  ring

theorem scan_mix (h : A.W0) (X Y : H.carrier) (n : ℕ)
    {z : ℂ} (hz : ‖z‖ = 1) (hi : z.im ≠ 0) :
    mixAxis (scan A X) (scan A Y) (scan A (X+Y)) n z =
      ((2*z)^2*(1-z^2))*read A (z.re • X + Y) (locus n z) := by
  rw [mix_circle _ _ _ _ hz,scan_edge A h _ _ hz hi,scan_edge A h _ _ hz hi,
    scan_edge A h _ _ hz hi,← read_combine]
  ring

theorem rest {z : ℂ} (hz : ‖z‖ = 1) (hi : z.im ≠ 0) :
    ∃ b σ : ℝ, |σ| = 1 ∧ c b * z.re = b ∧
      ∀ n : ℕ, locus n z = boostVec b (space (σ*(2*n))) := by
  let b := z.re/|z.im|
  let σ := -|z.im|/z.im
  have p := abs_pos.mpr hi
  have cb : c b = |z.im|⁻¹ := by
    have e : 1+b^2 = (|z.im|⁻¹)^2 := by
      unfold b
      field_simp
      nlinarith [circle_sq hz,sq_abs z.im]
    rw [c,e,Real.sqrt_sq (by positivity)]
  refine ⟨b,σ,?_,?_,?_⟩
  · rw [show σ = _ from rfl,abs_div,abs_neg,abs_abs,div_self p.ne']
  · rw [cb,mul_comm,← div_eq_mul_inv]
  intro n
  have e : -(2*n)/z.im = c b*(σ*(2*n)) := by
    rw [cb]
    unfold σ
    field_simp
  ext i
  fin_cases i <;> norm_num [locus,boostVec, space, clock, timeAxis, EuclideanSpace.single,
    PiLp.single_apply]
  · exact e
  · rw [e,cb]
    unfold b
    ring

def SpatialRate (M : ℝ) (u : H.carrier) :=
  ∀ σ : ℝ, |σ| = 1 → ∀ α : ℝ, 0 ≤ α → α < M →
    Tendsto (fun n : ℕ => Real.exp (α*n)*‖read A u (space (σ*(2*n)))‖) atTop (𝓝 0)

/-- Only equal-time data after each fixed real boost are used.
The velocity in that frame is purely temporal. -/
theorem derivative_gap (h : A.W0) {M : ℝ} (hm : 0 < M) (X Y : H.carrier)
    (rates : ∀ b r : ℝ, c b * r = b → SpatialRate A M (V A (-b) (r • X + Y))) :
    A.energyMomentum.projection (time ⁻¹' Iio (M/2)) X = 0 := by
  let F := mixAxis (scan A X) (scan A Y) (scan A (X+Y))
  let μ := A.energyMomentum.diagonal X
  have c2 : Continuous (fun p => 2 * time p) := continuous_const.mul ct
  have pos : ∀ᵐ u ∂μ.map (fun p => 2 * time p), 0 ≤ u := by
    rw [ae_map_iff c2.aemeasurable measurableSet_Ici]
    filter_upwards [cone A h X] with p hp
    exact mul_nonneg (by norm_num) ((norm_nonneg _).trans hp)
  have good : Good F := (scan_good A X).mix (scan_good A Y) (scan_good A (X+Y))
  have center (n) : F n 0 = ↑(laplace (μ.map fun p => 2*time p) n) :=
    (mix_center _ _ _ _).trans (disk_center ct (axial A h X) n)
  rw [← meas_kill A (measurableSet_Iio.preimage ct.measurable)]
  have eq : time ⁻¹' Iio (M/2) = (fun p => 2*time p) ⁻¹' Iio M := by
    ext x
    simp only [mem_preimage,mem_Iio]
    constructor <;> intro hx <;> linarith
  rw [eq,← Measure.map_apply c2.measurable measurableSet_Iio]
  apply good.exclusion hm pos center
  intro α ha ha' z hz
  by_cases hi : z.im = 0
  · filter_upwards with n
    simp [F,mixAxis,scan,disk_pole _ _ _ _ hz hi]
  obtain ⟨b,σ,hs,eqb,x⟩ := rest hz hi
  have lim := (rates b z.re eqb σ hs α ha ha').const_mul ‖(2*z)^2*(1-z^2)‖
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds zero_lt_one)] with n hn
  unfold F
  rw [scan_mix A h _ _ _ hz hi,x,read_boost,norm_mul,mul_left_comm]
  exact le_of_lt hn

end YMMassGap.Shift.OpenAI.Ward
