module

public import MassGap.ContinuumTarget.Fields
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Gromov.Physics
open YMMassGap.ContinuumTarget

namespace YMMassGap.AxisContinuum

def gamma (b : ℝ) : ℝ := Real.sqrt (1 + b^2)

theorem gamma_sq (b : ℝ) : gamma b ^ 2 = 1 + b^2 :=
  Real.sq_sqrt (by positivity)

def tilt (b : ℝ) (x : X) : X :=
  ![gamma b * x 0 + b * x 1, b * x 0 + gamma b * x 1, x 2, x 3]

theorem tilt_cancel (b : ℝ) (x : X) : tilt (-b) (tilt b x) = x := by
  have hn : gamma (-b) = gamma b := by simp [gamma]
  ext i
  fin_cases i <;> simp [tilt, hn]
  · linear_combination x 0 * gamma_sq b
  · linear_combination x 1 * gamma_sq b

def linearTilt (b : ℝ) : X ≃ₗ[ℝ] X where
  toFun := tilt b
  invFun := tilt (-b)
  left_inv := tilt_cancel b
  right_inv x := by simpa using tilt_cancel (-b) x
  map_add' x y := by ext i; fin_cases i <;> simp [tilt] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [tilt] <;> ring

theorem tilt_metric (b : ℝ) (x y : X) :
    mink (tilt b x) (tilt b y) = mink x y := by
  norm_num [mink, sign, Fin.sum_univ_four, tilt]
  linear_combination (x 0 * y 0 - x 1 * y 1) * gamma_sq b

theorem tilt_det (b : ℝ) :
    LinearMap.det (linearTilt b).toLinearMap = 1 := by
  rw [← LinearMap.det_toMatrix', Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have entry (i j : Index) :
      LinearMap.toMatrix' (linearTilt b).toLinearMap i j = tilt b (eVec j) i := rfl
  norm_num [Matrix.det_fin_three, Matrix.submatrix_apply, entry, Fin.succAbove,
    tilt, eVec, Pi.single_apply]
  linear_combination gamma_sq b

theorem tilt_forward (b : ℝ) (p : X) (hp : Forward p) : Forward (tilt b p) := by
  refine ⟨?_, by rw [tilt_metric]; exact hp.2⟩
  have cone := hp.2
  norm_num [mink, sign, Fin.sum_univ_four] at cone
  have hp1 : |p 1| ≤ p 0 :=
    (sq_le_sq₀ (abs_nonneg _) hp.1).mp (by
      rw [sq_abs]; nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)])
  have hb : |b| ≤ gamma b :=
    (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by
      rw [sq_abs, Real.sq_sqrt (by positivity)]; linarith)
  change 0 ≤ gamma b * p 0 + b * p 1
  have h := mul_le_mul hb hp1 (abs_nonneg _) (Real.sqrt_nonneg _)
  rw [← abs_mul] at h
  linarith only [h, neg_le_abs (b * p 1)]

def boost (b : ℝ) : Lorentz where
  L := (linearTilt b).toContinuousLinearEquiv
  metric := tilt_metric b
  orientation := tilt_det b
  orthochronous := tilt_forward b

theorem continuous_boost : Continuous boost := by
  refine continuous_induced_rng.mpr (continuous_clm_apply.mpr fun x =>
    continuous_pi_iff.mpr fun i => ?_)
  change Continuous (fun b => tilt b x i)
  fin_cases i <;> simp [tilt, gamma] <;> fun_prop

theorem boost_zero : boost 0 = Lorentz.id := by
  suffices h : (boost 0).L = Lorentz.id.L by
    have inj : Function.Injective Lorentz.L := by
      rintro ⟨a,_,_,_⟩ ⟨b,_,_,_⟩ h'
      change a = b at h'
      subst b
      rfl
    exact inj h
  ext x i
  change tilt 0 x i = x i
  fin_cases i <;> simp [tilt, gamma]

def space (z : ℝ) : X := z • eVec 1
def time (t : ℝ) : X := t • eVec 0

theorem split (t : ℝ) {b : ℝ} (hb : b ≠ 0) :
    (boost b).L (space (t/b)) = time t + space (gamma b * (t/b)) := by
  change tilt b _ = _
  ext i
  fin_cases i <;> norm_num [tilt, time, space, eVec, Pi.single_apply]
  field_simp

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {g : Gauge} {S : Sector H} (F : Fields g S) {x : H}

include F in

theorem time_fixed (hx : ∀ z, S.U (space z) x = x) (t : ℝ) :
    S.U (time t) x = x := by
  have ht : Tendsto (fun b : ℝ => dist (F.V (boost b) x) x) (𝓝[>] 0) (𝓝 0) := by
    have hc := (((F.v_cont x).comp continuous_boost).dist
      (continuous_const (y := x))).continuousWithinAt (x := 0) (s := Set.Ioi 0)
    simpa [Function.comp_def, boost_zero, F.v_id, ContinuousWithinAt] using hc
  suffices hh : dist (S.U (time t) x) x ≤ 0 by exact dist_le_zero.mp hh
  have lim := ht.add ht
  rw [add_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [eventually_mem_nhdsWithin] with b hb
  let z := gamma b * (t/b)
  let A := S.U (time t + space z)
  have he : A x = S.U (time t) x := by simp [A, S.u_add, hx]
  have hv : A (F.V (boost b) x) = F.V (boost b) x := by
    have h := F.semidirect (boost b) (space (t/b)) x
    rw [hx, split t (ne_of_gt (show 0 < b from hb))] at h
    exact h.symm
  rw [← he]
  calc
    _ ≤ dist (A x) (A (F.V (boost b) x)) + dist (A (F.V (boost b) x)) x :=
      dist_triangle _ _ _
    _ = _ := by rw [A.isometry.dist_eq, hv, dist_comm x]

end YMMassGap.AxisContinuum
