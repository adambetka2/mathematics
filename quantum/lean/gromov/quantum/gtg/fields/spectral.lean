module

public import gromov.quantum.gtg.fields.existence
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Topology NNReal ENNReal
open Set Real MeasureTheory Filter
namespace Gromov.Quantum.GTG.Fields

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A functional on which the linear evolution acts by one decay rate sees an
ordinary equation with the full nonlinear source. This is the weak equation
tested against one eigenvector of the adjoint generator. -/
theorem weak [CompleteSpace E] [CompleteSpace F] {S : Linear E} {N : E → E}
    (hN : Continuous N) {a : E} {u : ℝ → E} (hu : Mild S N a u) (j : E →L[ℝ] F) {r : ℝ}
    (hj : ∀ t, 0 ≤ t → ∀ x, j (S.map t x) = exp (-r*t) • j x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => j (u s)) (-r • j (u t) + j (N (u t))) t := by
  let U := fun s => u (max s 0)
  have cU : Continuous U := hu.1.comp_continuous (continuous_id.max continuous_const)
    fun s => le_max_right s 0
  let f := fun s => exp (r*s) • j (N (U s))
  have cf : Continuous f :=
    (by fun_prop : Continuous fun s : ℝ => exp (r*s)).smul (j.continuous.comp (hN.comp cU))
  let P := fun s : ℝ => exp (-r*s) • (j a + ∫ q in (0:ℝ)..s, f q)
  have eq (s : ℝ) (hs : 0 ≤ s) : j (u s) = P s := by
    have ci := (S.along (hN.comp cU) s).intervalIntegrable 0 s (μ := volume)
    rw [hu.2 s hs, map_add, hj s hs, S.replace hs (fun q => N (u q)) (N ∘ U)
      (fun q hq => by simp [U, max_eq_left hq.1]),
      ← ContinuousLinearMap.intervalIntegral_comp_comm j ci]
    unfold P
    rw [smul_add, ← intervalIntegral.integral_smul]
    congr 1
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hs] at hq
    change j (S.map (max (s-q) 0) (N (U q))) = exp (-r*s) • exp (r*q) • j (N (U q))
    rw [max_eq_left (sub_nonneg.mpr hq.2), hj _ (sub_nonneg.mpr hq.2), smul_smul, ← exp_add]
    congr 2
    ring
  have hi : HasDerivAt (fun s : ℝ => j a + ∫ q in (0:ℝ)..s, f q) (f t) t :=
    (intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable _ _)
      cf.stronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt).const_add _
  have he : HasDerivAt (fun s : ℝ => exp (-r*s)) (exp (-r*t)*(-r)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (-r)).exp
  have hP := he.smul hi
  have ev : (fun s => j (u s)) =ᶠ[𝓝 t] P := by
    filter_upwards [lt_mem_nhds ht] with s hs using eq s hs.le
  refine (hP.congr_of_eventuallyEq ev).congr_deriv ?_
  rw [eq t ht.le]
  simp only [P, f, U, max_eq_left ht.le, smul_smul, ← exp_add]
  rw [show -r*t+r*t = 0 by ring, exp_zero, one_smul, add_comm, mul_comm (exp _)]

section Diagonal
variable {ι : Type*}

abbrev Modes (ι : Type*) := lp (fun _ : ι => ℂ) 2

def damp (w : ι → ℝ) (t : ℝ) (i : ι) : ℝ := exp (-w i*max t 0)

theorem damp_le {w : ι → ℝ} {k : ℝ} (hw : ∀ i, k ≤ w i) (t : ℝ) (i : ι) :
    damp w t i ≤ exp (-k*max t 0) := by
  apply exp_le_exp.mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr (hw i)) (le_max_right t 0)]

theorem damp_point {w : ι → ℝ} {k : ℝ} (hw : ∀ i, k ≤ w i) (t : ℝ) (x : Modes ι) (i : ι) :
    ‖(damp w t i : ℂ) * x i‖ ≤ ‖exp (-k*max t 0) • x i‖ := by
  rw [norm_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (exp_pos (-k*max t 0)).le,
    Real.norm_of_nonneg (show 0 ≤ damp w t i from (exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (damp_le hw t i) (norm_nonneg _)

theorem damp_mem {w : ι → ℝ} {k : ℝ} (hw : ∀ i, k ≤ w i) (t : ℝ) (x : Modes ι) :
    Memℓp (fun i => (damp w t i : ℂ) * x i) 2 :=
  ((lp.memℓp x).const_smul (exp (-k*max t 0))).mono' (damp_point hw t x)

def dampLin (w : ι → ℝ) {k : ℝ} (hw : ∀ i, k ≤ w i) (t : ℝ) : Modes ι →ₗ[ℝ] Modes ι where
  toFun x := ⟨fun i => (damp w t i : ℂ) * x i, damp_mem hw t x⟩
  map_add' x y := by
    ext i
    exact mul_add (damp w t i : ℂ) (x i) (y i)
  map_smul' c x := by
    ext i
    exact mul_smul_comm c (damp w t i : ℂ) (x i)

theorem dampLin_norm (w : ι → ℝ) {k : ℝ} (hw : ∀ i, k ≤ w i) (t : ℝ) (x : Modes ι) :
    ‖dampLin w hw t x‖ ≤ exp (-k*max t 0) * ‖x‖ := by
  rw [← Real.norm_of_nonneg (exp_pos (-k*max t 0)).le, ← norm_smul]
  exact lp.norm_mono (by norm_num) fun i => damp_point hw t x i

def dampMap (w : ι → ℝ) {k : ℝ} (hw : ∀ i, k ≤ w i) (t : ℝ) : Modes ι →L[ℝ] Modes ι :=
  (dampLin w hw t).mkContinuous _ (dampLin_norm w hw t)

theorem dampMap_apply (w : ι → ℝ) {k : ℝ} (hw : ∀ i, k ≤ w i) (t : ℝ) (x : Modes ι) (i : ι) :
    dampMap w hw t x i = (damp w t i : ℂ) * x i := rfl

theorem dampMap_norm (w : ι → ℝ) {k : ℝ} (hw : ∀ i, k ≤ w i) (t : ℝ) (x : Modes ι) :
    ‖dampMap w hw t x‖ ≤ exp (-k*max t 0) * ‖x‖ := dampLin_norm w hw t x

theorem dampMap_cont (w : ι → ℝ) {k : ℝ} (hw : ∀ i, k ≤ w i) (x : Modes ι) :
    Continuous fun t => dampMap w hw t x := by
  rw [continuous_iff_continuousAt]
  intro t
  let C := exp (|k| * (|t|+1))
  have hC (s : ℝ) (hs : |s-t| < 1) (i : ι) : damp w s i ≤ C := by
    refine (damp_le hw s i).trans (exp_le_exp.mpr ?_)
    have h1 : max s 0 ≤ |t|+1 := by
      have := abs_sub_abs_le_abs_sub s t
      exact max_le (by linarith [le_abs_self s]) (by positivity)
    calc
      -k*max s 0 ≤ |k| * max s 0 :=
        mul_le_mul_of_nonneg_right (neg_le_abs k) (le_max_right _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have two : (0:ℝ) < (2:ℝ≥0∞).toReal := by norm_num
  have sq : Tendsto (fun s => ‖dampMap w hw s x-dampMap w hw t x‖^(2:ℝ≥0∞).toReal) (𝓝 t) (𝓝 0) := by
    simp_rw [lp.norm_rpow_eq_tsum two]
    rw [← tsum_zero (α := ℝ) (β := ι)]
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun i => (2*C)^(2:ℝ≥0∞).toReal * ‖x i‖^(2:ℝ≥0∞).toReal)
      ((lp.hasSum_norm two x).summable.mul_left _) (fun i => ?_) ?_
    · have hc : Continuous fun s => ‖((damp w s i : ℂ) - (damp w t i : ℂ)) * x i‖^(2:ℝ≥0∞).toReal := by
        unfold damp
        exact (by fun_prop : Continuous fun s =>
          ‖((exp (-w i*max s 0) : ℝ) - (exp (-w i*max t 0) : ℝ) : ℂ) * x i‖).rpow_const
            fun _ => Or.inr two.le
      have h := hc.tendsto t
      simp only [sub_self, zero_mul, norm_zero, zero_rpow two.ne'] at h
      refine h.congr fun s => ?_
      rw [sub_mul]
      rfl
    · have hb : ∀ᶠ s in 𝓝 t, |s-t| < 1 := Metric.ball_mem_nhds t one_pos
      filter_upwards [hb] with s hs i
      rw [Real.norm_of_nonneg (by positivity), ← mul_rpow (by positivity) (norm_nonneg _)]
      refine rpow_le_rpow (norm_nonneg _) ?_ two.le
      change ‖(damp w s i : ℂ) * x i - (damp w t i : ℂ) * x i‖ ≤ _
      rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (abs_sub _ _).trans ?_
      rw [abs_of_pos (show 0 < damp w s i from exp_pos _),
        abs_of_pos (show 0 < damp w t i from exp_pos _), two_mul]
      exact add_le_add (hC s hs i) (hC t (by simp) i)
  have root := sq.rpow_const (p := 1/2) (Or.inr (by norm_num))
  rw [zero_rpow (by norm_num)] at root
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (root.congr fun s => ?_)
  rw [← rpow_mul (norm_nonneg _)]
  norm_num

/-- Independent damped modes. Arbitrarily large rates are allowed. -/
def diagonal (w : ι → ℝ) {k : ℝ} (hw : ∀ i, k ≤ w i) : Linear (Modes ι) where
  map := dampMap w hw
  rate := k
  zero x := by ext i; simp [dampMap_apply, damp]
  add s t hs ht x := by
    ext i
    simp only [dampMap_apply, damp, max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht)]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← exp_add]
    congr 3
    ring
  bound t ht x := by simpa [max_eq_left ht] using dampMap_norm w hw t x
  cont x := (dampMap_cont w hw x).continuousOn

/-- Change coordinates by an isometry. -/
def Linear.transport (S : Linear E) (e : F ≃ₗᵢ[ℝ] E) : Linear F where
  map t := (e.symm.toContinuousLinearEquiv : E →L[ℝ] F).comp
    ((S.map t).comp (e.toContinuousLinearEquiv : F →L[ℝ] E))
  rate := S.rate
  zero x := by simp [S.zero]
  add s t hs ht x := by simp [S.add s t hs ht]
  bound t ht x := by simpa using S.bound t ht (e x)
  cont x := e.symm.continuous.comp_continuousOn (S.cont (e x))

end Diagonal

end Gromov.Quantum.GTG.Fields
