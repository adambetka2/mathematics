module

public import gromov.quantum.gtg.fields.mild

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Topology NNReal BoundedContinuousFunction
open Set Real MeasureTheory
namespace Gromov.Quantum.GTG.Fields

open Evolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Linear
variable (S : Linear E)

/-- Duhamel integral extended by a constant to negative times. -/
def duhamel (f : ℝ → E) (t : ℝ) : E :=
  ∫ s in (0:ℝ)..max t 0, S.map (max (max t 0-s) 0) (f s)

theorem duhamel_cont {f : ℝ → E} (hf : Continuous f) : Continuous (S.duhamel f) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun t s => S.map (max (max t 0-s) 0) (f s))
  · exact S.joint.comp ((((continuous_fst.max continuous_const).sub continuous_snd)).prodMk
      (hf.comp continuous_snd))
  · exact continuous_id.max continuous_const

/-- Exponentially weighted Duhamel estimate, uniform in the length of time. -/
theorem weighted {f : ℝ → E} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m+S.rate)
    (hb : ∀ s, 0 ≤ s → ‖f s‖ ≤ c * exp (m*s)) (t : ℝ) :
    exp (-m*max t 0) * ‖S.duhamel f t‖ ≤ c/(m+S.rate) := by
  let T := max t 0
  have hT : 0 ≤ T := le_max_right _ _
  have cg : Continuous fun s => exp (m*T) * (c * exp (-(m+S.rate)*(T-s))) := by fun_prop
  have h : ‖S.duhamel f t‖ ≤ ∫ s in (0:ℝ)..T, exp (m*T) * (c * exp (-(m+S.rate)*(T-s))) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hT (ae_of_all _ fun s hs => ?_)
      (cg.intervalIntegrable _ _)
    change ‖S.map (max (T-s) 0) (f s)‖ ≤ _
    rw [max_eq_left (sub_nonneg.mpr hs.2)]
    refine (S.bound _ (sub_nonneg.mpr hs.2) _).trans
      ((mul_le_mul_of_nonneg_left (hb s hs.1.le) (exp_pos _).le).trans_eq ?_)
    rw [mul_left_comm, mul_left_comm (exp (m*T)), ← exp_add, ← exp_add]
    congr 2
    ring
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  have hw := mul_le_mul_of_nonneg_left (exp_window (T := T) hm) hc
  calc
    _ ≤ exp (-m*T) * (exp (m*T) * (c * ∫ s in (0:ℝ)..T, exp (-(m+S.rate)*(T-s)))) :=
      mul_le_mul_of_nonneg_left h (exp_pos _).le
    _ = c * ∫ s in (0:ℝ)..T, exp (-(m+S.rate)*(T-s)) := by
      rw [← mul_assoc, ← exp_add]
      simp
    _ ≤ _ := hw.trans_eq (by ring)

end Linear

/-- Global existence for every initial datum. The fixed point is taken in an
exponentially weighted space, so no short time step or gluing is needed. -/
theorem exists_mild [CompleteSpace E] (S : Linear E) {N : E → E} {K : ℝ≥0}
    (hN : LipschitzWith K N) (a : E) : ∃ u, Mild S N a u := by
  let m : ℝ := K+1+|S.rate|
  have hm : 0 ≤ m := by positivity
  have gap : (K:ℝ)+1 ≤ m+S.rate := by
    have := neg_abs_le S.rate
    unfold m
    linarith
  have hp : 0 < m+S.rate := lt_of_lt_of_le (by positivity) gap
  let F := fun (w : ℝ →ᵇ E) (s : ℝ) => N (exp (m*s) • w s)
  have cF (w : ℝ →ᵇ E) : Continuous (F w) :=
    hN.continuous.comp ((by fun_prop : Continuous fun s : ℝ => exp (m*s)).smul w.continuous)
  have bF (w : ℝ →ᵇ E) (s : ℝ) (hs : 0 ≤ s) :
      ‖F w s‖ ≤ (‖N 0‖+K*‖w‖) * exp (m*s) := by
    have h := hN.dist_le_mul (exp (m*s) • w s) 0
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (exp_pos _).le, dist_eq_norm] at h
    have h1 : 1 ≤ exp (m*s) := one_le_exp (mul_nonneg hm hs)
    calc
      ‖F w s‖ ≤ ‖N (exp (m*s) • w s)-N 0‖ + ‖N 0‖ := by
        simpa [F] using norm_add_le (N (exp (m*s) • w s)-N 0) (N 0)
      _ ≤ K*(exp (m*s)*‖w‖) + ‖N 0‖*exp (m*s) := by
        refine add_le_add (h.trans ?_) (le_mul_of_one_le_right (norm_nonneg _) h1)
        gcongr
        exact w.norm_coe_le_norm s
      _ = _ := by ring
  let G := fun (w : ℝ →ᵇ E) (t : ℝ) =>
    exp (-m*max t 0) • (S.map (max t 0) a + S.duhamel (F w) t)
  have cG (w : ℝ →ᵇ E) : Continuous (G w) := by
    have h1 : Continuous fun t : ℝ => S.map (max t 0) a :=
      (S.cont a).comp_continuous (continuous_id.max continuous_const) fun r => le_max_right r 0
    exact (by fun_prop : Continuous fun t : ℝ => exp (-m*max t 0)).smul
      (h1.add (S.duhamel_cont (cF w)))
  have bG (w : ℝ →ᵇ E) (t : ℝ) :
      ‖G w t‖ ≤ ‖a‖ + (‖N 0‖+K*‖w‖)/(m+S.rate) := by
    have hT : (0:ℝ) ≤ max t 0 := le_max_right _ _
    have hd := S.weighted (by positivity) hp (bF w) t
    have h1 : exp (-m*max t 0) * ‖S.map (max t 0) a‖ ≤ ‖a‖ := by
      refine (mul_le_mul_of_nonneg_left (S.bound _ hT a) (exp_pos _).le).trans ?_
      rw [← mul_assoc, ← exp_add]
      refine mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr ?_)
      nlinarith only [mul_nonneg hp.le hT]
    calc
      ‖G w t‖ ≤ exp (-m*max t 0) * (‖S.map (max t 0) a‖ + ‖S.duhamel (F w) t‖) := by
        rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (exp_pos _).le
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add h1 hd
  let Φ : (ℝ →ᵇ E) → (ℝ →ᵇ E) := fun w =>
    BoundedContinuousFunction.ofNormedAddCommGroup (G w) (cG w) _ (bG w)
  let q : ℝ≥0 := K/(K+1)
  have hq : q < 1 := by
    rw [div_lt_one (by positivity)]
    exact lt_add_one K
  have lip : LipschitzWith q Φ := by
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro t
    let f := fun s => F v s-F w s
    have hf : Continuous f := (cF v).sub (cF w)
    have hb (s : ℝ) (_ : 0 ≤ s) : ‖f s‖ ≤ (K*dist v w) * exp (m*s) := by
      have h := hN.dist_le_mul (exp (m*s) • v s) (exp (m*s) • w s)
      rw [dist_smul₀, Real.norm_of_nonneg (exp_pos _).le, dist_eq_norm] at h
      refine h.trans ?_
      have hd : dist (v s) (w s) ≤ dist v w := BoundedContinuousFunction.dist_coe_le_dist s
      calc
        _ ≤ K*(exp (m*s)*dist v w) := by gcongr
        _ = _ := by ring
    have sub : S.duhamel (F v) t-S.duhamel (F w) t = S.duhamel f t := by
      unfold Linear.duhamel
      rw [← intervalIntegral.integral_sub ((S.along (cF v) _).intervalIntegrable _ _)
        ((S.along (cF w) _).intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun s _ => (map_sub _ _ _).symm
    have h := S.weighted (by positivity) hp hb t
    have eq : dist (Φ v t) (Φ w t) = exp (-m*max t 0) * ‖S.duhamel f t‖ := by
      change dist (G v t) (G w t) = _
      rw [dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub, sub, norm_smul,
        Real.norm_of_nonneg (exp_pos _).le]
    rw [eq]
    refine h.trans ?_
    have hk : (q:ℝ) = K/(K+1) := by simp [q]
    rw [hk, div_mul_eq_mul_div]
    gcongr
  have con : ContractingWith q Φ := ⟨hq,lip⟩
  let w := ContractingWith.fixedPoint Φ con
  have fix (t : ℝ) : G w t = w t := by
    have h : Φ w = w := con.fixedPoint_isFixedPt
    exact congrArg (fun z : ℝ →ᵇ E => z t) h
  refine ⟨fun t => exp (m*t) • w t,
    ((by fun_prop : Continuous fun t : ℝ => exp (m*t)).smul w.continuous).continuousOn,?_⟩
  intro t ht
  have h := fix t
  change exp (m*t) • w t = _
  rw [← h]
  change exp (m*t) • exp (-m*max t 0) • (S.map (max t 0) a + S.duhamel (F w) t) = _
  rw [smul_smul, ← exp_add, max_eq_left ht, neg_mul, add_neg_cancel, exp_zero, one_smul]
  congr 1
  unfold Linear.duhamel
  rw [max_eq_left ht]
  exact (S.replace ht _ _ fun s _ => rfl).symm

end Gromov.Quantum.GTG.Fields
