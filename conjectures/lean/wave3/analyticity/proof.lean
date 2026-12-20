module
public import wave3.analyticity.statement

@[expose] public section
noncomputable section
namespace Wave3.Analyticity
open scoped ContDiff
open Filter Topology
variable {m k : ℕ}

def b (t : ℝ) := expNegInvGlue t / 2
def a (t : ℝ) := Real.sqrt (1 - b t ^ 2)
def prim (f : ℝ → ℝ) (t : ℝ) := ∫ u in (0 : ℝ)..t, f u

theorem gap (t : ℝ) : 0 < 1 - b t ^ 2 := by
  have h : expNegInvGlue t ≤ 1 := by
    by_cases ht : t ≤ 0
    · simp [expNegInvGlue.zero_of_nonpos ht]
    rw [expNegInvGlue, ite_eq_right ht, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (inv_nonneg.mpr (le_of_not_ge ht))
  unfold b
  nlinarith [expNegInvGlue.nonneg t]

theorem smoothB : ContDiff ℝ ∞ b :=
  (expNegInvGlue.contDiff (n := ⊤)).div_const _
theorem smoothA : ContDiff ℝ ∞ a :=
  (contDiff_const.sub (smoothB.pow 2)).sqrt fun t => (gap t).ne'

theorem dprim {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (t : ℝ) :
    HasDerivAt (prim f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.continuous.intervalIntegrable _ _)
    (h.continuous.stronglyMeasurableAtFilter _ _) h.continuous.continuousAt

theorem smoothPrim {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (prim f) := by
  rw [contDiff_infty_iff_deriv, show deriv (prim f) = f from funext fun t => (dprim h t).deriv]
  exact ⟨fun t => (dprim h t).differentiableAt,h⟩

def bend (m k : ℕ) (x : Source m) : Target m k :=
  ((prim a x.1,prim b x.1),x.2,0)

theorem smoothBend : ContDiff ℝ ∞ (bend m k) :=
  (((smoothPrim smoothA).comp contDiff_fst).prodMk
    ((smoothPrim smoothB).comp contDiff_fst)).prodMk (contDiff_snd.prodMk contDiff_const)

theorem dbend (x v : Source m) :
    fderiv ℝ (bend m k) x v = ((a x.1 * v.1,b x.1 * v.1),v.2,0) := by
  have h₁ := (dprim smoothA x.1).comp_hasFDerivAt x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))
  have h₂ := (dprim smoothB x.1).comp_hasFDerivAt x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))
  have h₃ := (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).prodMk
    (hasFDerivAt_const (𝕜 := ℝ) (0 : Fin k → ℝ) x)
  exact congrArg (fun L : Source m →L[ℝ] Target m k => L v)
    (((h₁.prodMk h₂).prodMk h₃).fderiv)

theorem metric (x v : Source m) : sqOut (fderiv ℝ (bend m k) x v) = sq v := by
  rw [dbend]
  simp [sqOut,sq,mul_pow,a,Real.sq_sqrt (gap x.1).le]
  ring

theorem immersion (x : Source m) : Function.Injective (fderiv ℝ (bend m k) x) := by
  intro u v h
  rw [dbend,dbend] at h
  have ha : a x.1 ≠ 0 := (Real.sqrt_pos.mpr (gap x.1)).ne'
  exact Prod.ext (mul_left_cancel₀ ha (congrArg (fun z => z.1.1) h))
    (congrArg (fun z => z.2.1) h)

def arc (m : ℕ) (t : ℝ) : Source m := (t, Real.sqrt (1 - t ^ 2), 0)

theorem arcAnalytic : AnalyticAt ℝ (arc m) 0 :=
  (contDiffAt_id.prodMk (((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt
    (by simp)).prodMk contDiffAt_const) : ContDiffAt ℝ ω (arc m) 0).analyticAt

theorem onSphere : ∀ᶠ t in 𝓝 (0 : ℝ), sq (arc m t) = 1 := by
  filter_upwards [show ∀ᶠ t in 𝓝 (0 : ℝ), t ^ 2 < 1 from
    (continuousAt_id.pow 2).eventually (gt_mem_nhds (by simp))] with t ht
  simp [sq,arc,Real.sq_sqrt (sub_nonneg.mpr ht.le)]

theorem counterexample (m k : ℕ) : ¬ Automatic m k := by
  intro h
  have hA := h (bend m k) smoothBend metric immersion (arc m) arcAnalytic onSphere
  have hB : ContDiffAt ℝ ω (prim b) 0 := (hA.contDiffAt (n := ω)).fst.snd
  have hD := hB.analyticAt.deriv
  rw [show deriv (prim b) = b from funext fun t => (dprim smoothB t).deriv] at hD
  apply expNegInvGlue.not_analyticAt_zero
  have eq : expNegInvGlue = fun t => 2 * b t := by funext t; unfold b; ring
  rw [eq]
  exact (contDiffAt_const.mul (hD.contDiffAt (n := ω))).analyticAt
end Wave3.Analyticity
