module

public import gromov.quantum.gtg.fields.gauge

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ContDiff
open Finset
open Gromov.Physics Gromov.Physics.YangMills
namespace Gromov.Quantum.GTG.Fields.Gauge

/-- A spatially constant SU(2) potential in 3+1 dimensions locking color to space. -/
def locked (a : ℝ → ℝ) : YMField 4 3 := fun x => Fin.cons 0 fun i : Fin 3 => a (x 0) • eVec i

theorem ramp {b : ℝ → ℝ} (hb : Differentiable ℝ b) (c : Vec 3) (k : Fin 4) (x : Vec 4) :
    pderiv k (fun y => b (y 0) • c) x = ((eVec k : Vec 4) 0 * deriv b (x 0)) • c := by
  have h : HasFDerivAt (fun y : Vec 4 => b (y 0) • c)
      ((deriv b (x 0) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0)).smulRight c) x :=
    ((hb (x 0)).hasDerivAt.comp_hasFDerivAt x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt).smul_const c
  rw [pderiv, h.fderiv]
  simp [mul_comm]

theorem locked_smooth {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (locked a) := by
  refine contDiff_pi.mpr fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact contDiff_const
  · exact (ha.comp (contDiff_pi.mp contDiff_id (0 : Fin 4))).smul contDiff_const

theorem locked_electric {a : ℝ → ℝ} (ha : Differentiable ℝ a) (x : Vec 4) (i : Fin 3) :
    ymCurvature su2 (locked a) x 0 i.succ = deriv a (x 0) • eVec i := by
  have h1 : pderiv 0 (fun y => locked a y i.succ) x = deriv a (x 0) • eVec i := by
    change pderiv 0 (fun y : Vec 4 => a (y 0) • (eVec i : Vec 3)) x = _
    rw [ramp ha]
    simp [eVec]
  have h2 : pderiv i.succ (fun y => locked a y 0) x = 0 := pderiv_const _ _ _
  unfold ymCurvature
  rw [h1, h2]
  change _ - 0 + su2.bracket 0 _ = _
  rw [su2.bracket_zero_left, sub_zero, add_zero]

theorem locked_magnetic {a : ℝ → ℝ} (ha : Differentiable ℝ a) (x : Vec 4) (i j : Fin 3) :
    ymCurvature su2 (locked a) x i.succ j.succ = a (x 0)^2 • su2.bracket (eVec i) (eVec j) := by
  have h (i j : Fin 3) : pderiv i.succ (fun y => locked a y j.succ) x = 0 := by
    change pderiv i.succ (fun y : Vec 4 => a (y 0) • (eVec j : Vec 3)) x = _
    rw [ramp ha]
    simp [eVec]
  unfold ymCurvature
  rw [h, h]
  change _ - _ + su2.bracket (a (x 0) • eVec i) (a (x 0) • eVec j) = _
  rw [su2.bracket_smul_left, su2.bracket_smul_right, smul_smul, sub_zero, zero_add, sq]

/-- The color directions do not commute, so this is not an embedded electromagnetic wave. -/
theorem locked_noncommuting {a : ℝ → ℝ} (ha : Differentiable ℝ a) {x : Vec 4} (hx : a (x 0) ≠ 0) :
    ymCurvature su2 (locked a) x 1 2 ≠ 0 := by
  intro h
  have e := locked_magnetic ha x 0 1
  change ymCurvature su2 (locked a) x 1 2 = _ at e
  rw [h] at e
  have := congrFun e 2
  simp only [su2, su2Bracket, eVec, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this
  norm_num at this
  exact pow_ne_zero 2 hx this.symm

/-- The Yang–Mills equations reduce to one anharmonic oscillator. -/
theorem locked_evolves {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ode : ∀ t, deriv (deriv a) t = -2*a t^3) (x : Vec 4) : Evolves su2 (locked a) x := by
  have ne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have da := ha.differentiable ne
  have da' : Differentiable ℝ (deriv a) :=
    (contDiff_infty_iff_deriv.mp ha).2.differentiable ne
  have da2 : Differentiable ℝ fun t => a t^2 := da.pow 2
  intro i
  have left : ymCurvatureDeriv su2 (locked a) x 0 0 i.succ = (-2*a (x 0)^3) • eVec i := by
    unfold ymCurvatureDeriv
    simp_rw [locked_electric da]
    rw [ramp da']
    change _ + su2.bracket 0 _ = _
    rw [su2.bracket_zero_left, add_zero, ode]
    simp [eVec]
  have right (j : Fin 3) : ymCurvatureDeriv su2 (locked a) x j.succ j.succ i.succ =
      a (x 0)^3 • su2.bracket (eVec j) (su2.bracket (eVec j) (eVec i)) := by
    unfold ymCurvatureDeriv
    simp_rw [locked_magnetic da]
    rw [ramp da2]
    change _ + su2.bracket (a (x 0) • eVec j) _ = _
    rw [su2.bracket_smul_left, su2.bracket_smul_right, smul_smul]
    have : (eVec j.succ : Vec 4) 0 = 0 := by simp [eVec]
    rw [this, zero_mul, zero_smul, zero_add]
    congr 1
    ring
  rw [left]
  simp_rw [right]
  rw [← smul_sum]
  funext k
  fin_cases i <;> fin_cases k <;>
    simp [su2, su2Bracket, eVec, Fin.sum_univ_three] <;> ring

theorem locked_constrained {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (x : Vec 4) :
    Constrained su2 (locked a) x := by
  have ne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have da := ha.differentiable ne
  have da' : Differentiable ℝ (deriv a) :=
    (contDiff_infty_iff_deriv.mp ha).2.differentiable ne
  refine sum_eq_zero fun j _ => ?_
  rw [derivative_anti, neg_eq_zero]
  unfold ymCurvatureDeriv
  simp_rw [locked_electric da]
  rw [ramp da']
  change _ + su2.bracket (a (x 0) • eVec j) _ = _
  have : (eVec j.succ : Vec 4) 0 = 0 := by simp [eVec]
  rw [su2.bracket_smul_left, su2.bracket_smul_right, su2.bracket_self, this]
  simp

theorem locked_density {a : ℝ → ℝ} (ha : Differentiable ℝ a) (x : Vec 4) :
    density su2 (locked a) x = 3/2*(deriv a (x 0)^2+a (x 0)^4) := by
  unfold density
  simp_rw [locked_electric ha, locked_magnetic ha, euclInner_smul_left, euclInner_smul_right]
  simp [su2, su2Bracket, eVec, euclInner, Fin.sum_univ_three]
  ring

/-- Classical scaling. A larger amplitude oscillates proportionally faster, and a
small one arbitrarily slowly. The classical equations contain no mass. -/
theorem rescale {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ode : ∀ t, deriv (deriv a) t = -2*a t^3)
    (l : ℝ) : ∀ t, deriv (deriv fun s => l*a (l*s)) t = -2*(l*a (l*t))^3 := by
  have ne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have da := ha.differentiable ne
  have da' : Differentiable ℝ (deriv a) :=
    (contDiff_infty_iff_deriv.mp ha).2.differentiable ne
  have inner (s : ℝ) : HasDerivAt (fun s => l*s) l s := by
    simpa using (hasDerivAt_id' s).const_mul l
  have d1 : deriv (fun s => l*a (l*s)) = fun s => l*(deriv a (l*s)*l) := by
    funext s
    exact (((da (l*s)).hasDerivAt.comp s (inner s)).const_mul l).deriv
  intro t
  rw [d1]
  have h := ((((da' (l*t)).hasDerivAt.comp t (inner t)).mul_const l).const_mul l).deriv
  refine h.trans ?_
  rw [ode]
  ring

theorem rescale_period {a : ℝ → ℝ} {T : ℝ} (h : Function.Periodic a T) {l : ℝ} (hl : l ≠ 0) :
    Function.Periodic (fun s => l*a (l*s)) (T/l) := by
  intro s
  change l*a (l*(s+T/l)) = _
  rw [mul_add, mul_div_cancel₀ _ hl, h]

end Gromov.Quantum.GTG.Fields.Gauge
