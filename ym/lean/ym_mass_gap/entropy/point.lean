module

public import ym_mass_gap.axis_continuum.vacuum

/-! A finite-norm point vector fixed by two opposite boosts is vacuum.
This restricts the normalizations usable for a scalar continuum field. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Gromov.Physics
open YMMassGap.ContinuumTarget
namespace YMMassGap.AxisContinuum

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {g : Gauge} {S : Sector H} (F : Fields g S) {x : H}

/-- One boost halves a null displacement. Conjugate repeatedly and use
strong continuity of translations at zero. -/
theorem contracted_fixed (Λ : Lorentz) (hx : F.V Λ x = x) (a : X)
    (ha : Λ.L a = (1/2:ℝ) • a) : S.U a x = x := by
  let d := dist (S.U a x) x
  have eq (n : ℕ) : dist (S.U (((1/2:ℝ)^n) • a) x) x = d := by
    induction n with
    | zero => simp [d]
    | succ n ih =>
      have r : ((1/2:ℝ)^(n+1)) • a = Λ.L (((1/2:ℝ)^n) • a) := by
        rw [map_smul,ha,smul_smul,pow_succ]
      have h := (F.V Λ).isometry.dist_eq (S.U (((1/2:ℝ)^n) • a) x) x
      rw [F.semidirect,hx,ih] at h
      rw [r]
      exact h
  have lim : Tendsto (fun n : ℕ => ((1/2:ℝ)^n) • a) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).smul_const a
  have ht := ((S.u_cont x).continuousAt.tendsto.comp lim).dist
    (tendsto_const_nhds (x := x))
  simp only [Function.comp_def,eq,S.u_zero,dist_self] at ht
  exact dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ht)

/-- No mass assumption. Two boosts with Lorentz factor 5/4 suffice. -/
theorem point_vacuum (plus : F.V (boost (3/4)) x = x) (minus : F.V (boost (-3/4)) x = x) :
    x = inner ℂ S.Ω x • S.Ω := by
  apply vacuum_line
  intro t
  let a := time (t/2) + space (t/2)
  let c := time (t/2) + space (-(t/2))
  have g₁ : gamma (3/4) = 5/4 := by
    have := gamma_sq (3/4)
    have h : 0 ≤ gamma (3/4) := Real.sqrt_nonneg _
    nlinarith
  have g₂ : gamma (-3/4) = 5/4 := by
    rw [neg_div,show gamma (-(3/4)) = gamma (3/4) by simp [gamma],g₁]
  have ha : S.U a x = x := by
    apply contracted_fixed F _ minus
    change tilt _ _ = _
    ext i
    fin_cases i <;> simp only [tilt,g₂] <;> norm_num [a,time,space,eVec,Pi.single_apply] <;> ring
  have hc : S.U c x = x := by
    apply contracted_fixed F _ plus
    change tilt _ _ = _
    ext i
    fin_cases i <;> norm_num [tilt,g₁,c,time,space,eVec,Pi.single_apply] <;> ring
  have eq : time t = a + c := by
    ext i
    fin_cases i <;> norm_num [a,c,time,space,eVec,Pi.single_apply]
  rw [eq,S.u_add,hc,ha]

end YMMassGap.AxisContinuum
