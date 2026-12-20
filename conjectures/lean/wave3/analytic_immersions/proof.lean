module
public import wave3.analytic_immersions.primitive
public import wave3.analytic_immersions.circle
@[expose] public section
noncomputable section
namespace Wave3.Warp
open Real Function Set
open scoped ContDiff
variable {m : ℕ}

lemma base (g : Speed) (m : ℕ) :
    ∃ B : X m → ℝ × ℝ, ContDiff ℝ ω B ∧
      (∀ x y, Translates x y → B y = B x) ∧
      ∀ x v, energy B x v = (g.f x.1 * v.1)^2 := by
  let L (t : ℝ) := ∫ u in (0:ℝ)..t, g.f u
  have hc := g.smooth.continuous
  have hd (t) : HasDerivAt L (g.f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hL := primitive hd g.smooth
  have pp : 0 < P := by unfold P; positivity
  have hh : 0 < L P := intervalIntegral.integral_pos pp hc.continuousOn
    (fun t _ => (g.pos t).le) ⟨0,left_mem_Icc.mpr pp.le,g.pos _⟩
  let r := L P / P
  have hr : 0 < r := div_pos hh pp
  let B (t : ℝ) := polar r (L t / r)
  have he (t : ℝ) : HasDerivAt (fun s => L (s+P) - L s) 0 t := by
    have H := ((hd (t+P)).comp t ((hasDerivAt_id' t).add_const P)).sub (hd t)
    rw [g.per t,mul_one,sub_self] at H
    exact H
  have hper : Periodic B P := by
    intro t
    have e := is_const_of_deriv_eq_zero (fun s => (he s).differentiableAt)
      (fun s => (he s).deriv) t 0
    simp only [zero_add,show L 0 = 0 by simp [L],sub_zero] at e
    unfold B
    rw [show L (t+P)/r = L t/r + (1:ℤ)*P by
      rw [sub_eq_iff_eq_add.mp e,add_div,add_comm]
      unfold r
      push_cast
      field_simp]
    exact polar_per _ _ _
  refine ⟨fun z => B z.1,polar_smooth contDiff_const ((hL.comp contDiff_fst).div_const r),?_,?_⟩
  · intro x y h
    obtain ⟨k,hk⟩ := h.1
    change B y.1 = B x.1
    rw [hk,← zsmul_eq_mul]
    exact hper.zsmul k _
  · intro x v
    have h := (hd x.1).comp_of_eq 0 (path x.1 v.1) (by simp)
    rw [polar_energy (fun _ => r) (fun z => L z.1/r) x v (hasDerivAt_const _ _) (h.div_const _)]
    field_simp
    ring

theorem warped (a : Speed) (f : Fin m → Speed) : Warped a f := by
  obtain ⟨N,g,hn,hg⟩ := residual a f
  obtain ⟨B,hB,hp,hE⟩ := base g m
  let F : Option (Fin m) → X m → ℝ × ℝ := fun i => Option.elim i B (fiber f N)
  refine ⟨F,?_,?_,?_⟩
  · rintro (_|i)
    · exact hB
    · exact fiber_smooth f N i
  · rintro x y h (_|i)
    · exact hp x y h
    · exact fiber_per f N i h
  · intro x v
    rw [Fintype.sum_option]
    change energy B x v + ∑ i, energy (fiber f N i) x v = _
    simp_rw [hE,fiber_energy f N hn]
    rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_mul, mul_pow,hg]
    unfold loss
    ring

theorem dimension (n : ℕ) : 2*n ≤ n*(n+1)/2+1 := by
  have : 4*n ≤ n*(n+1)+2 := by
    by_cases h : n < 2
    · interval_cases n <;> decide
    · nlinarith
  omega
end Wave3.Warp
