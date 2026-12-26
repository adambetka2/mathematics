module

public import MinimumWidth.Powers.AnalyticPrimitive
public import MinimumWidth.Powers.Statement

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

open scoped ContDiff
open Wave3.Width.GlobalFive

namespace StripData

variable {p : ℕ} (D : StripData p)

def slope (t : ℝ) : ℝ := D.ε * (1+t^2)^(-(3/2:ℝ))

def compress (x : ℝ × ℝ) : ℝ × ℝ := (D.ε * sOfY x.1, x.2 / (D.scale * D.slope x.1 ^ p))

def plane (x : ℝ × ℝ) (i : Fin (p+2)) : ℝ := D.primitive i (D.compress x)

lemma slope_pos (t : ℝ) : 0 < D.slope t :=
  mul_pos D.pos (Real.rpow_pos_of_pos (one_add_sq_pos t) _)

lemma in_strip (x : ℝ × ℝ) : |(D.compress x).1| < D.ε := by
  change |D.ε * sOfY x.1| < D.ε
  rw [abs_mul, abs_of_pos D.pos]
  exact mul_lt_of_lt_one_right D.pos (abs_sOfY_lt_one _)

lemma analytic_slope : ContDiff ℝ ω D.slope :=
  contDiff_const.mul ((contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne one_add_sq_ne_zero)

lemma analytic_compress : ContDiff ℝ ω D.compress :=
  (contDiff_const.mul (analytic_s.comp contDiff_fst)).prodMk
    (contDiff_snd.div (contDiff_const.mul ((D.analytic_slope.comp contDiff_fst).pow p))
      (fun x => mul_ne_zero D.live.ne' (pow_ne_zero _ (D.slope_pos x.1).ne')))

lemma analytic_plane : ContDiff ℝ ω D.plane := by
  rw [contDiff_pi]
  intro i
  apply contDiff_omega_iff_analyticOnNhd.mpr
  intro x _
  exact (D.analytic_primitive (D.in_strip x) i).comp
    (D.analytic_compress.analyticOnNhd x (Set.mem_univ _))

lemma compress_fst (x d : ℝ × ℝ) :
    (fderiv ℝ D.compress x d).1 = D.slope x.1 * d.1 := by
  have hh := (D.analytic_compress.differentiable (by simp) x).hasFDerivAt.fst
  have ht := ((hasDerivAt_sOfY x.1).const_mul D.ε).comp_hasFDerivAt x
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have he := congrArg (fun L => L d) (hh.unique ht)
  simpa [slope] using he

lemma represents (hp : 0 < p) : Represents p D.plane := by
  intro x y u v
  let t := (x,y)
  let d := fderiv ℝ D.compress t (u,v)
  have hc := (D.analytic_compress.differentiable (by simp) t).hasFDerivAt
  have he : HasFDerivAt D.plane
      (ContinuousLinearMap.pi fun i => (fderiv ℝ (D.primitive i) (D.compress t)).comp
        (fderiv ℝ D.compress t)) t := by
    apply (hasFDerivAt_pi (φ := fun i => D.primitive i ∘ D.compress)).mpr
    intro i
    exact (D.analytic_primitive (D.in_strip t) i).differentiableAt.hasFDerivAt.comp t hc
  change ∑ i, (fderiv ℝ D.plane t (u,v) i)^p = _
  rw [he.fderiv]
  change ∑ i, (fderiv ℝ (D.primitive i) (D.compress t) (d.1,d.2))^p = _
  rw [D.primitive_identity hp (D.in_strip t), show d.1 = D.slope x * u from D.compress_fst t (u,v)]
  change D.scale * (y / (D.scale * D.slope x ^ p)) * (D.slope x * u)^p = _
  rw [mul_pow]
  field_simp [D.live.ne', (D.slope_pos x).ne']

end StripData

theorem analytic_minimal {p : ℕ} (hp : 3 ≤ p) (ho : Odd p) : Analytic p (p+2) := by
  obtain ⟨D⟩ := strip_data hp ho
  exact ⟨D.plane,D.analytic_plane.analyticOnNhd,D.represents (by omega)⟩

end Wave3.Width.Powers
end
