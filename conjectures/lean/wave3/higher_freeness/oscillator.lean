module
public import wave3.higher_freeness.primitives
@[expose] public section
noncomputable section
namespace Wave3.HigherFreeness
open scoped ContDiff

/-- Zero-constant trigonometric polynomials, with integer dilations
and scalar multiples kept explicit. -/
inductive Osc : (ℝ → ℝ) → Prop
  | trig_seed {M : ℕ} (a b : Fin M → ℝ) : Osc (trig a b)
  | scale {f : ℝ → ℝ} (hf : Osc f) (c : ℝ) : Osc (fun t => c * f t)
  | dilate {f : ℝ → ℝ} (hf : Osc f) {N : ℕ} (hN : 0 < N) : Osc (fun t => f ((N:ℝ)*t))

namespace Osc
variable {f : ℝ → ℝ}

theorem smooth (hf : Osc f) : ContDiff ℝ ∞ f := by
  induction hf with
  | trig_seed a b => exact trig_smooth a b
  | scale _ _ ih => exact contDiff_const.mul ih
  | dilate _ _ ih => exact ih.comp (contDiff_const.mul contDiff_id)

theorem periodic (hf : Osc f) : Function.Periodic f (2*Real.pi) := by
  induction hf with
  | trig_seed a b => exact trig_periodic a b
  | scale _ c ih => exact fun x => congrArg (c * ·) (ih x)
  | @dilate f _ N _ ih =>
    intro x
    simp only [mul_add]
    exact ih.nat_mul N _

theorem derivative (hf : Osc f) : Osc (deriv f) := by
  induction hf with
  | trig_seed a b => rw [trig_deriv]; exact trig_seed _ _
  | @scale f hf c ih =>
    have e : deriv (fun t => c*f t) = fun t => c * deriv f t :=
      funext fun t => (((hf.smooth.differentiable (by simp)) t).hasDerivAt.const_mul c).deriv
    rw [e]
    exact ih.scale c
  | @dilate f hf N hN ih =>
    have e : deriv (fun t => f ((N:ℝ)*t)) = fun t => (N:ℝ) * deriv f ((N:ℝ)*t) := by
      simpa using iteratedDeriv_comp_const_mul (n := 1) (hf.smooth.of_le (by simp)) (N:ℝ)
    rw [e]
    exact (ih.dilate hN).scale N

theorem iterated (hf : Osc f) (k : ℕ) : Osc (iteratedDeriv k f) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.derivative

theorem anti (hf : Osc f) : ∃ g, Osc g ∧ deriv g = f := by
  induction hf with
  | trig_seed a b =>
    obtain ⟨c,d,h⟩ := trig_primitive a b 1
    exact ⟨_,trig_seed c d,by simpa using h⟩
  | scale _ c ih =>
    obtain ⟨g,hg,e⟩ := ih
    refine ⟨_,hg.scale c,?_⟩
    rw [← e]
    exact funext fun t => (((hg.smooth.differentiable (by simp)) t).hasDerivAt.const_mul c).deriv
  | @dilate f hf N hN ih =>
    obtain ⟨g,hg,e⟩ := ih
    refine ⟨_,(hg.dilate hN).scale (N:ℝ)⁻¹,?_⟩
    have dn : deriv (fun t => g ((N:ℝ)*t)) = fun t => (N:ℝ) * deriv g ((N:ℝ)*t) := by
      simpa using iteratedDeriv_comp_const_mul (n := 1) (hg.smooth.of_le (by simp)) (N:ℝ)
    funext t
    rw [((((hg.dilate hN).smooth.differentiable (by simp)) t).hasDerivAt.const_mul
      (N:ℝ)⁻¹).deriv,dn,e,inv_mul_cancel_left₀ (by positivity : (N:ℝ) ≠ 0)]

theorem primitive (hf : Osc f) (k : ℕ) : ∃ g, Osc g ∧ iteratedDeriv k g = f := by
  induction k with
  | zero => exact ⟨_,hf,by simp⟩
  | succ k ih =>
    obtain ⟨g,hg,e⟩ := ih
    obtain ⟨h,hh,dh⟩ := hg.anti
    exact ⟨h,hh,by rw [iteratedDeriv_succ',dh,e]⟩
end Osc
end Wave3.HigherFreeness
