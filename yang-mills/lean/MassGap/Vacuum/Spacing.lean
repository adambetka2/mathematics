module

public import MassGap.Vacuum.Prediction
public import MassGap.Shared.Target

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Real Filter Topology MeasureTheory
open YMMassGap.ContinuumTarget YMMassGap.Bending YMMassGap.Response

namespace YMMassGap.Vacuum

private theorem cubic {z : ℝ} (hz : 0 ≤ z) :
    z^3 ≤ 3*(1+z)^2*(z - 3/2 + 2*exp (-z) - exp (-z)^2/2) := by
  let f : ℝ → ℝ := fun u =>
    3*(1+z)^2*(u - 3/2 + 2*exp (-u) - exp (-u)^2/2) - u^3
  have der (u : ℝ) : HasDerivAt f
      (3*((1+z)*(1-exp (-u)))^2 - 3*u^2) u := by
    have d := hasDerivAt_id' u
    have e := d.neg.exp
    have h := (((((d.sub_const (3/2)).add (e.const_mul 2)).sub
      ((e.pow 2).div_const 2))).const_mul (3*(1+z)^2)).sub (d.pow 3)
    convert h using 1
    simp only [Pi.neg_apply]
    ring
  have mono : MonotoneOn f (Icc 0 z) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z)
      (fun u _ => (der u).continuousAt.continuousWithinAt)
      (fun u _ => (der u).hasDerivWithinAt) ?_
    intro u hu
    obtain ⟨hl,hr⟩ := interior_subset hu
    have he := mul_le_mul_of_nonneg_right (add_one_le_exp u) (exp_pos (-u)).le
    rw [← exp_add,add_neg_cancel,exp_zero] at he
    have h : u ≤ (1+z)*(1-exp (-u)) := by
      linarith only [he,mul_nonneg (sub_nonneg.mpr hr)
        (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hl)))]
    linarith only [pow_le_pow_left₀ hl h 2]
  have h := mono (left_mem_Icc.mpr hz) (right_mem_Icc.mpr hz) hz
  simp [f] at h
  linarith only [h]

private theorem affine {z a : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ a) :
    3/2 - 2*exp (-z) + exp (-z)^2/2 ≤
      (1-a^2+2/3*a^3)*z + 2/3*a^3 := by
  apply le_of_mul_le_mul_left _ (show 0 < 3*(1+z)^2 by positivity)
  linarith only [cubic hz, mul_nonneg (sq_nonneg (z-a*(1+z)))
    (show 0 ≤ z+2*a*(1+z) by positivity)]

theorem Prediction.penalty {S : Spectrum} {t h c : ℝ} (p : Prediction S t)
    (ht : S.cut < t) (hh : 0 < h) (hc : 0 ≤ c) :
    h^2 * (c^2*S.M t - 2/3*c^3*(1+h*S.M t)) ≤ S.M t - p.rate h := by
  let a := h*c
  let A := (1-a^2+2/3*a^3)*h
  let B := 2/3*a^3
  have h₀ := S.finite t ht
  have h₁ := S.finite (t+h) (by linarith)
  have h₂ := S.finite (t+2*h) (by linarith)
  have he : 3/2*S.D t - 2*S.D (t+h) + (1/2)*S.D (t+2*h) ≤ A*S.N t + B*S.D t := by
    unfold Spectrum.D Spectrum.N
    have hi : Integrable (fun E => 3/2*exp (-t*E) - 2*exp (-(t+h)*E)) S.μ :=
      (h₀.const_mul (3/2:ℝ)).sub (h₁.const_mul (2:ℝ))
    have hj := (S.moment ht).const_mul A
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_const_mul,
        ← integral_const_mul, ← integral_sub (h₀.const_mul _) (h₁.const_mul _),
        ← integral_add hi (h₂.const_mul (1/2:ℝ)), ← integral_add hj (h₀.const_mul B)]
    refine integral_mono_ae (hi.add (h₂.const_mul (1/2:ℝ))) (hj.add (h₀.const_mul B)) ?_
    filter_upwards [S.lower] with E hE
    have hu := mul_le_mul_of_nonneg_right
      (affine (mul_nonneg hh.le (S.nonneg.trans hE)) (mul_nonneg hh.le hc)) (exp_pos (-t*E)).le
    have e₁ : exp (-(t+h)*E) = exp (-(h*E))*exp (-t*E) := by
      rw [← exp_add]; congr 1; ring
    have e₂ : exp (-(t+2*h)*E) = exp (-(h*E))^2*exp (-t*E) := by
      rw [sq,← exp_add,← exp_add]; congr 1; ring
    rw [e₁,e₂]
    dsimp only [A,B,a]
    linarith only [hu]
  have hd := S.pos ht
  have hu := upper (p.block h hh) (p.optimal hh)
  rw [p.unit,one_pow,mul_one,← p.single h hh,← p.twice h hh] at hu
  have hu' : h * p.rate h ≤ A * S.M t + B := by
    rw [Prediction.rate,mul_div_cancel₀ _ hh.ne']
    refine hu.trans ?_
    unfold Feedback.tilted Spectrum.M
    field_simp
    linarith only [he]
  dsimp only [A,B,a] at hu'
  apply le_of_mul_le_mul_left _ hh
  linarith only [hu']

namespace Family


end Family
end YMMassGap.Vacuum

namespace YMMassGap.Final

end YMMassGap.Final

namespace YMMassGap.Final

end YMMassGap.Final
