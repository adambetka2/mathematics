module

public import MassGap.Bending.Orders

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Filter Topology
namespace YMMassGap.Bending
namespace Ward

theorem converse {m M : ℝ} (h : M ≤ 2*m) : Packets m M := by
  intro τ ρ η ht hr hρ he
  let γ := (M-3*τ)/2
  have hg : 0 < γ := hr.trans hρ
  have hm : 0 < m := by linarith
  have hγ : γ ≤ m := by unfold γ;linarith
  let f := fun z : ℂ => Complex.exp ((↑(-(1/(2*m)):ℝ):ℂ)*z^2)
  have hn (z : ℂ) : ‖f z‖ = Real.exp ((z.im^2-z.re^2)/(2*m)) := by
    unfold f
    rw [norm_exp]
    congr 1
    rw [Complex.re_ofReal_mul]
    simp only [pow_two,Complex.mul_re]
    ring
  refine ⟨1,f,by norm_num,by simp [f],fun _ _ => by unfold f;fun_prop,?_,?_⟩
  · intro z hz
    rw [hn,Real.exp_le_exp,one_mul]
    change _ ≤ η+2*τ+(γ-√(γ^2-z.im^2))
    have hh := z.abs_im_le_norm.trans (hz.trans hρ.le)
    have h₀ : 0 ≤ γ^2-z.im^2 :=
      sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (abs_nonneg _) hh 2)
    have h₁ := Real.sq_sqrt h₀
    have hu : √(γ^2-z.im^2) ≤ γ := Real.sqrt_le_iff.mpr ⟨hg.le,by nlinarith⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [h₁,sq_nonneg (γ-√(γ^2-z.im^2)),sq_nonneg z.re,
      mul_nonneg (sub_nonneg.mpr hγ) (sub_nonneg.mpr hu),mul_pos he hm,mul_pos ht hm]
  · intro z _ h₀
    rw [hn,Real.exp_le_exp,one_mul,h₀,div_le_iff₀ (by positivity)]
    nlinarith only [Real.sq_sqrt (show 0 ≤ m^2+z.re^2 by positivity),
      sq_nonneg (√(m^2+z.re^2)-m),mul_pos he hm,mul_pos ht hm]

theorem exact_range {m M : ℝ} (hm : 0 ≤ m) : Packets m M ↔ M ≤ 2*m :=
  ⟨threshold hm,converse⟩

end Ward

namespace Orders
open Fourier
variable {X : Type*} [MeasurableSpace X] {m M : ℝ}

end Orders
end YMMassGap.Bending
