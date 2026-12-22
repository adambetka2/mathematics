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

def Germ (X : Type*) [MeasurableSpace X] (m M : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < M/2 → ∃ᶠ σ in 𝓝[>] (0:ℝ),
    ∃ (L : Fields X σ ((M-3*σ)/2)) (C : ℝ) (N : ℕ),
      L.ChargeLaw ∧
      ∀ s : ℝ, 1 ≤ s → ∀ z : ℂ, ‖z‖ ≤ ρ → z.im = 0 →
        ‖L.slice.transform s z‖ ≤ C*(1+s)^N * Real.exp (s*(3*σ+(m-√(m^2+z.re^2))))

theorem germ (h : Germ X m M) : Ward.Packets m M := by
  intro τ ρ η ht hr hρ he
  obtain ⟨σ,⟨F,C,N,hc,hs⟩,hσ,hστ⟩ := ((h ρ hr (by linarith)).and_eventually
    (eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht) :
      ∀ᶠ x in 𝓝[>] (0:ℝ), x < τ))).exists
  have hp : 0 < σ := hσ
  let γ := (M-3*τ)/2
  let Γ := (M-3*σ)/2
  have hg : 0 < γ := hr.trans hρ
  have hγ : γ < Γ := by unfold γ Γ;linarith
  let L := F.slice
  obtain ⟨s,h₁,h₂,h₃⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((L.poly γ he).and (Slice.absorb_poly he C N))).exists
  have hsp : 0 < s := by linarith
  have hn : 1 ≤ ‖L.transform s 0‖ := by
    rw [show L = F.slice from rfl,F.link,
      (Charge.constant (F.jump hc) (by linarith)).1 _ (by simp;linarith),norm_one]
  refine ⟨s,L.transform s,hsp,hn,fun z hz => L.analytic hg hγ h₁
    (z.abs_im_le_norm.trans_lt (hz.trans_lt hρ)),?_,?_⟩
  · intro z hz
    refine (L.integrated hg hγ h₁ (z.abs_im_le_norm.trans (hz.trans hρ.le))).trans ?_
    refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    unfold Slice.power rate γ
    linarith only [mul_lt_mul_of_pos_left hστ hsp]
  · intro z hz hi
    refine (hs s h₁ z hz hi).trans ((mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_lt_mul_of_pos_left hστ hsp]

end Orders
end YMMassGap.Bending
