module

public import MassGap.Crossing.Wilson

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology MeasureTheory YMMassGap.Bending YMMassGap.Response
namespace YMMassGap.Crossing

variable {S : Spectrum} {V : ℝ → ℝ} {a t δ : ℝ}

theorem flow (ht : S.cut < t) :
    HasDerivAt S.M (S.M t ^ 2 - second S t / S.D t) t := by
  have hd := S.pos ht
  have he := (second_deriv S ht).2.div (S.deriv ht) hd.ne'
  have eq : S.M t ^ 2 - second S t / S.D t =
      (-second S t*S.D t-S.N t*(-S.N t))/(S.D t)^2 := by
    unfold Spectrum.M
    field_simp
    ring
  rw [eq]
  exact he

theorem drift (B : Balance S a V) (ht : S.cut < t)
    (deficit : -δ*S.N t ≤ V t) :
    (a-δ-S.M t)*S.M t ≤ -deriv S.M t := by
  rw [(flow ht).deriv]
  have h₁ : (a-δ)*S.M t ≤ second S t / S.D t := by
    rw [le_div_iff₀ (S.pos ht),mul_assoc,S.mul_mean ht]
    linarith only [B.split t ht,deficit]
  linarith only [h₁]

theorem cancellation_price (B : Balance S a V) (ht : S.cut < t)
    (cancel : V t = 0) :
    (a-S.M t)*S.M t ≤ -deriv S.M t := by
  simpa using drift B ht (δ:=0) (by simp [cancel])

theorem stationary (B : Balance S a V) (ht : S.cut < t)
    (cancel : V t = 0) (fixed : deriv S.M t = 0) : a ≤ S.M t := by
  have hh := cancellation_price B ht cancel
  have hm : 0 < S.M t := div_pos (S.moment_pos B.live ht) (S.pos ht)
  by_contra! h
  linarith only [fixed,hh,mul_pos (sub_pos.mpr h) hm]

theorem sector {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [Nontrivial W]
    {m : ℝ} (B : Balance S a V) (hs : ∃ᶠ t in atTop, -δ*S.N t ≤ V t)
    (packets : Descent.Completion.HasPackets W m S.edge) :
    (a-δ)/2 ≤ m := by
  linarith only [persistent B hs,Descent.Completion.threshold packets]

theorem soft_limit {J : ℝ → ℝ} (A B : ℝ)
    (h : ∀ᶠ y in atTop, 0 ≤ J y ∧ J y ≤ (A+B*y^2)*exp (-y)) :
    Tendsto J atTop (𝓝 0) := by
  have he := (tendsto_exp_neg_atTop_nhds_zero.const_mul A).add
    ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul B)
  rw [mul_zero,mul_zero,add_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (h.mono fun _ hy => hy.1) ?_
  filter_upwards [h] with y hy
  exact hy.2.trans_eq (by ring)

end YMMassGap.Crossing
