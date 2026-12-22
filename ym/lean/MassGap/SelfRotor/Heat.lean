module

public import MassGap.SelfRotor.Defect

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace YMMassGap.SelfRotor

variable {r q : ℝ}

theorem flux_price {a b j u v : ℝ} (hq : 0 < q)
    (comm : |j| ≤ a + q*b) (energy : u ≤ -2*a^2 + 4*q*a)
    (backwards : v = 2*b^2) :
    2*q*|j| + u - q^2/2*v ≤ 6*q^2 := by
  rw [backwards]
  nlinarith only [energy,mul_le_mul_of_nonneg_left comm hq.le,
    sq_nonneg (a-2*q),sq_nonneg (a-q),sq_nonneg (q*b-q)]

structure Overlap (r q x y : ℝ) where
  J : ℝ → ℝ
  A : ℝ → ℝ
  B : ℝ → ℝ
  j : ℝ → ℝ
  u : ℝ → ℝ
  v : ℝ → ℝ
  cJ : ContinuousOn J (Icc 0 r)
  cA : ContinuousOn A (Icc 0 r)
  cB : ContinuousOn B (Icc 0 r)
  dJ : ∀ s ∈ Ioo 0 r, HasDerivAt J (j s) s
  dA : ∀ s ∈ Ioo 0 r, HasDerivAt A (u s) s
  dB : ∀ s ∈ Ioo 0 r, HasDerivAt B (v s) s
  localized : ∀ s ∈ Ioo 0 r, ∃ a b, |j s| ≤ a + q*b ∧
    u s ≤ -2*a^2 + 4*q*a ∧ v s = 2*b^2
  start : A 0 ≤ q^2
  stop : 0 ≤ A r
  growth : B r - B 0 ≤ 1
  left : |J 0-x| ≤ q
  right : |J r-y| ≤ q

variable {x y : ℝ}

theorem one_side (h : Overlap r q x y) (hr : 0 ≤ r) (hq : 0 < q)
    {σ : ℝ} (hs : |σ| ≤ 1) :
    σ*(h.J r-h.J 0) ≤ (1+3*r)*q := by
  let f (s : ℝ) := 2*q*σ*h.J s + h.A s - q^2/2*h.B s - 6*q^2*s
  have hm : AntitoneOn f (Icc 0 r) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 r)
      (f' := fun s => 2*q*σ*h.j s + h.u s - q^2/2*h.v s - 6*q^2) ?_ ?_ ?_
    · exact (((continuousOn_const.mul h.cJ).add h.cA).sub (continuousOn_const.mul h.cB)).sub
        (continuousOn_const.mul continuousOn_id)
    · rw [interior_Icc]
      intro s ht
      have hv : HasDerivAt (fun t => 6*q^2*t) (6*q^2) s := by
        simpa using (hasDerivAt_id' s).const_mul (6*q^2)
      exact (((((h.dJ s ht).const_mul _).add (h.dA s ht)).sub
        ((h.dB s ht).const_mul _)).sub hv).hasDerivWithinAt
    · rw [interior_Icc]
      intro s ht
      obtain ⟨a,b,ha,hb,hc⟩ := h.localized s ht
      have he : σ*h.j s ≤ |h.j s| := le_trans (le_abs_self (σ*h.j s)) (by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans_eq (one_mul _))
      nlinarith only [flux_price hq ha hb hc, mul_le_mul_of_nonneg_left he hq.le]
  have hu := hm (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr) hr
  unfold f at hu
  apply le_of_mul_le_mul_left _ hq
  nlinarith only [hu,h.start,h.stop,mul_le_mul_of_nonneg_left h.growth (sq_nonneg q),
    sq_nonneg q]

theorem half (h : Overlap r q x y) (hr : 0 ≤ r) (hq : 0 < q) :
    |y-x| ≤ 3*(1+r)*q := by
  have hp := one_side h hr hq (σ:=1) (by norm_num)
  have hn := one_side h hr hq (σ:=-1) (by norm_num)
  have ha := abs_le.mp h.left
  have hb := abs_le.mp h.right
  rw [abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hp,hn]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem heat_norm {S D : H →L[ℝ] H} (hr : 0 ≤ r) (hq : 0 < q)
    (bridge : ∀ a b : H, ‖a‖ = 1 → ‖b‖ = 1 → ∃ z,
      Nonempty (Overlap r q z ⟪b,S a⟫) ∧ Nonempty (Overlap r q z ⟪b,D a⟫)) :
    ‖S-D‖ ≤ 6*(1+r)*q := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro a ha
  let v := (S-D) a
  change ‖v‖ ≤ _
  rcases eq_or_ne v 0 with hz|hz
  · rw [hz,norm_zero]
    positivity
  have hv := norm_pos_iff.mpr hz
  let b := ‖v‖⁻¹ • v
  have hb : ‖b‖ = 1 := by
    unfold b
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖v‖⁻¹),
      inv_mul_cancel₀ hv.ne']
  obtain ⟨z,⟨hs⟩,⟨hd⟩⟩ := bridge a b ha hb
  have he : ⟪b,S a⟫ - ⟪b,D a⟫ = ‖v‖ := by
    rw [← inner_sub_right,show S a-D a = v from rfl]
    unfold b
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,← mul_assoc,
      inv_mul_cancel₀ hv.ne',one_mul]
  linarith only [he,(abs_le.mp (half hs hr hq)).2,(abs_le.mp (half hd hr hq)).1]

end YMMassGap.SelfRotor
