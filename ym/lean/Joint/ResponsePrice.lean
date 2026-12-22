import Response
import MassGap.Bending.Price

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Filter Real Topology YMMassGap.Bending
namespace YMMassGap.Joint

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {Q A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} {S : Spectrum} {m s p g : ℝ} {f z : H}

structure Inverse (Q A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (s : ℝ) (f z : H) : Prop where
  nn : ∀ x, 0 ≤ A x x
  sym : ∀ x y, A x y = A y x
  shift : ∀ x, A x x = Q x x+s*‖x‖^2
  solve : ∀ y, A z y = ⟪f,y⟫
  pos : 0 < ⟪f,z⟫

theorem upper (h : Inverse Q A s f z) (hu : ‖f‖ = 1) :
    1/⟪f,z⟫ - s ≤ Q f f := by
  have hh := _root_.YM.Price.dual A h.nn h.sym h.solve h.pos (x:=f)
  rw [h.shift,real_inner_self_eq_norm_sq,hu,one_pow,one_pow,mul_one] at hh
  rw [sub_le_iff_le_add,div_le_iff₀ h.pos,mul_comm]
  exact hh

theorem obstruction_price (h : Inverse Q A s f z) (hu : ‖f‖ = 1) (hs : 0 ≤ s)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    _root_.YM.Response.value p ⟪f,z⟫ s ≤ p*Q f f := by
  unfold _root_.YM.Response.value
  rw [← mul_one_div]
  linarith only [mul_le_mul_of_nonneg_left (upper h hu) hp,mul_nonneg (sub_nonneg.mpr hp') hs]

theorem lower (h : Inverse Q A s f z) (hu : ‖f‖ = 1)
    (hsec : Price.Sector Q f m g) (hm : 0 ≤ m) (hs : 0 ≤ s) :
    g ≤ 1/⟪f,z⟫ - s := by
  obtain ⟨v,w,hn,he,hv,hw,hq⟩ := hsec.split z
  have ht := abs_real_inner_le_norm f v
  rw [hu,one_mul] at ht
  have hh : ⟪f,z⟫^2 ≤ ‖v‖^2 := by
    rw [he,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hz := h.solve z
  rw [h.shift,hn,hq] at hz
  rw [le_sub_iff_add_le,le_div_iff₀ h.pos]
  apply le_of_mul_le_mul_right _ h.pos
  have hp := hm.trans hsec.le
  linarith only [hz,hv,hw,mul_nonneg (add_nonneg hm hs) (sq_nonneg ‖w‖),
    mul_le_mul_of_nonneg_left hh (add_nonneg hp hs)]

variable {F Z : ℝ → H} {U : ℝ → H →ₗ[ℝ] H →ₗ[ℝ] ℝ} {r : ℝ → ℝ}

theorem resolvent_edge (h : Price.Cooled S Q F m) (hm : 0 ≤ m)
    (hr : ∀ᶠ t in atTop, 0 ≤ r t ∧ Inverse Q (U t) (r t) (F t) (Z t)) :
    Tendsto (fun t => 1/⟪F t,Z t⟫ - r t) atTop (𝓝 S.edge) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds S.mean_limit ?_ ?_
  · filter_upwards [hr,eventually_gt_atTop S.cut] with t hi ht using
      lower hi.2 (h.unit t ht) (h.support t ht) hm hi.1
  · filter_upwards [hr,eventually_gt_atTop S.cut] with t hi ht
    exact (upper hi.2 (h.unit t ht)).trans_eq (h.energy t ht)

theorem discrepancy (h : Price.Cooled S Q F m) (hm : 0 ≤ m) (hp : 0 ≤ p) (hu : p < 1)
    (hr : ∀ᶠ t in atTop, 0 ≤ r t ∧ Inverse Q (U t) (r t) (F t) (Z t)) :
    Tendsto (fun t => Price.price Q (F t) p - p*(1/⟪F t,Z t⟫-r t))
      atTop (𝓝 ((1-p)*m)) := by
  have hh := (Price.limit h hp hu).sub ((resolvent_edge h hm hr).const_mul p)
  rwa [add_sub_cancel_left] at hh

theorem ward_floor (h : Price.Cooled S Q F m) (hm : 0 ≤ m) (hw : Ward.Packets m S.edge)
    (hr : ∀ᶠ t in atTop, 0 ≤ r t ∧ Inverse Q (U t) (r t) (F t) (Z t))
    {L : ℝ} (hl : ∃ᶠ t in atTop, L ≤ 1/⟪F t,Z t⟫-r t) :
    L/2 ≤ m := by
  linarith only [ge_of_tendsto_of_frequently (resolvent_edge h hm hr) hl,Ward.threshold hm hw]

end YMMassGap.Joint

#print axioms YMMassGap.Joint.upper
#print axioms YMMassGap.Joint.obstruction_price
#print axioms YMMassGap.Joint.lower
#print axioms YMMassGap.Joint.resolvent_edge
#print axioms YMMassGap.Joint.discrepancy
#print axioms YMMassGap.Joint.ward_floor
