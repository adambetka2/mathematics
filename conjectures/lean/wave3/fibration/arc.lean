module
public import wave3.fibration.jets
@[expose] public section
noncomputable section
namespace Wave3.Lift
open Function Filter Set
variable {A : Type} [TopologicalSpace A] {u : Fam A}

def arc (u : Fam A) : Fam A := fun a x => ∫ s in (0:ℝ)..x, u a s
def len (u : Fam A) (a : A) := arc u a 1
def normed (u : Fam A) : Fam A := fun a x => arc u a x / len u a
def back (u : Fam A) : Fam A := fun a => invFun (normed u a)

namespace Speed
variable (h : Speed u)
include h
lemma slice (a : A) : Continuous (u a) := (h.sm.diff a).continuous
lemma darc (a : A) (x : ℝ) : HasDerivAt (arc u a) (u a x) x :=
  intervalIntegral.integral_hasDerivAt_right ((h.slice a).intervalIntegrable _ _)
    ((h.slice a).stronglyMeasurableAtFilter _ _) (h.slice a).continuousAt

lemma inc (a : A) : StrictMono (arc u a) := by
  intro x y e
  apply sub_pos.mp
  unfold arc
  rw [intervalIntegral.integral_interval_sub_left ((h.slice a).intervalIntegrable _ _)
    ((h.slice a).intervalIntegrable _ _)]
  exact intervalIntegral.integral_pos e (h.slice a).continuousOn
    (fun s _ => (h.pos a s).le) ⟨x,left_mem_Icc.mpr e.le,h.pos _ _⟩

lemma lp (a : A) : 0 < len u a := by
  simpa [len,arc] using h.inc a (show (0:ℝ)<1 by norm_num)

lemma arcCont : Continuous (uncurry (arc u)) :=
  intervalIntegral.continuous_parametric_primitive_of_continuous h.sm.cont
lemma lc : Continuous (len u) := h.arcCont.comp (continuous_id.prodMk continuous_const)
lemma nc : Continuous (uncurry (normed u)) :=
  h.arcCont.div (h.lc.comp continuous_fst) (fun z => (h.lp z.1).ne')
lemma nd (a : A) (x : ℝ) : HasDerivAt (normed u a) (u a x / len u a) x :=
  (h.darc a x).div_const _
lemma ni (a : A) : StrictMono (normed u a) :=
  fun _ _ e => div_lt_div_of_pos_right (h.inc a e) (h.lp a)

lemma shift (a : A) (x : ℝ) : normed u a (x+1) = normed u a x + 1 := by
  have H (t : ℝ) : HasDerivAt (fun s => arc u a (s+1) - arc u a s) 0 t := by
    have e := ((h.darc a (t+1)).comp t ((hasDerivAt_id' t).add_const 1)).sub (h.darc a t)
    rw [h.per a t,mul_one,sub_self] at e
    exact e
  have e := is_const_of_deriv_eq_zero (fun s => (H s).differentiableAt)
    (fun s => (H s).deriv) x 0
  simp only [zero_add,show arc u a 0 = 0 by simp [arc],sub_zero] at e
  unfold normed
  rw [sub_eq_iff_eq_add.mp e,add_div,add_comm]
  exact congrArg (_ + ·) (div_self (h.lp a).ne')

lemma integer (a : A) (n : ℤ) : normed u a n = n := by
  have e : Periodic (fun x => normed u a x - x) 1 := fun x => by dsimp; rw [h.shift]; ring
  simpa [normed,arc,sub_eq_zero,zsmul_eq_mul] using e.zsmul n 0

lemma surj (a : A) : Surjective (normed u a) := by
  intro y
  obtain ⟨i,hi⟩ := exists_int_lt y
  obtain ⟨j,hj⟩ := exists_int_gt y
  obtain ⟨x,_,e⟩ := intermediate_value_Icc (hi.trans hj).le
    (show Continuous (normed u a) from h.nc.comp (continuous_const.prodMk continuous_id)).continuousOn
    (show y ∈ Icc (normed u a i) (normed u a j) by rw [h.integer,h.integer]; exact ⟨hi.le,hj.le⟩)
  exact ⟨x,e⟩

lemma nb (a : A) (x : ℝ) : normed u a (back u a x) = x := invFun_eq (h.surj a x)

lemma bc : Continuous (uncurry (back u)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hc (b : ℝ) : Continuous (fun p : A × ℝ => normed u p.1 b) :=
    h.nc.comp (continuous_fst.prodMk continuous_const)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have e := h.ni z.1 (show b < back u z.1 z.2 from hb)
    rw [h.nb] at e
    filter_upwards [(hc b).continuousAt.eventually_lt continuousAt_snd (x₀ := z) e] with w hw
    exact (h.ni w.1).lt_iff_lt.mp (by simp only [uncurry,h.nb]; exact hw)
  · intro b hb
    have e := h.ni z.1 (show back u z.1 z.2 < b from hb)
    rw [h.nb] at e
    filter_upwards [continuousAt_snd.eventually_lt (hc b).continuousAt (x₀ := z) e] with w hw
    exact (h.ni w.1).lt_iff_lt.mp (by simp only [uncurry,h.nb]; exact hw)
end Speed
end Wave3.Lift
