module

public import MassGap.Bending.Corners

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
namespace YMMassGap.Bending

namespace Spectrum
variable (S : Spectrum) {t : ℝ}

def average (t : ℝ) (g : ℝ → ℝ) : ℝ :=
  (∫ E, exp (-t*E)*g E ∂S.μ)/S.D t

theorem bracket (ht : S.cut < t) (g : ℝ → ℝ) (hg : Continuous g)
    (hm : MonotoneOn g (Ici 0)) (hr : ∀ E : ℝ, 0 ≤ E → 0 ≤ g E ∧ g E ≤ 1)
    {B : ℝ} (hb : S.edge < B) :
    g S.edge ≤ S.average t g ∧ S.average t g ≤ g B+(S.M t-S.edge)/(B-S.edge) := by
  have hp := sub_pos.mpr hb
  have hD := S.pos ht
  have hi := S.finite t ht
  have hj : Integrable (fun E => exp (-t*E)*g E) S.μ := by
    refine hi.mono' (show Continuous (fun E => exp (-t*E)*g E) by fun_prop).aestronglyMeasurable ?_
    filter_upwards [S.lower] with E hE
    have hh := hr E (S.nonneg.trans hE)
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le hh.1)]
    exact mul_le_of_le_one_right (exp_pos _).le hh.2
  rw [average,le_div_iff₀ hD,div_le_iff₀ hD]
  constructor
  · rw [mul_comm,D,← integral_mul_const]
    refine integral_mono_ae (hi.mul_const _) hj ?_
    filter_upwards [S.lower] with E hE
    exact mul_le_mul_of_nonneg_left (hm S.nonneg (S.nonneg.trans hE) hE) (exp_pos _).le
  · have he := (S.moment ht).sub (hi.const_mul S.edge)
    have h₀ : (g B+(S.M t-S.edge)/(B-S.edge))*S.D t =
        g B*S.D t + (S.N t-S.edge*S.D t)/(B-S.edge) := by
      rw [← S.mul_mean ht];ring
    rw [h₀,D,N,← integral_const_mul,← integral_const_mul,
      ← integral_sub' (S.moment ht) (hi.const_mul _),← integral_div,
      ← integral_add' (hi.const_mul _) (he.div_const _)]
    refine integral_mono_ae hj ((hi.const_mul _).add (he.div_const _)) ?_
    filter_upwards [S.lower] with E hE
    have hx := S.nonneg.trans hE
    have hu : g E ≤ g B + (E-S.edge)/(B-S.edge) := by
      rcases le_total E B with h|h
      · exact le_add_of_le_of_nonneg (hm hx (S.nonneg.trans hb.le) h)
          (div_nonneg (sub_nonneg.mpr hE) hp.le)
      have hh := (one_le_div hp).mpr (show B-S.edge ≤ E-S.edge by linarith)
      linarith only [hh,(hr E hx).2,(hr B (S.nonneg.trans hb.le)).1]
    simp only [Pi.add_apply,Pi.sub_apply]
    exact (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans_eq (by ring)

end Spectrum
namespace Momentum

def ω (c t E : ℝ) := √(E^2+c^2/t)
def tail (c t E : ℝ) := E/ω c t E * exp (-(c^2)/(ω c t E+E))
def limit (c E : ℝ) := if E = 0 then 0 else exp (-(c^2)/(2*E))
def fraction (S : Spectrum) (c t : ℝ) := S.average t (tail c t)

variable {c t E B : ℝ}

theorem freq (hc : 0 < c) (ht : 0 < t) (E : ℝ) : |E| < ω c t E := by
  apply (Real.lt_sqrt (abs_nonneg _)).mpr
  rw [sq_abs]
  exact lt_add_of_pos_right _ (by positivity)

theorem cont (hc : 0 < c) (ht : 0 < t) : Continuous (tail c t) := by
  have hp (x : ℝ) := (abs_nonneg x).trans_lt (freq hc ht x)
  have he (x : ℝ) : 0 < ω c t x+x := by linarith only [(neg_le_abs x).trans_lt (freq hc ht x)]
  have hw : Continuous (ω c t) := by unfold ω;fun_prop
  unfold tail
  exact (continuous_id.div hw (fun x => (hp x).ne')).mul
    (continuous_const.div (hw.add continuous_id) (fun x => (he x).ne')).rexp

theorem range (hc : 0 < c) (ht : 0 < t) (hE : 0 ≤ E) :
    0 ≤ tail c t E ∧ tail c t E ≤ 1 := by
  have hp := (abs_nonneg E).trans_lt (freq hc ht E)
  unfold tail
  refine ⟨by positivity, (mul_le_of_le_one_left (exp_pos _).le
    ((div_le_one hp).mpr ((le_abs_self E).trans (freq hc ht E).le))).trans (exp_le_one_iff.mpr ?_)⟩
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

theorem mono (hc : 0 < c) (ht : 0 < t) : MonotoneOn (tail c t) (Ici 0) := by
  intro x hx y hy he
  have ha : 0 ≤ x := hx
  have hb : 0 ≤ y := hy
  have hp := (abs_nonneg x).trans_lt (freq hc ht x)
  have hq := (abs_nonneg y).trans_lt (freq hc ht y)
  have hu : ω c t x ≤ ω c t y := Real.sqrt_le_sqrt (by gcongr)
  unfold tail
  refine mul_le_mul ?_ (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
  · rw [div_le_div_iff₀ hp hq]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    unfold ω
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha he 2)
      (show 0 ≤ c^2/t by positivity)]
  · rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (add_le_add hu he)

theorem fixed (c : ℝ) (hE : 0 ≤ E) :
    Tendsto (fun t => tail c t E) atTop (𝓝 (limit c E)) := by
  rcases hE.eq_or_lt with he|he
  · rw [← he];simp [tail,limit]
  have hw : Tendsto (fun t => ω c t E) atTop (𝓝 E) := by
    have hu : Tendsto (fun t : ℝ => c^2/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hu' := (hu.const_add (E^2)).sqrt
    rw [add_zero,sqrt_sq he.le] at hu'
    exact hu'
  have ht := (tendsto_const_nhds (x:=E) |>.div hw he.ne').mul
    ((tendsto_const_nhds (x:=-(c^2)) |>.div (hw.add_const E) (by linarith)).rexp)
  simpa only [limit,ite_eq_right he.ne',tail,div_self he.ne',one_mul,two_mul] using! ht

theorem upper_cut (hc : 0 < c) (hE : 0 ≤ E) {a : ℝ} (ha : limit c E < a) :
    ∃ B, E < B ∧ limit c B < a := by
  rcases hE.eq_or_lt with h|h
  · subst E
    simp [limit] at ha
    let B := a*c^2/4
    have hp : 0 < B := by unfold B;positivity
    refine ⟨B,hp,?_⟩
    rw [limit,ite_eq_right hp.ne',neg_div,exp_neg]
    have he : c^2/(2*B) = 2/a := by unfold B;field_simp;ring
    rw [he,inv_lt_comm₀ (exp_pos _) ha]
    rw [← one_div]
    exact lt_of_lt_of_le (by have hu : (1:ℝ)/a < 2/a := div_lt_div_of_pos_right (by norm_num) ha;linarith) (add_one_le_exp (2/a))
  · have hh : ContinuousAt (fun x => exp (-(c^2)/(2*x))) E := by fun_prop (disch:=positivity)
    have h₀ : exp (-(c^2)/(2*E)) < a := by simpa [limit,h.ne'] using ha
    obtain ⟨B,hB,hb⟩ := (eventually_mem_nhdsWithin.and
      (hh.continuousWithinAt (s:=Ioi E) |>.eventually (gt_mem_nhds h₀))).exists
    have hbp := h.trans (show E < B from hB)
    exact ⟨B,hB,by simpa only [limit,ite_eq_right hbp.ne'] using hb⟩

theorem tends (S : Spectrum) (hc : 0 < c) :
    Tendsto (fraction S c) atTop (𝓝 (limit c S.edge)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [(fixed c S.nonneg).eventually (lt_mem_nhds ha),
      eventually_gt_atTop S.cut] with t hl ht
    have hp := S.cut_nonneg.trans_lt ht
    exact hl.trans_le (S.bracket ht _ (cont hc hp) (mono hc hp)
      (fun _ => range hc hp) (B:=S.edge+1) (by linarith)).1
  · intro a ha
    obtain ⟨B,hB,hb⟩ := upper_cut hc S.nonneg ha
    have hl := (fixed c (S.nonneg.trans hB.le)).add
      ((S.mean_limit.sub_const S.edge).div_const (B-S.edge))
    rw [sub_self,zero_div,add_zero] at hl
    filter_upwards [hl.eventually (gt_mem_nhds hb),eventually_gt_atTop S.cut] with t hu ht
    have hp := S.cut_nonneg.trans_lt ht
    exact (S.bracket ht _ (cont hc hp) (mono hc hp) (fun _ => range hc hp) hB).2.trans_lt hu

theorem certificate {S : Spectrum} {m p : ℝ} (hm : 0 ≤ m) (hw : Ward.Packets m S.edge)
    (hc : 0 < c) (hp : 0 < p) (hu : p < 1) (h : ∃ᶠ t in atTop, p ≤ fraction S c t) :
    c^2/(4*log (1/p)) ≤ m := by
  have hl := ge_of_tendsto_of_frequently (tends S hc) h
  have he : 0 < S.edge := S.nonneg.lt_of_ne (by
    intro he
    rw [← he] at hl
    simp [limit] at hl
    exact hp.not_ge hl)
  rw [limit,ite_eq_right he.ne'] at hl
  have hh := log_le_log hp hl
  rw [log_exp,le_div_iff₀ (by positivity)] at hh
  have ht := log_neg hp hu
  rw [one_div,log_inv,div_le_iff₀ (by linarith)]
  linarith only [hh,mul_le_mul_of_nonpos_left (Ward.threshold hm hw) ht.le]

end Momentum
end YMMassGap.Bending
