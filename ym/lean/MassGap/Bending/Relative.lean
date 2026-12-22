module

public import MassGap.Bending.ReturnResult
public import MassGap.Bending.Momentum

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
namespace YMMassGap.Bending.Relative
open Difference Return

variable {S : Spectrum} {k : ℕ} {h t B p m : ℝ}

def R (S : Spectrum) (h : ℝ) (k : ℕ) (t : ℝ) := D S h k t / S.D t

def score (S : Spectrum) (h : ℝ) (k : ℕ) (t : ℝ) := R S h k t ^ 2 / R S h k (2*t)

theorem rpos (hx : S.Excited) (hh : 0 < h) (ht : S.cut < t) (k : ℕ) :
    0 < R S h k t := div_pos (pos S k hx hh ht) (S.pos ht)

theorem identity (hx : S.Excited) (hh : 0 < h) (ht : S.cut < t) (k : ℕ) :
    score S h k t = (D S h k t ^ 2 / D S h k (2*t))/(S.D t ^ 2 / S.D (2*t)) := by
  have hn := S.cut_nonneg.trans_lt ht
  have ht' : S.cut < 2*t := by linarith
  have hp := S.pos ht
  have hd := S.pos ht'
  have hu := pos S k hx hh ht'
  unfold score R
  field_simp

theorem limit (S : Spectrum) (hh : 0 < h) (k : ℕ) :
    Tendsto (R S h k) atTop (𝓝 (mask h S.edge ^ k)) := by
  let f := fun x => mask h x ^ k
  have hc : Continuous f := by unfold f mask;fun_prop
  have h₀ (x : ℝ) (hx : 0 ≤ x) : 0 ≤ mask h x :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))
  have hi : MonotoneOn f (Ici 0) := by
    intro x hx y _ hxy
    refine pow_le_pow_left₀ (h₀ x hx) ?_ k
    unfold mask
    exact sub_le_sub_left (exp_le_exp.mpr (by nlinarith)) _
  have hu (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x ∧ f x ≤ 1 :=
    ⟨pow_nonneg (h₀ x hx) _,pow_le_one₀ (h₀ x hx) (sub_le_self _ (exp_pos _).le)⟩
  have he (t : ℝ) : R S h k t = S.average t f := by
    simp only [R,D,wave,Spectrum.average,f,mul_comm (exp _)]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop S.cut] with t ht
    rw [he]
    exact ha.trans_le (S.bracket ht f hc hi hu (B:=S.edge+1) (by linarith)).1
  · intro a ha
    obtain ⟨B,hB,hb⟩ := (eventually_mem_nhdsWithin.and
      (hc.continuousWithinAt (x:=S.edge) (s:=Ioi S.edge) |>.eventually
        (gt_mem_nhds (show f S.edge < a from ha)))).exists
    have hl := ((S.mean_limit.sub_const S.edge).div_const (B-S.edge)).const_add (f B)
    rw [sub_self,zero_div,add_zero] at hl
    filter_upwards [hl.eventually (gt_mem_nhds hb),eventually_gt_atTop S.cut] with t he' ht
    rw [he]
    exact (S.bracket ht _ hc hi hu hB).2.trans_lt he'

theorem positive_limit (he : 0 < S.edge) (hh : 0 < h) (k : ℕ) :
    Tendsto (score S h k) atTop (𝓝 (mask h S.edge ^ k)) := by
  have hl := limit S hh k
  have hp := pow_pos (ht_mask hh he) k
  have hh' := (hl.pow 2).div (hl.comp
    (tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num))) hp.ne'
  rw [sq, mul_div_cancel_right₀ _ hp.ne'] at hh'
  exact hh'

theorem rigidity (hx : S.Excited) (hh : 0 < h) (ht : S.cut < t) (hp : 0 < p)
    (hr : ∀ i, p ≤ score S h k (time t i)) : p ≤ R S h k t := by
  by_contra! hsmall
  have ht₀ := S.cut_nonneg.trans_lt ht
  have hc : Continuous (fun x : ℝ => exp (t*x)*R S h k t) := by fun_prop
  obtain ⟨B,hB,hb⟩ := (eventually_mem_nhdsWithin.and
    (hc.continuousWithinAt (x:=0) (s:=Ioi 0) |>.eventually
      (gt_mem_nhds (show exp (t*0)*R S h k t < p by simpa)))).exists
  have hB' : 0 < B := hB
  have hs : Survives (R S h k) 0 p t := by
    intro i
    dsimp only
    rw [pow_zero,one_mul]
    have hn := ht.trans_le (early ht₀.le i)
    have h₀ := S.cut_nonneg
    exact (le_div_iff₀ (rpos hx hh (t:=2*time t i) (by linarith) k)).mp (hr i)
  have he := propagate ht₀ hp hs (fun _ ha => (rpos hx hh (ht.trans_le ha) k).le)
    (B:=B) (by simpa only [scaled,pow_zero,one_mul] using hb.le)
  obtain ⟨c,hc',hf⟩ := Difference.floor S k hx hh (B:=S.edge+B/2) (by linarith)
  have hg := grow ht₀
  have hl := (Real.tendsto_exp_atTop.comp (hg.atTop_mul_const (show 0 < B/2 by positivity))).atTop_mul_const hc'
  obtain ⟨i,hi,hf'⟩ := ((hg.eventually (eventually_ge_atTop (S.cut+1))).and
    (hl.eventually (eventually_gt_atTop (p*S.D t*exp (t*S.edge))))).exists
  have hlt : S.cut < time t i := by linarith
  have hu := he i
  rw [scaled,pow_zero,one_mul,R,← mul_div_assoc,div_le_iff₀ (S.pos hlt)] at hu
  have hz := ((mul_le_mul_of_nonneg_left (hf _ hi) (exp_pos (time t i*B)).le).trans hu).trans
    (mul_le_mul_of_nonneg_left (S.shifted_upper ht (early ht₀.le i)) hp.le)
  have hq := mul_le_mul_of_nonneg_right hz (exp_pos (time t i*S.edge)).le
  apply hf'.not_ge
  change exp (time t i*(B/2))*c ≤ _
  rw [show (exp (time t i*B)*(c*exp (-time t i*(S.edge+B/2))))*exp (time t i*S.edge)
      = exp (time t i*(B/2))*c by
        rw [mul_left_comm _ c,← exp_add,mul_assoc,← exp_add];ring_nf,
      show p*(S.D t*exp ((t-time t i)*S.edge))*exp (time t i*S.edge)
      = p*S.D t*exp (t*S.edge) by
        rw [mul_assoc,mul_assoc,← exp_add,← mul_assoc];ring_nf] at hq
  exact hq

theorem sharp (hx : S.Excited) (hh : 0 < h) (ht : S.cut < t)
    (hr : ∀ᶠ i in atTop, p ≤ score S h k (time t i)) : p ≤ mask h S.edge ^ k := by
  have hn := S.cut_nonneg.trans_lt ht
  rcases le_or_gt p 0 with hp|hp
  · have hm : 0 ≤ mask h S.edge := sub_nonneg.mpr (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) S.nonneg))
    exact hp.trans (pow_nonneg hm _)
  obtain ⟨j,hj⟩ := eventually_atTop.1 hr
  apply ge_of_tendsto ((limit S hh k).comp (grow hn))
  filter_upwards [eventually_ge_atTop j] with i hi
  refine rigidity hx hh (ht.trans_le (early hn.le i)) hp (fun n => ?_)
  rw [show time (time t i) n = time t (n+i) by unfold time;rw [pow_add,mul_assoc]]
  exact hj (n+i) (by omega)

theorem exact_edge (hx : S.Excited) (hh : 0 < h) (ht : S.cut < t) (hk : k ≠ 0) :
    liminf (fun i => score S h k (time t i)) atTop = mask h S.edge ^ k := by
  have hn := S.cut_nonneg.trans_lt ht
  rcases S.nonneg.eq_or_lt with he|he
  · have h₀ : ∀ᶠ i in atTop, 0 ≤ score S h k (time t i) := by
      apply Eventually.of_forall
      intro i
      have hs := ht.trans_le (early hn.le i)
      have hp := S.cut_nonneg
      exact div_nonneg (sq_nonneg _) (rpos hx hh (t:=2*time t i) (by linarith) k).le
    apply le_antisymm (liminf_le_of_le (isBoundedUnder_of_eventually_ge h₀)
      (fun _ h => sharp hx hh ht h))
    refine le_liminf_of_le ⟨mask h S.edge ^ k,fun _ h => sharp hx hh ht h⟩ ?_
    simpa [← he,mask,hk] using h₀
  · exact ((positive_limit he hh k).comp (grow hn)).liminf_eq

theorem certificate (hm : 0 ≤ m) (hw : Ward.Packets m S.edge)
    (hx : S.Excited) (hh : 0 < h) (ht : S.cut < t)
    (hr : ∀ᶠ i in atTop, p ≤ score S h 1 (time t i)) :
    -log (1-p)/(2*h) ≤ m := by
  have hl := sharp hx hh ht hr
  rw [pow_one,mask] at hl
  have hb := log_le_log (exp_pos _) (show exp (-h*S.edge) ≤ 1-p by linarith)
  rw [log_exp] at hb
  rw [div_le_iff₀ (by positivity)]
  linarith only [hb,mul_le_mul_of_nonneg_left (Ward.threshold hm hw) hh.le]

end YMMassGap.Bending.Relative
