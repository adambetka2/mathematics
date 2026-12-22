module

public import MassGap.Bending.Lens

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
namespace YMMassGap.Bending

namespace Spectrum

theorem tangent_linear (S : Spectrum) {t s : ℝ} (ht : S.cut < t) (hs : t ≤ s) :
    S.D s+(s-t)*S.N s ≤ S.D t := by
  have hu := ht.trans_le hs
  have h := Real.exp_le_exp.mpr (S.tangent hu ht)
  rw [exp_add,exp_log (S.pos hu),exp_log (S.pos ht)] at h
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((s-t)*S.M s)) (S.pos hu).le
  rw [← S.mul_mean hu]
  linarith only [h,hh]

theorem moment_decay (S : Spectrum) (hx : S.Excited) :
    Tendsto (fun s => s*S.N s) atTop (𝓝 0) := by
  have ht := tendsto_id.atTop_mul_const (show 0 < (2:ℝ)⁻¹ by norm_num)
  have he := ((S.decay hx).comp ht).const_mul 2
  rw [mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [eventually_gt_atTop S.cut] with t hu
    exact mul_nonneg (S.cut_nonneg.trans hu.le) (S.moment_pos hx hu).le
  · filter_upwards [eventually_gt_atTop (2*S.cut)] with t hu
    have hh := S.cut_nonneg
    simp only [Function.comp_apply,id_eq,← div_eq_mul_inv]
    linarith only [S.tangent_linear (t:=t/2) (s:=t) (by linarith) (by linarith),
      S.pos (t:=t) (by linarith)]

end Spectrum

namespace Radius
open Square

def profile (S : Spectrum) (t u : ℝ) :=
  1-(S.D (r t u)+u/(2*r t u)*S.N (r t u))/S.D t

def phi (u : ℝ) := 1-(1+u/2)*exp (-(u/2))

variable (S : Spectrum) {t u v b : ℝ}

theorem continuous (ht : S.cut < t) : ContinuousOn (profile S t) (Ici 0) := by
  intro u hu
  have h := ht.trans_le (near hu)
  have hr := (dr (S.cut_nonneg.trans_lt ht) hu).continuousAt
  have h₀ : 0 < r t u := S.cut_nonneg.trans_lt h
  have hd : ContinuousAt (fun x => S.D (r t x)) u := (S.deriv h).continuousAt.comp hr
  have hn : ContinuousAt (fun x => S.N (r t x)) u := (S.moment_cont h).comp hr
  exact (continuousAt_const.sub ((hd.add ((continuousAt_id.div
    (continuousAt_const.mul hr) (by change 2*r t u ≠ 0;positivity)).mul hn)).div_const
    (S.D t))).continuousWithinAt

theorem strict (hx : S.Excited) (ht : S.cut < t) :
    StrictMonoOn (profile S t) (Ici 0) := by
  intro u hu v _ huv
  have hp := S.cut_nonneg.trans_lt ht
  have hu' : 0 ≤ u := hu
  have hv := hu'.trans huv.le
  let a := r t u
  let b := r t v
  have ha : S.cut < a := ht.trans_le (near hu')
  have hab : a < b := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hb := ha.trans hab
  have h₀ := S.cut_nonneg.trans_lt ha
  have h₁ := S.cut_nonneg.trans_lt hb
  have hn := S.moment_pos hx hb
  have hs : (v-u)/(2*b) < b-a := by
    rw [div_lt_iff₀ (by positivity)]
    have he : a^2 = t^2+u := Real.sq_sqrt (by positivity)
    have hf : b^2 = t^2+v := Real.sq_sqrt (by positivity)
    linarith only [he,hf,sq_pos_of_pos (sub_pos.mpr hab)]
  have he := mul_le_mul (div_le_div_of_nonneg_left hu' (show 0 < 2*a by positivity)
    (show 2*a ≤ 2*b by linarith)) (S.moment_anti ha hab.le) hn.le (by positivity)
  have hd := mul_lt_mul_of_pos_right hs hn
  rw [sub_div] at hd
  refine sub_lt_sub_left (div_lt_div_of_pos_right ?_ (S.pos ht)) _
  change S.D b+v/(2*b)*S.N b < S.D a+u/(2*a)*S.N a
  linarith only [hd,he,S.tangent_linear ha hab.le]

theorem zero (ht : S.cut < t) : profile S t 0 = 0 := by
  simp [profile,r,sqrt_sq (S.cut_nonneg.trans ht.le),div_self (S.pos ht).ne']

theorem bounds (hx : S.Excited) (ht : S.cut < t) (hu : 0 ≤ u) :
    0 ≤ profile S t u ∧ profile S t u ≤ 1 := by
  have h := ht.trans_le (near hu)
  have hr := S.cut_nonneg.trans_lt h
  have hd := S.pos h
  have hn := S.moment_pos hx h
  refine ⟨(zero S ht).symm.trans_le ((strict S hx ht).monotoneOn le_rfl hu hu),?_⟩
  have h₀ := S.pos ht
  unfold profile
  exact sub_le_self _ (by positivity)

theorem top (hx : S.Excited) (ht : S.cut < t) :
    Tendsto (profile S t) atTop (𝓝 1) := by
  have hr : Tendsto (r t) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ (t^2) tendsto_id)
  have hn : Tendsto (fun u => u/(2*r t u)*S.N (r t u)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((S.moment_decay hx).comp hr) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
      exact mul_nonneg (div_nonneg hu (mul_nonneg (by norm_num) (sqrt_nonneg _)))
        (S.moment_pos hx (ht.trans_le (near hu))).le
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
      have hp := S.cut_nonneg.trans_lt (ht.trans_le (near hu))
      refine mul_le_mul_of_nonneg_right ?_ (S.moment_pos hx (ht.trans_le (near hu))).le
      rw [div_le_iff₀ (by positivity)]
      have hh : r t u ^ 2 = t^2+u := Real.sq_sqrt (by positivity)
      nlinarith
  simpa only [add_zero,zero_div,sub_zero] using!
    ((((S.decay hx).comp hr).add hn).div_const (S.D t)).const_sub 1

theorem scale (ht : 0 ≤ b) :
    Tendsto (fun t => profile S t (b*t)) atTop (𝓝 (phi (b*S.edge))) := by
  let R := fun t => r t (b*t)
  have he : ∀ᶠ t in atTop, t ≤ R t := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t h using near (mul_nonneg ht h)
  have hr : Tendsto R atTop atTop := tendsto_atTop_mono' atTop he tendsto_id
  have ha : Tendsto (fun t => t/R t) atTop (𝓝 1) := by
    have hu := (offset ht).div_atTop hr
    rw [show (1:ℝ)=1-0 by norm_num]
    refine (hu.const_sub 1).congr' ?_
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with t h
    change 1-(R t-t)/R t = t/R t
    rw [sub_div,div_self h.ne']
    ring
  have h₁ := ((ha.const_mul (b/2)).mul (S.mean_limit.comp hr)).const_add 1
  have h₂ := (h₁.mul (width S ht)).const_sub 1
  rw [mul_one,show b/2*S.edge = b*S.edge/2 by ring,show -(b/2)*S.edge = -(b*S.edge/2) by ring] at h₂
  refine h₂.congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop S.cut)] with t h
  change 1-(1+(b/2*(t/R t))*S.M (R t))*(S.D (R t)/S.D t) =
    1-(S.D (R t)+b*t/(2*R t)*S.N (R t))/S.D t
  rw [← S.mul_mean h]
  ring

theorem signed_to_positive (ht : S.cut < t) (hk : 0 ≤ b) :
    1-(∫ s in (0:ℝ)..1, Lens.kernel s*(S.D (r t (b*s^2))/S.D t)) =
      ∫ s in (0:ℝ)..1, Lens.weight s*profile S t (b*s^2) := by
  let g := fun s : ℝ => b*s^2
  let G := fun s => S.D (r t (g s))/S.D t
  let D := fun s => -S.N (r t (g s))*(1/(2*r t (g s)))*(b*(2*s))/S.D t
  have hn (s : ℝ) : 0 ≤ g s := mul_nonneg hk (sq_nonneg _)
  have hd (s : ℝ) : HasDerivAt g (b*(2*s)) s := by
    simpa [g] using ((hasDerivAt_id' s).pow 2).const_mul b
  have hf (s : ℝ) : HasDerivAt G (D s) s :=
    ((radial_deriv S ht (hn s)).comp s (hd s)).div_const (S.D t)
  have hc : ContinuousOn D (Icc 0 1) := by
    intro s _
    have hr := (dr (S.cut_nonneg.trans_lt ht) (hn s)).continuousAt.comp (hd s).continuousAt
    have hs := ht.trans_le (near (hn s))
    have hu := S.cut_nonneg.trans_lt hs
    have ha : ContinuousAt (fun x => S.N (r t (g x))) s := (S.moment_cont hs).comp (f:=fun x => r t (g x)) hr
    have ht' : ContinuousAt (fun x => r t (g x)) s := hr
    unfold D
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch:=positivity)
  have he := Lens.identity (fun s _ => hf s) hc
  refine he.trans ?_
  congr 1
  funext s
  unfold G D profile g
  ring

end Radius
end YMMassGap.Bending
