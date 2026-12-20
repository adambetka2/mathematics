import ShiftProducts
import ShiftSensor

/-!
# The constant commutator and its exponential bound

On the entire real-time plateau the local charge translates
the near word and commutes with the far word. The frequency
filter pays for exactly half of the spacelike separation.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace YMMassGap.Shift.OpenAI.Ward

open TubeWave Charge


open Real

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    (P : PhaseSource T χ H A)

include P in
theorem commute_far {R s p : ℝ} {n : ℕ} (u : Word T.labels)
    (hu : near R u) (hp : |p| = 2*n) (hs : |s| ≤ n-(2*R+5))
    (v : A.fields.domain) :
    Q T A n s (op A (adj A (u.map (moved A (space p)))) v) =
      op A (adj A (u.map (moved A (space p)))) (Q T A n s v) := by
  rw [adj_translate]
  exact (through A P.axioms.w3 (label T,wide n s) _
    (fun _ ha => word_wide A (near_adj A hu) hp hs ha) v).symm

include P in
theorem constant (recon : T.Reconstructed) (ward : ContinuedStress T A)
    {R s p : ℝ} {n : ℕ} (u w : Word T.labels) (hu : near R u) (hw : near R w)
    (hn : 0 < (n:ℝ)) (hp : |p| = 2*n) (hs : |s| ≤ n-(2*R+5)) :
    let a := u.map (moved A (space p))
    let l := op A (adj A w) (op A a A.fields.vacuum)
    let r := op A (adj A a) (op A w A.fields.vacuum)
    let q := A.translations.operator (clock s) (signal T A n)
    ⟪q,r.val⟫_ℂ - ⟪l.val,q⟫_ℂ =
      -Complex.I * ⟪A.translations.operator (space p) (vec A u),dvec A (clock 1) w⟫_ℂ := by
  let a := u.map (moved A (space p))
  let v := A.fields.vacuum
  have au := op_mates A P.axioms.w1 a
  have bw := op_mates A P.axioms.w1 w
  have e : ⟪v.val,(op A (adj A a) (op A w v)).val⟫_ℂ =
      ⟪(op A (adj A w) (op A a v)).val,v.val⟫_ℂ := by
    rw [← au,mates.flip A bw]
  have mov : A.translations.operator (space p) (vec A u) = (op A a v).val := by
    rw [op_vec,vec]
    exact (move_word P _ _).symm
  have eq := LinearMap.congr_fun (local_charge P recon ward hn hs w hw) v
  have val : (dop A (clock 1) w v).val = Complex.I •
      ((Q T A n s (op A w v)).val - (op A w (Q T A n s v)).val) := by
    rw [← eq]
    rfl
  change _ - _ = _
  rw [from_center P n s _ _ e, Q_star P,commute_far P _ hu hp hs,← au,
    mates.flip A bw,mov,dvec,val,inner_smul_right,inner_sub_right,← mul_assoc,neg_mul,
    Complex.I_mul_I,neg_neg,one_mul]

include P in
theorem mixed (recon : T.Reconstructed) (ward : ContinuedStress T A)
    {M : ℝ} (hm : 0 < M) (gap : Silent T A M)
    {R p : ℝ} {n : ℕ} (u w : Word T.labels) (hu : near R u) (hw : near R w)
    (hn : 0 < (n:ℝ)) (hp : |p| = 2*n) (hR : 2*R+5 ≤ n) :
    cosh (M*(n-(2*R+5))) *
      ‖⟪A.translations.operator (space p) (vec A u),dvec A (clock 1) w⟫_ℂ‖ ≤
      (budget A u w * ‖centered T A‖)*(2*n+2 : ℝ)^3 := by
  let a := u.map (moved A (space p))
  let l := op A (adj A w) (op A a A.fields.vacuum)
  let r := op A (adj A a) (op A w A.fields.vacuum)
  have e := constant_cost A P.axioms.w0 (signal T A n) l.val r.val hm.le (sub_nonneg.mpr hR)
    (signal_support P gap n) (fun _ hs => constant P recon ward u w hu hw hn hp hs)
  rw [norm_mul,norm_neg,Complex.norm_I,one_mul] at e
  have b : ‖r.val‖ + ‖l.val‖ ≤ budget A u w := product_cost P _ _ hu hw hp hR
  apply e.trans
  rw [mul_right_comm,mul_assoc]
  exact mul_le_mul b (signal_cost n) (norm_nonneg _) ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans b)

theorem cubic_kill {M α C K : ℝ} {f : ℕ → ℂ} (ha : α < M)
    (h : ∀ᶠ n : ℕ in atTop, cosh (M*(n-C)) * ‖f n‖ ≤ K * (2*n+2:ℝ)^3) :
    Tendsto (fun n : ℕ => Real.exp (α*n)*‖f n‖) atTop (𝓝 0) := by
  have up : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have lim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3:ℕ) (M-α)
    (sub_pos.mpr ha)).comp up).const_mul (16*K*Real.exp (M*C+(M-α)))
  rw [mul_zero] at lim
  refine squeeze_zero' (.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) ?_ lim
  filter_upwards [h] with n hn
  have a : Real.exp (M*(n-C))*‖f n‖ ≤ 2*(K * (2*n+2:ℝ)^3) := by
    rw [Real.cosh_eq] at hn
    linarith [mul_nonneg (Real.exp_pos (-(M*(n-C)))).le (norm_nonneg (f n))]
  have e := mul_le_mul_of_nonneg_left a (Real.exp_pos (α*n-M*(n-C))).le
  rw [← mul_assoc,← Real.exp_add,sub_add_cancel] at e
  refine e.trans_eq ?_
  rw [Function.comp_apply,Real.rpow_natCast,
    show α*n-M*(n-C) = M*C+(M-α)+ -(M-α)*(n+1) by ring,Real.exp_add]
  ring

include P in
theorem mixed_rate (recon : T.Reconstructed) (ward : ContinuedStress T A)
    {M : ℝ} (hm : 0 < M) (gap : Silent T A M)
    (u w : Word T.labels) (hu : compact u) (hw : compact w)
    (σ : ℝ) (hs : |σ| = 1) (α : ℝ) (ha : α < M) :
    Tendsto (fun n : ℕ => Real.exp (α*n)*
      ‖⟪A.translations.operator (space (σ*(2*n))) (vec A u),dvec A (clock 1) w⟫_ℂ‖)
      atTop (𝓝 0) := by
  obtain ⟨R,_,a⟩ := near_compact hu
  obtain ⟨B,_,b⟩ := near_compact hw
  apply cubic_kill (C:=2*max R B+5) (K:=budget A u w * ‖centered T A‖) ha
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*max R B+5)),
    eventually_gt_atTop 0] with n hn pn
  exact mixed P recon ward hm gap u w (near_mono a (le_max_left _ _))
    (near_mono b (le_max_right _ _)) (by positivity)
    (by rw [abs_mul,hs,one_mul,abs_of_nonneg (by positivity)]) hn

end YMMassGap.Shift.OpenAI.Ward
