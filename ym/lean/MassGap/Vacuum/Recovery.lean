module

public import MassGap.Vacuum.Spacing

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open Set Real Filter Topology MeasureTheory Gromov.Quantum.Transfer
open YMMassGap.ContinuumTarget YMMassGap.Bending YMMassGap.Response
open scoped RealInnerProductSpace
namespace YMMassGap.Vacuum

section Transfer
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : H →L[ℝ] H} {Ω : H}

private theorem dual (B : Block T Ω) (x u : H) :
    loss T x ((1/2:ℝ) • x) - ‖x - (2:ℝ) • T x + T (T x)‖^2 / 2 ≤ loss T x u := by
  let d := x - (2:ℝ) • u
  let r := x - (2:ℝ) • T x + T (T x)
  have he : 0 ≤ ‖d-r‖^2 + ‖T d‖^2 := by positivity
  rw [norm_sub_sq_real] at he
  dsimp only [d,r] at he
  rw [midpoint_loss B]
  unfold loss
  simp only [map_sub,map_smul,norm_sub_sq_real,norm_smul,Real.norm_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2),inner_sub_left,inner_add_right,inner_sub_right,
    real_inner_smul_right,real_inner_smul_left,real_inner_self_eq_norm_sq] at he
  have he₂ := B.symm x (T x)
  rw [real_inner_self_eq_norm_sq] at he₂
  rw [← B.symm u (T x),real_inner_comm (T x) (T u),real_inner_comm (T x) u,real_inner_comm x u] at he
  linarith only [he,he₂]

private theorem norm_four (B : Block T Ω) (x : H) :
    ‖x - (2:ℝ) • T x + T (T x)‖^2 =
    ‖x‖^2 - 4*⟪x,T x⟫ + 6*⟪x,T (T x)⟫ - 4*⟪T x,T (T x)⟫ + ‖T (T x)‖^2 := by
  rw [norm_add_sq_real,norm_sub_sq_real,norm_smul,Real.norm_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2),inner_sub_left,real_inner_smul_left,real_inner_smul_right,
    mul_pow,← real_inner_self_eq_norm_sq (T x),B.symm x (T x)]
  ring
end Transfer

namespace Prediction
variable {S : Spectrum} {t h : ℝ} (p : Prediction S t)

def Coherent : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → p.U a (p.U b p.x) = p.U (a+b) p.x

theorem dual_trial (ok : p.Coherent) (hh : 0 < h) :
    1 - 5/2 * Feedback.tilted S t (2*h) + 2 * Feedback.tilted S t (3*h)
      - Feedback.tilted S t (4*h)/2 ≤ h * p.rate h := by
  have B := p.block h hh
  have h₂ : p.U h (p.U h p.x) = p.U (2*h) p.x := by
    rw [ok h h hh hh,two_mul]
  have h₃ : ⟪p.U h p.x,p.U h (p.U h p.x)⟫ = Feedback.tilted S t (3*h) := by
    rw [B.symm,h₂,ok h (2*h) hh (by positivity),show h+2*h = 3*h by ring,
      p.single (3*h) (by positivity)]
  have h₄ : ‖p.U h (p.U h p.x)‖^2 = Feedback.tilted S t (4*h) := by
    rw [h₂,← real_inner_self_eq_norm_sq,(p.block (2*h) (by positivity)).symm,
      ← p.twice (2*h) (by positivity),show 2*(2*h) = 4*h by ring]
  have hl := dual B p.x (p.fit h)
  rw [midpoint_loss B,norm_four B,p.unit,one_pow,h₃,h₄,← p.twice h hh] at hl
  rw [rate,mul_div_cancel₀ _ hh.ne']
  linarith only [hl]
end Prediction

private theorem cubic_upper {z : ℝ} (hz : 0 ≤ z) :
    z - (1-5/2*exp (-z)^2+2*exp (-z)^3-exp (-z)^4/2) ≤ z^3/3 + z^4/2 := by
  let f : ℝ → ℝ := fun u => u^3/3 - (u - 3/2 + 2*exp (-u) - exp (-u)^2/2)
  have der (u : ℝ) : HasDerivAt f (u^2-(1-exp (-u))^2) u := by
    have d := hasDerivAt_id' u
    have e := d.neg.exp
    have h := ((d.pow 3).div_const 3).sub (((d.sub_const (3/2)).add (e.const_mul 2)).sub
      ((e.pow 2).div_const 2))
    convert h using 1
    simp only [Pi.neg_apply]
    ring
  have bound (u : ℝ) (hu : 0 ≤ u) : 0 ≤ 1 - exp (-u) ∧ 1 - exp (-u) ≤ u :=
    ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hu)),by
      linarith only [add_one_le_exp (-u)]⟩
  have mono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun u _ => (der u).continuousAt.continuousWithinAt)
      (fun u _ => (der u).hasDerivWithinAt) ?_
    intro u hu
    have hb := bound u (interior_subset hu)
    exact sub_nonneg.mpr (pow_le_pow_left₀ hb.1 hb.2 2)
  have hl := mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz) hz
  simp [f] at hl
  linarith only [hl,pow_le_pow_left₀ (bound z hz).1 (bound z hz).2 4]

private theorem envelope {h E : ℝ} (c : ℝ) (hh : 0 < h) (he : 0 ≤ E) :
    h*E - (1-5/2*exp (-(h*E))^2 + 2*exp (-(h*E))^3 - exp (-(h*E))^4/2) ≤
    h^3/3*((c-1)*E^2 + exp (E-c)*E^2) + h^4/2*(exp (2*E)*E^2) := by
  have h₃ := mul_le_mul_of_nonneg_right (add_one_le_exp (E-c))
    (show 0 ≤ h^3*E^2 by positivity)
  have h₄ : E^2 ≤ exp (2*E) := by
    rw [two_mul,exp_add,← sq]
    exact pow_le_pow_left₀ he (by linarith only [add_one_le_exp E]) 2
  linarith only [cubic_upper (mul_nonneg hh.le he),h₃,
    mul_le_mul_of_nonneg_right h₄ (show 0 ≤ h^4*E^2 by positivity)]

def budget (S : Spectrum) (c t h : ℝ) :=
  (((c-1)*second S t + exp (-c)*second S (t-1))/3 +
    h/2 * second S (t-2)) / S.D t

private theorem integrated (S : Spectrum) (c : ℝ) {h t : ℝ}
    (ht : S.cut < t-2) (hh : 0 < h) :
    h*S.N t - (S.D t - 5/2*S.D (t+2*h) + 2*S.D (t+3*h) - 1/2*S.D (t+4*h)) ≤
    h^3/3*((c-1)*second S t + exp (-c)*second S (t-1)) + h^4/2*second S (t-2) := by
  have ht' : S.cut < t := by linarith
  have h₀ := S.finite t ht'
  have h₂ := (S.finite (t+2*h) (by linarith)).const_mul (5/2:ℝ)
  have h₃ := (S.finite (t+3*h) (by linarith)).const_mul (2:ℝ)
  have h₄ := (S.finite (t+4*h) (by linarith)).const_mul (1/2:ℝ)
  have i₀ := (second_deriv S ht').1.const_mul (c-1)
  have i₁ := (second_deriv S (t:=t-1) (by linarith)).1.const_mul (exp (-c))
  have i₂ := (second_deriv S ht).1.const_mul (h^4/2)
  have L := ((S.moment ht').const_mul h).sub (((h₀.sub h₂).add h₃).sub h₄)
  have R := ((i₀.add i₁).const_mul (h^3/3)).add i₂
  unfold Spectrum.D Spectrum.N second
  erw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_sub h₀ h₂,← integral_add (h₀.sub h₂) h₃,← integral_sub ((h₀.sub h₂).add h₃) h₄,
      ← integral_sub ((S.moment ht').const_mul h) (((h₀.sub h₂).add h₃).sub h₄),
      ← integral_const_mul,← integral_const_mul,← integral_add i₀ i₁,
      ← integral_const_mul,← integral_const_mul,← integral_add ((i₀.add i₁).const_mul _) i₂]
  refine integral_mono_ae L R ?_
  filter_upwards [S.lower] with E he
  have eq (k : ℕ) : exp (-(t+k*h)*E) = exp (-(h*E))^k * exp (-t*E) := by
    rw [← exp_natCast_mul,← exp_add]
    congr 1
    ring
  have a := eq 2
  have b := eq 3
  have d := eq 4
  norm_num only [Nat.cast_ofNat] at a b d
  simp only [Pi.add_apply,Pi.sub_apply]
  rw [a,b,d]
  have u := mul_le_mul_of_nonneg_right (envelope c hh (S.nonneg.trans he)) (exp_pos (-t*E)).le
  have e : exp (E-c) = exp (-c) * exp E := by rw [← exp_add]; congr 1; ring
  have f : exp (-(t-1)*E) = exp E * exp (-t*E) := by rw [← exp_add]; congr 1; ring
  have g : exp (-(t-2)*E) = exp (2*E) * exp (-t*E) := by rw [← exp_add]; congr 1; ring
  rw [e] at u
  rw [f,g]
  linarith only [u]

theorem Prediction.recovery {S : Spectrum} {t h : ℝ} (p : Prediction S t)
    (ok : p.Coherent) (c : ℝ) (ht : S.cut < t-2) (hh : 0 < h) :
    S.M t - p.rate h ≤ h^2 * budget S c t h := by
  have hd := S.pos (show S.cut < t by linarith)
  have a := p.dual_trial ok hh
  unfold Feedback.tilted at a
  field_simp at a
  rw [mul_comm h 3,mul_comm h 4] at a
  unfold budget Spectrum.M
  field_simp
  apply le_of_mul_le_mul_left _ hh
  linarith only [a,integrated S c ht hh]

theorem budget_refine {S : Spectrum} {A : ℕ → Spectrum} (R : Refinement A S)
    {t c : ℝ} (ht : S.cut < t-2) {s : ℕ → ℝ} (small : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => budget (A n) c t (s n)) atTop (𝓝 (budget S c t 0)) := by
  have ht' : S.cut < t := by linarith
  exact (((((second_convergence R ht').const_mul (c-1)).add
    ((second_convergence R (show S.cut < t-1 by linarith)).const_mul (exp (-c)))).div_const
    3).add ((small.div_const 2).mul (second_convergence R ht))).div (R.corr t ht') (S.pos ht').ne'

theorem budget_limit (S : Spectrum) :
    Tendsto (fun t => budget S S.edge t 0) atTop (𝓝 (S.edge^3/3)) := by
  have back : Tendsto (fun t : ℝ => t-1) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using (tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id)
  have hr := ((Feedback.corr_limit S (show (0:ℝ) ≤ 1 by norm_num)).comp back).inv₀ (exp_pos _).ne'
  simp only [Function.comp_def,Feedback.corr,sub_add_cancel,inv_div,neg_mul,one_mul] at hr
  have hb := (((second_limit S).const_mul (S.edge-1)).add
    ((((second_limit S).comp back).mul hr).const_mul (exp (-S.edge)))).div_const 3
  rw [show ((S.edge-1)*S.edge^2 + exp (-S.edge)*(S.edge^2*(exp (-S.edge))⁻¹))/3 =
      S.edge^3/3 by field_simp; ring] at hb
  apply hb.congr'
  filter_upwards [back.eventually (eventually_gt_atTop S.cut)] with t ht
  have h₀ := S.pos (show S.cut < t by linarith)
  have h₁ := S.pos (show S.cut < t-1 from ht)
  simp only [Function.comp_def,budget,zero_div,zero_mul,add_zero]
  field_simp

namespace Family

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {S : Sector H} (F : Family S) (p : F.Predictions)
  {s : ℕ → ℝ} {α δ : ℝ}

def Coherent : Prop :=
  ∀ x hx h n t ht, (p x hx h n t ht).Coherent

theorem recover (ok : F.Coherent p) (hd : 0 < δ) (ha : 0 ≤ α)
    (allowed : ∀ᶠ n in atTop, 0 < s n ∧ δ ≤ F.κ n / 2)
    (small : Tendsto s atTop (𝓝 0))
    (often : ∀ b : ℝ, α < b → ∃ᶠ n in atTop, F.κ n * s n ^ 2 < b)
    (edges : ∀ x ∈ F.probes, ∀ h : S.center x ≠ 0,
      δ + α * (detector S h).edge^2/6 < (detector S h).edge) :
    F.PredictionTest p s δ := by
  refine ⟨allowed,?_⟩
  intro x hx h
  let L := detector S h
  let E := F.read x hx h
  let c := L.edge
  have he : δ + α*c^2/6 < c := edges x hx h
  have hc : 0 < c := lt_trans (by positivity) he
  have ha' : α < (c-δ)*6/c^2 := by
    rw [lt_div_iff₀ (by positivity : 0 < c^2)]
    linarith only [he]
  obtain ⟨b,hb,hb'⟩ := exists_between ha'
  have strict : δ*c + b/2*(c^3/3) < c^2 := by
    have hu := (lt_div_iff₀ (by positivity : 0 < c^2)).mp hb'
    linarith only [mul_lt_mul_of_pos_right hu hc]
  have lt := ((L.mean_limit.const_mul δ).add ((budget_limit L).const_mul (b/2))).eventually_lt
    (second_limit L) strict
  apply Eventually.frequently
  filter_upwards [lt,eventually_gt_atTop (L.cut+2)] with t hlt ht
  have ht' : L.cut < t-2 := by linarith
  have ht₀ : L.cut < t := by linarith
  have ht₁ : 0 < t := L.cut_nonneg.trans_lt ht₀
  refine ⟨ht₁,?_⟩
  have approx := (((mean_convergence E.refinement ht₀).const_mul δ).add
    ((budget_refine (c:=c) E.refinement ht' small).const_mul (b/2))).eventually_lt
      (E.net_limit ht₀) hlt
  apply ((often b hb).and_eventually (allowed.and approx)).mono
  rintro n ⟨hs,⟨hp,hk⟩,hn⟩
  let P := p x hx h n t ht₁
  have up := P.recovery (ok x hx h n t ht₁) c (lt_of_le_of_lt (E.refinement.cut n) ht') hp
  have lo := P.rate_le (lt_of_le_of_lt (E.refinement.cut n) ht₀) hp
  have pos : 0 ≤ budget (E.cutoff n) c t (s n) :=
    nonneg_of_mul_nonneg_right ((sub_nonneg.mpr lo).trans up) (by positivity : 0 < s n ^ 2)
  have size : (F.κ n / 2 - δ) * s n ^ 2 ≤ b/2 := by
    linarith only [hs,mul_nonneg hd.le (sq_nonneg (s n))]
  have cost := (mul_le_mul_of_nonneg_left up (sub_nonneg.mpr hk)).trans
    (show (F.κ n / 2 - δ) * (s n ^ 2 * budget (E.cutoff n) c t (s n)) ≤
      b/2 * budget (E.cutoff n) c t (s n) by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right size pos)
  dsimp only [E,Experiment.net,L,c,P] at hn cost ⊢
  rw [congrFun (F.common x hx h) n] at hn
  linarith only [cost,hn]

theorem tests_iff (ok : F.Coherent p) (hd : 0 < δ) (ha : 0 ≤ α)
    (allowed : ∀ᶠ n in atTop, 0 < s n ∧ δ ≤ F.κ n / 2)
    (small : Tendsto s atTop (𝓝 0))
    (below : ∀ b : ℝ, b < α → ∀ᶠ n in atTop, b ≤ F.κ n * s n ^ 2)
    (often : ∀ b : ℝ, α < b → ∃ᶠ n in atTop, F.κ n * s n ^ 2 < b) :
    (∀ r : ℝ, 0 < r → r < δ → F.PredictionTest p s r) ↔
      ∀ x ∈ F.probes, ∀ h : S.center x ≠ 0,
        δ + α * (detector S h).edge^2/6 ≤ (detector S h).edge := by
  constructor
  · intro test x hx h
    by_contra! hfail
    have hu : max 0 ((detector S h).edge - α*(detector S h).edge^2/6) < δ :=
      max_lt hd (by linarith only [hfail])
    obtain ⟨r,h₁,h₂⟩ := exists_between hu
    obtain ⟨hr,he⟩ := max_lt_iff.mp h₁
    linarith only [he,F.edge_penalty p hr (test r hr h₂) small below hx h]
  · intro edges r hr hrd
    refine F.recover p ok hr ha (allowed.mono fun _ h => ⟨h.1,hrd.le.trans h.2⟩)
      small often ?_
    intro x hx h
    linarith only [hrd,edges x hx h]

theorem subcritical_iff (ok : F.Coherent p) (hd : 0 < δ)
    (allowed : ∀ᶠ n in atTop, 0 < s n ∧ δ ≤ F.κ n / 2)
    (small : Tendsto s atTop (𝓝 0))
    (cheap : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, F.κ n * s n ^ 2 < ε) :
    S.OpenGap δ ↔ ∀ r : ℝ, 0 < r → r < δ → F.PredictionTest p s r := by
  have below : ∀ b : ℝ, b < 0 → ∀ᶠ n in atTop, b ≤ F.κ n * s n ^ 2 := by
    intro b hb
    filter_upwards [allowed] with n hn
    have hκ : 0 ≤ F.κ n := by linarith only [hd,hn.2]
    exact hb.le.trans (mul_nonneg hκ (sq_nonneg _))
  rw [← S.gap_iff_open,Vacuum.gap_iff S F.total,
    F.tests_iff p ok hd le_rfl allowed small below cheap]
  simp only [hd,true_and,zero_mul,zero_div,add_zero]

end Family
end YMMassGap.Vacuum

namespace YMMassGap.Final

theorem massive_iff_flexibility {g : Gauge} {R : Reference g} (Q : Theory R)
    (F : Vacuum.Family Q.sector) (p : F.Predictions) (ok : F.Coherent p)
    {s : ℕ → ℝ} (pos : ∀ᶠ n in atTop, 0 < s n)
    (grow : Tendsto F.κ atTop atTop)
    (small : Tendsto s atTop (𝓝 0))
    (cheap : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, F.κ n * s n ^ 2 < ε) :
    Q.Massive ↔ ∃ δ > 0, F.PredictionTest p s δ := by
  constructor
  · intro h
    obtain ⟨d,hg⟩ := Q.massive_iff.mp h
    have hd := hg.1
    have allowed : ∀ᶠ n in atTop, 0 < s n ∧ d ≤ F.κ n/2 := by
      filter_upwards [pos,grow.eventually (eventually_ge_atTop (2*d))] with n hn hk
      exact ⟨hn,by linarith only [hk]⟩
    obtain ⟨r,hr,hrd⟩ := exists_between hd
    exact ⟨r,hr,(F.subcritical_iff p ok hd allowed small cheap).mp
      (Q.sector.gap_iff_open.mp hg) r hr hrd⟩
  · rintro ⟨d,hd,test⟩
    exact Q.massive_iff.mpr ⟨d,F.gap_iff.mpr ⟨hd,F.of_prediction p test⟩⟩

end YMMassGap.Final
