module

public import MassGap.Vacuum.Prediction
public import MassGap.Shared.Target

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Real Filter Topology MeasureTheory
open YMMassGap.ContinuumTarget YMMassGap.Bending YMMassGap.Response

namespace YMMassGap.Vacuum

private theorem cubic {z : ℝ} (hz : 0 ≤ z) :
    z^3 ≤ 3*(1+z)^2*(z - 3/2 + 2*exp (-z) - exp (-z)^2/2) := by
  let f : ℝ → ℝ := fun u =>
    3*(1+z)^2*(u - 3/2 + 2*exp (-u) - exp (-u)^2/2) - u^3
  have der (u : ℝ) : HasDerivAt f
      (3*((1+z)*(1-exp (-u)))^2 - 3*u^2) u := by
    have d := hasDerivAt_id' u
    have e := d.neg.exp
    have h := (((((d.sub_const (3/2)).add (e.const_mul 2)).sub
      ((e.pow 2).div_const 2))).const_mul (3*(1+z)^2)).sub (d.pow 3)
    convert h using 1
    simp only [Pi.neg_apply]
    ring
  have mono : MonotoneOn f (Icc 0 z) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z)
      (fun u _ => (der u).continuousAt.continuousWithinAt)
      (fun u _ => (der u).hasDerivWithinAt) ?_
    intro u hu
    obtain ⟨hl,hr⟩ := interior_subset hu
    have he := mul_le_mul_of_nonneg_right (add_one_le_exp u) (exp_pos (-u)).le
    rw [← exp_add,add_neg_cancel,exp_zero] at he
    have h : u ≤ (1+z)*(1-exp (-u)) := by
      linarith only [he,mul_nonneg (sub_nonneg.mpr hr)
        (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hl)))]
    linarith only [pow_le_pow_left₀ hl h 2]
  have h := mono (left_mem_Icc.mpr hz) (right_mem_Icc.mpr hz) hz
  simp [f] at h
  linarith only [h]

private theorem affine {z a : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ a) :
    3/2 - 2*exp (-z) + exp (-z)^2/2 ≤
      (1-a^2+2/3*a^3)*z + 2/3*a^3 := by
  apply le_of_mul_le_mul_left _ (show 0 < 3*(1+z)^2 by positivity)
  linarith only [cubic hz, mul_nonneg (sq_nonneg (z-a*(1+z)))
    (show 0 ≤ z+2*a*(1+z) by positivity)]

theorem Prediction.penalty {S : Spectrum} {t h c : ℝ} (p : Prediction S t)
    (ht : S.cut < t) (hh : 0 < h) (hc : 0 ≤ c) :
    h^2 * (c^2*S.M t - 2/3*c^3*(1+h*S.M t)) ≤ S.M t - p.rate h := by
  let a := h*c
  let A := (1-a^2+2/3*a^3)*h
  let B := 2/3*a^3
  have h₀ := S.finite t ht
  have h₁ := S.finite (t+h) (by linarith)
  have h₂ := S.finite (t+2*h) (by linarith)
  have he : 3/2*S.D t - 2*S.D (t+h) + (1/2)*S.D (t+2*h) ≤ A*S.N t + B*S.D t := by
    unfold Spectrum.D Spectrum.N
    have hi : Integrable (fun E => 3/2*exp (-t*E) - 2*exp (-(t+h)*E)) S.μ :=
      (h₀.const_mul (3/2:ℝ)).sub (h₁.const_mul (2:ℝ))
    have hj := (S.moment ht).const_mul A
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_const_mul,
        ← integral_const_mul, ← integral_sub (h₀.const_mul _) (h₁.const_mul _),
        ← integral_add hi (h₂.const_mul (1/2:ℝ)), ← integral_add hj (h₀.const_mul B)]
    refine integral_mono_ae (hi.add (h₂.const_mul (1/2:ℝ))) (hj.add (h₀.const_mul B)) ?_
    filter_upwards [S.lower] with E hE
    have hu := mul_le_mul_of_nonneg_right
      (affine (mul_nonneg hh.le (S.nonneg.trans hE)) (mul_nonneg hh.le hc)) (exp_pos (-t*E)).le
    have e₁ : exp (-(t+h)*E) = exp (-(h*E))*exp (-t*E) := by
      rw [← exp_add]; congr 1; ring
    have e₂ : exp (-(t+2*h)*E) = exp (-(h*E))^2*exp (-t*E) := by
      rw [sq,← exp_add,← exp_add]; congr 1; ring
    rw [e₁,e₂]
    dsimp only [A,B,a]
    linarith only [hu]
  have hd := S.pos ht
  have hu := upper (p.block h hh) (p.optimal hh)
  rw [p.unit,one_pow,mul_one,← p.single h hh,← p.twice h hh] at hu
  have hu' : h * p.rate h ≤ A * S.M t + B := by
    rw [Prediction.rate,mul_div_cancel₀ _ hh.ne']
    refine hu.trans ?_
    unfold Feedback.tilted Spectrum.M
    field_simp
    linarith only [he]
  dsimp only [A,B,a] at hu'
  apply le_of_mul_le_mul_left _ hh
  linarith only [hu']

namespace Family

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {S : Sector H} (F : Family S)
  {spacing : ℕ → ℝ} {δ α : ℝ} (p : F.Predictions)

theorem edge_penalty (hd : 0 < δ) (test : F.PredictionTest p spacing δ)
    (small : Tendsto spacing atTop (𝓝 0))
    (scale : ∀ b : ℝ, b < α → ∀ᶠ n in atTop, b ≤ F.κ n * spacing n ^ 2)
    {x : H} (hx : x ∈ F.probes) (h : S.center x ≠ 0) :
    δ + α * (detector S h).edge ^ 2 / 6 ≤ (detector S h).edge := by
  let L := detector S h
  let E := F.read x hx h
  let c := L.edge
  have hc : δ ≤ c := ((F.read x hx h).survives_iff (excited S h)).mp (F.of_prediction p test x hx h)
  have he : 0 < c := hd.trans_le hc
  have live : L.Excited := excited S h
  by_cases ha : 0 < α
  case neg => exact (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ha) (sq_nonneg _)) (by norm_num))).trans hc
  let w := fun n => min α (F.κ n * spacing n ^ 2)
  have hw : Tendsto w atTop (𝓝 α) := by
    refine tendsto_order.mpr ⟨?_,fun b hb => Eventually.of_forall
      fun n => (min_le_left _ _).trans_lt hb⟩
    intro b hb
    obtain ⟨a,hba,ha'⟩ := exists_between hb
    exact (scale a ha').mono fun n hn => lt_min hb (hba.trans_le hn)
  have nk : Tendsto (fun n => w n / 2 - δ * spacing n^2) atTop (𝓝 (α/2)) := by
    have hh := (hw.div_const 2).sub ((small.pow 2).const_mul δ)
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at hh
    exact hh
  have lim : δ*c + α/2*(c^2*c - 2/3*c^3) ≤ c*c := by
    refine le_of_tendsto_of_tendsto_of_frequently
      ((L.mean_limit.const_mul δ).add (((L.mean_limit.const_mul (c^2)).sub_const
        (2/3*c^3)).const_mul (α/2)))
      ((Crossing.edge_limit live).mul L.mean_limit) ?_
    apply (test.2 x hx h).mono
    rintro t ⟨ht,hn⟩
    have ht' : L.cut < t := ht
    have hm := mean_convergence E.refinement ht'
    have hh := ((hm.const_mul (c^2)).sub (((small.mul hm).const_add 1).const_mul (2/3*c^3)))
    simp only [zero_mul,add_zero,mul_one] at hh
    refine le_of_tendsto_of_tendsto_of_frequently
      ((hm.const_mul δ).add (nk.mul hh)) ((E.price_limit live ht').mul hm) ?_
    have pos := hm.eventually_const_lt
      (div_pos (L.moment_pos live ht') (L.pos ht'))
    apply (hn.and_eventually (test.1.and (pos.and (nk.eventually_const_lt (half_pos ha))))).mono
    rintro n ⟨hs,⟨hp,hk⟩,hmn,hnk⟩
    have hh' := (p x hx h n t ht).penalty
      ((E.refinement.cut n).trans_lt ht') hp he.le
    have hi := mul_le_mul_of_nonneg_left hh' (sub_nonneg.mpr hk)
    have bound : w n / 2 - δ * spacing n^2 ≤
        (F.κ n / 2 - δ) * spacing n^2 := by
      linarith only [show w n ≤ F.κ n * spacing n^2 from min_le_right _ _]
    let W := c^2*(E.cutoff n).M t - 2/3*c^3*(1+spacing n*(E.cutoff n).M t)
    have bound' : (w n / 2 - δ * spacing n^2) * W ≤
        (F.κ n / 2 - δ) * ((E.cutoff n).M t - (p x hx h n t ht).rate (spacing n)) := by
      rcases le_total W 0 with hw' | hw'
      · exact (mul_nonpos_of_nonneg_of_nonpos hnk.le hw').trans
          (mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr
            ((p x hx h n t ht).rate_le ((E.refinement.cut n).trans_lt ht') hp)))
      · exact (mul_le_mul_of_nonneg_right bound hw').trans (by rw [mul_assoc]; exact hi)
    dsimp only at hs hmn ⊢
    rw [div_mul_cancel₀ _ hmn.ne',Experiment.net,congrFun (F.common x hx h) n]
    dsimp only [W,E] at bound' ⊢
    linarith only [hs,bound']
  change δ + α*c^2/6 ≤ c
  apply le_of_mul_le_mul_right _ he
  linarith only [lim]

end Family
end YMMassGap.Vacuum

namespace YMMassGap.Final

theorem from_spacing {g : Gauge} {R : Reference g} (Q : Theory R)
    (F : Vacuum.Family Q.sector) (p : F.Predictions)
    {spacing : ℕ → ℝ} {δ α : ℝ} (hd : 0 < δ) (ha : 0 ≤ α)
    (test : F.PredictionTest p spacing δ)
    (small : Tendsto spacing atTop (𝓝 0))
    (scale : ∀ b : ℝ, b < α → ∀ᶠ n in atTop, b ≤ F.κ n * spacing n ^ 2) :
    ∃ m : ℝ, AtMass Q m ∧ δ + α*m^2/6 ≤ m ∧ 2*α*δ ≤ 3 := by
  obtain ⟨m,hm,_⟩ := lower_bound Q (Q.sector.gap_iff_open.mp
    (F.gap_iff.mpr ⟨hd,F.of_prediction p test⟩))
  have hi := ((Vacuum.gap_iff Q.sector F.total).mp
    (Q.sector.gap_iff_open.mpr (show Q.sector.OpenGap m from ⟨hm.1,hm.2.1⟩))).2
  have le : δ + α*m^2/6 ≤ m := by
    apply ((sharp_iff Q).mp hm).2.1
    apply Q.sector.gap_iff_open.mp
    refine (Vacuum.gap_iff Q.sector F.total).mpr ⟨by positivity,?_⟩
    intro x hx h
    have hc := pow_le_pow_left₀ hm.1.le (hi x hx h) 2
    linarith only [F.edge_penalty p hd test small scale hx h, mul_le_mul_of_nonneg_left hc ha]
  exact ⟨m,hm,le,by linarith only [mul_le_mul_of_nonneg_left le ha, sq_nonneg (α*m-3)]⟩

end YMMassGap.Final

namespace YMMassGap.Final

theorem spacing_ceiling {g : Gauge} {R : Reference g} (Q : Theory R)
    (F : Vacuum.Family Q.sector) (p : F.Predictions)
    {spacing : ℕ → ℝ} {δ : ℝ} (hd : 0 < δ)
    (test : F.PredictionTest p spacing δ)
    (small : Tendsto spacing atTop (𝓝 0)) :
    ∀ a : ℝ, 3 < 2*a*δ → ∃ᶠ n in atTop, F.κ n * spacing n ^ 2 < a := by
  intro a ha
  by_contra hf
  have hw := not_frequently.mp hf
  have hp : 0 ≤ a := by
    by_contra! h
    linarith only [ha,mul_neg_of_neg_of_pos h hd]
  obtain ⟨_,_,_,hc⟩ := from_spacing Q F p hd hp test small
    (fun b hb => hw.mono fun _ h => hb.le.trans (le_of_not_gt h))
  exact ha.not_ge hc

end YMMassGap.Final
