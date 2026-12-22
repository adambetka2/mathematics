module

public import MassGap.Vacuum.Recovery
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open Set Real Filter Topology MeasureTheory Gromov.Quantum.Transfer
open YMMassGap.ContinuumTarget YMMassGap.Bending YMMassGap.Response
open scoped RealInnerProductSpace

namespace YMMassGap.Vacuum

section MarkovKrein
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : H →L[ℝ] H} {Ω : H}

theorem loss_markov_krein (B : Block T Ω) {x u : H} (hx : ‖x‖ = 1) (hu : normal T x u)
    (hc₁ : 0 < ⟪x, T x⟫) (hle : ⟪x, T (T x)⟫ ≤ ⟪x, T x⟫) :
    1 - 2 * ⟪x, T x⟫ ^ 2 * ⟪x, T (T x)⟫ / (⟪x, T x⟫ ^ 2 + ⟪x, T (T x)⟫ ^ 2) ≤ loss T x u := by
  set c₁ : ℝ := ⟪x, T x⟫
  set c₂ : ℝ := ⟪x, T (T x)⟫
  have hc₂ : 0 ≤ c₂ := by
    have : c₂ = ‖T x‖ ^ 2 := by rw [← real_inner_self_eq_norm_sq, B.symm]
    rw [this]; positivity
  set lam : ℝ := c₂ / c₁
  have hlam0 : 0 ≤ lam := div_nonneg hc₂ hc₁.le
  have hlam1 : lam ≤ 1 := (div_le_one hc₁).mpr hle
  obtain ⟨R, hR⟩ := Response.solve B
  let v : H := R x
  have hv : v + T (T v) = x := hR x
  have huv : u = T v := by
    refine Response.unique B hu ?_
    have h := congrArg T hv
    rwa [map_add] at h
  let z : H := T v - lam • v
  have hT2z : z + T (T z) = T x - lam • x := by
    have hstep : (T v - lam • v) + T (T (T v - lam • v)) =
        T (v + T (T v)) - lam • (v + T (T v)) := by
      simp only [map_sub, map_add, map_smul, smul_add]
      abel
    rw [← hv]
    exact hstep
  have hpos : 0 ≤ (1 - lam ^ 2) * (‖T z‖ ^ 2 + ‖T (T z)‖ ^ 2) +
      2 * lam * (⟪z, T z⟫ + ⟪T z, T (T z)⟫) := by
    have h1 : 0 ≤ 1 - lam ^ 2 := by nlinarith
    have h2 : 0 ≤ ‖T z‖ ^ 2 + ‖T (T z)‖ ^ 2 := by positivity
    have h3 : 0 ≤ ⟪z, T z⟫ + ⟪T z, T (T z)⟫ := add_nonneg (B.pos z) (B.pos (T z))
    positivity
  have hsq : ‖T z‖ ^ 2 + ‖T (T z)‖ ^ 2 = ⟪z + T (T z), T (T z)⟫ := by
    rw [inner_add_left, ← real_inner_self_eq_norm_sq (T z), ← real_inner_self_eq_norm_sq (T (T z)),
      ← B.symm z (T z)]
  have hlin : ⟪z, T z⟫ + ⟪T z, T (T z)⟫ = ⟪z + T (T z), T z⟫ := by
    rw [inner_add_left, real_inner_comm (T (T z)) (T z)]
  have hform : (1 - lam ^ 2) * (‖T z‖ ^ 2 + ‖T (T z)‖ ^ 2) +
      2 * lam * (⟪z, T z⟫ + ⟪T z, T (T z)⟫) =
      2 * lam ^ 3 * c₁ + (1 - lam ^ 2) * c₂ - (1 + lam ^ 2) ^ 2 * ⟪T x, u⟫ := by
    rw [hsq, hlin, hT2z]
    have hTu : T (T u) = T x - u := eq_sub_of_add_eq' hu
    have hTz : T z = T u - lam • u := by
      dsimp only [z]; rw [map_sub, map_smul, ← huv]
    have hT2z' : T (T z) = (T x - u) - lam • T u := by
      rw [hTz, map_sub, map_smul, hTu]
    have hxu : ⟪x, T u⟫ = ⟪T x, u⟫ := (B.symm x u).symm
    have hTxTu : ⟪T x, T u⟫ = c₁ - ⟪x, u⟫ := by
      rw [B.symm x (T u), hTu, inner_sub_right]
    have hTxT : ⟪T x, T x⟫ = c₂ := by rw [B.symm]
    rw [hT2z', hTz]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hTxT, hxu, hTxTu]
    have hc1' : ⟪x, T x⟫ = c₁ := rfl
    rw [hc1']
    ring
  have hbound : (1 + lam ^ 2) ^ 2 * ⟪T x, u⟫ ≤ 2 * lam ^ 3 * c₁ + (1 - lam ^ 2) * c₂ := by
    linarith only [hpos, hform]
  have hloss : loss T x u = 1 - 2 * ⟪T x, u⟫ := by
    have hn : ‖u‖ ^ 2 + ‖T u‖ ^ 2 = ⟪T x, u⟫ := by
      have h1 := congrArg (fun w => ⟪u, w⟫) (show u + T (T u) = T x from hu)
      rw [inner_add_right, real_inner_self_eq_norm_sq, ← B.symm u (T u),
        real_inner_self_eq_norm_sq, real_inner_comm (T x) u] at h1
      exact h1
    rw [loss, hx, one_pow]
    linarith only [hn]
  rw [hloss]
  have h1lam : 0 < (1 + lam ^ 2) ^ 2 := by positivity
  have hsimp : (2 * lam ^ 3 * c₁ + (1 - lam ^ 2) * c₂) / (1 + lam ^ 2) ^ 2 =
      c₁ ^ 2 * c₂ / (c₁ ^ 2 + c₂ ^ 2) := by
    dsimp only [lam]
    field_simp
    ring
  have hinner : ⟪T x, u⟫ ≤ c₁ ^ 2 * c₂ / (c₁ ^ 2 + c₂ ^ 2) := by
    rw [← hsimp, le_div_iff₀ h1lam, mul_comm]
    exact hbound
  have hmul2 : 2 * ⟪T x, u⟫ ≤ 2 * c₁ ^ 2 * c₂ / (c₁ ^ 2 + c₂ ^ 2) := by
    have := mul_le_mul_of_nonneg_left hinner (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [this, show 2 * (c₁ ^ 2 * c₂ / (c₁ ^ 2 + c₂ ^ 2)) =
      2 * c₁ ^ 2 * c₂ / (c₁ ^ 2 + c₂ ^ 2) by ring]
  linarith only [hmul2]

end MarkovKrein

section SpectrumBounds

theorem spectrum_D_anti (S : Spectrum) {t s : ℝ} (ht : S.cut < t) (hts : t ≤ s) :
    S.D s ≤ S.D t := by
  unfold Spectrum.D
  refine integral_mono_ae (S.finite s (ht.trans_le hts)) (S.finite t ht) ?_
  filter_upwards [S.lower] with E hE
  exact exp_le_exp.mpr (by nlinarith [S.nonneg.trans hE])

theorem tilted_pos (S : Spectrum) {t h : ℝ} (ht : S.cut < t) (hh : 0 < h) :
    0 < Feedback.tilted S t h :=
  div_pos (S.pos (by linarith)) (S.pos ht)

theorem tilted_le_one (S : Spectrum) {t h : ℝ} (ht : S.cut < t) (hh : 0 < h) :
    Feedback.tilted S t h ≤ 1 := by
  rw [Feedback.tilted, div_le_one (S.pos ht)]
  exact spectrum_D_anti S ht (by linarith)

theorem tilted_twice_le (S : Spectrum) {t h : ℝ} (ht : S.cut < t) (hh : 0 < h) :
    Feedback.tilted S t (2 * h) ≤ Feedback.tilted S t h := by
  apply div_le_div_of_nonneg_right _ (S.pos ht).le
  exact spectrum_D_anti S (by linarith) (by linarith)

theorem tilted_sq_le_twice (S : Spectrum) {t h : ℝ} (ht : S.cut < t) (hh : 0 < h) :
    Feedback.tilted S t h ^ 2 ≤ Feedback.tilted S t (2 * h) := by
  have hd := S.pos ht
  set c := Feedback.tilted S t h
  have h0 := S.finite t ht
  have h1 := S.finite (t + h) (by linarith)
  have h2 := S.finite (t + 2 * h) (by linarith)
  have hint : 0 ≤ c ^ 2 * S.D t - 2 * c * S.D (t + h) + S.D (t + 2 * h) := by
    unfold Spectrum.D
    have hi1 : Integrable (fun E => c ^ 2 * exp (-t * E) - 2 * c * exp (-(t + h) * E)) S.μ :=
      (h0.const_mul (c ^ 2)).sub (h1.const_mul (2 * c))
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (h0.const_mul (c ^ 2)) (h1.const_mul (2 * c)),
      ← integral_add hi1 h2]
    refine integral_nonneg_of_ae ?_
    filter_upwards [S.lower] with E _
    have e1 : exp (-(t + h) * E) = exp (-(h * E)) * exp (-t * E) := by
      rw [← exp_add]; congr 1; ring
    have e2 : exp (-(t + 2 * h) * E) = exp (-(h * E)) ^ 2 * exp (-t * E) := by
      rw [sq, ← exp_add, ← exp_add]; congr 1; ring
    change 0 ≤ c ^ 2 * exp (-t * E) - 2 * c * exp (-(t + h) * E) + exp (-(t + 2 * h) * E)
    rw [e1, e2]
    have hsq : 0 ≤ (c - exp (-(h * E))) ^ 2 * exp (-t * E) := by positivity
    linarith only [hsq]
  have hcD : c * S.D t = S.D (t + h) := div_mul_cancel₀ _ hd.ne'
  have hdiff : c ^ 2 * S.D t - 2 * c * S.D (t + h) + S.D (t + 2 * h) =
      S.D (t + 2 * h) - c ^ 2 * S.D t := by
    rw [← hcD]; ring
  rw [hdiff] at hint
  rw [Feedback.tilted, le_div_iff₀ hd]
  linarith only [hint]

private theorem exp_quad_lower {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ 1 - exp (-u) := by
  let f : ℝ → ℝ := fun x => 1 - exp (-x) - (x - x ^ 2 / 2)
  have hd (x : ℝ) : HasDerivAt f (exp (-x) - 1 + x) x := by
    have d := hasDerivAt_id' x
    have e := d.neg.exp
    have h := ((hasDerivAt_const x (1 : ℝ)).sub e).sub (d.sub ((d.pow 2).div_const 2))
    convert h using 1
    simp only [Pi.neg_apply]
    ring
  have mono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt) ?_
    intro x _
    linarith only [add_one_le_exp (-x)]
  have h := mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
  simp [f] at h
  linarith only [h]

private theorem exp_diff_lower {u : ℝ} (hu : 0 ≤ u) :
    u - 3 / 2 * u ^ 2 ≤ exp (-u) - exp (-u) ^ 2 := by
  let g : ℝ → ℝ := fun x => exp (-x) - exp (-x) ^ 2 - (x - 3 / 2 * x ^ 2)
  let g' : ℝ → ℝ := fun x => -exp (-x) + 2 * exp (-x) ^ 2 - 1 + 3 * x
  have hg (x : ℝ) : HasDerivAt g (g' x) x := by
    have d := hasDerivAt_id' x
    have e := d.neg.exp
    have h := (e.sub (e.pow 2)).sub (d.sub ((d.pow 2).const_mul (3 / 2)))
    convert h using 1
    simp only [g', Pi.neg_apply]
    ring
  have hg' (x : ℝ) : HasDerivAt g' (exp (-x) - 4 * exp (-x) ^ 2 + 3) x := by
    have d := hasDerivAt_id' x
    have e := d.neg.exp
    have h := ((e.neg.add ((e.pow 2).const_mul 2)).sub_const 1).add (d.const_mul 3)
    convert h using 1
    simp only [Pi.neg_apply]
    ring
  have mono' : MonotoneOn g' (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hg' x).continuousAt.continuousWithinAt)
      (fun x _ => (hg' x).hasDerivWithinAt) ?_
    intro x hx
    have hle : exp (-x) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (interior_subset hx))
    have hpos : 0 < exp (-x) := exp_pos _
    nlinarith only [hle, hpos]
  have mono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hg x).continuousAt.continuousWithinAt)
      (fun x _ => (hg x).hasDerivWithinAt) ?_
    intro x hx
    have h0 := mono' (mem_Ici.mpr le_rfl) (mem_Ici.mpr (interior_subset hx)) (interior_subset hx)
    simp [g'] at h0
    linarith only [h0]
  have h := mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
  simp [g] at h
  linarith only [h]

private theorem one_sub_tilted_ge (S : Spectrum) {t h : ℝ} (ht : S.cut < t) (hh : 0 < h) :
    h * S.M t - h ^ 2 / 2 * (second S t / S.D t) ≤ 1 - Feedback.tilted S t h := by
  have hd := S.pos ht
  have h0 := S.finite t ht
  have h1 := S.finite (t + h) (by linarith)
  have h2 := (second_deriv S ht).1
  have hint : h * S.N t - h ^ 2 / 2 * second S t ≤ S.D t - S.D (t + h) := by
    unfold Spectrum.D Spectrum.N second
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((S.moment ht).const_mul h) (h2.const_mul (h ^ 2 / 2)),
      ← integral_sub h0 h1]
    refine integral_mono_ae (((S.moment ht).const_mul h).sub (h2.const_mul (h ^ 2 / 2)))
      (h0.sub h1) ?_
    filter_upwards [S.lower] with E hE
    have hu := mul_le_mul_of_nonneg_right
      (exp_quad_lower (mul_nonneg hh.le (S.nonneg.trans hE))) (exp_pos (-t * E)).le
    have e1 : exp (-(t + h) * E) = exp (-(h * E)) * exp (-t * E) := by
      rw [← exp_add]; congr 1; ring
    change h * (E * exp (-t * E)) - h ^ 2 / 2 * (E * (E * exp (-t * E))) ≤
      exp (-t * E) - exp (-(t + h) * E)
    rw [e1]
    linarith only [hu]
  unfold Feedback.tilted Spectrum.M
  field_simp
  linarith only [hint]

private theorem tilted_diff_ge (S : Spectrum) {t h : ℝ} (ht : S.cut < t) (hh : 0 < h) :
    h * S.M t - 3 / 2 * h ^ 2 * (second S t / S.D t) ≤
      Feedback.tilted S t h - Feedback.tilted S t (2 * h) := by
  have hd := S.pos ht
  have h1 := S.finite (t + h) (by linarith)
  have h2 := S.finite (t + 2 * h) (by linarith)
  have hs := (second_deriv S ht).1
  have hint : h * S.N t - 3 / 2 * h ^ 2 * second S t ≤ S.D (t + h) - S.D (t + 2 * h) := by
    unfold Spectrum.D Spectrum.N second
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((S.moment ht).const_mul h) (hs.const_mul (3 / 2 * h ^ 2)),
      ← integral_sub h1 h2]
    refine integral_mono_ae (((S.moment ht).const_mul h).sub (hs.const_mul (3 / 2 * h ^ 2)))
      (h1.sub h2) ?_
    filter_upwards [S.lower] with E hE
    have hu := mul_le_mul_of_nonneg_right
      (exp_diff_lower (mul_nonneg hh.le (S.nonneg.trans hE))) (exp_pos (-t * E)).le
    have e1 : exp (-(t + h) * E) = exp (-(h * E)) * exp (-t * E) := by
      rw [← exp_add]; congr 1; ring
    have e2 : exp (-(t + 2 * h) * E) = exp (-(h * E)) ^ 2 * exp (-t * E) := by
      rw [sq, ← exp_add, ← exp_add]; congr 1; ring
    change h * (E * exp (-t * E)) - 3 / 2 * h ^ 2 * (E * (E * exp (-t * E))) ≤
      exp (-(t + h) * E) - exp (-(t + 2 * h) * E)
    rw [e1, e2]
    linarith only [hu]
  unfold Feedback.tilted Spectrum.M
  field_simp
  rw [mul_comm h 2]
  linarith only [hint]

private theorem one_sub_tilted_le (S : Spectrum) {t h : ℝ} (ht : S.cut < t) (hh : 0 < h) :
    1 - Feedback.tilted S t h ≤ h * S.M t := by
  have hd := S.pos ht
  have h0 := S.finite t ht
  have h1 := S.finite (t + h) (by linarith)
  have hint : S.D t - S.D (t + h) ≤ h * S.N t := by
    unfold Spectrum.D Spectrum.N
    rw [← integral_const_mul, ← integral_sub h0 h1]
    refine integral_mono_ae (h0.sub h1) ((S.moment ht).const_mul h) ?_
    filter_upwards [S.lower] with E hE
    have hu := mul_le_mul_of_nonneg_right
      (show 1 - exp (-(h * E)) ≤ h * E by linarith only [add_one_le_exp (-(h * E))])
      (exp_pos (-t * E)).le
    have e1 : exp (-(t + h) * E) = exp (-(h * E)) * exp (-t * E) := by
      rw [← exp_add]; congr 1; ring
    change exp (-t * E) - exp (-(t + h) * E) ≤ h * (E * exp (-t * E))
    rw [e1]
    linarith only [hu]
  unfold Feedback.tilted Spectrum.M
  field_simp
  linarith only [hint]

def variance (S : Spectrum) (t : ℝ) : ℝ :=
  second S t / S.D t - S.M t ^ 2

theorem variance_limit (S : Spectrum) :
    Tendsto (fun t => variance S t) atTop (𝓝 0) := by
  have h := (second_limit S).sub (S.mean_limit.pow 2)
  simpa only [variance, sub_self] using h

theorem variance_refine {S : Spectrum} {A : ℕ → Spectrum} (R : Refinement A S)
    {t : ℝ} (ht : S.cut < t) :
    Tendsto (fun n => variance (A n) t) atTop (𝓝 (variance S t)) :=
  (square_convergence R ht).sub ((mean_convergence R ht).pow 2)

end SpectrumBounds

namespace Prediction

theorem incoherent_lower {S : Spectrum} {t h : ℝ} (p : Prediction S t)
    (ht : S.cut < t) (hh : 0 < h) :
    (1 - 2 * Feedback.tilted S t h ^ 2 * Feedback.tilted S t (2 * h) /
      (Feedback.tilted S t h ^ 2 + Feedback.tilted S t (2 * h) ^ 2)) / h ≤ p.rate h := by
  have hc₁ : 0 < ⟪p.x, p.U h p.x⟫ := by
    rw [← p.single h hh]; exact tilted_pos S ht hh
  have hle : ⟪p.x, p.U h (p.U h p.x)⟫ ≤ ⟪p.x, p.U h p.x⟫ := by
    rw [← p.single h hh, ← p.twice h hh]; exact tilted_twice_le S ht hh
  have hmk := loss_markov_krein (p.block h hh) p.unit (p.optimal hh) hc₁ hle
  rw [← p.single h hh, ← p.twice h hh] at hmk
  exact div_le_div_of_nonneg_right hmk hh.le

theorem incoherent_recovery {S : Spectrum} {t h : ℝ} (p : Prediction S t)
    (ht : S.cut < t) (hh : 0 < h) :
    S.M t - p.rate h ≤
      h / 2 * variance S t + h ^ 2 / 2 * (S.M t ^ 3 + 3 * S.M t * (second S t / S.D t)) := by
  set c₁ := Feedback.tilted S t h
  set c₂ := Feedback.tilted S t (2 * h)
  set M := S.M t
  set M₂ := second S t / S.D t
  have hc₁p : 0 < c₁ := tilted_pos S ht hh
  have hc₂p : 0 < c₂ := tilted_pos S ht (by positivity)
  have hc₁1 : c₁ ≤ 1 := tilted_le_one S ht hh
  have hc₂1 : c₂ ≤ 1 := tilted_le_one S ht (by positivity)
  have hM0 : 0 ≤ M := S.nonneg.trans (S.le_mean ht)
  have hM₂0 : 0 ≤ M₂ := div_nonneg (integral_nonneg_of_ae (S.lower.mono fun E hE => by
    have := S.nonneg.trans hE; positivity)) (S.pos ht).le
  have hlow := p.incoherent_lower ht hh
  have hsplit : 1 - 2 * c₁ ^ 2 * c₂ / (c₁ ^ 2 + c₂ ^ 2) =
      (1 - c₁) + c₁ * (c₁ - c₂) ^ 2 / (c₁ ^ 2 + c₂ ^ 2) := by
    have hden : c₁ ^ 2 + c₂ ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hquad : h ^ 2 / 2 * M ^ 2 - h ^ 3 / 2 * (M ^ 3 + 3 * M * M₂) ≤
      c₁ * (c₁ - c₂) ^ 2 / (c₁ ^ 2 + c₂ ^ 2) := by
    by_cases hsmall : h * M ≤ 1 ∧ 3 / 2 * h * M₂ ≤ M
    · have hc1 : 1 - h * M ≤ c₁ := by linarith only [one_sub_tilted_le S ht hh]
      have hcd : h * M - 3 / 2 * h ^ 2 * M₂ ≤ c₁ - c₂ := tilted_diff_ge S ht hh
      have hcd0 : 0 ≤ h * M - 3 / 2 * h ^ 2 * M₂ := by nlinarith only [hsmall.2, hh]
      have hsq : h ^ 2 * M ^ 2 - 3 * h ^ 3 * M * M₂ ≤ (c₁ - c₂) ^ 2 := by
        have h1 := pow_le_pow_left₀ hcd0 hcd 2
        nlinarith only [h1, sq_nonneg (3 / 2 * h ^ 2 * M₂)]
      have hden2 : c₁ ^ 2 + c₂ ^ 2 ≤ 2 := by nlinarith only [hc₁1, hc₂1, hc₁p, hc₂p]
      have hfrac : c₁ / 2 * (c₁ - c₂) ^ 2 ≤ c₁ * (c₁ - c₂) ^ 2 / (c₁ ^ 2 + c₂ ^ 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < c₁ ^ 2 + c₂ ^ 2),
          div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have hnn : 0 ≤ c₁ * (c₁ - c₂) ^ 2 := by positivity
        nlinarith only [hden2, hnn]
      have h1m : 0 ≤ 1 - h * M := by linarith only [hsmall.1]
      have hmul : (1 - h * M) / 2 * (h ^ 2 * M ^ 2 - 3 * h ^ 3 * M * M₂) ≤
          c₁ / 2 * (c₁ - c₂) ^ 2 := by
        by_cases hneg : h ^ 2 * M ^ 2 - 3 * h ^ 3 * M * M₂ ≤ 0
        · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg).trans (by positivity)
        · push Not at hneg
          have h1 := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hc1 (by norm_num : (0 : ℝ) ≤ 2)) hneg.le
          have h2 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ c₁ / 2)
          exact h1.trans h2
      have hexp : h ^ 2 / 2 * M ^ 2 - h ^ 3 / 2 * (M ^ 3 + 3 * M * M₂) ≤
          (1 - h * M) / 2 * (h ^ 2 * M ^ 2 - 3 * h ^ 3 * M * M₂) := by
        nlinarith only [show 0 ≤ h ^ 4 * M ^ 2 * M₂ by positivity]
      exact hexp.trans (hmul.trans hfrac)
    · have hnonpos : h ^ 2 / 2 * M ^ 2 - h ^ 3 / 2 * (M ^ 3 + 3 * M * M₂) ≤ 0 := by
        rw [not_and_or] at hsmall
        rcases hsmall with h1 | h2
        · push Not at h1
          have : M ^ 2 ≤ h * M ^ 3 := by nlinarith only [h1, hM0, sq_nonneg M]
          nlinarith only [this, show 0 ≤ h * M * M₂ by positivity, sq_nonneg h, hh]
        · push Not at h2
          have : M ^ 2 ≤ 3 * h * M * M₂ := by nlinarith only [h2, hM0, hh, hM₂0]
          nlinarith only [this, show 0 ≤ h * M ^ 3 by positivity, sq_nonneg h, hh]
      exact hnonpos.trans (by positivity)
  have h1 := one_sub_tilted_ge S ht hh
  have hcomb : h * M - h ^ 2 / 2 * (M₂ - M ^ 2) - h ^ 3 / 2 * (M ^ 3 + 3 * M * M₂) ≤
      h * p.rate h := by
    have hr := (div_le_iff₀ hh).mp hlow
    rw [mul_comm (p.rate h) h] at hr
    rw [hsplit] at hr
    linarith only [hr, h1, hquad]
  unfold variance
  apply le_of_mul_le_mul_left _ hh
  linarith only [hcomb]

abbrev R3 := EuclideanSpace ℝ (Fin 3)

def eb (i : Fin 3) : R3 := WithLp.toLp 2 (Pi.single i (1 : ℝ))

theorem eb_norm (i : Fin 3) : ‖eb i‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin 3, ‖(eb i) j‖ ^ 2 = 1 := by
    fin_cases i <;> simp [eb]
  rw [hsum, Real.sqrt_one]

theorem eb_inner (i j : Fin 3) : ⟪eb i, eb j⟫ = if i = j then 1 else 0 := by
  rw [PiLp.inner_apply]
  fin_cases i <;> fin_cases j <;> simp [eb]

def extremalV (S : Spectrum) (t h : ℝ) : R3 :=
  if 0 < h then
    Real.sqrt (Feedback.tilted S t h ^ 2 / Feedback.tilted S t (2 * h)) • eb 1 +
      Real.sqrt (1 - Feedback.tilted S t h ^ 2 / Feedback.tilted S t (2 * h)) • eb 2
  else eb 1

def extremalU (S : Spectrum) (t h : ℝ) : R3 →L[ℝ] R3 :=
  if 0 < h then
    (innerSL ℝ (eb 0)).smulRight (eb 0) +
      (Feedback.tilted S t (2 * h) / Feedback.tilted S t h) •
        (innerSL ℝ (extremalV S t h)).smulRight (extremalV S t h)
  else ContinuousLinearMap.id ℝ R3

def extremal (S : Spectrum) (t : ℝ) (ht : S.cut < t) : Prediction S t := by
  let c1 : ℝ → ℝ := fun h => Feedback.tilted S t h
  let c2 : ℝ → ℝ := fun h => Feedback.tilted S t (2 * h)
  let v : ℝ → R3 := extremalV S t
  let U : ℝ → R3 →L[ℝ] R3 := extremalU S t
  have he0 : ‖eb 0‖ = 1 := eb_norm 0
  have he1 : ‖eb 1‖ = 1 := eb_norm 1
  have he2 : ‖eb 2‖ = 1 := eb_norm 2
  have h01 : ⟪eb 0, eb 1⟫ = 0 := by simp [eb_inner]
  have h02 : ⟪eb 0, eb 2⟫ = 0 := by simp [eb_inner]
  have h12 : ⟪eb 1, eb 2⟫ = 0 := by simp [eb_inner]
  have hv_orth (h : ℝ) (hh : 0 < h) : ⟪eb 0, v h⟫ = 0 := by
    simp [v, extremalV, hh, inner_add_right, real_inner_smul_right, h01, h02]
  have hv_norm (h : ℝ) (hh : 0 < h) : ‖v h‖ ^ 2 = 1 := by
    have hp0 : 0 ≤ c1 h ^ 2 / c2 h := div_nonneg (sq_nonneg _) (tilted_pos S ht (by positivity)).le
    have hp1 : c1 h ^ 2 / c2 h ≤ 1 :=
      (div_le_one (tilted_pos S ht (by positivity))).mpr (tilted_sq_le_twice S ht hh)
    simp only [v, extremalV, hh, ↓reduceIte, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), he1, he2, mul_one,
      real_inner_smul_left, real_inner_smul_right, h12, mul_zero]
    change (Real.sqrt (c1 h ^ 2 / c2 h)) ^ 2 + 0 + (Real.sqrt (1 - c1 h ^ 2 / c2 h)) ^ 2 = 1
    rw [Real.sq_sqrt hp0, Real.sq_sqrt (sub_nonneg.mpr hp1)]
    ring
  have hv_e1 (h : ℝ) (hh : 0 < h) : ⟪eb 1, v h⟫ = Real.sqrt (c1 h ^ 2 / c2 h) := by
    simp [v, extremalV, c1, c2, hh, inner_add_right, real_inner_smul_right, he1, h12]
  have hU_apply (h : ℝ) (hh : 0 < h) (w : R3) :
      U h w = ⟪eb 0, w⟫ • eb 0 + (c2 h / c1 h * ⟪v h, w⟫) • v h := by
    simp [U, extremalU, v, c1, c2, hh, ContinuousLinearMap.smulRight_apply, mul_smul]
  refine
    { H := R3
      Ω := eb 0
      x := eb 1
      unit := he1
      U := U
      block := ?_
      single := ?_
      twice := ?_ }
  · intro h hh
    have hlam0 : 0 ≤ c2 h / c1 h :=
      div_nonneg (tilted_pos S ht (by positivity)).le (tilted_pos S ht hh).le
    have hlam1 : c2 h / c1 h ≤ 1 :=
      (div_le_one (tilted_pos S ht hh)).mpr (tilted_twice_le S ht hh)
    refine ⟨he0, ?_, ?_, ?_, ?_⟩
    · rw [hU_apply h hh (eb 0), real_inner_self_eq_norm_sq, he0, one_pow, one_smul,
        real_inner_comm (eb 0) (v h), hv_orth h hh, mul_zero, zero_smul, add_zero]
    · intro w z
      rw [hU_apply h hh w, hU_apply h hh z, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (eb 0) w, real_inner_comm (v h) w]
      ring
    · intro w
      rw [hU_apply h hh w, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (eb 0) w, real_inner_comm (v h) w]
      nlinarith [sq_nonneg ⟪eb 0, w⟫, sq_nonneg ⟪v h, w⟫, hlam0]
    · intro w
      rw [hU_apply h hh w, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (eb 0) w, real_inner_comm (v h) w]
      have hbessel : ⟪eb 0, w⟫ ^ 2 + ⟪v h, w⟫ ^ 2 ≤ ‖w‖ ^ 2 := by
        have hnn : 0 ≤ ‖w - ⟪eb 0, w⟫ • eb 0 - ⟪v h, w⟫ • v h‖ ^ 2 := sq_nonneg _
        rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
          norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, he0, one_pow, mul_one, hv_norm h hh,
          mul_one, hv_orth h hh, real_inner_comm (eb 0) w, real_inner_comm (v h) w] at hnn
        linarith only [hnn]
      nlinarith only [hbessel, sq_nonneg ⟪v h, w⟫, hlam1]
  · intro h hh
    have hc1p := tilted_pos S ht hh
    have hc2p := tilted_pos S ht (show 0 < 2 * h by positivity)
    have hp0 : 0 ≤ c1 h ^ 2 / c2 h := by positivity
    rw [hU_apply h hh (eb 1), inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (eb 0) (eb 1), h01, mul_zero, zero_add,
      real_inner_comm (eb 1) (v h), hv_e1 h hh,
      show c2 h / c1 h * Real.sqrt (c1 h ^ 2 / c2 h) * Real.sqrt (c1 h ^ 2 / c2 h) =
        c2 h / c1 h * (Real.sqrt (c1 h ^ 2 / c2 h)) ^ 2 by ring,
      Real.sq_sqrt hp0]
    dsimp only [c1, c2]
    field_simp
  · intro h hh
    have hc1p := tilted_pos S ht hh
    have hc2p := tilted_pos S ht (show 0 < 2 * h by positivity)
    have hp0 : 0 ≤ c1 h ^ 2 / c2 h := by positivity
    have hUe1 : U h (eb 1) = (c2 h / c1 h * Real.sqrt (c1 h ^ 2 / c2 h)) • v h := by
      rw [hU_apply h hh (eb 1), h01, zero_smul, zero_add, real_inner_comm (eb 1) (v h), hv_e1 h hh]
    have hUv : U h (v h) = (c2 h / c1 h) • v h := by
      rw [hU_apply h hh (v h), hv_orth h hh, zero_smul, zero_add,
        real_inner_self_eq_norm_sq, hv_norm h hh, mul_one]
    rw [hUe1, map_smul, hUv, smul_smul, real_inner_smul_right, hv_e1 h hh]
    have hsq := Real.mul_self_sqrt hp0
    dsimp only [c1, c2] at hsq hc1p hc2p ⊢
    calc Feedback.tilted S t (2 * h) =
        (Feedback.tilted S t (2 * h) / Feedback.tilted S t h) ^ 2 *
          (Feedback.tilted S t h ^ 2 / Feedback.tilted S t (2 * h)) := by field_simp
      _ = (Feedback.tilted S t (2 * h) / Feedback.tilted S t h) ^ 2 *
          (Real.sqrt (Feedback.tilted S t h ^ 2 / Feedback.tilted S t (2 * h)) *
            Real.sqrt (Feedback.tilted S t h ^ 2 / Feedback.tilted S t (2 * h))) := by rw [hsq]
      _ = _ := by ring

theorem extremal_rate (S : Spectrum) {t h : ℝ} (ht : S.cut < t) (hh : 0 < h) :
    (extremal S t ht).rate h =
      (1 - 2 * Feedback.tilted S t h ^ 2 * Feedback.tilted S t (2 * h) /
        (Feedback.tilted S t h ^ 2 + Feedback.tilted S t (2 * h) ^ 2)) / h := by
  set p := extremal S t ht
  set c₁ := Feedback.tilted S t h
  set c₂ := Feedback.tilted S t (2 * h)
  have hc₁ : 0 < c₁ := tilted_pos S ht hh
  have hc₂ : 0 < c₂ := tilted_pos S ht (by positivity)
  apply le_antisymm _ (p.incoherent_lower ht hh)
  let a : ℝ := c₁ ^ 2 / (c₁ ^ 2 + c₂ ^ 2)
  have h1 : p.rate h ≤ Response.loss (p.U h) p.x (a • p.U h p.x) / h :=
    p.minimum hh _
  refine h1.trans (div_le_div_of_nonneg_right ?_ hh.le)
  have hU3 : p.U h (p.U h (p.U h p.x)) = (c₂ / c₁) ^ 2 • p.U h p.x := by
    let vh : R3 := extremalV S t h
    have h01 : ⟪eb 0, eb 1⟫ = 0 := by simp [eb_inner]
    have h02 : ⟪eb 0, eb 2⟫ = 0 := by simp [eb_inner]
    have h12 : ⟪eb 1, eb 2⟫ = 0 := by simp [eb_inner]
    have hv_orth : ⟪eb 0, vh⟫ = 0 := by
      simp [vh, extremalV, hh, inner_add_right, real_inner_smul_right, h01, h02]
    have hp0 : 0 ≤ c₁ ^ 2 / c₂ := by positivity
    have hp1 : c₁ ^ 2 / c₂ ≤ 1 := (div_le_one hc₂).mpr (tilted_sq_le_twice S ht hh)
    have hv_norm : ‖vh‖ ^ 2 = 1 := by
      simp only [vh, extremalV, hh, ↓reduceIte, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), eb_norm 1, eb_norm 2, mul_one,
        real_inner_smul_left, real_inner_smul_right, h12, mul_zero]
      change (Real.sqrt (c₁ ^ 2 / c₂)) ^ 2 + 0 + (Real.sqrt (1 - c₁ ^ 2 / c₂)) ^ 2 = 1
      rw [Real.sq_sqrt hp0, Real.sq_sqrt (sub_nonneg.mpr hp1)]
      ring
    have hU_apply (w : R3) : extremalU S t h w = ⟪eb 0, w⟫ • eb 0 + (c₂ / c₁ * ⟪vh, w⟫) • vh := by
      simp [extremalU, vh, c₁, c₂, hh, ContinuousLinearMap.smulRight_apply, mul_smul]
    have hUx : extremalU S t h (eb 1) = (c₂ / c₁ * ⟪vh, eb 1⟫) • vh := by
      rw [hU_apply (eb 1), h01, zero_smul, zero_add]
    have hUvh : extremalU S t h vh = (c₂ / c₁) • vh := by
      rw [hU_apply vh, hv_orth, zero_smul, zero_add, real_inner_self_eq_norm_sq, hv_norm, mul_one]
    change extremalU S t h (extremalU S t h (extremalU S t h (eb 1))) =
      (c₂ / c₁) ^ 2 • extremalU S t h (eb 1)
    rw [hUx, map_smul, hUvh, map_smul, map_smul, hUvh, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  have hnorm : Response.normal (p.U h) p.x (a • p.U h p.x) := by
    unfold Response.normal
    rw [map_smul, map_smul, hU3, smul_smul, ← add_smul]
    have ha : a + a * (c₂ / c₁) ^ 2 = 1 := by
      dsimp only [a]; field_simp
    rw [ha, one_smul]
  have hloss : Response.loss (p.U h) p.x (a • p.U h p.x) = 1 - 2 * ⟪p.U h p.x, a • p.U h p.x⟫ := by
    have hn : ‖a • p.U h p.x‖ ^ 2 + ‖p.U h (a • p.U h p.x)‖ ^ 2 = ⟪p.U h p.x, a • p.U h p.x⟫ := by
      have hB := p.block h hh
      have hq := congrArg (fun w => ⟪a • p.U h p.x, w⟫) hnorm
      rw [inner_add_right, real_inner_self_eq_norm_sq, ← hB.symm _ (p.U h _),
        real_inner_self_eq_norm_sq, real_inner_comm (p.U h p.x) (a • p.U h p.x)] at hq
      exact hq
    rw [Response.loss, p.unit, one_pow]
    linarith only [hn]
  rw [hloss, real_inner_smul_right, (p.block h hh).symm, ← p.twice h hh]
  dsimp only [a, c₁, c₂]
  apply le_of_eq
  ring

end Prediction

namespace Family

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {S : Sector H} (F : Family S) (p : F.Predictions)
  {s : ℕ → ℝ} {δ : ℝ}

theorem incoherent_recover (hd : 0 < δ) {B : ℝ}
    (allowed : ∀ᶠ n in atTop, 0 < s n ∧ δ ≤ F.κ n / 2)
    (small : Tendsto s atTop (𝓝 0))
    (linear : ∃ᶠ n in atTop, F.κ n * s n ≤ B)
    (edges : ∀ x ∈ F.probes, ∀ h : S.center x ≠ 0, δ < (detector S h).edge) :
    F.PredictionTest p s δ := by
  refine ⟨allowed, ?_⟩
  intro x hx h
  let L := detector S h
  let E := F.read x hx h
  let c := L.edge
  have hlt_c : δ < c := edges x hx h
  have hc : 0 < c := hd.trans hlt_c
  have hstrict : δ * c + B / 2 * (0 / 2) < c ^ 2 := by
    nlinarith only [hlt_c, hc]
  have hlim_lhs : Tendsto (fun t => δ * L.M t + B / 2 * (variance L t / 2))
      atTop (𝓝 (δ * c + B / 2 * (0 / 2))) :=
    (L.mean_limit.const_mul δ).add (((variance_limit L).div_const 2).const_mul (B / 2))
  have hlt := hlim_lhs.eventually_lt (second_limit L) hstrict
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop L.cut, hlt] with t ht hlt_t
  have ht0 : 0 < t := L.cut_nonneg.trans_lt ht
  refine ⟨ht0, ?_⟩
  let R : ℕ → ℝ := fun n =>
    δ * (E.cutoff n).M t +
      B / 2 * (variance (E.cutoff n) t / 2 +
        s n / 2 * ((E.cutoff n).M t ^ 3 + 3 * (E.cutoff n).M t *
          (second (E.cutoff n) t / (E.cutoff n).D t)))
  have hR_lim : Tendsto R atTop (𝓝 (δ * L.M t + B / 2 * (variance L t / 2))) := by
    have hrem : Tendsto (fun n => s n / 2 * ((E.cutoff n).M t ^ 3 +
        3 * (E.cutoff n).M t * (second (E.cutoff n) t / (E.cutoff n).D t))) atTop (𝓝 0) := by
      have hcube := ((mean_convergence E.refinement ht).pow 3).add
        (((mean_convergence E.refinement ht).const_mul 3).mul (square_convergence E.refinement ht))
      simpa only [zero_div, zero_mul] using (small.div_const 2).mul hcube
    have harg := ((variance_refine E.refinement ht).div_const 2).add hrem
    simpa only [add_zero] using ((mean_convergence E.refinement ht).const_mul δ).add
      (harg.const_mul (B / 2))
  have happrox := hR_lim.eventually_lt (E.net_limit ht) hlt_t
  apply (linear.and_eventually (allowed.and happrox)).mono
  rintro n ⟨hlin, ⟨hp, hk⟩, hn⟩
  let P := p x hx h n t ht0
  have hc_cut : (E.cutoff n).cut < t := (E.refinement.cut n).trans_lt ht
  have hup := P.incoherent_recovery hc_cut hp
  have hlo := P.rate_le hc_cut hp
  have hvar_nonneg : 0 ≤ variance (E.cutoff n) t / 2 +
      s n / 2 * ((E.cutoff n).M t ^ 3 + 3 * (E.cutoff n).M t *
        (second (E.cutoff n) t / (E.cutoff n).D t)) := by
    have h1 : 0 ≤ s n * (variance (E.cutoff n) t / 2 +
        s n / 2 * ((E.cutoff n).M t ^ 3 + 3 * (E.cutoff n).M t *
          (second (E.cutoff n) t / (E.cutoff n).D t))) := by
      have : (E.cutoff n).M t - P.rate (s n) ≥ 0 := sub_nonneg.mpr hlo
      linarith only [hup, this]
    exact nonneg_of_mul_nonneg_right h1 hp
  have hsize : (F.κ n / 2 - δ) * s n ≤ B / 2 := by
    linarith only [hlin, mul_nonneg hd.le hp.le]
  have hcost : (F.κ n / 2 - δ) * ((E.cutoff n).M t - P.rate (s n)) ≤
      B / 2 * (variance (E.cutoff n) t / 2 +
        s n / 2 * ((E.cutoff n).M t ^ 3 + 3 * (E.cutoff n).M t *
          (second (E.cutoff n) t / (E.cutoff n).D t))) := by
    have h1 := mul_le_mul_of_nonneg_left hup (sub_nonneg.mpr hk)
    have h2 : (F.κ n / 2 - δ) * (s n / 2 * variance (E.cutoff n) t +
        s n ^ 2 / 2 * ((E.cutoff n).M t ^ 3 + 3 * (E.cutoff n).M t *
          (second (E.cutoff n) t / (E.cutoff n).D t))) =
        ((F.κ n / 2 - δ) * s n) * (variance (E.cutoff n) t / 2 +
          s n / 2 * ((E.cutoff n).M t ^ 3 + 3 * (E.cutoff n).M t *
            (second (E.cutoff n) t / (E.cutoff n).D t))) := by ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hsize hvar_nonneg)
  dsimp only [R, E, Experiment.net, L, P] at hn hcost ⊢
  rw [congrFun (F.common x hx h) n] at hn
  linarith only [hcost, hn]

theorem incoherent_subcritical_iff (hd : 0 < δ)
    (allowed : ∀ᶠ n in atTop, 0 < s n ∧ δ ≤ F.κ n / 2)
    (small : Tendsto s atTop (𝓝 0))
    (linear : ∃ B : ℝ, ∃ᶠ n in atTop, F.κ n * s n ≤ B) :
    S.OpenGap δ ↔ ∀ r : ℝ, 0 < r → r < δ → F.PredictionTest p s r := by
  constructor
  · intro hgap r hr hrd
    obtain ⟨B, hB⟩ := linear
    have hB' : ∃ᶠ n in atTop, F.κ n * s n ≤ max B 0 :=
      hB.mono fun n hn => hn.trans (le_max_left _ _)
    have hedges := ((Vacuum.gap_iff S F.total).mp (S.gap_iff_open.mpr hgap)).2
    refine F.incoherent_recover p hr (allowed.mono fun _ h => ⟨h.1, hrd.le.trans h.2⟩)
      small hB' ?_
    intro x hx h
    exact hrd.trans_le (hedges x hx h)
  · intro htest
    have hedges : ∀ x ∈ F.probes, ∀ h : S.center x ≠ 0, δ ≤ (detector S h).edge := by
      intro x hx h
      by_contra! hlt
      obtain ⟨r, hr, hrd⟩ := exists_between (max_lt hd hlt)
      obtain ⟨hr0, hre⟩ := max_lt_iff.mp hr
      have hsurv := F.of_prediction p (htest r hr0 hrd) x hx h
      have hle := ((F.read x hx h).survives_iff (excited S h)).mp hsurv
      exact hre.not_ge hle
    exact S.gap_iff_open.mp ((Vacuum.gap_iff S F.total).mpr ⟨hd, hedges⟩)

theorem incoherent_failure
    (small : Tendsto s atTop (𝓝 0))
    (superlinear : Tendsto (fun n => F.κ n * s n) atTop atTop)
    {x₀ : H} (hx₀ : x₀ ∈ F.probes) (h₀ : S.center x₀ ≠ 0)
    (hvar : ∀ t : ℝ, 0 < t → 0 < variance (detector S h₀) t) :
    ∃ p : F.Predictions, ∀ δ : ℝ, 0 < δ → ¬ F.PredictionTest p s δ := by
  refine ⟨fun x hx h n t ht =>
    Prediction.extremal ((F.read x hx h).cutoff n) t (((F.read x hx h).refinement.cut n).trans_lt ht), ?_⟩
  intro δ hδ test
  let L := detector S h₀
  let E := F.read x₀ hx₀ h₀
  obtain ⟨t, ht, hn⟩ := (test.2 x₀ hx₀ h₀).exists
  have htc : L.cut < t := ht
  have hvt : 0 < variance L t := hvar t ht
  have hM_lim := mean_convergence E.refinement htc
  have hD_lim := E.refinement.corr t htc
  have hD_pos := L.pos htc
  have h1_bound : ∀ {u : ℝ}, 0 ≤ u → u ^ 2 / 2 * exp (-u) ≤ u - (1 - exp (-u)) := by
    intro u hu
    let g : ℝ → ℝ := fun x => x - (1 - exp (-x)) - x ^ 2 / 2 * exp (-x)
    have hg (x : ℝ) : HasDerivAt g (1 - (1 + x - x ^ 2 / 2) * exp (-x)) x := by
      have d := hasDerivAt_id' x
      have e : HasDerivAt (fun y : ℝ => exp (-y)) (-exp (-x)) x := by
        simpa [Function.comp_def] using d.neg.exp
      have h1 := d.sub ((hasDerivAt_const x (1 : ℝ)).sub e)
      have h2 := ((d.pow 2).div_const 2).mul e
      convert h1.sub h2 using 1
      simp only [Pi.pow_apply]
      ring
    have mono : MonotoneOn g (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun x _ => (hg x).continuousAt.continuousWithinAt)
        (fun x _ => (hg x).hasDerivWithinAt) ?_
      intro x hx
      have h1 : 1 + x - x ^ 2 / 2 ≤ exp x := by
        linarith only [add_one_le_exp x, sq_nonneg x]
      have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (-x)).le
      rw [← exp_add, add_neg_cancel, exp_zero] at h2
      linarith only [h2]
    have h := mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
    simp [g] at h
    linarith only [h]

  have hseq_dom : Tendsto (fun k : ℕ => second L (t + 1 / ((k + 1 : ℕ) : ℝ))) atTop (𝓝 (second L t)) := by
    refine tendsto_integral_of_dominated_convergence (fun E => E * (E * exp (-t * E)))
      (fun k => (show Continuous (fun E => E * (E * exp (-(t + 1 / ((k + 1 : ℕ) : ℝ)) * E))) by
        fun_prop).aestronglyMeasurable)
      (second_deriv L ht).1 ?_ ?_
    · intro k
      filter_upwards [L.lower] with E hE
      have hE0 := L.nonneg.trans hE
      have hk : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (by nlinarith only [hk, hE0])) hE0) hE0
    · filter_upwards [L.lower] with E _
      have htseq : Tendsto (fun k : ℕ => t + 1 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 t) := by
        have h0 : Tendsto (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        simpa only [add_zero] using tendsto_const_nhds.add h0
      have hc : Continuous (fun u : ℝ => E * (E * exp (-u * E))) := by fun_prop
      exact hc.continuousAt.tendsto.comp htseq
  have hvar_seq : Tendsto (fun k : ℕ => second L (t + 1 / ((k + 1 : ℕ) : ℝ)) / L.D t - L.M t ^ 2)
      atTop (𝓝 (variance L t)) :=
    (hseq_dom.div_const (L.D t)).sub_const (L.M t ^ 2)
  obtain ⟨k₀, hk₀⟩ := (hvar_seq.eventually_const_lt (half_lt_self hvt)).exists
  let ε : ℝ := 1 / ((k₀ + 1 : ℕ) : ℝ)
  have hε : 0 < ε := by positivity
  have hsec_eps : variance L t / 2 < second L (t + ε) / L.D t - L.M t ^ 2 := hk₀
  have hsec_n_lim : Tendsto (fun n => second (E.cutoff n) (t + ε) / (E.cutoff n).D t)
      atTop (𝓝 (second L (t + ε) / L.D t)) :=
    (second_convergence E.refinement (show L.cut < t + ε by linarith only [htc, hε])).div
      hD_lim hD_pos.ne'
  have hc2_lim : Tendsto (fun n => 1 - 2 * s n * (E.cutoff n).M t) atTop (𝓝 1) := by
    have h0 := (small.const_mul (2 : ℝ)).mul hM_lim
    simpa only [mul_zero, zero_mul, sub_zero] using tendsto_const_nhds.sub h0
  have hpen_lim : Tendsto (fun n =>
      second (E.cutoff n) (t + ε) / (E.cutoff n).D t / 2 -
        (E.cutoff n).M t ^ 2 / (2 * (1 - 2 * s n * (E.cutoff n).M t) ^ 2))
      atTop (𝓝 ((second L (t + ε) / L.D t - L.M t ^ 2) / 2)) := by
    have h1 := hsec_n_lim.div_const 2
    have h2 := (hM_lim.pow 2).div ((hc2_lim.pow 2).const_mul 2) (by norm_num)
    have hsub := h1.sub h2
    convert hsub using 2
    ring
  have hpen_ev : ∀ᶠ n in atTop, variance L t / 4 <
      second (E.cutoff n) (t + ε) / (E.cutoff n).D t / 2 -
        (E.cutoff n).M t ^ 2 / (2 * (1 - 2 * s n * (E.cutoff n).M t) ^ 2) :=
    hpen_lim.eventually_const_lt (by linarith only [hsec_eps])
  have hc2_pos : ∀ᶠ n in atTop, 0 < 1 - 2 * s n * (E.cutoff n).M t :=
    hc2_lim.eventually_const_lt zero_lt_one
  have hs_small : ∀ᶠ n in atTop, s n ≤ ε :=
    (small.eventually_lt_const hε).mono fun _ h => h.le
  have hbig : Tendsto (fun n => (F.κ n / 2 - δ) * s n) atTop atTop := by
    have h1 : Tendsto (fun n => F.κ n * s n / 2) atTop atTop :=
      superlinear.atTop_div_const (by norm_num : (0 : ℝ) < 2)
    have h2 : Tendsto (fun n => δ * s n) atTop (𝓝 0) := by
      simpa only [mul_zero] using small.const_mul δ
    have h3 : Tendsto (fun n => F.κ n * s n / 2 - δ * s n) atTop atTop := by
      rw [tendsto_atTop]
      intro b
      filter_upwards [h1.eventually_ge_atTop (b + 1), h2.eventually_lt_const zero_lt_one] with n hn1 hn2
      linarith only [hn1, hn2]
    exact h3.congr fun n => by ring
  let Mbound := second L t / L.D t + 1
  have hnet_ev : ∀ᶠ n in atTop, E.net n t < Mbound :=
    (E.net_limit ht).eventually_lt_const (lt_add_one _)
  have hbig_ev : ∀ᶠ n in atTop, Mbound / (variance L t / 4) < (F.κ n / 2 - δ) * s n :=
    hbig.eventually_gt_atTop _
  have hall : ∀ᶠ n in atTop,
      ¬ (0 ≤ E.split.bend n t + E.split.vacuum n t +
        (F.κ n / 2 - δ) *
          (Prediction.extremal (E.cutoff n) t ((E.refinement.cut n).trans_lt ht)).rate (s n)) := by
    filter_upwards [test.1, hs_small, hc2_pos, hpen_ev, hnet_ev, hbig_ev] with
      n ⟨hp, hk⟩ hse hc2p hpen hnet hbg
    let Sn := E.cutoff n
    have hct : Sn.cut < t := (E.refinement.cut n).trans_lt ht
    have hrate := Prediction.extremal_rate Sn hct hp
    set c₁ := Feedback.tilted Sn t (s n)
    set c₂ := Feedback.tilted Sn t (2 * s n)
    have hc₁1 : c₁ ≤ 1 := tilted_le_one Sn hct hp
    have hc₂le : c₂ ≤ c₁ := tilted_twice_le Sn hct hp
    have hc₂p' : 0 < c₂ := tilted_pos Sn hct (by positivity)
    have hsub1 : (s n) ^ 2 / 2 * (second Sn (t + ε) / Sn.D t) ≤ s n * Sn.M t - (1 - c₁) := by
      have hd := Sn.pos hct
      have hsec_mono : second Sn (t + ε) ≤ second Sn (t + s n) :=
        second_anti Sn (by linarith) (by linarith)
      have hint : (s n) ^ 2 / 2 * second Sn (t + s n) ≤ s n * Sn.N t - (Sn.D t - Sn.D (t + s n)) := by
        have h0 := Sn.finite t hct
        have h1 := Sn.finite (t + s n) (by linarith)
        have h2 := (second_deriv Sn (show Sn.cut < t + s n by linarith)).1
        unfold Spectrum.D Spectrum.N second
        erw [← integral_const_mul, ← integral_const_mul, ← integral_sub h0 h1,
          ← integral_sub ((Sn.moment hct).const_mul (s n)) (h0.sub h1)]
        refine integral_mono_ae (h2.const_mul ((s n) ^ 2 / 2))
          (((Sn.moment hct).const_mul (s n)).sub (h0.sub h1)) ?_
        filter_upwards [Sn.lower] with E hE
        have hu := mul_le_mul_of_nonneg_right
          (h1_bound (mul_nonneg hp.le (Sn.nonneg.trans hE))) (exp_pos (-t * E)).le
        have e1 : exp (-(t + s n) * E) = exp (-(s n * E)) * exp (-t * E) := by
          rw [← exp_add]; congr 1; ring
        change (s n) ^ 2 / 2 * (E * (E * exp (-(t + s n) * E))) ≤
          s n * (E * exp (-t * E)) - (exp (-t * E) - exp (-(t + s n) * E))
        rw [e1]
        linarith only [hu]
      have hdiv := div_le_div_of_nonneg_right (le_trans
        (mul_le_mul_of_nonneg_left hsec_mono (by positivity)) hint) hd.le
      have hrw : (s n * Sn.N t - (Sn.D t - Sn.D (t + s n))) / Sn.D t = s n * Sn.M t - (1 - c₁) := by
        unfold Spectrum.M c₁ Feedback.tilted
        field_simp
      rw [hrw] at hdiv
      linarith only [hdiv, show (s n) ^ 2 / 2 * second Sn (t + ε) / Sn.D t =
        (s n) ^ 2 / 2 * (second Sn (t + ε) / Sn.D t) by ring]
    have hdiff_le : c₁ - c₂ ≤ s n * Sn.M t := by
      have hd := Sn.pos hct
      have h1' := Sn.finite (t + s n) (by linarith)
      have h2' := Sn.finite (t + 2 * s n) (by linarith)
      have hint : Sn.D (t + s n) - Sn.D (t + 2 * s n) ≤ s n * Sn.N t := by
        unfold Spectrum.D Spectrum.N
        rw [← integral_const_mul, ← integral_sub h1' h2']
        refine integral_mono_ae (h1'.sub h2') ((Sn.moment hct).const_mul (s n)) ?_
        filter_upwards [Sn.lower] with E hE
        have hE0 := Sn.nonneg.trans hE
        have he1 : exp (-(t + s n) * E) = exp (-(s n * E)) * exp (-t * E) := by
          rw [← exp_add]; congr 1; ring
        have he2 : exp (-(t + 2 * s n) * E) = exp (-(s n * E)) ^ 2 * exp (-t * E) := by
          rw [sq, ← exp_add, ← exp_add]; congr 1; ring
        have hle1 : exp (-(s n * E)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
        have hle2 : 1 - exp (-(s n * E)) ≤ s n * E := by linarith only [add_one_le_exp (-(s n * E))]
        have hle3 : exp (-(s n * E)) * (1 - exp (-(s n * E))) ≤ s n * E := by
          have hnn : 0 ≤ 1 - exp (-(s n * E)) := sub_nonneg.mpr hle1
          nlinarith only [hle1, hle2, hnn]
        have hu := mul_le_mul_of_nonneg_right hle3 (exp_pos (-t * E)).le
        change exp (-(t + s n) * E) - exp (-(t + 2 * s n) * E) ≤ s n * (E * exp (-t * E))
        rw [he1, he2]
        linarith only [hu]
      unfold c₁ c₂ Feedback.tilted Spectrum.M
      field_simp
      rw [mul_comm (s n) 2]
      linarith only [hint]
    have hc2_ge : 1 - 2 * s n * Sn.M t ≤ c₂ := by
      have := one_sub_tilted_le Sn hct (by positivity : 0 < 2 * s n)
      linarith only [this]
    have hden_ge : 2 * (1 - 2 * s n * Sn.M t) ^ 2 ≤ c₁ ^ 2 + c₂ ^ 2 := by
      have hsq1 : (1 - 2 * s n * Sn.M t) ^ 2 ≤ c₂ ^ 2 := pow_le_pow_left₀ hc2p.le hc2_ge 2
      have hsq2 : c₂ ^ 2 ≤ c₁ ^ 2 := pow_le_pow_left₀ hc₂p'.le hc₂le 2
      linarith only [hsq1, hsq2]
    have hterm_le : c₁ * (c₁ - c₂) ^ 2 / (c₁ ^ 2 + c₂ ^ 2) ≤
        (s n * Sn.M t) ^ 2 / (2 * (1 - 2 * s n * Sn.M t) ^ 2) := by
      have hnum : c₁ * (c₁ - c₂) ^ 2 ≤ (s n * Sn.M t) ^ 2 := by
        have hcd0 : 0 ≤ c₁ - c₂ := sub_nonneg.mpr hc₂le
        have hsq : (c₁ - c₂) ^ 2 ≤ (s n * Sn.M t) ^ 2 := pow_le_pow_left₀ hcd0 hdiff_le 2
        nlinarith only [hc₁1, hsq, sq_nonneg (c₁ - c₂)]
      have hd1 : 0 < 2 * (1 - 2 * s n * Sn.M t) ^ 2 := by positivity
      have hd2 : 0 < c₁ ^ 2 + c₂ ^ 2 := by positivity
      exact (div_le_div_of_nonneg_right hnum hd2.le).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) hd1 hden_ge)
    have hsplit : 1 - 2 * c₁ ^ 2 * c₂ / (c₁ ^ 2 + c₂ ^ 2) =
        (1 - c₁) + c₁ * (c₁ - c₂) ^ 2 / (c₁ ^ 2 + c₂ ^ 2) := by
      have hden : c₁ ^ 2 + c₂ ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    have hgap_n : s n * (variance L t / 4) < Sn.M t -
        (Prediction.extremal Sn t hct).rate (s n) := by
      rw [hrate, lt_sub_iff_add_lt]
      apply lt_of_mul_lt_mul_left _ hp.le
      rw [mul_add, mul_div_cancel₀ _ hp.ne', hsplit]
      have hpen' : s n ^ 2 * (variance L t / 4) <
          s n ^ 2 / 2 * (second Sn (t + ε) / Sn.D t) -
            (s n * Sn.M t) ^ 2 / (2 * (1 - 2 * s n * Sn.M t) ^ 2) := by
        have hm := mul_lt_mul_of_pos_left hpen (sq_pos_of_pos hp)
        convert hm using 1
        ring
      linarith only [hpen', hsub1, hterm_le]
    have hcost_big : Mbound < (F.κ n / 2 - δ) * (Sn.M t -
        (Prediction.extremal Sn t hct).rate (s n)) := by
      have hv4 : 0 < variance L t / 4 := by positivity
      have h1 : Mbound < ((F.κ n / 2 - δ) * s n) * (variance L t / 4) := by
        rwa [div_lt_iff₀ hv4] at hbg
      have h2 : ((F.κ n / 2 - δ) * s n) * (variance L t / 4) ≤
          (F.κ n / 2 - δ) * (Sn.M t - (Prediction.extremal Sn t hct).rate (s n)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hgap_n.le (sub_nonneg.mpr hk)
      exact h1.trans_le h2
    have hM0 : 0 ≤ Sn.M t := Sn.nonneg.trans (Sn.le_mean hct)
    have hnet' : E.split.bend n t + F.κ n / 2 * Sn.M t + E.split.vacuum n t < Mbound := by
      dsimp only [E, Experiment.net, Sn] at hnet ⊢
      rwa [congrFun (F.common x₀ hx₀ h₀) n] at hnet
    have hdM : 0 ≤ δ * Sn.M t := mul_nonneg hδ.le hM0
    linarith only [hnet', hcost_big, hdM]
  exact (hn.and_eventually hall).exists.elim fun _ h => h.2 h.1

end Family

section Counterexample

private abbrev C3 := EuclideanSpace ℂ (Fin 3)

private def ceb (i : Fin 3) : C3 := WithLp.toLp 2 (Pi.single i (1 : ℂ))

private theorem ceb_norm (i : Fin 3) : ‖ceb i‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin 3, ‖(ceb i) j‖ ^ 2 = 1 := by
    fin_cases i <;> simp [ceb, Fin.sum_univ_three]
  rw [hsum, Real.sqrt_one]

private def p0 : ContinuumTarget.X := 0
private def p1 : ContinuumTarget.X := fun i => if i = 0 then 1 else 0
private def p2 : ContinuumTarget.X := fun i => if i = 0 then 2 else 0

private def twoLevelU (a : ContinuumTarget.X) : C3 ≃ₗᵢ[ℂ] C3 :=
  let φ : C3 →ₗ[ℂ] C3 :=
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin 3 =>
        match i with
        | 0 => v 0
        | 1 => Complex.exp (Complex.I * (a 0 : ℂ)) * v 1
        | 2 => Complex.exp (Complex.I * ((2 * a 0 : ℝ) : ℂ)) * v 2)
      map_add' := by intro x y; ext i; fin_cases i <;> simp [mul_add]
      map_smul' := by intro c x; ext i; fin_cases i <;> simp [mul_left_comm] }
  let φinv : C3 →ₗ[ℂ] C3 :=
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin 3 =>
        match i with
        | 0 => v 0
        | 1 => Complex.exp (-(Complex.I * (a 0 : ℂ))) * v 1
        | 2 => Complex.exp (-(Complex.I * ((2 * a 0 : ℝ) : ℂ))) * v 2)
      map_add' := by intro x y; ext i; fin_cases i <;> simp [mul_add]
      map_smul' := by intro c x; ext i; fin_cases i <;> simp [mul_left_comm] }
  { toLinearEquiv := LinearEquiv.ofLinearMap φ φinv
      (by ext v i; fin_cases i <;> simp [φ, φinv, ← mul_assoc, ← Complex.exp_add])
      (by ext v i; fin_cases i <;> simp [φ, φinv, ← mul_assoc, ← Complex.exp_add])
    norm_map' := by
      intro v
      have h1 : ‖Complex.exp (Complex.I * (a 0 : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (a 0)
      have h2 : ‖Complex.exp (Complex.I * ((2 * a 0 : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (2 * a 0)
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simp only [Fin.sum_univ_three, LinearEquiv.coe_ofLinearMap, φ, LinearMap.coe_mk,
        AddHom.coe_mk, norm_mul, h1, h2, one_mul] }

private def twoLevelT (t : ℝ) : C3 →L[ℂ] C3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin 3 =>
        match i with
        | 0 => v 0
        | 1 => ((Real.exp (-t) : ℝ) : ℂ) * v 1
        | 2 => ((Real.exp (-2 * t) : ℝ) : ℂ) * v 2)
      map_add' := by intro x y; ext i; fin_cases i <;> simp [mul_add]
      map_smul' := by intro c x; ext i; fin_cases i <;> simp [mul_left_comm] }

private def twoLevelLaw (v : C3) : Measure ContinuumTarget.X :=
  ENNReal.ofReal (‖v 0‖ ^ 2) • Measure.dirac p0 +
  ENNReal.ofReal (‖v 1‖ ^ 2) • Measure.dirac p1 +
  ENNReal.ofReal (‖v 2‖ ^ 2) • Measure.dirac p2

private theorem twoLevelLaw_finite (v : C3) : IsFiniteMeasure (twoLevelLaw v) := by
  have : IsFiniteMeasure (ENNReal.ofReal (‖v 0‖ ^ 2) • Measure.dirac p0) :=
    ⟨by simp⟩
  have : IsFiniteMeasure (ENNReal.ofReal (‖v 1‖ ^ 2) • Measure.dirac p1) :=
    ⟨by simp⟩
  have : IsFiniteMeasure (ENNReal.ofReal (‖v 2‖ ^ 2) • Measure.dirac p2) :=
    ⟨by simp⟩
  unfold twoLevelLaw
  infer_instance

private theorem dirac_smul_ae {α : Type*} [MeasurableSpace α] {P : α → Prop} {q : α}
    (c : ENNReal) (hmeas : MeasurableSet {x | P x}) (hq : P q) :
    ∀ᵐ x ∂(c • Measure.dirac q), P x := by
  rw [ae_iff]
  change (c • Measure.dirac q) {x | P x}ᶜ = 0
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas.compl,
    Set.indicator_of_notMem (show q ∉ {x | P x}ᶜ from fun h => h hq), mul_zero]

private theorem add_ae_of {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {P : α → Prop}
    (hμ : ∀ᵐ x ∂μ, P x) (hν : ∀ᵐ x ∂ν, P x) : ∀ᵐ x ∂(μ + ν), P x := by
  rw [ae_iff] at hμ hν ⊢
  simp [hμ, hν]

private def twoLevelSector : Sector C3 where
  Ω := ceb 0
  unit := ceb_norm 0
  U := twoLevelU
  u_zero := by intro x; ext i; fin_cases i <;> simp [twoLevelU]
  u_add := by
    intro a b x; ext i; fin_cases i
    · simp [twoLevelU]
    · simp only [twoLevelU, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_ofLinearMap,
        LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Pi.add_apply, Complex.ofReal_add]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; ring
    · simp only [twoLevelU, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_ofLinearMap,
        LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Pi.add_apply, Complex.ofReal_add]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
  u_cont := by
    intro x
    have hc : Continuous (fun a : ContinuumTarget.X => fun i : Fin 3 =>
        match i with
        | 0 => x 0
        | 1 => Complex.exp (Complex.I * (a 0 : ℂ)) * x 1
        | 2 => Complex.exp (Complex.I * ((2 * a 0 : ℝ) : ℂ)) * x 2) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · change Continuous fun a : ContinuumTarget.X => Complex.exp (Complex.I * (a 0 : ℂ)) * x 1
        fun_prop
      · change Continuous fun a : ContinuumTarget.X =>
          Complex.exp (Complex.I * ((2 * a 0 : ℝ) : ℂ)) * x 2
        fun_prop
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp hc
  u_vac := by
    intro a; ext i; fin_cases i <;> simp [twoLevelU, ceb]
  law := twoLevelLaw
  finite := twoLevelLaw_finite
  cone := by
    intro v
    have h0 : ContinuumTarget.Forward p0 := ⟨le_rfl, by simp [ContinuumTarget.mink, p0]⟩
    have h1 : ContinuumTarget.Forward p1 :=
      ⟨by norm_num [p1], by simp [ContinuumTarget.mink, ContinuumTarget.sign, p1]⟩
    have h2 : ContinuumTarget.Forward p2 :=
      ⟨by norm_num [p2], by simp [ContinuumTarget.mink, ContinuumTarget.sign, p2]⟩
    have hmf : MeasurableSet {p : ContinuumTarget.X | ContinuumTarget.Forward p} := by
      have hc : Continuous (fun p : ContinuumTarget.X => ContinuumTarget.mink p p) := by
        unfold ContinuumTarget.mink; fun_prop
      exact (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
        (measurableSet_le measurable_const hc.measurable)
    unfold twoLevelLaw
    exact add_ae_of (add_ae_of (dirac_smul_ae _ hmf h0) (dirac_smul_ae _ hmf h1))
      (dirac_smul_ae _ hmf h2)
  atom := by
    intro v
    have hp0 : p0 ∈ {p : ContinuumTarget.X | p 0 = 0} := rfl
    have hp1 : p1 ∉ {p : ContinuumTarget.X | p 0 = 0} := by simp [p1]
    have hp2 : p2 ∉ {p : ContinuumTarget.X | p 0 = 0} := by simp [p2]
    have hmeas : MeasurableSet {p : ContinuumTarget.X | p 0 = 0} :=
      measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
    have hinner : inner ℂ (ceb 0) v = v 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [ceb]
    rw [hinner]
    unfold twoLevelLaw
    simp only [Measure.real, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ hmeas, Set.indicator_of_mem hp0,
      Set.indicator_of_notMem hp1, Set.indicator_of_notMem hp2, Pi.one_apply, mul_one, mul_zero,
      add_zero, ENNReal.toReal_ofReal (sq_nonneg _)]
  fourier := by
    intro v a
    have hm0 : ContinuumTarget.mink p0 a = 0 := by simp [ContinuumTarget.mink, p0]
    have hm1 : ContinuumTarget.mink p1 a = a 0 := by
      simp [ContinuumTarget.mink, ContinuumTarget.sign, p1]
    have hm2 : ContinuumTarget.mink p2 a = 2 * a 0 := by
      simp [ContinuumTarget.mink, ContinuumTarget.sign, p2]
    have hd (q : ContinuumTarget.X) (c : ENNReal) (hc : c ≠ ⊤) :
        Integrable (fun p : ContinuumTarget.X =>
          Complex.exp (Complex.I * (ContinuumTarget.mink p a : ℂ))) (c • Measure.dirac q) :=
      (integrable_dirac (by simp)).smul_measure hc
    have h0 := hd p0 (ENNReal.ofReal (‖v 0‖ ^ 2)) ENNReal.ofReal_ne_top
    have h1 := hd p1 (ENNReal.ofReal (‖v 1‖ ^ 2)) ENNReal.ofReal_ne_top
    have h2 := hd p2 (ENNReal.ofReal (‖v 2‖ ^ 2)) ENNReal.ofReal_ne_top
    unfold twoLevelLaw
    rw [integral_add_measure (h0.add_measure h1) h2, integral_add_measure h0 h1,
      integral_smul_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, integral_dirac, hm0, hm1, hm2]
    simp only [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, PiLp.inner_apply,
      RCLike.inner_apply, Fin.sum_univ_three, twoLevelU, LinearIsometryEquiv.coe_mk,
      LinearEquiv.coe_ofLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one]
    have hnorm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [hnorm]
    ring
  T := twoLevelT
  t_zero := by ext v i; fin_cases i <;> simp [twoLevelT]
  t_add := by
    intro s t _ _
    ext v i; fin_cases i
    · simp [twoLevelT]
    · simp only [twoLevelT, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 3; ring
    · simp only [twoLevelT, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 3; ring
  t_cont := by
    intro v
    apply Continuous.continuousOn
    have hc : Continuous (fun t : ℝ => fun i : Fin 3 =>
        match i with
        | 0 => v 0
        | 1 => ((Real.exp (-t) : ℝ) : ℂ) * v 1
        | 2 => ((Real.exp (-2 * t) : ℝ) : ℂ) * v 2) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · change Continuous fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ) * v 1; fun_prop
      · change Continuous fun t : ℝ => ((Real.exp (-2 * t) : ℝ) : ℂ) * v 2; fun_prop
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp hc
  t_vac := by
    intro t _; ext i; fin_cases i <;> simp [twoLevelT, ceb]
  t_symm := by
    intro t _ x y
    simp only [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three, twoLevelT,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, map_mul,
      Complex.conj_ofReal]
    ring
  laplace := by
    intro v t _
    have hd (q : ContinuumTarget.X) (c : ENNReal) (hc : c ≠ ⊤) :
        Integrable (fun p : ContinuumTarget.X => Real.exp (-p 0 * t)) (c • Measure.dirac q) :=
      (integrable_dirac (by simp)).smul_measure hc
    have h0 := hd p0 (ENNReal.ofReal (‖v 0‖ ^ 2)) ENNReal.ofReal_ne_top
    have h1 := hd p1 (ENNReal.ofReal (‖v 1‖ ^ 2)) ENNReal.ofReal_ne_top
    have h2 := hd p2 (ENNReal.ofReal (‖v 2‖ ^ 2)) ENNReal.ofReal_ne_top
    unfold twoLevelLaw
    rw [integral_add_measure (h0.add_measure h1) h2, integral_add_measure h0 h1,
      integral_smul_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, integral_dirac]
    simp only [p0, p1, p2, Pi.zero_apply, ↓reduceIte, neg_zero, zero_mul, Real.exp_zero,
      neg_mul, one_mul, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, PiLp.inner_apply,
      RCLike.inner_apply, Fin.sum_univ_three, twoLevelT, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Complex.add_re]
    have hre (z : ℂ) : (z * (starRingEnd ℂ) z).re = ‖z‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hre' (r : ℝ) (z : ℂ) : ((r : ℂ) * z * (starRingEnd ℂ) z).re = r * ‖z‖ ^ 2 := by
      rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre]
    rw [hre (v 0), hre' (Real.exp (-t)) (v 1), hre' (Real.exp (-(2 * t))) (v 2)]
    ring

theorem incoherent_subcritical_false :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (S : Sector H) (F : Family S) (p : F.Predictions) (s : ℕ → ℝ),
      S.OpenGap 1 ∧
      (∀ᶠ n in atTop, 0 < s n ∧ 1 ≤ F.κ n / 2) ∧
      Tendsto F.κ atTop atTop ∧
      Tendsto s atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, F.κ n * s n ^ 2 < ε) ∧
      ∀ δ : ℝ, 0 < δ → ¬ F.PredictionTest p s δ := by
  let S := twoLevelSector
  let κ : ℕ → ℝ := fun n => ((n + 2 : ℕ) : ℝ) ^ 4
  let s : ℕ → ℝ := fun n => 1 / ((n + 2 : ℕ) : ℝ) ^ 3
  let F : Family S :=
    { probes := Set.univ
      total := by
        rw [Submodule.span_univ]
        exact dense_univ
      κ := κ
      read := fun x _ hx =>
        let L := detector S hx
        { cutoff := fun _ => L
          κ := κ
          refinement := ⟨fun _ => le_rfl, fun _ _ => tendsto_const_nhds⟩
          split :=
            { bend := fun _ t => second L t / L.D t
              vacuum := fun n t => -(κ n / 2) * L.M t
              bend_nonneg := fun _ t ht =>
                div_nonneg (integral_nonneg_of_ae (L.lower.mono fun E hE => by
                  have := L.nonneg.trans hE; positivity)) (L.pos ht).le
              balance := fun _ _ _ => by ring } }
      common := fun _ _ _ => rfl }
  have hgap : S.OpenGap 1 := by
    refine ⟨zero_lt_one, ?_⟩
    intro x
    have hp0 : p0 ∉ {p : ContinuumTarget.X | 0 < p 0 ∧ p 0 < 1} := by simp [p0]
    have hp1 : p1 ∉ {p : ContinuumTarget.X | 0 < p 0 ∧ p 0 < 1} := by simp [p1]
    have hp2 : p2 ∉ {p : ContinuumTarget.X | 0 < p 0 ∧ p 0 < 1} := by norm_num [p2]
    have hmeas : MeasurableSet {p : ContinuumTarget.X | 0 < p 0 ∧ p 0 < 1} :=
      (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
        (measurableSet_lt (measurable_pi_apply 0) measurable_const)
    change twoLevelLaw x {p | 0 < p 0 ∧ p 0 < 1} = 0
    unfold twoLevelLaw
    simp [Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem hp0,
      Set.indicator_of_notMem hp1, Set.indicator_of_notMem hp2]
  have hcast_top : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hκ_top : Tendsto F.κ atTop atTop := by
    change Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ 4) atTop atTop
    exact (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hcast_top
  have hs_small : Tendsto s atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ 3) atTop (𝓝 0)
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hcast_top)
  have hsuper : Tendsto (fun n => F.κ n * s n) atTop atTop := by
    have heq : (fun n => F.κ n * s n) = (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) := by
      funext n
      dsimp only [F, κ, s]
      have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      field_simp
    rw [heq]
    exact hcast_top
  have hcheap : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, F.κ n * s n ^ 2 < ε := by
    intro ε hε
    have hlim : Tendsto (fun n => F.κ n * s n ^ 2) atTop (𝓝 0) := by
      have heq : (fun n => F.κ n * s n ^ 2) = (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ 2) := by
        funext n
        dsimp only [F, κ, s]
        have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
        field_simp
      rw [heq]
      exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hcast_top)
    exact (hlim.eventually_lt_const hε).frequently
  have hallow : ∀ᶠ n in atTop, 0 < s n ∧ 1 ≤ F.κ n / 2 := by
    refine Eventually.of_forall fun n => ?_
    have h2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + 2 by omega)
    constructor
    · dsimp only [s]; positivity
    · dsimp only [F, κ]
      have hpow : (2 : ℝ) ^ 4 ≤ ((n + 2 : ℕ) : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
      linarith only [hpow]
  let x₀ : C3 := ceb 1 + ceb 2
  have hx₀_orth : inner ℂ S.Ω x₀ = 0 := by
    change inner ℂ (ceb 0) (ceb 1 + ceb 2) = 0
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [ceb]
  have hx₀_center : S.center x₀ = x₀ := by
    simp [Sector.center, hx₀_orth]
  have hx₀_ne : S.center x₀ ≠ 0 := by
    rw [hx₀_center]
    intro h
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    simp [x₀, ceb] at h1
  have hvar : ∀ t : ℝ, 0 < t → 0 < variance (detector S hx₀_ne) t := by
    intro t ht
    let L := detector S hx₀_ne
    have hlaw_x₀ : S.law (S.center x₀) = Measure.dirac p1 + Measure.dirac p2 := by
      rw [hx₀_center]
      have h0 : x₀ 0 = 0 := by simp [x₀, ceb]
      have h1 : x₀ 1 = 1 := by simp [x₀, ceb]
      have h2 : x₀ 2 = 1 := by simp [x₀, ceb]
      simp [S, twoLevelSector, twoLevelLaw, h0, h1, h2]
    have hLμ : L.μ = Measure.dirac (1 : ℝ) + Measure.dirac (2 : ℝ) := by
      change (S.law (S.center x₀)).map (fun p => p 0) = _
      rw [hlaw_x₀, Measure.map_add,
        Measure.map_dirac' (measurable_pi_apply 0) p1,
        Measure.map_dirac' (measurable_pi_apply 0) p2]
      · simp [p1, p2]
      · exact measurable_pi_apply 0
    have hint_dirac (f : ℝ → ℝ) :
        (∫ E, f E ∂L.μ) = f 1 + f 2 := by
      rw [hLμ, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
        integral_dirac, integral_dirac]
    have hD : L.D t = exp (-t) + exp (-2 * t) := by
      change (∫ E, exp (-t * E) ∂L.μ) = _
      rw [hint_dirac]
      congr 1 <;> ring_nf
    have hN : L.N t = exp (-t) + 2 * exp (-2 * t) := by
      change (∫ E, E * exp (-t * E) ∂L.μ) = _
      rw [hint_dirac]
      ring_nf
    have hS2 : second L t = exp (-t) + 4 * exp (-2 * t) := by
      change (∫ E, E * (E * exp (-t * E)) ∂L.μ) = _
      rw [hint_dirac]
      ring_nf
    have he1 : 0 < exp (-t) := exp_pos _
    have he2 : 0 < exp (-2 * t) := exp_pos _
    have hvar_eq : variance L t = exp (-t) * exp (-2 * t) / (exp (-t) + exp (-2 * t)) ^ 2 := by
      unfold variance Spectrum.M
      rw [hD, hN, hS2]
      have hden : exp (-t) + exp (-2 * t) ≠ 0 := by positivity
      field_simp
      ring
    rw [hvar_eq]
    positivity
  obtain ⟨p, hp⟩ := F.incoherent_failure hs_small hsuper (mem_univ x₀) hx₀_ne hvar
  exact ⟨C3, inferInstance, inferInstance, inferInstance,
    S, F, p, s, hgap, hallow, hκ_top, hs_small, hcheap, hp⟩

end Counterexample

end YMMassGap.Vacuum

namespace YMMassGap.Final

open Set Filter Topology
open YMMassGap.ContinuumTarget

theorem incoherent_massive_iff {g : Gauge} {R : Reference g} (Q : Theory R)
    (F : Vacuum.Family Q.sector) (p : F.Predictions)
    {s : ℕ → ℝ} (pos : ∀ᶠ n in atTop, 0 < s n)
    (grow : Tendsto F.κ atTop atTop)
    (small : Tendsto s atTop (𝓝 0))
    (linear : ∃ B : ℝ, ∃ᶠ n in atTop, F.κ n * s n ≤ B) :
    Q.Massive ↔ ∃ δ > 0, F.PredictionTest p s δ := by
  constructor
  · intro h
    obtain ⟨d, hg⟩ := Q.massive_iff.mp h
    have hd := hg.1
    have allowed : ∀ᶠ n in atTop, 0 < s n ∧ d ≤ F.κ n / 2 := by
      filter_upwards [pos, grow.eventually (eventually_ge_atTop (2 * d))] with n hn hk
      exact ⟨hn, by linarith only [hk]⟩
    obtain ⟨r, hr, hrd⟩ := exists_between hd
    exact ⟨r, hr, (F.incoherent_subcritical_iff p hd allowed small linear).mp
      (Q.sector.gap_iff_open.mp hg) r hr hrd⟩
  · rintro ⟨d, hd, test⟩
    exact Q.massive_iff.mpr ⟨d, F.gap_iff.mpr ⟨hd, F.of_prediction p test⟩⟩

end YMMassGap.Final
