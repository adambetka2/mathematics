module

public import MassGap.NonabelianRigidity.Wilson4DGap
public import MassGap.NonabelianRigidity.IRCFTObstruction
public import MassGap.Lattice.Survival

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Filter Topology
open scoped RealInnerProductSpace

namespace YMMassGap.NonabelianRigidity

theorem su2Rate4D_antitone {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : β₂ < Real.sqrt 3 / 9)
    (hle : β₁ ≤ β₂) :
    su2Rate4D β₂ ≤ su2Rate4D β₁ := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hg₁ := (su2Coeff_good_iff β₁).mpr ⟨hβ₁, hlt.trans hβ₂⟩
    have hg₂ := (su2Coeff_good_iff β₂).mpr ⟨hβ₁.trans hlt, hβ₂⟩
    have hc_lt : su2Coeff β₁ < su2Coeff β₂ := by
      unfold su2Coeff
      exact div_lt_div_of_pos_right hlt (by positivity)
    exact (gap_strictMono hg₂.pos (stiffness_strictAnti hg₁ hg₂ hc_lt)).le

lemma transfer_sq_descent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (vac : H)
    (h_symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫)
    {q : ℝ} (hq : 0 ≤ q)
    (h2 : ∀ x, ⟪x, vac⟫ = 0 → ⟪x, T (T x)⟫ ≤ q ^ 2 * ‖x‖ ^ 2) :
    ∀ x, ⟪x, vac⟫ = 0 → ⟪x, T x⟫ ≤ q * ‖x‖ ^ 2 := by
  intro x hx
  have hnorm_Tx : ‖T x‖ ^ 2 = ⟪x, T (T x)⟫ := by
    rw [← real_inner_self_eq_norm_sq, h_symm]
  have hcs : ⟪x, T x⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖T x‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm x (T x)
    have h2' := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow] at h2'
    exact h2'
  have hsq : ⟪x, T x⟫ ^ 2 ≤ (q * ‖x‖ ^ 2) ^ 2 := by
    calc ⟪x, T x⟫ ^ 2
        ≤ ‖x‖ ^ 2 * ‖T x‖ ^ 2 := hcs
      _ = ‖x‖ ^ 2 * ⟪x, T (T x)⟫ := by rw [hnorm_Tx]
      _ ≤ ‖x‖ ^ 2 * (q ^ 2 * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left (h2 x hx) (sq_nonneg _)
      _ = (q * ‖x‖ ^ 2) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg hq (sq_nonneg _))

lemma transfer_iter_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (h_symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) :
    ∀ n x y, ⟪T^[n] x, y⟫ = ⟪x, T^[n] y⟫ := by
  intro n
  induction n with
  | zero => intro x y; rfl
  | succ n ih =>
    intro x y
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, h_symm, ih]

lemma transfer_iter_nonneg_even {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (h_symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) (n : ℕ) (x : H) :
    0 ≤ ⟪x, T^[2 * n] x⟫ := by
  have heq : ⟪x, T^[2 * n] x⟫ = ‖T^[n] x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, transfer_iter_symm T h_symm,
      ← Function.iterate_add_apply, show n + n = 2 * n by omega]
  rw [heq]; exact sq_nonneg _

theorem dyadic_transfer_gap_descent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (T : H →L[ℝ] H) (vac : H)
    (h_vac_norm : ‖vac‖ = 1)
    (h_vac_fix : T vac = vac)
    (h_symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫)
    (h_nonneg : ∀ x, 0 ≤ ⟪x, T x⟫)
    (h_le_one : ∀ x, ⟪x, T x⟫ ≤ ‖x‖ ^ 2)
    {r : ℕ} {m : ℝ} (hm : 0 < m)
    (hblock : ∀ x, ⟪x, vac⟫ = 0 → ⟪x, T^[2 ^ r] x⟫ ≤ Real.exp (-m) * ‖x‖ ^ 2) :
    HasTransferGap T vac (m / (2 : ℝ) ^ r) := by
  have hgap : ∀ (k : ℕ) (S : H →L[ℝ] H),
      (∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) →
      ∀ (m' : ℝ),
      (∀ x, ⟪x, vac⟫ = 0 → ⟪x, S^[2 ^ k] x⟫ ≤ Real.exp (-m') * ‖x‖ ^ 2) →
      ∀ x, ⟪x, vac⟫ = 0 → ⟪x, S x⟫ ≤ Real.exp (-(m' / (2 : ℝ) ^ k)) * ‖x‖ ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro S _ m' hS x hx
      simpa using hS x hx
    | succ k ih =>
      intro S hS_symm m' hS

      let S2 : H →L[ℝ] H := S.comp S
      have hS2_symm : ∀ x y, ⟪S2 x, y⟫ = ⟪x, S2 y⟫ := by
        intro x y; dsimp only [S2, ContinuousLinearMap.comp_apply]; rw [hS_symm, hS_symm]
      have hS2_iter : ∀ n x, S2^[n] x = S^[2 * n] x := by
        intro n
        induction n with
        | zero => intro x; rfl
        | succ n ihn =>
          intro x
          rw [Function.iterate_succ_apply', ihn, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
            Function.iterate_succ_apply', Function.iterate_succ_apply']
          rfl
      have hS2_block : ∀ x, ⟪x, vac⟫ = 0 → ⟪x, S2^[2 ^ k] x⟫ ≤ Real.exp (-m') * ‖x‖ ^ 2 := by
        intro x hx
        rw [hS2_iter, show 2 * 2 ^ k = 2 ^ (k + 1) by ring]
        exact hS x hx
      have hS2_bound := ih S2 hS2_symm m' hS2_block
      have hsq_exp : Real.exp (-(m' / (2 : ℝ) ^ k)) =
          (Real.exp (-(m' / (2 : ℝ) ^ (k + 1)))) ^ 2 := by
        rw [sq, ← Real.exp_add]
        congr 1
        rw [pow_succ]; ring
      refine transfer_sq_descent S vac hS_symm (Real.exp_pos _).le ?_
      intro x hx
      rw [← hsq_exp]
      exact hS2_bound x hx
  exact ⟨div_pos hm (by positivity), h_vac_norm, h_vac_fix, h_symm, h_nonneg, h_le_one,
    hgap r T h_symm m hblock⟩

theorem multiscale_rg_continuum_mass_gap
    {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a : ℕ → ℝ}
    (hScale : Survival.Scaling S D a)
    {r : ℕ → ℕ} {β_eff : ℕ → ℝ} {β_target ℓ_star : ℝ}
    (hβt_pos : 0 < β_target) (hβt_lt : β_target < Real.sqrt 3 / 9)
    (hℓ_pos : 0 < ℓ_star)
    (hβ_pos : ∀ k, 0 < β_eff k)
    (hβ_le : ∀ k, β_eff k ≤ β_target)
    (hPhysScale : ∀ k, ((2 : ℝ) ^ (r k)) * a k ≤ ℓ_star)
    (hBlockedGap : ∀ k, ∀ x : OSHilbert (D k), ⟪x, osVac (D k)⟫ = 0 →
      ⟪x, (osTransfer (D k))^[2 ^ (r k)] x⟫ ≤
        Real.exp (-(su2Rate4D (β_eff k))) * ‖x‖ ^ 2) :
    0 < su2Rate4D β_target / ℓ_star ∧
    HasContinuousGap (osContSemigroup S) (osContVac S) (su2Rate4D β_target / ℓ_star) := by
  have hδ_pos : 0 < su2Rate4D β_target / ℓ_star :=
    div_pos (su2Rate4D_pos hβt_pos hβt_lt) hℓ_pos
  have hfine_gap : ∀ k, HasTransferGap (osTransfer (D k)) (osVac (D k))
      (su2Rate4D (β_eff k) / (2 : ℝ) ^ (r k)) := by
    intro k
    exact dyadic_transfer_gap_descent (osTransfer (D k)) (osVac (D k))
      (osVac_norm (D k)) (osTransfer_vac (D k)) (osTransfer_symm (D k))
      (osTransfer_nonneg (D k)) (osTransfer_le_one (D k))
      (su2Rate4D_pos (hβ_pos k) ((hβ_le k).trans_lt hβt_lt))
      (hBlockedGap k)
  have hfreq : ∃ᶠ k in atTop,
      (su2Rate4D β_target / ℓ_star) * a k ≤ su2Rate4D (β_eff k) / (2 : ℝ) ^ (r k) := by
    refine Filter.Frequently.of_forall fun k => ?_
    have hrate_ge : su2Rate4D β_target ≤ su2Rate4D (β_eff k) :=
      su2Rate4D_antitone (hβ_pos k) hβt_lt (hβ_le k)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (r k) := by positivity
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hℓ_pos h2pos]
    calc su2Rate4D β_target * a k * (2 : ℝ) ^ (r k)
        = su2Rate4D β_target * ((2 : ℝ) ^ (r k) * a k) := by ring
      _ ≤ su2Rate4D β_target * ℓ_star :=
          mul_le_mul_of_nonneg_left (hPhysScale k) (su2Rate4D_pos hβt_pos hβt_lt).le
      _ ≤ su2Rate4D (β_eff k) * ℓ_star :=
          mul_le_mul_of_nonneg_right hrate_ge hℓ_pos.le
  exact ⟨hδ_pos, Survival.of_frequent hScale hfine_gap hδ_pos hfreq⟩

theorem bare_scale_no_survival_below
    {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a β : ℕ → ℝ}
    (hScale : Survival.Scaling S D a)
    {β_target : ℝ} (hβt_lt : β_target < Real.sqrt 3 / 9)
    (hβ_pos : ∀ k, 0 < β k) (hβ_le : ∀ k, β k ≤ β_target)
    (hgap : ∀ k, HasTransferGap (osTransfer (D k)) (osVac (D k)) (su2Rate4D (β k))) :
    ¬ Survival.Survives S := by
  intro hSurv
  obtain ⟨C, hC_pos, hbd⟩ := Survival.bounded_rate hScale hgap hSurv
  have hβt_pos : 0 < β_target := lt_of_lt_of_le (hβ_pos 0) (hβ_le 0)
  have hr_pos : 0 < su2Rate4D β_target := su2Rate4D_pos hβt_pos hβt_lt
  have hsmall : ∀ᶠ k in atTop, C * a k < su2Rate4D β_target := by
    have ht : Tendsto (fun k => C * a k) atTop (nhds 0) := by
      simpa using hScale.zero.const_mul C
    exact ht.eventually (gt_mem_nhds hr_pos)
  obtain ⟨k, hk1, hk2⟩ := (hbd.and hsmall).exists
  have hge : su2Rate4D β_target ≤ su2Rate4D (β k) :=
    su2Rate4D_antitone (hβ_pos k) hβt_lt (hβ_le k)
  linarith

def su2BetaSlope1Loop : ℝ := 11 / (3 * Real.pi ^ 2)

lemma su2BetaSlope1Loop_pos : 0 < su2BetaSlope1Loop := by
  unfold su2BetaSlope1Loop; positivity

def betaRunning1Loop (β₀ c₀ a ℓ : ℝ) : ℝ :=
  β₀ - c₀ * Real.log (ℓ / a)

theorem af_hits_su2_basin {β₀ c₀ a β_target : ℝ}
    (hc₀ : 0 < c₀) (ha : 0 < a) (hβt_pos : 0 < β_target) (hβt_lt : β_target < Real.sqrt 3 / 9)
    (hUV : β_target < β₀) :
    let ℓ_star := a * Real.exp ((β₀ - β_target) / c₀)
    a < ℓ_star ∧
    betaRunning1Loop β₀ c₀ a ℓ_star = β_target ∧
    Feedback.Good (su2Coeff (betaRunning1Loop β₀ c₀ a ℓ_star)) ∧
    (∀ t : ℝ, (a * Real.exp (-t)) * Real.exp (((β₀ + c₀ * t) - β_target) / c₀) = ℓ_star) := by
  dsimp only
  have hpos_arg : 0 < (β₀ - β_target) / c₀ := div_pos (by linarith) hc₀
  have h1 : a < a * Real.exp ((β₀ - β_target) / c₀) :=
    lt_mul_of_one_lt_right ha (Real.one_lt_exp_iff.mpr hpos_arg)
  have h2 : betaRunning1Loop β₀ c₀ a (a * Real.exp ((β₀ - β_target) / c₀)) = β_target := by
    unfold betaRunning1Loop
    rw [mul_div_cancel_left₀ _ ha.ne', Real.log_exp, mul_div_cancel₀ _ hc₀.ne']
    ring
  have h3 : Feedback.Good (su2Coeff (betaRunning1Loop β₀ c₀ a (a * Real.exp ((β₀ - β_target) / c₀)))) := by
    rw [h2]
    exact (su2Coeff_good_iff β_target).mpr ⟨hβt_pos, hβt_lt⟩
  have h4 : ∀ t : ℝ, (a * Real.exp (-t)) * Real.exp (((β₀ + c₀ * t) - β_target) / c₀) =
      a * Real.exp ((β₀ - β_target) / c₀) := by
    intro t
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    field_simp [hc₀.ne']
    ring
  exact ⟨h1, h2, h3, h4⟩

theorem filter1_u1_never_enters_basin {β₀ c_IR a : ℝ}
    (hc : 0 ≤ c_IR) (ha : 0 < a) (hβ₀ : Real.sqrt 2 / 18 ≤ β₀) :
    ∀ ℓ : ℝ, a ≤ ℓ → Real.sqrt 2 / 18 ≤ betaRunning1Loop β₀ (-c_IR) a ℓ := by
  intro ℓ hℓ
  unfold betaRunning1Loop
  have hlog : 0 ≤ Real.log (ℓ / a) := Real.log_nonneg ((one_le_div ha).mpr hℓ)
  nlinarith

theorem filter2_fast_tuning_escapes_basin {c_f c₀ ℓ : ℝ}
    (hcf : 0 < c_f) (hℓ : 0 < ℓ) :
    Tendsto (fun a : ℝ => betaRunning1Loop (c_f * (Real.log (1 / a)) ^ 2) c₀ a ℓ)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by

  have hinv : Tendsto (fun a : ℝ => (1 : ℝ) / a) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have hlog : Tendsto (fun a : ℝ => Real.log (1 / a)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Real.tendsto_log_atTop.comp hinv
  have hquad : Tendsto (fun L : ℝ => c_f * L ^ 2 - c₀ * L - c₀ * Real.log ℓ) atTop atTop := by
    have h1 : Tendsto (fun L : ℝ => L * (c_f * L - c₀)) atTop atTop := by
      have hlin : Tendsto (fun L : ℝ => c_f * L - c₀) atTop atTop :=
        (tendsto_id.const_mul_atTop hcf).atTop_add tendsto_const_nhds
      exact Filter.Tendsto.atTop_mul_atTop₀ tendsto_id hlin
    have h2 : Tendsto (fun L : ℝ => L * (c_f * L - c₀) - c₀ * Real.log ℓ) atTop atTop :=
      h1.atTop_add tendsto_const_nhds
    refine h2.congr fun L => by ring
  refine (hquad.comp hlog).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  dsimp only [Function.comp_def, betaRunning1Loop]
  have hdiv : Real.log (ℓ / a) = Real.log ℓ + Real.log (1 / a) := by
    rw [show ℓ / a = ℓ * (1 / a) by ring, Real.log_mul hℓ.ne' (one_div_ne_zero ha.ne')]
  rw [hdiv]; ring

theorem filter3_banks_zaks_separation {β_star : ℝ} (hβs : Real.sqrt 3 / 7 < β_star)
    {β_bz : ℝ → ℝ} (hflow : ∀ ℓ, β_star ≤ β_bz ℓ) :
    (∀ ℓ, Real.sqrt 3 / 9 < β_bz ℓ ∧ Real.sqrt 3 / 7 < β_bz ℓ) ∧
    (∀ {D negC L : ℝ → ℝ} {c_IR C₀ γ T₀ : ℝ},
      0 < c_IR → 0 ≤ C₀ → 0 < γ → 0 < T₀ →
      (∀ t ≥ T₀, c_IR * t ^ (-8 : ℝ) ≤ D t) →
      (∀ t ≥ T₀, 0 ≤ negC t) →
      (∀ t ≥ T₀, negC t ≤ C₀ * t ^ (-(8 + 2 * γ) : ℝ)) →
      (∀ t ≥ T₀, HasDerivAt (fun s => (negC s / D s) / s) (-L t / t ^ 2) t) →
      (∀ R ≥ T₀, IntervalIntegrable (fun t => L t / t ^ 2) MeasureTheory.volume T₀ R) →
      Tendsto (fun t => negC t / D t) atTop (nhds 0) ∧
      ∀ c < negC T₀ / D T₀, ∃ t > T₀, c < L t) := by
  refine ⟨fun ℓ => ?_, fun hc hC hγ hT hD hCnn hCub hode hLint =>
    IRCFTObstruction.banks_zaks_ir_collapse hc hC hγ hT hD hCnn hCub hode hLint⟩
  have hlt : Real.sqrt 3 / 9 < Real.sqrt 3 / 7 := by
    have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    exact div_lt_div_of_pos_left hs (by norm_num) (by norm_num)
  exact ⟨lt_of_lt_of_le (hlt.trans hβs) (hflow ℓ), lt_of_lt_of_le hβs (hflow ℓ)⟩

theorem four_filter_separation_and_open_window :

    (∀ {ε T : ℝ}, 0 < ε → 0 < T →
      Tendsto (IRCFTObstruction.swA ε) atTop (nhds 0) ∧
      Tendsto (IRCFTObstruction.swXbar ε) atTop (nhds 2) ∧
      Tendsto (IRCFTObstruction.swVm6 ε) atTop (nhds 2) ∧
      (∀ c < IRCFTObstruction.swA ε T, ∃ t > T, c < IRCFTObstruction.swL ε t)) ∧

    (∀ {β₀ a β_target : ℝ}, 0 < a → 0 < β_target → β_target < Real.sqrt 3 / 9 → β_target < β₀ →
      ∃ ℓ_star > a, Feedback.Good (su2Coeff (betaRunning1Loop β₀ su2BetaSlope1Loop a ℓ_star))) ∧

    (Real.sqrt 3 / 9 < Real.sqrt 3 / 7 ∧ Real.sqrt 3 / 7 < (9 / 4 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ε T hε hT
    obtain ⟨hA, hX, hV, _, _, _⟩ := IRCFTObstruction.seiberg_witten_ir_collapse hε
    obtain ⟨hspike, _⟩ := IRCFTObstruction.seiberg_witten_L_spike hε hT
    exact ⟨hA, hX, hV, hspike⟩
  · intro β₀ a β_target ha hβt0 hβt1 hUV
    obtain ⟨hgt, _, hgood, _⟩ := af_hits_su2_basin su2BetaSlope1Loop_pos ha hβt0 hβt1 hUV
    exact ⟨a * Real.exp ((β₀ - β_target) / su2BetaSlope1Loop), hgt, hgood⟩
  · have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    refine ⟨div_lt_div_of_pos_left hs (by norm_num) (by norm_num), ?_⟩
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 7)]
    nlinarith

end YMMassGap.NonabelianRigidity
