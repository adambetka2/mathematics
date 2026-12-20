module

public import ym_mass_gap.feedback.directions
public import ym_mass_gap.opposite.marked

/-! A covariance estimate proportional to the probability of the conditioning
event. Adapt the weighted sweep in feedback/compare.lean and the time profile in
feedback/directions.lean. This permits summing over arbitrarily many outcomes. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Filter Set Topology Real

namespace YMMassGap.Opposite
open Feedback

lemma weighted_osc {E : Type*} [Fintype E] {S F G : (E → SU2) → ℝ}
    (hs : Measurable S) (bs : ∃ B, ∀ U, |S U| ≤ B)
    (hf : Measurable F) (bf : ∃ B, ∀ U, |F U| ≤ B)
    (hg : Measurable G) (bg : ∃ B, ∀ U, |G U| ≤ B) (nn : ∀ U, 0 ≤ G U)
    {r : ℝ} (osc : ∀ U V, |F U - F V| ≤ r) :
    gibbsCov S F G ≤ r * gibbsExpect S G := by
  have int := integrable_mul_gibbsWeight hs bs hg bg
  have int' : Integrable (fun U => F U * G U * gibbsWeight S U) (piHaar E) := by
    obtain ⟨m,hm⟩ := bf
    obtain ⟨k,hk⟩ := bg
    exact integrable_mul_gibbsWeight hs bs (hf.mul hg)
      ⟨m*k,fun U => (abs_mul _ _).le.trans (mul_le_mul (hm U) (hk U)
        (abs_nonneg _) ((abs_nonneg _).trans (hm U)))⟩
  have a : gibbsExpect S (fun U => F U * G U) ≤
      (gibbsExpect S F + r) * gibbsExpect S G := by
    rw [← gibbsExpect_const_mul]
    unfold gibbsExpect
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (gibbsPartition_pos hs bs)).le
    simp only [mul_assoc]
    have i : Integrable (fun U => F U * (G U * gibbsWeight S U)) (piHaar E) := by
      simpa only [mul_assoc] using int'
    apply integral_mono i (int.const_mul _)
    intro U
    have d := (abs_le.mp (gibbsExpect_sub_le_of_osc hs bs hf bf osc U)).2
    exact mul_le_mul_of_nonneg_right (show F U ≤ gibbsExpect S F + r by linarith)
      (mul_nonneg (nn U) (exp_pos _).le)
  unfold gibbsCov
  linarith only [a]

theorem posterior_profile {E : Type*} [Fintype E] [DecidableEq E]
    {S : (E → SU2) → ℝ} (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (Bset : Finset E)
    {C : E → E → ℝ} {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (hC_nn : ∀ e e', 0 ≤ C e e') (hC_diag : ∀ e, C e e = 0)
    (hC_sum : ∀ e, e ∉ Bset → ∑ e' : E, C e e' ≤ α)
    (hvar : ∀ e, e ∉ Bset → HasSingleLinkVarBound S (fun i j => 4 * C i j) e)
    {w : E → ℝ} (hw : ∀ e, e ∉ Bset → ∑ f, C e f * w f ≤ w e)
    (hn : ∀ e, 0 ≤ w e) (hD : ∀ e ∈ Bset, 1 ≤ w e)
    {F G : (E → SU2) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    {v : E → ℝ} (hF_lip : IsLinkLip F v)
    (hG_meas : Measurable G) (hG_bd : ∃ MG : ℝ, ∀ U, |G U| ≤ MG)
    (hG_dep : ∀ U V, (∀ e ∈ Bset, U e = V e) → G U = G V)
    (g : ∀ U, 0 ≤ G U) :
    gibbsCov S F G ≤
      (∑ e : E, w e * v e) * gibbsExpect S G := by
  rcases hF_bd with ⟨MF, hMF⟩
  let rest : Finset E := Finset.univ \ Bset
  let q : ℝ := 1 - (1 - α) / (max rest.card 1 : ℝ)
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have h1 : (1 : ℝ) ≤ (max rest.card 1 : ℝ) := by exact_mod_cast le_max_right rest.card 1
    have hdiv : (1 - α) / (max rest.card 1 : ℝ) ≤ 1 - α := div_le_self (by linarith) h1
    linarith
  have hq_lt : q < 1 := by
    dsimp only [q]
    have hpos : 0 < (max rest.card 1 : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right rest.card 1)
    have hdiv : 0 < (1 - α) / (max rest.card 1 : ℝ) := div_pos (by linarith) hpos
    linarith
  have hstep : ∀ n : ℕ, gibbsCov S F G ≤
      ((∑ e : E, w e * v e) +
        q ^ n * ∑ e ∈ rest, v e) * gibbsExpect S G := by
    intro n
    obtain ⟨Fn, vn, hFn_meas, hFn_bd, hFn_lip, hlyap, hrem, hGinv, hS2inv⟩ :=
      sweep_profile hS_meas hS_bd Bset hα_pos hα_lt hC_nn hC_diag hC_sum hvar hw
        hF_meas hMF hF_lip n
    have hFn_exp : gibbsExpect S Fn = gibbsExpect S F :=
      hS2inv S hS_meas hS_bd (fun _ _ _ _ _ => rfl)
    have hcov_eq : gibbsCov S F G = gibbsCov S Fn G := by
      unfold gibbsCov
      rw [hGinv G hG_meas hG_bd hG_dep, hFn_exp]
    rw [hcov_eq]
    have hB_le : ∑ e ∈ Bset, vn e ≤
        (∑ e : E, w e * v e) := by
      calc
        _ ≤ ∑ e ∈ Bset, w e * vn e := Finset.sum_le_sum fun e he =>
              le_mul_of_one_le_left (hFn_lip.1 e) (hD e he)
        _ ≤ ∑ e, w e * vn e := Finset.sum_le_univ_sum_of_nonneg fun e =>
              mul_nonneg (hn e) (hFn_lip.1 e)
        _ ≤ _ := hlyap
    have hsum_split : ∑ e : E, vn e = (∑ e ∈ Bset, vn e) + ∑ e ∈ rest, vn e := by
      dsimp only [rest]
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ Bset)]
    apply weighted_osc hS_meas hS_bd hFn_meas ⟨MF,hFn_bd⟩ hG_meas hG_bd g
    intro U V
    apply (hFn_lip.abs_sub_le U V).trans
    rw [hsum_split]
    exact add_le_add hB_le hrem
  have hlim : Tendsto
      (fun n : ℕ => ((∑ e : E, w e * v e) +
        q ^ n * ∑ e ∈ rest, v e) * gibbsExpect S G)
      atTop
      (nhds (((∑ e : E, w e * v e) +
        0 * ∑ e ∈ rest, v e) * gibbsExpect S G)) := by
    refine (((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const _).const_add _).mul_const _
  have hle := ge_of_tendsto' hlim hstep
  simp only [zero_mul, add_zero] at hle
  exact hle

variable {L T : ℕ} [NeZero L] [NeZero T] {b : ℝ}

theorem posterior_finite (hb : Good b)
    (A B : Finset (Link4 L T)) {R k : ℕ}
    (ha : ∀ e ∈ A, dist e.1.2.2.2 ≤ R) (hd : ∀ e ∈ B, k ≤ dist e.1.2.2.2)
    {F G : Config4 L T → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    {v : Link4 L T → ℝ} (hF_lip : IsLinkLip F v) (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hG_meas : Measurable G) (hG_bd : ∃ MG : ℝ, ∀ U, |G U| ≤ MG)
    (hG_dep : ∀ U V, (∀ e ∈ B, U e = V e) → G U = G V)
    (g : ∀ U, 0 ≤ G U) :
    wilsonCov4 L T b F G ≤
      (∑ e ∈ A, v e) * wilsonExpect4 L T b G * cap b R * exp (-rate b*k) := by
  rw [wilsonCov4_eq_gibbsCov]
  let w (e : Link4 L T) := weight b e * exp (-rate b*k)
  have hw (e : Link4 L T) : ∑ f, wilson4DMatrix (b/4) e f * w f ≤ w e := by
    unfold w
    simp_rw [← mul_assoc,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (harmonic hb e) (exp_pos _).le
  have hnt (e : Link4 L T) : 0 ≤ w e :=
    mul_nonneg (weight_pos hb e).le (exp_pos _).le
  have hgt (e : Link4 L T) (he : e ∈ B) : 1 ≤ w e := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (lower hb e)
      (exp_pos (-rate b*k)).le)
    rw [← exp_add]
    apply Real.one_le_exp
    have hu : (k:ℝ) ≤ dist e.1.2.2.2 := by exact_mod_cast hd e he
    have hl : 0 < rate b := gap_pos hb.pos
    nlinarith
  have hs : ∃ r : ℝ, ∀ U : Config4 L T, |wilsonAction4 b U| ≤ r := by
    rw [wilsonAction4_eq_weighted]
    exact bounded_wilsonWeightedAction4 _
  have hv (e : Link4 L T) :
      HasSingleLinkVarBound (wilsonAction4 b) (fun i j => 4 * wilson4DMatrix (b/4) i j) e := by
    simp_rw [Slab.matrix_four]
    rw [wilsonAction4_eq_weighted]
    exact hasSingleLinkVarBound_wilsonWeightedAction4 (fun _ _ => by rw [abs_of_pos hb.1]) e
  have hp := hb.1
  have hu := hb.2
  have he := posterior_profile (continuous_wilsonAction4 b).measurable hs B
    (show 0 < 18*b by positivity) (show 18*b < 1 by linarith)
    (wilson4DMatrix_nonneg (show 0 ≤ b/4 by positivity)) (wilson4DMatrix_diag (b/4))
    (fun e _ => (wilson4DMatrix_row_sum_le (show 0 ≤ b/4 by positivity) e).trans
      (by linarith)) (fun e _ => hv e) (fun e _ => hw e) hnt hgt
    hF_meas hF_bd hF_lip hG_meas hG_bd hG_dep g
  have hsum : ∑ e, w e * v e ≤ (cap b R * exp (-rate b*k)) * ∑ e ∈ A, v e := by
    rw [← Finset.sum_subset (Finset.subset_univ A),Finset.mul_sum]
    · refine Finset.sum_le_sum fun e he' => ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (upper hb (ha e he')) (exp_pos _).le) (hF_lip.1 e)
    · intro e _ ha'
      simp [hv_supp e ha']
  have hn : 0 ≤ gibbsExpect (wilsonAction4 b) G := by
    exact mul_nonneg (inv_pos.mpr (gibbsPartition_pos (continuous_wilsonAction4 b).measurable hs)).le
      (integral_nonneg fun U => mul_nonneg (g U) (exp_pos _).le)
  rw [wilsonExpect4_eq_gibbsExpect]
  exact he.trans ((mul_le_mul_of_nonneg_right hsum hn).trans (le_of_eq (by ring)))

end YMMassGap.Opposite
