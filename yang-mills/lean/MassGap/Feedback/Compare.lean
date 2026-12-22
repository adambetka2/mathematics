module

public import MassGap.Lattice.Slab.Sweep

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set Topology
namespace YMMassGap.Feedback

theorem update_le {E : Type*} [Fintype E] [DecidableEq E] {v w : E → ℝ}
    {C : E → E → ℝ} {e : E} (hv : 0 ≤ v e) (hd : C e e = 0)
    (hw : ∑ f, C e f * w f ≤ w e) :
    ∑ f, w f * dobrushinUpdate C e v f ≤ ∑ f, w f * v f := by
  have he (f : E) : w f * dobrushinUpdate C e v f =
      w f * v f + (C e f * w f) * v e - if f = e then w e * v e else 0 := by
    by_cases h : f = e
    · simp [h,dobrushinUpdate,hd]
    · simp only [dobrushinUpdate,h,↓reduceIte]
      ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
    Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _)]
  linarith only [mul_le_mul_of_nonneg_right hw hv]

lemma sweep_profile {E : Type*} [Fintype E] [DecidableEq E]
    {S : (E → SU2) → ℝ} (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (Bset : Finset E)
    {C : E → E → ℝ} {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (hC_nn : ∀ e e', 0 ≤ C e e') (hC_diag : ∀ e, C e e = 0)
    (hC_sum : ∀ e, e ∉ Bset → ∑ e' : E, C e e' ≤ α)
    (hvar : ∀ e, e ∉ Bset → HasSingleLinkVarBound S (fun i j => 4 * C i j) e)
    {w : E → ℝ} (hw : ∀ e, e ∉ Bset → ∑ f, C e f * w f ≤ w e)
    {F₀ : (E → SU2) → ℝ} (hF₀_meas : Measurable F₀)
    {MF : ℝ} (hF₀_bd : ∀ U, |F₀ U| ≤ MF)
    {v₀ : E → ℝ} (hF₀_lip : IsLinkLip F₀ v₀) :
    ∀ n : ℕ, ∃ (Fn : (E → SU2) → ℝ) (vn : E → ℝ),
      Measurable Fn ∧
      (∀ U, |Fn U| ≤ MF) ∧
      IsLinkLip Fn vn ∧
      (∑ e : E, w e * vn e ≤
        ∑ e : E, w e * v₀ e) ∧
      (∑ e ∈ Finset.univ \ Bset, vn e ≤
        (1 - (1 - α) / (max (Finset.univ \ Bset).card 1 : ℝ)) ^ n *
          ∑ e ∈ Finset.univ \ Bset, v₀ e) ∧
      (∀ (G : (E → SU2) → ℝ), Measurable G → (∃ MG : ℝ, ∀ U, |G U| ≤ MG) →
        (∀ U V, (∀ e ∈ Bset, U e = V e) → G U = G V) →
        gibbsExpect S (fun U => Fn U * G U) = gibbsExpect S (fun U => F₀ U * G U)) ∧
      (∀ (S₂ : (E → SU2) → ℝ), Measurable S₂ → (∃ B₂ : ℝ, ∀ U, |S₂ U| ≤ B₂) →
        (∀ e, e ∉ Bset → ∀ U u v,
          S (Function.update U e u) - S (Function.update U e v) =
            S₂ (Function.update U e u) - S₂ (Function.update U e v)) →
        gibbsExpect S₂ Fn = gibbsExpect S₂ F₀) := by
  let rest : Finset E := Finset.univ \ Bset
  let q : ℝ := 1 - (1 - α) / (max rest.card 1 : ℝ)
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have h1 : (1 : ℝ) ≤ (max rest.card 1 : ℝ) := by exact_mod_cast le_max_right rest.card 1
    have hdiv : (1 - α) / (max rest.card 1 : ℝ) ≤ 1 - α :=
      div_le_self (by linarith) h1
    linarith
  intro n
  induction n with
  | zero =>
    exact ⟨F₀, v₀, hF₀_meas, hF₀_bd, hF₀_lip, le_rfl, by simp, fun _ _ _ _ => rfl,
      fun _ _ _ _ => rfl⟩
  | succ n ih =>
    rcases ih with ⟨Fn, vn, hFn_meas, hFn_bd, hFn_lip, hlyap, hrem, hGinv, hS2inv⟩
    by_cases hne : rest.Nonempty
    · obtain ⟨eStar, heStar_mem, heStar_max⟩ := Finset.exists_max_image rest vn hne
      have heStar_notB : eStar ∉ Bset := (Finset.mem_sdiff.mp heStar_mem).2
      let Fn1 := singleLinkCond S eStar Fn
      let vn1 := dobrushinUpdate C eStar vn
      refine ⟨Fn1, vn1, measurable_singleLinkCond hS_meas hFn_meas eStar,
        fun U => abs_singleLinkCond_le hS_meas hS_bd hFn_meas hFn_bd eStar U,
        Slab.update_four hS_meas hS_bd hFn_meas ⟨MF, hFn_bd⟩ hFn_lip
          (hC_nn eStar) (hvar eStar heStar_notB),
        ?_, ?_, ?_, ?_⟩
      · exact (update_le (hFn_lip.1 eStar) (hC_diag eStar)
          (hw eStar heStar_notB)).trans hlyap
      ·
        have hstep_sum : ∑ e' ∈ rest, vn1 e' ≤
            (∑ e' ∈ rest, vn e') - (1 - α) * vn eStar := by
          have hsub : ∑ e' ∈ rest, vn1 e' - ∑ e' ∈ rest, vn e' =
              vn eStar * (∑ e' ∈ rest, C eStar e') - vn eStar := by
            rw [← Finset.sum_sub_distrib]
            have hpt : ∀ e' ∈ rest, vn1 e' - vn e' =
                vn eStar * C eStar e' - if e' = eStar then vn eStar else 0 := fun e' _ => by
              dsimp only [vn1, dobrushinUpdate]
              by_cases h : e' = eStar
              · simp [h, hC_diag eStar]
              · simp [h]; ring
            rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib,
              Finset.sum_ite_eq' rest eStar]
            simp only [heStar_mem, ↓reduceIte, ← Finset.mul_sum]
          have hC_rest : ∑ e' ∈ rest, C eStar e' ≤ α :=
            (Finset.sum_le_univ_sum_of_nonneg (hC_nn eStar)).trans (hC_sum eStar heStar_notB)
          have hmul : vn eStar * (∑ e' ∈ rest, C eStar e') ≤ vn eStar * α :=
            mul_le_mul_of_nonneg_left hC_rest (hFn_lip.1 eStar)
          linarith
        have hcard_pos : 0 < (rest.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
        have hmax_eq : (max rest.card 1 : ℝ) = (rest.card : ℝ) := by
          have h1 : 1 ≤ rest.card := hne.card_pos
          exact_mod_cast max_eq_left h1
        have hsum_le_max : ∑ e' ∈ rest, vn e' ≤ (rest.card : ℝ) * vn eStar := by
          calc
            ∑ e' ∈ rest, vn e' ≤ ∑ _ ∈ rest, vn eStar :=
              Finset.sum_le_sum fun e' he' => heStar_max e' he'
            _ = (rest.card : ℝ) * vn eStar := by simp
        have hge : (∑ e' ∈ rest, vn e') / (rest.card : ℝ) ≤ vn eStar :=
          (div_le_iff₀ hcard_pos).mpr (by linarith)
        have hcontr : ∑ e' ∈ rest, vn1 e' ≤ q * ∑ e' ∈ rest, vn e' := by
          dsimp only [q]
          rw [hmax_eq]
          have h1 : (1 - α) * ((∑ e' ∈ rest, vn e') / (rest.card : ℝ)) ≤
              (1 - α) * vn eStar :=
            mul_le_mul_of_nonneg_left hge (by linarith)
          calc
            ∑ e' ∈ rest, vn1 e' ≤ (∑ e' ∈ rest, vn e') - (1 - α) * vn eStar := hstep_sum
            _ ≤ (∑ e' ∈ rest, vn e') - (1 - α) * ((∑ e' ∈ rest, vn e') / (rest.card : ℝ)) := by
                linarith
            _ = (1 - (1 - α) / (rest.card : ℝ)) * ∑ e' ∈ rest, vn e' := by ring
        calc
          ∑ e' ∈ rest, vn1 e' ≤ q * ∑ e' ∈ rest, vn e' := hcontr
          _ ≤ q * (q ^ n * ∑ e' ∈ rest, v₀ e') := mul_le_mul_of_nonneg_left hrem hq_nn
          _ = q ^ (n + 1) * ∑ e' ∈ rest, v₀ e' := by rw [pow_succ']; ring
      · intro G hG_meas hG_bd hG_dep
        have hG_indep : ∀ U u, G (Function.update U eStar u) = G U := fun U u =>
          hG_dep _ _ fun e he => by
            have hne' : e ≠ eStar := fun h => heStar_notB (h ▸ he)
            simp [Function.update, hne']
        rw [gibbsExpect_singleLinkCond_mul hS_meas hS_bd hFn_meas ⟨MF, hFn_bd⟩ hG_meas hG_bd
          eStar hG_indep, hGinv G hG_meas hG_bd hG_dep]
      · intro S₂ hS₂_meas hS₂_bd hdiff
        have hcond_eq : singleLinkCond S eStar Fn = singleLinkCond S₂ eStar Fn :=
          singleLinkCond_eq_of_diff_eq eStar Fn (hdiff eStar heStar_notB)
        dsimp only [Fn1]
        rw [hcond_eq, gibbsExpect_singleLinkCond hS₂_meas hS₂_bd hFn_meas ⟨MF, hFn_bd⟩ eStar,
          hS2inv S₂ hS₂_meas hS₂_bd hdiff]
    ·
      have hempty : rest = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      refine ⟨Fn, vn, hFn_meas, hFn_bd, hFn_lip, hlyap, ?_, hGinv, hS2inv⟩
      change ∑ e ∈ rest, vn e ≤ q ^ (n + 1) * ∑ e ∈ rest, v₀ e
      rw [hempty]
      simp

theorem cov_profile {E : Type*} [Fintype E] [DecidableEq E]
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
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    |gibbsCov S F G| ≤
      (∑ e : E, w e * v e) * oscG := by
  rcases hF_bd with ⟨MF, hMF⟩
  have hoscG_nn : 0 ≤ oscG := (abs_nonneg _).trans (hoscG (fun _ => 1) (fun _ => 1))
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
  have hstep : ∀ n : ℕ, |gibbsCov S F G| ≤
      ((∑ e : E, w e * v e) +
        q ^ n * ∑ e ∈ rest, v e) * oscG := by
    intro n
    obtain ⟨Fn, vn, hFn_meas, hFn_bd, hFn_lip, hlyap, hrem, hGinv, hS2inv⟩ :=
      sweep_profile hS_meas hS_bd Bset hα_pos hα_lt hC_nn hC_diag hC_sum hvar hw
        hF_meas hMF hF_lip n
    have hFn_exp : gibbsExpect S Fn = gibbsExpect S F :=
      hS2inv S hS_meas hS_bd (fun _ _ _ _ _ => rfl)
    have hcov_eq : gibbsCov S F G = gibbsCov S Fn G := by
      unfold gibbsCov
      rw [hGinv G hG_meas hG_bd hG_dep, hFn_exp]
    let U0 : E → SU2 := fun _ => 1
    rw [hcov_eq, gibbsCov_eq_expect_centered hS_meas hS_bd hFn_meas ⟨MF, hFn_bd⟩ hG_meas hG_bd
      (Fn U0)]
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
    have hbd_integrand : ∀ U : E → SU2,
        |(Fn U - Fn U0) * (G U - gibbsExpect S G)| ≤
          ((∑ e : E, w e * v e) +
            q ^ n * ∑ e ∈ rest, v e) * oscG := fun U => by
      rw [abs_mul]
      refine mul_le_mul ?_ (gibbsExpect_sub_le_of_osc hS_meas hS_bd hG_meas hG_bd hoscG U)
        (abs_nonneg _) ?_
      · calc
          |Fn U - Fn U0| ≤ ∑ e : E, vn e := hFn_lip.abs_sub_le U U0
          _ = (∑ e ∈ Bset, vn e) + ∑ e ∈ rest, vn e := hsum_split
          _ ≤ (∑ e : E, w e * v e) +
              q ^ n * ∑ e ∈ rest, v e := add_le_add hB_le hrem
      · refine add_nonneg ?_ (mul_nonneg (pow_nonneg hq_nn n)
          (Finset.sum_nonneg fun e _ => hF_lip.1 e))
        exact Finset.sum_nonneg fun e _ => mul_nonneg (hn e) (hF_lip.1 e)
    exact abs_gibbsExpect_le hS_meas hS_bd
      ((hFn_meas.sub measurable_const).mul (hG_meas.sub measurable_const)) hbd_integrand
  have hlim : Tendsto
      (fun n : ℕ => ((∑ e : E, w e * v e) +
        q ^ n * ∑ e ∈ rest, v e) * oscG)
      atTop
      (nhds (((∑ e : E, w e * v e) +
        0 * ∑ e ∈ rest, v e) * oscG)) := by
    refine (((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const _).const_add _).mul_const _
  have hle := ge_of_tendsto' hlim hstep
  simp only [zero_mul, add_zero] at hle
  exact hle

end YMMassGap.Feedback
