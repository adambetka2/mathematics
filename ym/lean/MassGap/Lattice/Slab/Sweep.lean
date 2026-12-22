module

public import MassGap.Lattice.Slab.Tilt

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

lemma update_four {E : Type*} [DecidableEq E]
    {S F : (E → SU2) → ℝ} {C : E → E → ℝ} {v : E → ℝ} {e : E}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    (hF_lip : IsLinkLip F v)
    (hC_nn : ∀ e', 0 ≤ C e e')
    (hvar : HasSingleLinkVarBound S (fun i j => 4 * C i j) e) :
    IsLinkLip (singleLinkCond S e F) (dobrushinUpdate C e v) := by
  rcases hS_bd with ⟨B, hB⟩
  rcases hF_bd with ⟨MF, hMF⟩
  have hMF_nn : 0 ≤ MF := (abs_nonneg _).trans (hMF (fun _ => 1))
  refine ⟨fun e' => ?_, fun U V e' hUV => ?_⟩
  · dsimp only [dobrushinUpdate]
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hF_lip.1 e') (mul_nonneg (hC_nn e') (hF_lip.1 e))
  · dsimp only [dobrushinUpdate]
    by_cases he' : e' = e
    · simp only [he', ↓reduceIte]
      have hupd : ∀ u : SU2, Function.update U e u = Function.update V e u := fun u => by
        funext x
        by_cases hx : x = e
        · subst hx; simp
        · simp [Function.update, hx, hUV x (he' ▸ hx)]
      unfold singleLinkCond singleLinkZ
      simp_rw [hupd]
      simp
    · simp only [he', ↓reduceIte]
      obtain ⟨c, hc⟩ := hvar e' he' U V hUV
      dsimp only at hc
      let δ : ℝ := 4 * C e e' / 2
      have hδ_nn : 0 ≤ δ := div_nonneg (mul_nonneg (by norm_num) (hC_nn e')) (by norm_num)
      let w1 : SU2 → ℝ := fun u => Real.exp (S (Function.update U e u) - c)
      let w2 : SU2 → ℝ := fun u => Real.exp (S (Function.update V e u))
      let Z1 : ℝ := ∫ u, w1 u ∂su2Haar
      let Z2 : ℝ := ∫ u, w2 u ∂su2Haar
      have hupdU : Measurable (fun u : SU2 => Function.update U e u) :=
        (measurable_update_prod e).comp (measurable_const.prodMk measurable_id)
      have hupdV : Measurable (fun u : SU2 => Function.update V e u) :=
        (measurable_update_prod e).comp (measurable_const.prodMk measurable_id)
      have hw1_meas : Measurable w1 :=
        Real.continuous_exp.measurable.comp ((hS_meas.comp hupdU).sub measurable_const)
      have hw2_meas : Measurable w2 :=
        Real.continuous_exp.measurable.comp (hS_meas.comp hupdV)
      have hw1_int : Integrable w1 su2Haar :=
        Integrable.of_bound hw1_meas.aestronglyMeasurable (Real.exp (B - c))
          (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr (sub_le_sub_right ((le_abs_self _).trans (hB _)) c))
      have hw2_int : Integrable w2 su2Haar :=
        Integrable.of_bound hw2_meas.aestronglyMeasurable (Real.exp B)
          (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hB _)))
      have hZ1_eq : Z1 = Real.exp (-c) * singleLinkZ S e U := by
        dsimp only [Z1, w1, singleLinkZ]
        have h : (fun u => Real.exp (S (Function.update U e u) - c)) =
            fun u => Real.exp (-c) * Real.exp (S (Function.update U e u)) := by
          funext u; rw [← Real.exp_add]; congr 1; ring
        rw [h, integral_const_mul]
      have hZ1_pos : 0 < Z1 := by
        rw [hZ1_eq]
        exact mul_pos (Real.exp_pos _) (singleLinkZ_pos hS_meas ⟨B, hB⟩ e U)
      have hZ2_pos : 0 < Z2 := singleLinkZ_pos hS_meas ⟨B, hB⟩ e V
      let p1 : SU2 → ℝ := fun u => Z1⁻¹ * w1 u
      let p2 : SU2 → ℝ := fun u => Z2⁻¹ * w2 u
      have hp1_int : Integrable p1 su2Haar := hw1_int.const_mul Z1⁻¹
      have hp2_int : Integrable p2 su2Haar := hw2_int.const_mul Z2⁻¹
      have hp1_sum : ∫ u, p1 u ∂su2Haar = 1 := by
        dsimp only [p1]
        rw [integral_const_mul, inv_mul_cancel₀ (ne_of_gt hZ1_pos)]
      have hp2_sum : ∫ u, p2 u ∂su2Haar = 1 := by
        dsimp only [p2]
        rw [integral_const_mul, inv_mul_cancel₀ (ne_of_gt hZ2_pos)]
      have hcondU : singleLinkCond S e F U = ∫ u, F (Function.update U e u) * p1 u ∂su2Haar := by
        unfold singleLinkCond
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only [p1, w1]
        rw [hZ1_eq, mul_inv, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
        have hpos : Real.exp (-c) ≠ 0 := ne_of_gt (Real.exp_pos _)
        field_simp [hpos]
      have hcondV : singleLinkCond S e F V = ∫ u, F (Function.update V e u) * p2 u ∂su2Haar := by
        unfold singleLinkCond
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only [p2, w2, Z2, singleLinkZ]; ring
      have hw_hi : ∀ u, w1 u ≤ Real.exp δ * w2 u := fun u => by
        dsimp only [w1, w2]
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h := (abs_le.mp (hc u)).2
        dsimp only [δ]; linarith
      have hw_lo : ∀ u, Real.exp (-δ) * w2 u ≤ w1 u := fun u => by
        dsimp only [w1, w2]
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h := (abs_le.mp (hc u)).1
        dsimp only [δ]; linarith
      let fU : SU2 → ℝ := fun u => F (Function.update U e u)
      let fV : SU2 → ℝ := fun u => F (Function.update V e u)
      have hfU_meas : Measurable fU := hF_meas.comp hupdU
      have hfV_meas : Measurable fV := hF_meas.comp hupdV
      have hint_U1 : Integrable (fun u => fU u * p1 u) su2Haar :=
        Integrable.of_bound (hfU_meas.mul (measurable_const.mul hw1_meas)).aestronglyMeasurable
          (MF * (Z1⁻¹ * Real.exp (B - c))) (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hZ1_pos) (Real.exp_pos _))]
            exact mul_le_mul (hMF _)
              (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (sub_le_sub_right ((le_abs_self _).trans (hB _)) c))
                (inv_pos.mpr hZ1_pos).le)
              (mul_pos (inv_pos.mpr hZ1_pos) (Real.exp_pos _)).le hMF_nn)
      have hint_V1 : Integrable (fun u => fV u * p1 u) su2Haar :=
        Integrable.of_bound (hfV_meas.mul (measurable_const.mul hw1_meas)).aestronglyMeasurable
          (MF * (Z1⁻¹ * Real.exp (B - c))) (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hZ1_pos) (Real.exp_pos _))]
            exact mul_le_mul (hMF _)
              (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (sub_le_sub_right ((le_abs_self _).trans (hB _)) c))
                (inv_pos.mpr hZ1_pos).le)
              (mul_pos (inv_pos.mpr hZ1_pos) (Real.exp_pos _)).le hMF_nn)
      have hint_V2 : Integrable (fun u => fV u * p2 u) su2Haar :=
        Integrable.of_bound (hfV_meas.mul (measurable_const.mul hw2_meas)).aestronglyMeasurable
          (MF * (Z2⁻¹ * Real.exp B)) (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hZ2_pos) (Real.exp_pos _))]
            exact mul_le_mul (hMF _)
              (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB _)))
                (inv_pos.mpr hZ2_pos).le)
              (mul_pos (inv_pos.mpr hZ2_pos) (Real.exp_pos _)).le hMF_nn)

      have hterm1 : |∫ u, (fU u - fV u) * p1 u ∂su2Haar| ≤ v e' := by
        have hsub : (fun u => (fU u - fV u) * p1 u) = fun u => fU u * p1 u - fV u * p1 u := by
          funext u; ring
        have hint : Integrable (fun u => (fU u - fV u) * p1 u) su2Haar := by
          rw [hsub]; exact hint_U1.sub hint_V1
        calc
          |∫ u, (fU u - fV u) * p1 u ∂su2Haar|
              ≤ ∫ u, |(fU u - fV u) * p1 u| ∂su2Haar := abs_integral_le_integral_abs
          _ ≤ ∫ u, v e' * p1 u ∂su2Haar :=
              integral_mono hint.abs (hp1_int.const_mul (v e')) fun u => by
                have hp1_nn : 0 ≤ p1 u := mul_nonneg (inv_pos.mpr hZ1_pos).le (Real.exp_pos _).le
                rw [abs_mul, abs_of_nonneg hp1_nn]
                refine mul_le_mul_of_nonneg_right ?_ hp1_nn
                refine hF_lip.2 (Function.update U e u) (Function.update V e u) e' fun x hx => ?_
                by_cases hxe : x = e
                · subst hxe; simp
                · simp [Function.update, hxe, hUV x hx]
          _ = v e' := by rw [integral_const_mul, hp1_sum, mul_one]

      have hpq (u) : Z1 * p1 u ≤ Real.exp δ * (Z2 * p2 u) := by
        dsimp only [p1, p2]
        rw [mul_inv_cancel_left₀ hZ1_pos.ne', mul_inv_cancel_left₀ hZ2_pos.ne']
        exact hw_hi u
      have hqp (u) : Z2 * p2 u ≤ Real.exp δ * (Z1 * p1 u) := by
        dsimp only [p1, p2]
        rw [mul_inv_cancel_left₀ hZ2_pos.ne', mul_inv_cancel_left₀ hZ1_pos.ne']
        have h := mul_le_mul_of_nonneg_left (hw_lo u) (Real.exp_pos δ).le
        rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h
      have hterm2 : |∫ u, fV u * p1 u ∂su2Haar - ∫ u, fV u * p2 u ∂su2Haar| ≤
          C e e' * v e := by
        have h := density_tilt (v := v e) hZ1_pos hZ2_pos hδ_nn hp1_int hp2_int
          (fun _ => mul_nonneg (inv_pos.mpr hZ1_pos).le (Real.exp_pos _).le)
          (fun _ => mul_nonneg (inv_pos.mpr hZ2_pos).le (Real.exp_pos _).le)
          hp1_sum hp2_sum hpq hqp hint_V1 hint_V2 (fun u z =>
            hF_lip.2 (Function.update V e u) (Function.update V e z) e
              (fun x hx => by simp [Function.update, hx]))
        rwa [show δ / 2 = C e e' by unfold δ; ring] at h

      rw [hcondU, hcondV]
      have hsplit : ∫ u, fU u * p1 u ∂su2Haar - ∫ u, fV u * p2 u ∂su2Haar =
          (∫ u, (fU u - fV u) * p1 u ∂su2Haar) +
            (∫ u, fV u * p1 u ∂su2Haar - ∫ u, fV u * p2 u ∂su2Haar) := by
        have h1 : (fun u => (fU u - fV u) * p1 u) = fun u => fU u * p1 u - fV u * p1 u := by
          funext u; ring
        rw [h1, integral_sub hint_U1 hint_V1]
        ring
      rw [hsplit]
      calc
        |(∫ u, (fU u - fV u) * p1 u ∂su2Haar) +
            (∫ u, fV u * p1 u ∂su2Haar - ∫ u, fV u * p2 u ∂su2Haar)|
            ≤ |∫ u, (fU u - fV u) * p1 u ∂su2Haar| +
              |∫ u, fV u * p1 u ∂su2Haar - ∫ u, fV u * p2 u ∂su2Haar| := abs_add_le _ _
        _ ≤ v e' + C e e' * v e := add_le_add hterm1 hterm2

lemma sweep_four {E : Type*} [Fintype E] [DecidableEq E]
    {S : (E → SU2) → ℝ} (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (Bset : Finset E)
    {C : E → E → ℝ} {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (hC_nn : ∀ e e', 0 ≤ C e e') (hC_diag : ∀ e, C e e = 0)
    (hC_sum : ∀ e, e ∉ Bset → ∑ e' : E, C e e' ≤ α)
    (hvar : ∀ e, e ∉ Bset → HasSingleLinkVarBound S (fun i j => 4 * C i j) e)
    {d : E → ℝ} (hd_lip : ∀ e, e ∉ Bset → ∀ e', C e e' ≠ 0 → d e' ≤ d e + 1)
    {F₀ : (E → SU2) → ℝ} (hF₀_meas : Measurable F₀)
    {MF : ℝ} (hF₀_bd : ∀ U, |F₀ U| ≤ MF)
    {v₀ : E → ℝ} (hF₀_lip : IsLinkLip F₀ v₀) :
    ∀ n : ℕ, ∃ (Fn : (E → SU2) → ℝ) (vn : E → ℝ),
      Measurable Fn ∧
      (∀ U, |Fn U| ≤ MF) ∧
      IsLinkLip Fn vn ∧
      (∑ e : E, Real.exp ((-Real.log α) * d e) * vn e ≤
        ∑ e : E, Real.exp ((-Real.log α) * d e) * v₀ e) ∧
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
        update_four hS_meas hS_bd hFn_meas ⟨MF, hFn_bd⟩ hFn_lip
          (hC_nn eStar) (hvar eStar heStar_notB),
        ?_, ?_, ?_, ?_⟩
      · exact (dobrushin_lyapunov_le hα_pos hα_lt (hFn_lip.1 eStar) (hC_nn eStar)
          (hC_diag eStar) (hC_sum eStar heStar_notB) (hd_lip eStar heStar_notB)).trans hlyap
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

theorem cov_four {E : Type*} [Fintype E] [DecidableEq E]
    {S : (E → SU2) → ℝ} (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (Bset : Finset E)
    {C : E → E → ℝ} {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (hC_nn : ∀ e e', 0 ≤ C e e') (hC_diag : ∀ e, C e e = 0)
    (hC_sum : ∀ e, e ∉ Bset → ∑ e' : E, C e e' ≤ α)
    (hvar : ∀ e, e ∉ Bset → HasSingleLinkVarBound S (fun i j => 4 * C i j) e)
    {d : E → ℝ} (hd_lip : ∀ e, e ∉ Bset → ∀ e', C e e' ≠ 0 → d e' ≤ d e + 1)
    {D : ℝ} (hD : ∀ e ∈ Bset, D ≤ d e)
    {F G : (E → SU2) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    {v : E → ℝ} (hF_lip : IsLinkLip F v)
    (hG_meas : Measurable G) (hG_bd : ∃ MG : ℝ, ∀ U, |G U| ≤ MG)
    (hG_dep : ∀ U V, (∀ e ∈ Bset, U e = V e) → G U = G V)
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    |gibbsCov S F G| ≤
      (∑ e : E, Real.exp ((-Real.log α) * d e) * v e) * oscG *
        Real.exp (-(-Real.log α) * D) := by
  rcases hF_bd with ⟨MF, hMF⟩
  let lam : ℝ := -Real.log α
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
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
      ((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG := by
    intro n
    obtain ⟨Fn, vn, hFn_meas, hFn_bd, hFn_lip, hlyap, hrem, hGinv, hS2inv⟩ :=
      sweep_four hS_meas hS_bd Bset hα_pos hα_lt hC_nn hC_diag hC_sum hvar hd_lip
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
        (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := by
      have hmul : Real.exp (lam * D) * ∑ e ∈ Bset, vn e ≤
          ∑ e : E, Real.exp (lam * d e) * v e := by
        rw [Finset.mul_sum]
        calc
          ∑ e ∈ Bset, Real.exp (lam * D) * vn e
              ≤ ∑ e ∈ Bset, Real.exp (lam * d e) * vn e :=
                Finset.sum_le_sum fun e he =>
                  mul_le_mul_of_nonneg_right
                    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hD e he) hlam_pos.le))
                    (hFn_lip.1 e)
          _ ≤ ∑ e : E, Real.exp (lam * d e) * vn e :=
                Finset.sum_le_univ_sum_of_nonneg fun e =>
                  mul_nonneg (Real.exp_pos _).le (hFn_lip.1 e)
          _ ≤ ∑ e : E, Real.exp (lam * d e) * v e := hlyap
      calc
        ∑ e ∈ Bset, vn e = Real.exp (-lam * D) * (Real.exp (lam * D) * ∑ e ∈ Bset, vn e) := by
          rw [← mul_assoc, ← Real.exp_add]
          have h0 : -lam * D + lam * D = 0 := by ring
          rw [h0, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-lam * D) * ∑ e : E, Real.exp (lam * d e) * v e :=
          mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := mul_comm _ _
    have hsum_split : ∑ e : E, vn e = (∑ e ∈ Bset, vn e) + ∑ e ∈ rest, vn e := by
      dsimp only [rest]
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ Bset)]
    have hbd_integrand : ∀ U : E → SU2,
        |(Fn U - Fn U0) * (G U - gibbsExpect S G)| ≤
          ((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
            q ^ n * ∑ e ∈ rest, v e) * oscG := fun U => by
      rw [abs_mul]
      refine mul_le_mul ?_ (gibbsExpect_sub_le_of_osc hS_meas hS_bd hG_meas hG_bd hoscG U)
        (abs_nonneg _) ?_
      · calc
          |Fn U - Fn U0| ≤ ∑ e : E, vn e := hFn_lip.abs_sub_le U U0
          _ = (∑ e ∈ Bset, vn e) + ∑ e ∈ rest, vn e := hsum_split
          _ ≤ (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
              q ^ n * ∑ e ∈ rest, v e := add_le_add hB_le hrem
      · refine add_nonneg ?_ (mul_nonneg (pow_nonneg hq_nn n)
          (Finset.sum_nonneg fun e _ => hF_lip.1 e))
        exact mul_nonneg
          (Finset.sum_nonneg fun e _ => mul_nonneg (Real.exp_pos _).le (hF_lip.1 e))
          (Real.exp_pos _).le
    exact abs_gibbsExpect_le hS_meas hS_bd
      ((hFn_meas.sub measurable_const).mul (hG_meas.sub measurable_const)) hbd_integrand
  have hlim : Tendsto
      (fun n : ℕ => ((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG)
      atTop
      (nhds (((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        0 * ∑ e ∈ rest, v e) * oscG)) := by
    refine (((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const _).const_add _).mul_const _
  have hle := ge_of_tendsto' hlim hstep
  simp only [zero_mul, add_zero] at hle
  calc
    |gibbsCov S F G|
        ≤ (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) * oscG := hle
    _ = (∑ e : E, Real.exp (lam * d e) * v e) * oscG * Real.exp (-lam * D) := by ring

end YMMassGap.Slab
end
