module
public import wave3.gauss_extension.surgery
@[expose] public section
noncomputable section
namespace Wave3.Gauss
open MeasureTheory Set Filter Metric
open scoped ContDiff RealInnerProductSpace Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Field E} {C R : ℝ} {χ : X → ℝ} {U : Electric E}

omit [InnerProductSpace ℝ E] in
lemma lp_bound {F : Type} [NormedAddCommGroup F] {f : X → E} {g : X → F}
    {μ : Measure X} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h : ∀ x, ‖f x‖ ≤ C*‖g x‖) : ‖hf.toLp _‖ ≤ C*‖hg.toLp _‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy]
  exact h x

lemma error_estimate (hR : 0 < R) (hc : ContDiff ℝ ∞ χ)
    (hz : ∀ x, 3*R ≤ ‖x‖ → χ x = 0)
    (hd : ∀ x, ‖fderiv ℝ χ x‖ ≤ C / R) (hU : MemLp U 2 volume) :
    ∃ h : MemLp (weight R • error χ U) 2 (volume.restrict (ball (0:X) (2*R))ᶜ),
      ‖h.toLp _‖ ≤ (16*C)*‖hU.toLp _‖ := by
  have hc' := hc.continuous_fderiv (by simp)
  have he : AEStronglyMeasurable (error χ U) volume := by
    let B (p : X × (Fin 4 → E)) := ∑ i, fderiv ℝ χ p.1 (basis i) • p.2 i
    have hh : Continuous B := by unfold B; fun_prop
    exact hh.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hU.aestronglyMeasurable)
  have hC : 0 ≤ C := by simpa using (le_div_iff₀ hR).mp ((norm_nonneg _).trans (hd 0))
  have hb (x) : ‖(weight R • error χ U) x‖ ≤ 16*C*‖U x‖ := by
    by_cases h : 3*R < ‖x‖
    · have h' : χ =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with y hy
        exact hz y (le_of_lt hy)
      simp [Pi.smul_apply',error,h'.fderiv_eq (𝕜 := ℝ)]
      positivity
    have hw : weight R x ≤ 4*R := by
      rw [weight,Real.sqrt_le_iff]
      exact ⟨by positivity,by nlinarith [norm_nonneg x]⟩
    have ht (i : Fin 4) : ‖fderiv ℝ χ x (basis i) • U x i‖ ≤ C/R * ‖U x‖ := by
      rw [norm_smul]
      have h' := (fderiv ℝ χ x).le_of_opNorm_le (hd x) (basis i)
      have hn : ‖basis i‖ = 1 := by rw [basis,PiLp.norm_single,norm_one]
      rw [hn,mul_one] at h'
      exact mul_le_mul h' (norm_le_pi_norm _ _) (norm_nonneg _) (by positivity)
    rw [Pi.smul_apply',norm_smul,Real.norm_eq_abs,abs_of_pos (weight_pos hR x)]
    refine (mul_le_mul hw ((norm_sum_le _ _).trans (Finset.sum_le_sum
      (fun i (_ : i ∈ Finset.univ) => ht i))) (norm_nonneg _) (by positivity)).trans ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    exact le_of_eq (by field_simp; ring)
  have hm := hU.of_le_mul ((weight_cont R).aestronglyMeasurable.smul he) (Eventually.of_forall hb)
  refine ⟨hm.mono_measure Measure.restrict_le_self,?_⟩
  apply le_trans _ (lp_bound hm hU hb)
  rw [Lp.norm_toLp,Lp.norm_toLp]
  exact ENNReal.toReal_mono hm.eLpNorm_lt_top.ne (eLpNorm_mono_measure _ Measure.restrict_le_self)

lemma lift_estimate (hR : 0 < R) (d : Lp E 2 (volume.restrict (ball (0:X) (2*R))ᶜ)) :
    ∃ h : MemLp (lift R ((ball (0:X) (2*R))ᶜ.indicator d)) 2 volume,
      ‖h.toLp _‖ ≤ ‖d‖ := by
  let Ω := (ball (0:X) (2*R))ᶜ
  have hs : MeasurableSet Ω := measurableSet_ball.compl
  have hm : MemLp (Ω.indicator d) 2 volume := (memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr
    (Lp.memLp d)
  let F (p : X × E) := fun i : Fin 4 => (p.1 i * (weight R p.1)⁻¹) • p.2
  have hf : Continuous F := by
    have hh := (weight_cont R).inv₀ (fun x => (weight_pos hR x).ne')
    apply continuous_pi
    intro i
    exact (((PiLp.continuous_apply 2 _ i).comp continuous_fst).mul
      (hh.comp continuous_fst)).smul continuous_snd
  have he : AEStronglyMeasurable (lift R (Ω.indicator d)) volume :=
    hf.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hm.aestronglyMeasurable)
  have hb (x) : ‖lift R (Ω.indicator d) x‖ ≤ 1 * ‖Ω.indicator d x‖ := by
    rw [one_mul]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    rw [lift,norm_smul,norm_mul,Real.norm_eq_abs (weight R x)⁻¹,abs_of_pos
      (inv_pos.mpr (weight_pos hR x))]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [← div_eq_mul_inv,div_le_one (weight_pos hR x)]
    exact (PiLp.norm_apply_le x i).trans ((Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
      (by linarith [sq_nonneg R]))
  have hi := hm.of_le_mul he (Eventually.of_forall hb)
  refine ⟨hi,(lp_bound hi hm hb).trans ?_⟩
  rw [one_mul,Lp.norm_toLp,eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]
  exact le_rfl
end Wave3.Gauss
