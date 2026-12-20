module
public import wave3.gauss_extension.duality
@[expose] public section
noncomputable section
namespace Wave3.Gauss
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Ω : Set X} {R : ℝ} {A : Field E}

/-- Continuous coefficients always satisfy the local integrability condition. -/
lemma radial_mem (hR : 0 < R) (ha : Continuous A) (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (φ : X → E) (hφ : Test φ) : MemLp (radial R A φ) 2 μ := by
  have hc : Continuous (radial R A φ) := ((weight_cont R).inv₀ (fun x => (weight_pos hR x).ne')).smul
    (((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_id).add
      ((ha.clm_apply continuous_id).clm_apply hφ.1.continuous))
  apply hc.memLp_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (hφ.2.isCompact.union (hφ.2.fderiv ℝ).isCompact)
  intro x hx
  by_contra hn
  have hz : φ x = 0 := by
    by_contra h
    exact hn (.inl (subset_closure (Function.mem_support.mpr h)))
  have hd : fderiv ℝ φ x = 0 := by
    by_contra h
    exact hn (.inr (subset_closure (Function.mem_support.mpr h)))
  exact hx (by simp [radial,hz,hd])

variable [CompleteSpace E]

/-- The weighted right inverse. No compact support is imposed at infinity.
The test functions are global even when the data are prescribed on Ω only. -/
theorem weighted (ho : Exterior Ω) (hR : 0 < R) (ha : Skew A)
    (hi : ∀ φ : X → E, Test φ → MemLp (radial R A φ) 2 (volume.restrict Ω))
    (h : X → E) (hh : MemLp (weight R • h) 2 (volume.restrict Ω)) :
    ∃ d : Lp E 2 (volume.restrict Ω), ‖d‖ ≤ ‖hh.toLp _‖ ∧ Solves Ω R A h d := by
  obtain ⟨d,hd,he⟩ := represent (Dmap hi) (Smap (volume.restrict Ω) hR)
    (fun φ => hardy ho hR ha (test_ok φ) (hi _ (test_ok φ))) (hh.toLp _)
  refine ⟨d,hd,fun φ ht => ?_⟩
  have hφ := he ⟨φ,ht⟩
  change ⟪d,(hi φ ht).toLp _⟫ = -⟪hh.toLp _,(ht.scaled_mem hR (volume.restrict Ω)).toLp _⟫ at hφ
  rw [L2.inner_def,L2.inner_def] at hφ
  refine Eq.trans ?_ (hφ.trans ?_)
  · apply integral_congr_ae
    filter_upwards [(hi φ ht).coeFn_toLp] with x hx
    rw [hx]
  · congr 1
    apply integral_congr_ae
    filter_upwards [hh.coeFn_toLp,(ht.scaled_mem hR (volume.restrict Ω)).coeFn_toLp] with x hx hy
    rw [hx,hy,scaled,Pi.smul_apply',real_inner_smul_left,real_inner_smul_right,
      ← mul_assoc,mul_inv_cancel₀ (weight_pos hR x).ne',one_mul]

theorem annular : AnnularCorrection E := by
  intro Ω ho R hR A ha hi h hh
  have hb : ∀ᵐ x ∂volume.restrict Ω, ‖(weight R • ⇑h) x‖ ≤ 2*R * ‖h x‖ := by
    filter_upwards [hh] with x hx
    rw [Pi.smul_apply',norm_smul,Real.norm_eq_abs,abs_of_pos (weight_pos hR x)]
    by_cases hn : R < ‖x‖
    · simp [hx hn]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [weight,Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith [norm_nonneg x]⟩
  have hm := (Lp.memLp h).of_le_mul
    ((weight_cont R).aestronglyMeasurable.smul (Lp.aestronglyMeasurable h)) hb
  obtain ⟨d,hd,hs⟩ := weighted ho hR ha hi h hm
  refine ⟨d,hd.trans (Lp.norm_le_mul_norm_of_ae_le_mul ?_),hs⟩
  filter_upwards [hb,hm.coeFn_toLp] with x hx he
  rwa [he]

lemma exterior_ball (r : ℝ) : Exterior (Metric.ball (0:X) r)ᶜ := by
  intro x hx t ht
  simp only [mem_compl_iff,Metric.mem_ball,dist_zero_right,not_lt,norm_smul,Real.norm_eq_abs] at hx ⊢
  exact hx.trans (le_mul_of_one_le_left (norm_nonneg _) (ht.trans (le_abs_self _)))

theorem ball_correction (r : ℝ) (hR : 0 < R) (ha : Skew A) (hc : Continuous A)
    (h : Lp E 2 (volume.restrict (Metric.ball (0:X) r)ᶜ))
    (hh : ∀ᵐ x ∂volume.restrict (Metric.ball (0:X) r)ᶜ, R < ‖x‖ → h x = 0) :
    ∃ d : Lp E 2 (volume.restrict (Metric.ball (0:X) r)ᶜ),
      ‖d‖ ≤ 2*R*‖h‖ ∧ Solves (Metric.ball (0:X) r)ᶜ R A h d :=
  annular _ (exterior_ball r) R hR _ ha (radial_mem hR hc _) h hh
end Wave3.Gauss
