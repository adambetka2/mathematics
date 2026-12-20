module
public import wave3.gauss_extension.extension
@[expose] public section
noncomputable section
namespace Wave3.Gauss
open MeasureTheory Set Filter Metric
open scoped ContDiff RealInnerProductSpace Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Field E} {U : Electric E} {Ω : Set X}

lemma GaussOn.restrict (h : GaussOn A U Ω) : GaussOn A (Ω.indicator U) Ω := by
  intro φ ht hp
  have he : pairing A (Ω.indicator U) φ = pairing A U φ := by
    funext x
    by_cases hx : x ∈ Ω
    · simp [pairing,hx]
    have hz : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hp h))
    simp [pairing,hz.fderiv_eq (𝕜 := ℝ),hz.eq_of_nhds]
  rw [he]
  exact h φ ht hp

variable [CompleteSpace E]

/-- Shell input only. After correction the exact Gauss equation holds
throughout the exterior and the inner subannulus is unchanged. -/
theorem annulus : ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 0 < R → ∀ A : Field E, LocallySquare A → Skew A →
    ∀ U : Electric E, ∀ hU : MemLp U 2 (volume.restrict (shell R)), GaussOn A U (shell R) →
    ∃ V : Electric E, ∃ hV : MemLp V 2 volume,
      ‖hV.toLp _‖ ≤ K * ‖hU.toLp _‖ ∧
      EqOn V U (out R ∩ ball 0 (2*R)) ∧ GaussOn A V (out R) := by
  obtain ⟨K,hK,H⟩ := extension (E := E)
  refine ⟨K,hK,fun R hR A ha hs U hU hg => ?_⟩
  have hme : MeasurableSet (shell R) :=
    ((isOpen_lt continuous_const continuous_norm).inter isOpen_ball).measurableSet
  have hm := (memLp_indicator_iff_restrict hme.nullMeasurableSet).mpr hU
  obtain ⟨V,hV,hb,he,hd⟩ := H R hR A ha hs _ hm hg.restrict
  refine ⟨V,hV,?_,fun x hx => ?_,hd⟩
  · rw [Lp.norm_toLp _ hm,eLpNorm_indicator_eq_eLpNorm_restrict hme.nullMeasurableSet] at hb
    rwa [Lp.norm_toLp _ hU]
  · have hh : x ∈ shell R := ⟨hx.1,ball_subset_ball (by linarith : 2*R ≤ 4*R) hx.2⟩
    exact (he hx.2).trans (indicator_of_mem hh _)
end Wave3.Gauss
