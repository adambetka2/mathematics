module
public import wave3.area_quantifier.statement

@[expose] public section
noncomputable section
namespace Wave3.Wilson
open YMMassGap YMMassGap.Strings YMMassGap.PlaquetteDecay MeasureTheory
open scoped Matrix

theorem unit : ρ 1 = 1 := by rw [ρ,su2Mat_one,Matrix.fromBlocks_one]

theorem multiply (g h : SU2) : ρ (g*h) = ρ g * ρ h := by
  simp [ρ,su2Mat_mul,Matrix.fromBlocks_multiply]

theorem unitary (g : SU2) : (ρ g)ᴴ * ρ g = 1 ∧ ρ g * (ρ g)ᴴ = 1 := by
  have h : (ρ g)ᴴ = ρ g⁻¹ := by simp [ρ,Matrix.fromBlocks_conjTranspose,su2Mat_inv]
  rw [h,← multiply,← multiply,inv_mul_cancel,mul_inv_cancel,unit]
  exact ⟨rfl,rfl⟩

theorem faithful : Function.Injective ρ := by
  intro g h e
  have h₀ : su2Mat g 0 0 = su2Mat h 0 0 := congrArg (fun M => M (Sum.inl 0) (Sum.inl 0)) e
  have h₁ : su2Mat g 0 1 = su2Mat h 0 1 := congrArg (fun M => M (Sum.inl 0) (Sum.inl 1)) e
  apply Subtype.ext
  funext i
  fin_cases i
  · exact congrArg Complex.re h₀
  · exact congrArg Complex.im h₀
  · exact congrArg Complex.re h₁
  · exact congrArg Complex.im h₁

theorem continuous_representation : Continuous ρ := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  cases i with
  | inl a =>
    cases j with
    | inl b => exact continuous_su2Mat_entry a b
    | inr b => exact continuous_const
  | inr a =>
    cases j <;> exact continuous_const

theorem compact_image : IsCompact (Set.range ρ) :=
  isCompact_range continuous_representation

theorem noncommuting : ∃ g h : SU2, ρ g * ρ h ≠ ρ h * ρ g := by
  let i : SU2 := ⟨![0,1,0,0], by norm_num⟩
  let j : SU2 := ⟨![0,0,1,0], by norm_num⟩
  refine ⟨i,j,fun h => ?_⟩
  rw [← multiply,← multiply] at h
  have e := congrArg (fun u : SU2 => u.val 3) (faithful h)
  change SU2.qmul i.val j.val 3 = SU2.qmul j.val i.val 3 at e
  norm_num [i,j,SU2.qmul] at e

theorem full_trace (g : SU2) :
    Matrix.trace (ρ g) = ((2 * SU2.normTrace g + 3 : ℝ) : ℂ) := by
  rw [ρ, Matrix.trace_fromBlocks, su2Mat_trace]
  norm_num

theorem trace_formula (g : SU2) : trace5 g = 2 * SU2.normTrace g + 3 := by
  rw [trace5,full_trace,Complex.ofReal_re]

theorem action (β : ℝ) {L T : ℕ} [NeZero L] [NeZero T] (U : Config4 L T) :
    β * (∑ x : Site4 L T, ∑ p ∈ plaqPairs4,
      (trace5 (plaquetteHol4 U x p.1 p.2) - 5)) =
    wilsonAction4 (2*β) U - 2*β * (∑ _x : Site4 L T, ∑ _p ∈ plaqPairs4, (1:ℝ)) := by
  unfold wilsonAction4
  simp_rw [trace_formula]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  simp
  ring

theorem shift {E : Type} [Fintype E] (S F : (E → SU2) → ℝ) (c : ℝ) :
    gibbsExpect (fun U => S U - c) F = gibbsExpect S F := by
  unfold gibbsExpect gibbsPartition gibbsWeight
  simp_rw [sub_eq_add_neg,Real.exp_add,← mul_assoc]
  rw [integral_mul_const, integral_mul_const, mul_inv]
  have h := (Real.exp_pos (-c)).ne'
  field_simp

theorem same_law (β : ℝ) (L T : ℕ) [NeZero L] [NeZero T] (F : Config4 L T → ℝ) :
    gibbsExpect (fun U : Config4 L T => β * (∑ x : Site4 L T, ∑ p ∈ plaqPairs4,
      (trace5 (plaquetteHol4 U x p.1 p.2) - 5))) F =
    wilsonExpect4 L T (2*β) F := by
  simp_rw [action]
  rw [shift, wilsonExpect4_eq_gibbsExpect]

theorem bounds (μ : ProbabilityMeasure ConfigZ4) (R T : ℕ) :
    1 ≤ loop μ R T ∧ loop μ R T ≤ 5 := by
  have hb (U : ConfigZ4) : 1 ≤ observable R T U ∧ observable R T U ≤ 5 := by
    unfold observable
    rw [trace_formula]
    have h := abs_le.mp (SU2.abs_normTrace_le_one
      (wilsonLoopHolZ4 U (0,0,0,0) (rectLoopSteps R T)))
    constructor <;> linarith
  have hm : Measurable (observable R T) := by
    obtain ⟨_,_,h,_,_⟩ := rectWilsonLoopZ4_isLocalObs4 R T
    unfold observable
    simp_rw [trace_formula]
    exact (measurable_const.mul h).add measurable_const
  have hi : Integrable (observable R T) (μ : Measure ConfigZ4) :=
    Integrable.of_bound hm.aestronglyMeasurable 5 (ae_of_all _ fun U => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [(hb U).1] : 0 ≤ observable R T U)]
      exact (hb U).2)
  constructor
  · simpa [loop] using integral_mono (integrable_const (1:ℝ)) hi (fun U => (hb U).1)
  · simpa [loop] using integral_mono hi (integrable_const (5:ℝ)) (fun U => (hb U).2)

theorem no_area (μ : ProbabilityMeasure ConfigZ4) (c C : ℝ) (hc : 0 < c) :
    ∃ R T : ℕ, 1 ≤ R ∧ 1 ≤ T ∧ C * Real.exp (-c * (R:ℝ) * (T:ℝ)) < |loop μ R T| := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (C/c) 0)
  have hn := lt_of_le_of_lt (le_max_left _ _) hN
  have hn' := lt_of_le_of_lt (le_max_right _ _) hN
  have hpos : 0 < N := by exact_mod_cast hn'
  refine ⟨N,1,hpos,le_rfl,lt_of_lt_of_le ?_ ((bounds μ N 1).1.trans (le_abs_self _))⟩
  rw [Nat.cast_one,mul_one,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
  linarith [(div_lt_iff₀ hc).mp hn,Real.add_one_le_exp (c*N)]

theorem chatterjee41_false : ¬ PaddedAreaLaw := by
  intro h
  obtain ⟨μ,hμ⟩ := exists_wilson4D_periodic_subseq_limit (2*1)
  obtain ⟨c,C,hc,_,ha⟩ := h 1 one_pos μ hμ
  obtain ⟨R,T,hR,hT,hlt⟩ := no_area μ c C hc
  exact hlt.not_ge (ha R T hR hT)
end Wave3.Wilson
