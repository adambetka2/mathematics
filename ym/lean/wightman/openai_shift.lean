import OpenAIContinuumAdapter
import ShiftBoost
import ShiftWilson

/-!
# A single translated periodic boundary condition as a gap test

This file uses the unmodified external Wightman interface. The input
Matching consists of a total family, an identification of its translated
spectral laws in the selected phase, and approximation of the mixture
by local insertions on the prescribed periodic Wilson lattices. Matching contains no rate,
low-energy exclusion, or phase uniqueness. Pass is the dynamical input.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory YangMills Set
open YMMassGap.OpenAIContinuumAdapter
open YMMassGap.QuantumRigidity.ContinuumSpectrumBridge

namespace YMMassGap.Shift.OpenAI

variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)
    {A : Type} [TopologicalSpace A] [MeasurableSpace A] (ν : Measure A)
    [ν.IsOpenPosMeasure] (a : A) {g : GaugeGroup} (C : WilsonFamily g)
    (he : EvenPeriods C) (q : ℕ → ℕ)

/-- Moment order k+1. The target law is on the half-line, in physical
energy units. It is the law of (U(1)-1)u, with no centering operation. -/
def Matching (k : ℕ) : Prop :=
  ∃ B : Set H.carrier, Dense (Submodule.span ℂ B : Set H.carrier) ∧
    ∀ u ∈ B, ∃ ρ : A → Measure ℝ, Family ν ρ ∧
      ρ a = (T.energyMomentum.diagonal (diff T 1 u)).map time ∧
      (model C he q).Samples C.haar k (mix ν ρ)

variable {ν a C he q} {γ : ℝ}

/-- The second endpoint moment alone gives half the test exponent. -/
theorem projection_of_moment (h0 : T.W0) (hp : 0 < γ)
    (test : Pass (model C he q).R ((model C he q).cost C.haar) γ) {k : ℕ} (h : Matching T ν a C he q k) :
    T.energyMomentum.projection (time ⁻¹' Ioo 0 (rate γ k)) = 0 := by
  obtain ⟨B,hB,b⟩ := h
  apply projection_zero T h0 (by norm_num : (0:ℝ) < 1) hB
  intro u hu
  obtain ⟨ρ,f,eq,c⟩ := b u hu
  rw [← eq]
  exact measure_mono_null Ioo_subset_Iio_self (c.exclusion f hp.le test a)

/-- Different moments may even use different total families. -/
theorem projection_of_pass (h0 : T.W0) (hp : 0 < γ)
    (test : Pass (model C he q).R ((model C he q).cost C.haar) γ) (h : ∀ k, Matching T ν a C he q k) :
    T.energyMomentum.projection (time ⁻¹' Ioo 0 γ) = 0 := by
  have ct : Continuous time := PiLp.continuous_apply 2 _ _
  let M := T.energyMomentum
  let J := fun d => time ⁻¹' Ioo (0:ℝ) d
  have jm (d) : MeasurableSet (J d) := measurableSet_Ioo.preimage ct.measurable
  have sub : J γ ⊆ ⋃ k : ℕ, J (rate γ k) := by
    intro x hx
    obtain ⟨k,hk⟩ := exists_nat_gt (γ / (γ-time x))
    rw [div_lt_iff₀ (sub_pos.mpr hx.2)] at hk
    refine mem_iUnion.mpr ⟨k,hx.1,?_⟩
    unfold rate
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
    nlinarith only [hk, hx.2]
  let P := M.projection (J γ)
  have hid : P.comp P = P := by unfold P; rw [M.intersection (jm _) (jm _), inter_self]
  apply ContinuousLinearMap.ext
  intro v
  have q (k : ℕ) : M.diagonal v (J (rate γ k)) = 0 := by
    have e := M.diagonalIdentity (jm (rate γ k)) v
    rw [show M.projection (J (rate γ k)) = 0 from
      projection_of_moment T h0 hp test (h k)] at e
    apply (measureReal_eq_zero_iff (measure_ne_top (M.diagonal v) _)).mp
    simpa using e
  have he := measure_mono_null sub (measure_iUnion_null q)
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  change inner ℂ (P v) (P v) = 0
  rw [← ContinuousLinearMap.adjoint_inner_right, show P.adjoint = P from M.selfAdjoint (jm _),
    ← ContinuousLinearMap.comp_apply, hid]
  unfold P
  rw [← M.diagonalIdentity (jm _), Measure.real_def, he]
  simp

/-- Only the nontriviality and spectral statements of the existing
adapter are used. The auxiliary singleton supplies ignored fields of
StrippedContinuum and says nothing about the actual phase space A. -/
theorem sharp (h0 : T.W0) (h1 : T.W1) (faith : T.fields.Faithful)
    (c : L.carrier) (hc : c ≠ 0)
    (centered : ∀ f : TestFunction,
      inner ℂ T.fields.vacuum.1 (T.fields.field c f T.fields.vacuum).1 = 0)
    (hp : 0 < γ) (gap : T.energyMomentum.projection (time ⁻¹' Ioo 0 γ) = 0) :
    ∃! m : ℝ, 0 < m ∧ γ ≤ m ∧
      IsLUB {d : ℝ | 0 < d ∧ T.energyMomentum.projection (time ⁻¹' Ioo 0 d) = 0} m ∧
      T.energyMomentum.projection (time ⁻¹' Ioo 0 m) = 0 := by
  have hopen : (Measure.dirac ()).IsOpenPosMeasure := ⟨fun U _ hne => by
    obtain ⟨u, hu⟩ := hne
    have hmem : () ∈ U := by cases u; exact hu
    simp [hmem]⟩
  let C := @openai_wightman_to_stripped_continuum H L T h0 h1 faith c hc centered
    Unit Unit _ _ _ _ (Measure.dirac ()) inferInstance hopen () (fun _ => 0) (fun _ _ => 0)
    (fun _ => continuous_const) (fun _ _ _ => rfl)
    (fun _ => by simp) (fun _ _ => 0) (fun _ => by simp)
  exact sharp_finite_mass_of_stripped_gap C hp gap

theorem gap_of_pass (h0 : T.W0) (h1 : T.W1) (faith : T.fields.Faithful)
    (c : L.carrier) (hc : c ≠ 0)
    (centered : ∀ f : TestFunction,
      inner ℂ T.fields.vacuum.1 (T.fields.field c f T.fields.vacuum).1 = 0)
    (hp : 0 < γ) (test : Pass (model C he q).R ((model C he q).cost C.haar) γ) (h : ∀ k, Matching T ν a C he q k) :
    T.energyMomentum.projection (time ⁻¹' Ioo 0 γ) = 0 ∧
    ∃! m : ℝ, 0 < m ∧ γ ≤ m ∧
      IsLUB {d : ℝ | 0 < d ∧ T.energyMomentum.projection (time ⁻¹' Ioo 0 d) = 0} m ∧
      T.energyMomentum.projection (time ⁻¹' Ioo 0 m) = 0 := by
  have e := projection_of_pass T h0 hp test h
  exact ⟨e, sharp T h0 h1 faith c hc centered hp e⟩

/-- Choose periods first. Whatever subsequent refinement is used for
the continuum, matching the ordinary local readings suffices. -/
theorem gap_of_test (he : EvenPeriods C) (hp : 0 < γ) (test : Test C γ) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∀ (r : ℕ → ℕ) {H' : HilbertSpace} {L' : FieldLabels}
      (W : WightmanTheory H' L') {P : Type} [TopologicalSpace P] [MeasurableSpace P]
      (μ : Measure P) [μ.IsOpenPosMeasure] (chosen : P),
      W.W0 → W.W1 → W.fields.Faithful →
      ∀ c : L'.carrier, c ≠ 0 →
      (∀ f : TestFunction,
        inner ℂ W.fields.vacuum.1 (W.fields.field c f W.fields.vacuum).1 = 0) →
      (∀ k, Matching W μ chosen C he (q ∘ r) k) →
      W.energyMomentum.projection (time ⁻¹' Ioo 0 γ) = 0 ∧
      ∃! m : ℝ, 0 < m ∧ γ ≤ m ∧
        IsLUB {d : ℝ | 0 < d ∧ W.energyMomentum.projection (time ⁻¹' Ioo 0 d) = 0} m ∧
        W.energyMomentum.projection (time ⁻¹' Ioo 0 m) = 0 := by
  obtain ⟨q,hq,p⟩ := select C he test
  refine ⟨q,hq,?_⟩
  intro r H' L' W P _ _ μ _ chosen hw₀ hw₁ faith c hc center h
  exact gap_of_pass W hw₀ hw₁ faith c hc center hp (p r) h

end YMMassGap.Shift.OpenAI

#print axioms YMMassGap.Shift.OpenAI.time_fixed
#print axioms YMMassGap.Shift.OpenAI.projection_of_moment
#print axioms YMMassGap.Shift.OpenAI.cost_eq
#print axioms YMMassGap.Shift.OpenAI.gap_of_test
