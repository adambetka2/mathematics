import ShiftLocal

/-!
# Shifted trace on the selected hierarchy of Construction.Realizes

Two obligations remain beyond Realizes. Test is a scalar statement on the
given Wilson family. Identified asks for the finite gluing equalities
and the positive-time identification on the actual refined hierarchy.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson MeasureTheory Filter Set Real
open scoped Topology

namespace YMMassGap.Shift.OpenAI

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {run : Construction g} {γ : ℝ}

def Edge (T : Hierarchy C) (γ : ℝ) :=
  T.theory.energyMomentum.projection (time ⁻¹' Ioo 0 γ) = 0 ∧
  ∃! m : ℝ, 0 < m ∧ γ ≤ m ∧
    IsLUB {d : ℝ | 0 < d ∧ T.theory.energyMomentum.projection (time ⁻¹' Ioo 0 d) = 0} m ∧
    T.theory.energyMomentum.projection (time ⁻¹' Ioo 0 m) = 0

def ForRefinement (run : Construction g) (p : ℕ → ℕ) (h : StrictMono p) :=
  ∀ k, Identified (run.refine p h).hierarchy (p ∘ (run.refine p h).indices) k

/-- Only the actual refinement of one successful sequence has to be
matched. All other continuum data are consequences of Realizes. -/
theorem selected (r : run.Realizes B) (hp : 0 < γ) (test : Test run.family γ) :
    ∃ (p : ℕ → ℕ) (h : StrictMono p),
      (run.refine p h).hierarchy.theory.Axioms ∧
      (ForRefinement run p h → Edge (run.refine p h).hierarchy γ) := by
  obtain ⟨schedule,lat,F,fixed,limit⟩ := r
  have he : EvenPeriods run.family :=
    fun p => dvd_trans (by decide : 2 ∣ 4) (schedule.periodFour p)
  obtain ⟨p,h,pay⟩ := select run.family he test
  let v := run.refine p h
  have l : ContinuumLimit lat F (p ∘ v.indices) v.hierarchy := limit p h
  have recn := l.reconstruction
  have := recn.fullSupport
  refine ⟨p,h,recn.axioms,fun link => ?_⟩
  exact gap_of_pass v.hierarchy.theory recn.axioms.w0 recn.axioms.w1 recn.faithful _
    (trace_label recn l.trace) l.trace.centered hp (pay v.indices)
    (fun k => (link k).matching he (h.comp v.increasing) fixed l)

/-- With the same local-identification theorem available on every
sequence one can take the existential conclusion directly. -/
theorem realized_gap (r : run.Realizes B)
    (localID : ∀ p h, ForRefinement run p h)
    (hp : 0 < γ) (test : Test run.family γ) :
    ∃ (p : ℕ → ℕ) (h : StrictMono p), Edge (run.refine p h).hierarchy γ := by
  obtain ⟨p,h,_,e⟩ := selected r hp test
  exact ⟨p,h,e (localID p h)⟩

/-- If every refinement is gapless, no rate can succeed, even along
cofinal cutoffs within a subsequence of periods. -/
theorem escape (r : run.Realizes B) (localID : ∀ p h, ForRefinement run p h)
    (hp : 0 < γ)
    (bad : ∀ p h, (run.refine p h).hierarchy.theory.energyMomentum.projection
      (time ⁻¹' Ioo 0 γ) ≠ 0) (A : ℝ) :
    ∀ᶠ p in atTop, ∀ᶠ N in atTop,
      A < exp (γ*(run.family.period p).val) * relative run.family p N := by
  have z : ¬ Test run.family γ := by
    intro test
    obtain ⟨p,h,e⟩ := realized_gap r localID hp test
    exact bad p h e.1
  unfold Test Pass at z
  push Not at z
  exact z A

end YMMassGap.Shift.OpenAI

#print axioms YMMassGap.Shift.OpenAI.hierarchy_excited
#print axioms YMMassGap.Shift.OpenAI.Formula.limit
#print axioms YMMassGap.Shift.OpenAI.Identified.matching
#print axioms YMMassGap.Shift.OpenAI.selected
#print axioms YMMassGap.Shift.OpenAI.realized_gap
#print axioms YMMassGap.Shift.OpenAI.escape
