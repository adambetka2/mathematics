import PhysicalDecayObstruction
import ShiftStress
import ShiftEdge

/-! Necessary simultaneous finite-volume signatures of a counterexample. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
open YangMills YangMills.Wilson MeasureTheory Filter Set Real
open YMMassGap.Torus YMMassGap.Shift.Cycle
open YMMassGap.QuantumRigidity.StrippedContinuumCore
namespace YMMassGap.Shift.OpenAI
open TubeWave Ward

/-- The window, pressure scale and seam bound are chosen after the insertion.
The same period and mesh work for all three tests. -/
theorem joint_failure (fail : ¬ PositivePhysicalDecay) :
    ∃ g : GaugeGroup, g.IsSimple ∧
    ∀ (B : Maxwell.Reference g) (run : Construction g), run.Realizes B →
    ∀ (p : ℕ → ℕ) (h : StrictMono p),
      let R := run.refine p h
      let q := p ∘ R.indices
      ∃ (D : WilsonData B run.family) (F : PeriodPointTable run.family)
        (v : Fin 1 → run.family.Token),
        FixedPointReturns run.family F ∧ ContinuumLimit D F q R.hierarchy ∧
        (originPin (T:=R.hierarchy) (label R.hierarchy)).lifts v ∧
        ∀ (γ A : ℝ), 0 < γ → ∀ (L : ℕ), 0 < L →
        ∀ᶠ n in atTop, ∀ᶠ i in iterated,
          let b := stressPair R.hierarchy D (h.comp R.increasing) v
          let k := q i.1
          let C := run.family
          0 < (b n).finite i ∧
          (b n).finite i < exp γ * (b (n+1)).finite i ∧
          (b (n+1)).finite i < exp γ * (b n).finite i ∧
          A < exp (γ*(C.period k).val) * relative C k i.2 ∧
          151/100000 < ThermalBridge.pressure
            (table (action g (C.beta i.2 k)) C.haar) (L*den C i.2) := by
  obtain ⟨g,hg,bad⟩ := failure_iff_occupied.mp fail
  refine ⟨g,hg,?_⟩
  intro B run r p h R q
  obtain ⟨D,F,fixed,limits⟩ := r.2
  have lim : ContinuumLimit D F q R.hierarchy := limits p h
  let U := originPin (T:=R.hierarchy) (label R.hierarchy)
  obtain ⟨v,hv⟩ := U.lift_exists lim.reconstruction lim.adjoints
  refine ⟨D,F,v,fixed,lim,hv,?_⟩
  intro γ A hg' L hl
  have seam := seam_witness r hg' (fun a ha => bad B run r a ha γ hg') A
  have hot : ¬ ∃ᶠ k in atTop, ∃ᶠ N in atTop,
      ThermalBridge.pressure (table (action g (run.family.beta N k)) run.family.haar)
        (L*den run.family N) ≤ 151/100000 := by
    intro cold
    obtain ⟨a,ha,_,edge⟩ := pressure_edge r hl cold
    exact bad B run r a ha _ (div_pos (log_pos (by norm_num)) (by positivity)) edge.1
  push Not at hot
  have late := (h.comp R.increasing).tendsto_atTop.eventually (seam.and hot)
  have pl := finite_plateau (h.comp R.increasing) fixed lim hg' v hv
    (bad B run r p h _ (half_pos hg'))
  filter_upwards [pl] with n hn
  rw [iterated,eventually_curry_iff] at hn ⊢
  filter_upwards [hn,late] with j hj hj'
  filter_upwards [hj,hj'.1,hj'.2] with N hb hs hp
  exact ⟨hb.1,hb.2.1,hb.2.2,hs,hp⟩

end YMMassGap.Shift.OpenAI

#print axioms YMMassGap.Shift.OpenAI.joint_failure
