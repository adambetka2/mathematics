import ShiftCut

/-!
# From unselected Euclidean readings to the sharp selected edge

No phase-specific input and no spectral assumption. Sparse successful
separations per reflected word suffice. The second version reduces this
test to the physical shifted Wilson integral and finite gluing.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Real
open scoped Topology

namespace YMMassGap.Shift.OpenAI.TubeWave

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {B : Maxwell.Reference g} {run : Construction g}
    {γ : ℝ} {recn : T.Reconstructed}

/-- All phases inherit the rate, including a selected phase of mass zero. -/
theorem every_phase (ph : Phases T) (hγ : 0 ≤ γ) (test : Diagonals recn γ)
    (χ : T.Character) :
    (ph.phaseTheory χ).2.energyMomentum.projection (time ⁻¹' Ioo 0 γ) = 0 :=
  all_words (ph.source χ) recn hγ (euclidean_of_diagonals (ph.source χ) ph hγ test)

theorem mean_edge (tr : T.TraceTest) (ph : Nonempty (Phases T)) (hγ : 0 < γ)
    (test : Diagonals recn γ) : Edge T γ := by
  obtain ⟨p⟩ := ph
  exact selected_edge recn tr ⟨p⟩ hγ (euclidean_of_diagonals (p.source T.selected) p hγ.le test)

theorem mean_witness (ph : Nonempty (Phases T)) (recn : T.Reconstructed) (hγ : 0 ≤ γ)
    (bad : T.theory.energyMomentum.projection (time ⁻¹' Ioo 0 γ) ≠ 0) :
    ∃ U : Block T, ∀ M : ℝ, ∀ᶠ n : ℕ in atTop,
      M < exp (γ*n) * Block.raw recn U none n := by
  obtain ⟨p⟩ := ph
  have v : ¬ Diagonals recn γ := fun test => bad (selected_projection recn p hγ
    (euclidean_of_diagonals (p.source T.selected) p hγ test))
  unfold Diagonals Wave.Dips at v
  push Not at v
  exact v

def Average (T : Hierarchy C) (γ : ℝ) :=
  ∀ r : T.Reconstructed, Diagonals r γ

theorem realized_average (r : run.Realizes B) {p : ℕ → ℕ} (h : StrictMono p)
    (hγ : 0 < γ) (test : Average (run.refine p h).hierarchy γ) :
    Edge (run.refine p h).hierarchy γ := by
  obtain ⟨_,_,_,_,l⟩ := r
  exact mean_edge (l p h).trace (l p h).vacuumSectors hγ (test (l p h).reconstruction)

/-- One finite gluing calculation for each padded word. Only its
unselected value is required, at fixed integer separations. -/
def Glued (T : Hierarchy C) (q : ℕ → ℕ) (k : ℕ) :=
  ∀ (r : T.Reconstructed) (U : Block T), ∃ W : LocalData C q k,
    ∀ n : ℕ, Block.raw r U none n = (W.expr n).value T none

theorem glued_diagonals {lat : WilsonData B C} {F : PeriodPointTable C}
    {q : ℕ → ℕ} {k : ℕ} (he : EvenPeriods C) (hq : StrictMono q)
    (fixed : FixedPointReturns C F) (lim : ContinuumLimit lat F q T)
    (hγ : 0 ≤ γ) (test : Pass (model C he q).R ((model C he q).cost C.haar) γ)
    (glue : Glued T q k) : Diagonals lim.reconstruction (rate γ k) := by
  intro U
  obtain ⟨W,id⟩ := glue lim.reconstruction U
  obtain ⟨M,b⟩ := (W.samples he hq fixed lim).bounded hγ test
  refine ⟨M,(Eventually.of_forall fun n => ?_).frequently⟩
  dsimp only
  rw [id]
  exact b n

theorem full_edge (recn : T.Reconstructed) (tr : T.TraceTest) (ph : Nonempty (Phases T))
    (hγ : 0 < γ) (tests : ∀ k, Diagonals recn (rate γ k)) : Edge T γ := by
  have h (k : ℕ) : Edge T (rate γ (k+1)) :=
    mean_edge tr ph (by unfold rate; positivity) (tests _)
  obtain ⟨m,⟨mp,_,sup,zero⟩,_⟩ := (h 0).2
  have ml : γ ≤ m := by
    by_contra! bad
    obtain ⟨k,hk⟩ := exists_nat_gt (γ / (γ-m))
    rw [div_lt_iff₀ (sub_pos.mpr bad)] at hk
    have le : rate γ (k+1) ≤ m := sup.1 ⟨by unfold rate; positivity,(h k).1⟩
    unfold rate at le
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),Nat.cast_add,Nat.cast_one] at le
    nlinarith only [le,bad,hk]
  have sub : time ⁻¹' Ioo 0 γ ⊆ time ⁻¹' Ioo 0 m := preimage_mono (Ioo_subset_Ioo_right ml)
  have ct : Continuous time := PiLp.continuous_apply 2 _ _
  have s (d : ℝ) : MeasurableSet (time ⁻¹' Ioo 0 d) := measurableSet_Ioo.preimage ct.measurable
  have e := T.theory.energyMomentum.intersection (s γ) (s m)
  rw [inter_eq_left.mpr sub,zero] at e
  refine ⟨?_,m,⟨mp,ml,sup,zero⟩,fun y hy => hy.2.2.1.unique sup⟩
  simpa using e.symm

def Gluing (run : Construction g) (p : ℕ → ℕ) (h : StrictMono p) (k : ℕ) :=
  Glued (run.refine p h).hierarchy (p ∘ (run.refine p h).indices) k

/-- Two and four copies suffice for some positive edge. -/
theorem glued_half (r : run.Realizes B) (hγ : 0 < γ) (test : Test run.family γ)
    (glue : ∀ p h, Gluing run p h 1) :
    ∃ (p : ℕ → ℕ) (h : StrictMono p), Edge (run.refine p h).hierarchy (γ/2) := by
  obtain ⟨traj,lat,F,fixed,limit⟩ := r
  have he : EvenPeriods run.family :=
    fun p => dvd_trans (by decide : 2 ∣ 4) (traj.periodFour p)
  obtain ⟨p,h,pay⟩ := select run.family he test
  let v := run.refine p h
  have l : ContinuumLimit lat F (p ∘ v.indices) v.hierarchy := limit p h
  have d := glued_diagonals he (h.comp v.increasing) fixed l hγ.le (pay v.indices) (glue p h)
  rw [show rate γ 1 = γ/2 by norm_num [rate]] at d
  exact ⟨p,h,mean_edge l.trace l.vacuumSectors (by positivity) d⟩

/-- On the successful refinement, higher fixed moments recover
the full rate. No compatibility of the gluings across k is needed. -/
theorem glued_full (r : run.Realizes B) (hγ : 0 < γ) (test : Test run.family γ) :
    ∃ (p : ℕ → ℕ) (h : StrictMono p),
      (∀ k, Gluing run p h k) → Edge (run.refine p h).hierarchy γ := by
  obtain ⟨traj,lat,F,fixed,limit⟩ := r
  have he : EvenPeriods run.family :=
    fun p => dvd_trans (by decide : 2 ∣ 4) (traj.periodFour p)
  obtain ⟨p,h,pay⟩ := select run.family he test
  let v := run.refine p h
  have l : ContinuumLimit lat F (p ∘ v.indices) v.hierarchy := limit p h
  exact ⟨p,h,fun glue => full_edge l.reconstruction l.trace l.vacuumSectors hγ
    (fun k => glued_diagonals he (h.comp v.increasing) fixed l hγ.le (pay v.indices) (glue k))⟩

end YMMassGap.Shift.OpenAI.TubeWave

#print axioms YMMassGap.Shift.OpenAI.TubeWave.every_phase
#print axioms YMMassGap.Shift.OpenAI.TubeWave.mean_edge
#print axioms YMMassGap.Shift.OpenAI.TubeWave.mean_witness
#print axioms YMMassGap.Shift.OpenAI.TubeWave.realized_average
#print axioms YMMassGap.Shift.OpenAI.TubeWave.glued_half
#print axioms YMMassGap.Shift.OpenAI.TubeWave.glued_full
