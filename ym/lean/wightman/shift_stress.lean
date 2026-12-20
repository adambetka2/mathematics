import ShiftPoint
import ShiftCharge
import ShiftGlue

/-!
# A single unselected Wilson stress pair

Combine point reflection, boundary continuation, the local charge theorem
and the actual two-token Wilson formula. No spectral matching premise.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace YMMassGap.Shift.OpenAI.Ward

open TubeWave

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {γ : ℝ} (P : PhaseSource T χ H A)

/-- A single projected vector fixed by one spatial step has no positive energy.
We only need invariance of the kernel of the projection under translations. -/
theorem remove_step (h : A.W0) (u : H.carrier)
    (hu : (A.energyMomentum.diagonal (diff A 1 u)).map time (Iio γ) = 0) :
    A.energyMomentum.projection (time ⁻¹' Ioo 0 γ) u = 0 := by
  let S := time ⁻¹' Ioo 0 γ
  let R := A.energyMomentum.projection S
  have hs : MeasurableSet S := measurableSet_Ioo.preimage ct.measurable
  have idem : R.comp R = R := by
    unfold R
    rw [A.energyMomentum.intersection hs hs,inter_self]
  have kill : R (diff A 1 u) = 0 := by
    rw [Measure.map_apply ct.measurable measurableSet_Iio] at hu
    exact (meas_kill A hs _).mp (measure_mono_null (preimage_mono Ioo_subset_Iio_self) hu)
  have rem : R (u - R u) = 0 := by
    rw [map_sub,← ContinuousLinearMap.comp_apply,idem,sub_self]
  have k := kill_move A h hs rem (space 1)
  change R (A.translations.operator (space 1) (u - R u)) = 0 at k
  change R (A.translations.operator (space 1) u - u) = 0 at kill
  rw [map_sub,map_sub] at k
  rw [map_sub] at kill
  have eq : R (A.translations.operator (space 1) (R u)) = R u :=
    (sub_eq_zero.mp k).symm.trans (sub_eq_zero.mp kill)
  have fix : A.translations.operator (space 1) (R u) = R u := by
    have e : ⟪R u,A.translations.operator (space 1) (R u)⟫_ℂ = ⟪R u,R u⟫_ℂ := by
      have adj : R.adjoint = R := A.energyMomentum.selfAdjoint hs
      rw [← ContinuousLinearMap.adjoint_inner_right,adj,eq,
        ← ContinuousLinearMap.adjoint_inner_right,adj,← ContinuousLinearMap.comp_apply,idem]
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_rev,@norm_sub_sq ℂ,e,A.translations.unitary,inner_self_eq_norm_sq]
    ring
  have law := law_zero A h (time_fixed A one_pos fix)
  have z : (A.energyMomentum.diagonal (R u)).map time (Ioo 0 γ) = 0 := by
    rw [law,Measure.map_apply measurable_const measurableSet_Ioo]
    simp
  rw [Measure.map_apply ct.measurable measurableSet_Ioo] at z
  have zz : R (R u) = 0 := (meas_kill A hs _).mp z
  rw [← ContinuousLinearMap.comp_apply,idem] at zz
  exact zz

include P in
theorem point_silent (r : T.Reconstructed) (ph : Phases T) (hg : 0 ≤ γ)
    (test : Drops γ (measured (label T) r)) : Silent T A γ := by
  let l := label T
  let w : List (Letter T.labels) := [(l,sensor)]
  let a := adj A w
  let c : Fin (1+1) → Letter T.labels := Fin.append a.get w.get
  let v := fun i => (c i).1
  let tests := fun i => (c i).2
  obtain ⟨f,hf,_⟩ := P.tensor (1+1) v tests
  have vl : v = pairLabels (T:=T) l := by
    funext i
    fin_cases i
    · change A.adjointLabel l = T.theory.adjointLabel l
      rw [P.commonAdjoint]
    · rfl
  have read_eq (t u : ℝ) : reading P v (step 1 1) f t u =
      ⟪sensorVec T A,A.translations.operator (displacement t u) (sensorVec T A)⟫_ℂ := by
    change _ = ⟪(A.fields.vector w).val,A.translations.operator _ (A.fields.vector w).val⟫_ℂ
    rw [read_tensor P v _ _ tests hf,← move_word P,← adj_pair A P.axioms.w1]
    unfold FieldSystem.vacuumExpectation
    rw [← list_step A (adj A w) w]
    rfl
  have hp : ∀ x, Wave.Pure (spread P v (step 1 1) x) (step 1 1) γ := by
    rw [vl]
    exact pair_pure P l r ph hg test
  apply remove_step P.axioms.w0
  have e : diff A 1 (centered T A) = diff A 1 (sensorVec T A) := by
    have z : diff A 1 A.fields.vacuum.val = 0 := sub_eq_zero.mpr (vac_move P _)
    rw [centered,map_sub,map_smul,z,smul_zero,sub_zero]
  rw [e]
  apply exclusion_of_pure P v _ hg (step_mono 1 1) hp f (positive A P.axioms.w0 P.axioms.w1 _)
  intro t
  rw [char_time A P.axioms.w0 P.axioms.w1,← second_diff,funext (read_eq t)]

theorem stress_edge (r : T.Reconstructed) (tr : T.TraceTest) (ph : Phases T)
    (hg : 0 < γ) (test : Drops γ (measured (label T) r)) : Edge T (γ/2) := by
  let src (B : Σ F, WightmanTheory F T.labels) := PhaseSource T T.selected B.1 B.2
  have p : src ⟨T.H,T.theory⟩ :=
    Eq.mp (congrArg src ph.selectedTheory) (ph.source _)
  exact single_edge r tr ⟨ph⟩ hg (point_silent p r ph hg.le test)

theorem measured_order (r : T.Reconstructed) (ph : Phases T) :
    (∀ n, 0 ≤ measured (label T) r n) ∧ Antitone (measured (label T) r) := by
  have := r.normalized
  let U := originPin (T:=T) (label T)
  have i (n : ℕ) : Integrable (fun x => Block.raw r U (some x) n) T.phaseMeasure :=
    (Block.raw_cont r U (Nat.cast_nonneg n)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have e (n : ℕ) : measured (label T) r n = ∫ x, Block.raw r U (some x) n ∂T.phaseMeasure :=
    (Block.raw_mix r U (Nat.cast_nonneg n)).symm
  constructor
  · intro n
    rw [e]
    exact integral_nonneg fun x => (Block.raw_reflections r U ph x).pos _ (Nat.cast_nonneg n)
  · intro m n mn
    rw [e,e]
    exact integral_mono (i n) (i m) fun x =>
      (Block.raw_reflections r U ph x).anti (Nat.cast_nonneg m) (Nat.cast_le.mpr mn)

/-- Even without decay, the stress contrast cannot vanish at any finite separation. -/
theorem stress_pos (r : T.Reconstructed) (tr : T.TraceTest) (ph : Phases T) (n : ℕ) :
    0 < measured (label T) r n := by
  by_contra! h
  obtain ⟨nn,anti⟩ := measured_order r ph
  have all (M : ℝ) (hm : 0 < M) : Edge T (M/2) := by
    apply stress_edge r tr ph hm
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop n] with k hk
    have z := le_antisymm ((anti (hk.trans (Nat.le_succ k))).trans h) (nn _)
    rw [z,mul_zero]
    exact nn k
  obtain ⟨m,⟨mp,_,sup,_⟩,_⟩ := (all 1 one_pos).2
  have bad : 2*(m+1)/2 ≤ m := sup.1 ⟨by positivity,(all (2*(m+1)) (by positivity)).1⟩
  linarith

variable {B : Maxwell.Reference g} {D : WilsonData B C} {p : ℕ → ℕ}
    {F : PeriodPointTable C}

/-- One microscopic representative of the energy density and its reflected
adjoint. The four terms implement the spatial difference on both ends. -/
def stressPair (T : Hierarchy C) (D : WilsonData B C) (hp : StrictMono p)
    (v : Fin 1 → C.Token) (n : ℕ) :=
  let U := originPin (T:=T) (label T)
  U.frame.quartet v D hp U.positive n

def FiniteDrops (γ : ℝ) (b : ℕ → Formula C p) :=
  ∃ᶠ n in atTop, ∃ᶠ i in iterated,
    Real.exp γ * (b (n+1)).finite i ≤ (b n).finite i

theorem stress_limit (hp : StrictMono p) (fixed : FixedPointReturns C F)
    (lim : ContinuumLimit D F p T)
    (v : Fin 1 → C.Token) (hv : (originPin (T:=T) (label T)).lifts v)
    (n : ℕ) : Tendsto (stressPair T D hp v n).finite iterated
      (𝓝 (measured (label T) lim.reconstruction n)) := by
  obtain ⟨ph⟩ := lim.vacuumSectors
  unfold measured
  rw [Block.quartet_value _ _ lim.adjoints ph hv hp]
  exact Formula.limit _ hp fixed lim

theorem finite_stress_edge (hp : StrictMono p) (fixed : FixedPointReturns C F)
    (lim : ContinuumLimit D F p T) (hg : 0 < γ)
    (v : Fin 1 → C.Token) (hv : (originPin (T:=T) (label T)).lifts v)
    (test : FiniteDrops γ (stressPair T D hp v)) : Edge T (γ/2) := by
  obtain ⟨ph⟩ := lim.vacuumSectors
  apply stress_edge lim.reconstruction lim.trace ph hg
  have c := stress_limit hp fixed lim v hv
  apply test.mono
  intro n hn
  by_contra! h
  exact hn (((c n).eventually_lt ((c (n+1)).const_mul _) h).mono fun _ e => not_le.mpr e)

/-- If the selected strip is occupied, the *same* finite measurement must
eventually be positive and nearly unchanged, in the stated limit order. -/
theorem finite_plateau (hp : StrictMono p) (fixed : FixedPointReturns C F)
    (lim : ContinuumLimit D F p T) (hg : 0 < γ)
    (v : Fin 1 → C.Token) (hv : (originPin (T:=T) (label T)).lifts v)
    (bad : T.theory.energyMomentum.projection (time ⁻¹' Ioo 0 (γ/2)) ≠ 0) :
    let b := stressPair T D hp v
    ∀ᶠ n in atTop, ∀ᶠ i in iterated, 0 < (b n).finite i ∧
      (b n).finite i < Real.exp γ * (b (n+1)).finite i ∧
      (b (n+1)).finite i < Real.exp γ * (b n).finite i := by
  obtain ⟨ph⟩ := lim.vacuumSectors
  have fail : ¬ FiniteDrops γ (stressPair T D hp v) :=
    fun h => bad (finite_stress_edge hp fixed lim hg v hv h).1
  unfold FiniteDrops at fail
  push Not at fail
  filter_upwards [fail] with n hn
  have pos := stress_pos lim.reconstruction lim.trace ph n
  have strict := ((measured_order lim.reconstruction ph).2 (Nat.le_succ n)).trans_lt
    (lt_mul_of_one_lt_left pos (Real.one_lt_exp_iff.mpr hg))
  have c := stress_limit hp fixed lim v hv
  filter_upwards [hn,(c n).eventually (lt_mem_nhds pos),
    (c (n+1)).eventually_lt ((c n).const_mul _) strict] with i a b d
  exact ⟨b,a,d⟩

/-- The lattice and token are supplied once, before the candidate rate is chosen. -/
theorem realized_stress {run : Construction g} (r : run.Realizes B) (hp : StrictMono p) :
    let R := run.refine p hp
    let U := originPin (T:=R.hierarchy) (label R.hierarchy)
    ∃ (lat : WilsonData B run.family) (v : Fin 1 → run.family.Token),
      lat.AdjointOn R.hierarchy ∧ U.lifts v ∧ R.hierarchy.theory.Axioms ∧
      ∀ γ : ℝ, 0 < γ → FiniteDrops γ (stressPair R.hierarchy lat (hp.comp R.increasing) v) →
        Edge R.hierarchy (γ/2) := by
  obtain ⟨_,lat,F,fixed,lim⟩ := r
  let R := run.refine p hp
  let U := originPin (T:=R.hierarchy) (label R.hierarchy)
  have L : ContinuumLimit lat F (p ∘ R.indices) R.hierarchy := lim p hp
  obtain ⟨v,hv⟩ := U.lift_exists L.reconstruction L.adjoints
  exact ⟨lat,v,L.adjoints,hv,L.reconstruction.axioms,
    fun _ hg => finite_stress_edge (hp.comp R.increasing) fixed L hg v hv⟩

end YMMassGap.Shift.OpenAI.Ward

#print axioms YMMassGap.Shift.OpenAI.Ward.remove_step
#print axioms YMMassGap.Shift.OpenAI.Ward.point_silent
#print axioms YMMassGap.Shift.OpenAI.Ward.stress_edge
#print axioms YMMassGap.Shift.OpenAI.Ward.finite_stress_edge
#print axioms YMMassGap.Shift.OpenAI.Ward.realized_stress
#print axioms YMMassGap.Shift.OpenAI.Ward.stress_pos
#print axioms YMMassGap.Shift.OpenAI.Ward.finite_plateau
