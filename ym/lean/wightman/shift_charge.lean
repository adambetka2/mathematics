import ShiftTotal
import ShiftPlateau

/-!
# One fixed energy-density vector detects the mass threshold

In any published phase, a gap to M for this one vector forces a
full gap to M/2. This theorem uses the actual finite-radius stress
implementation law. Establishing a positive threshold for the
energy-density vector is a separate dynamical question.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace YMMassGap.Shift.OpenAI.Ward

open TubeWave Charge


variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    (P : PhaseSource T χ H A)

theorem compact_append {L : FieldLabels} {a b : Word L} (ha : compact a) (hb : compact b) :
    compact (a++b) := by
  intro l hl
  exact (List.mem_append.mp hl).elim (ha l) (hb l)

theorem compact_cons {L : FieldLabels} {a : Letter L} {w : Word L}
    (ha : HasCompactSupport ⇑a.2) (hw : compact w) : compact (a::w) := by
  intro l hl
  rcases List.mem_cons.mp hl with rfl|e
  · exact ha
  · exact hw _ e

/-- A derivative word is a finite sum of compact words, including
when a fixed compact prefix has already been applied. -/
theorem derivative_induction {L : FieldLabels} {A : WightmanTheory H L}
    {B : H.carrier → Prop} (z : B 0) (add : ∀ u v, B u → B v → B (u+v))
    (ok : ∀ u : Word L, compact u → B (vec A u))
    (v : Spacetime) (w : Word L) (hw : compact w) :
    B (dvec A v w) := by
  have general (a : Word L) (ha : compact a) :
      B ((op A a) (dop A v w A.fields.vacuum)).val := by
    induction w generalizing a with
    | nil => simpa [dop] using z
    | cons l w ih =>
      have c : compact w := fun _ h => hw _ (List.mem_cons_of_mem _ h)
      have s : HasCompactSupport ⇑l.2 := hw _ List.mem_cons_self
      have d : HasCompactSupport ⇑(delta v l.2) :=
        s.of_isClosed_subset (isClosed_tsupport _) (delta_sub _ _)
      let b : Letter L := (l.1,delta v l.2)
      have hb : compact (b::w) := compact_cons d c
      have hh := ok _ (compact_append ha hb)
      unfold vec at hh
      rw [← op_vec,op_cat,LinearMap.comp_apply,op,LinearMap.comp_apply] at hh
      have h := ih c (a++[l]) (compact_append ha (compact_cons s (by simp [compact])))
      rw [op_cat,LinearMap.comp_apply] at h
      rw [dop,LinearMap.add_apply,map_add,Submodule.coe_add]
      exact add _ _ hh h
  exact general [] (by simp [compact])

include P in
theorem time_rate (recn : T.Reconstructed) (ward : ContinuedStress T A)
    {M : ℝ} (hm : 0 < M) (gap : Silent T A M) (w : Word T.labels) (hw : compact w) :
    SpatialRate A M (dvec A (clock 1) w) := by
  intro σ hs α _ ha
  let d := dvec A (clock 1) w
  let p := fun n : ℕ => space ((-σ)*(2*n))
  let B (u : H.carrier) := Tendsto (fun n : ℕ => Real.exp (α*n)*
    ‖⟪A.translations.operator (p n) u,d⟫_ℂ‖) atTop (𝓝 0)
  have bd : B d := by
    apply derivative_induction (A:=A) (B:=B) _ _ _ _ w hw
    · simp [B]
    · intro u v a b
      unfold B at a b ⊢
      have k := a.add b
      rw [add_zero] at k
      refine squeeze_zero' (.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        (.of_forall fun n => ?_) k
      rw [map_add,inner_add_left,← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
    · exact fun u hu => mixed_rate P recn ward hm gap u w hu hw (-σ)
        (by rwa [abs_neg]) α ha
  apply bd.congr'
  filter_upwards with n
  have e : -(space (σ*(2*n))) = p n := by
    ext i
    simp [p,space]
    split <;> simp
  rw [read,shift_bra,e]

include P in
/-- Every actual phase, using one fixed compact smearing. -/
theorem exclusion (recn : T.Reconstructed) (ward : ContinuedStress T A)
    {M : ℝ} (hm : 0 < M) (gap : Silent T A M) :
    A.energyMomentum.projection (time ⁻¹' Ioo 0 (M/2)) = 0 :=
  rate_exclusion P hm (time_rate P recn ward hm gap)

theorem selected (recn : T.Reconstructed) (ph : Phases T)
    {M : ℝ} (hm : 0 < M) (gap : Silent T T.theory M) :
    T.theory.energyMomentum.projection (time ⁻¹' Ioo 0 (M/2)) = 0 := by
  let src (B : Σ F, WightmanTheory F T.labels) := PhaseSource T T.selected B.1 B.2
  let act (B : Σ F, WightmanTheory F T.labels) := ContinuedStress T B.2
  have p : src ⟨T.H,T.theory⟩ :=
    Eq.mp (congrArg src ph.selectedTheory) (ph.source _)
  have a : act ⟨T.H,T.theory⟩ :=
    Eq.mp (congrArg act ph.selectedTheory) (ph.continuedStress _)
  exact exclusion p recn a hm gap

theorem single_edge (recn : T.Reconstructed) (tr : T.TraceTest) (ph : Nonempty (Phases T))
    {M : ℝ} (hm : 0 < M) (gap : Silent T T.theory M) : Edge T (M/2) := by
  obtain ⟨p⟩ := ph
  have pr := selected recn p hm gap
  exact ⟨pr,sharp T.theory recn.axioms.w0 recn.axioms.w1 recn.faithful _
    (trace_label recn tr) tr.centered (half_pos hm) pr⟩

theorem charge_edge {run : Construction g} {B : Maxwell.Reference g}
    (r : run.Realizes B) {p : ℕ → ℕ} (h : StrictMono p)
    {M : ℝ} (hm : 0 < M) (gap : Silent (run.refine p h).hierarchy
      (run.refine p h).hierarchy.theory M) : Edge (run.refine p h).hierarchy (M/2) := by
  obtain ⟨_,_,_,_,l⟩ := r
  exact single_edge (l p h).reconstruction (l p h).trace (l p h).vacuumSectors hm gap

theorem sensor_nonzero (recn : T.Reconstructed) (tr : T.TraceTest) (ph : Nonempty (Phases T)) :
    centered T T.theory ≠ 0 := by
  intro e
  have pass (M : ℝ) (hm : 0 < M) := single_edge recn tr ph hm (by simp [Silent,e])
  obtain ⟨m,⟨p,_,u,_⟩,_⟩ := (pass 1 one_pos).2
  have contra := (pass (2*(m+1)) (by positivity)).1
  have : 2*(m+1)/2 ≤ m := u.1 ⟨by positivity,contra⟩
  linarith

end YMMassGap.Shift.OpenAI.Ward

#print axioms YMMassGap.Shift.OpenAI.Ward.exclusion
#print axioms YMMassGap.Shift.OpenAI.Ward.charge_edge
#print axioms YMMassGap.Shift.OpenAI.Ward.sensor_nonzero
