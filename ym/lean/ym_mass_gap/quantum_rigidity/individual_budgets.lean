module

public import ym_mass_gap.quantum_rigidity.reciprocal_rigidity
import Mathlib.Topology.Baire.CompleteMetrizable

/-! A common mass from individual reciprocal flexibility integrals.
Only arbitrarily late upper bounds are needed. The starting time, bound and
observation times can all vary with the state. The nonmeagreness condition
is an infrared estimate on a given theory and remains to be established. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter YMMassGap.ContinuumTarget YMMassGap.Vacuum

namespace YMMassGap.QuantumRigidity.ReciprocalRigidity

/-- Monotonicity of the accumulated flexibility fills in the times between
observations. No common schedule is needed. -/
theorem reciprocal_gap_iff_sparse {S : Bending.Spectrum} (h : S.Excited)
    {T : ℝ} (hT : S.cut < T) :
    0 < S.edge ↔ ∃ I : ℝ, ∀ R : ℝ, ∃ u ≥ R, (∫ t in T..u, relFlex S t) ≤ I := by
  rw [reciprocal_gap_iff h hT]
  constructor
  · rintro ⟨I, hI⟩
    exact ⟨I, fun R => ⟨max T R, le_max_right _ _, hI _ (le_max_left _ _)⟩⟩
  rintro ⟨I, hI⟩
  refine ⟨I, fun v hv => ?_⟩
  obtain ⟨u, hu, hb⟩ := hI v
  refine le_trans ?_ hb
  rw [← reciprocal_conservation_law h hT hv, ← reciprocal_conservation_law h hT (hv.trans hu)]
  exact sub_le_sub (one_div_le_one_div_of_le
    (M_pos_of_excited h (hT.trans_le (hv.trans hu))) (S.mean_anti (hT.trans_le hv) hu)) le_rfl

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma sparse_of_le_edge (S : Sector H) {x : H} (hx : S.center x ≠ 0)
    {d : ℝ} (hd : d ≤ (detector S hx).edge) : S.Sparse (S.center x) d := by
  have low : ∀ᵐ p ∂S.law (S.center x), (detector S hx).edge ≤ p 0 := bottom S x
  exact ⟨‖S.center x‖ ^ 2, fun r => ⟨max 0 r, le_max_right _ _,
    S.decay_of_support (low.mono fun _ hp => hd.trans hp) (le_max_left _ _)⟩⟩

/-- Zero centered vectors require no measurement. For any other state the
detector comes directly from the sector's joint energy-momentum law. -/
def IndividualBudget (S : Sector H) (x : H) : Prop :=
  ∀ hx : S.center x ≠ 0, ∃ T I : ℝ, 0 < T ∧ ∀ R : ℝ, ∃ u ≥ R,
    (∫ t in T..u, relFlex (detector S hx) t) ≤ I

theorem individualBudget_iff (S : Sector H) (x : H) :
    IndividualBudget S x ↔ ∃ δ > 0, S.Sparse (S.center x) δ := by
  constructor
  · intro test
    by_cases hx : S.center x = 0
    · exact ⟨1, one_pos, 0, fun r => ⟨r, le_rfl, by simp [hx]⟩⟩
    obtain ⟨T, I, hT, hI⟩ := test hx
    have pos := (reciprocal_gap_iff_sparse (excited S hx) (T := T) hT).mpr ⟨I, hI⟩
    exact ⟨_, pos, sparse_of_le_edge S hx le_rfl⟩
  · rintro ⟨δ, hδ, h⟩ hx
    have pos : 0 < (detector S hx).edge :=
      hδ.trans_le (le_csSup (Vacuum.bounded S hx) (S.support_of_sparse h))
    obtain ⟨I, hI⟩ := (reciprocal_gap_iff_sparse (excited S hx) (T := 1) one_pos).mp pos
    exact ⟨1, I, one_pos, hI⟩

variable {g : Gauge} {R : Reference g} (Q : Theory R)

/-- For a residual set of Hilbert-space probes, a single detector sees the
entire lower edge, even if it is zero or is not an eigenvalue. -/
theorem generic_detector :
    ∀ᶠ x in residual Q.H, ∃ hx : Q.sector.center x ≠ 0, ∀ d > 0,
      Q.sector.HasGap d ↔ d ≤ (detector Q.sector hx).edge := by
  let D := {e : ℝ | ∃ (x : Q.H) (h : Q.sector.center x ≠ 0), (detector Q.sector h).edge = e}
  obtain ⟨_, _, _, _, _, h⟩ := Q.fields.excited
  have hn : D.Nonempty := ⟨_, _, h, rfl⟩
  have h0 : 0 ∈ lowerBounds D := by
    rintro e ⟨x, hx, rfl⟩
    exact (detector Q.sector hx).nonneg
  have hm := isGLB_csInf hn ⟨0, h0⟩
  have gap (d : ℝ) (hd : 0 < d) : Q.sector.HasGap d ↔ d ≤ sInf D := by
    rw [Vacuum.gap_iff Q.sector (P := univ) (by simp)]
    exact ⟨fun h => hm.2 (by rintro e ⟨x, hx, rfl⟩; exact h.2 x (mem_univ _) hx),
      fun h => ⟨hd, fun x _ hx => h.trans (hm.1 ⟨_, hx, rfl⟩)⟩⟩
  let d (n : ℕ) := sInf D + 1 / ((n : ℝ) + 1)
  let bad (n : ℕ) := {x : Q.H | Q.sector.Sparse (Q.sector.center x) (d n)}
  have small : IsMeagre (⋃ n, bad n) := by
    refine isMeagre_iUnion fun n => IsNowhereDense.isMeagre ?_
    have ht : LocallyTotal (id : Q.H → Q.H) :=
      locallyTotal_of_dense (A := ContinuousLinearMap.id ℂ Q.H) denseRange_id
    rw [IsNowhereDense, (show IsClosed (bad n) from Q.sector.sparse_closed continuous_id _).closure_eq,
      ← not_nonempty_iff_eq_empty]
    intro hi
    have lt : sInf D < d n := lt_add_of_pos_right _ (by positivity)
    have pos := (hm.2 h0).trans_lt lt
    apply lt.not_ge
    apply (gap _ pos).mp
    refine (Q.sector.gap_iff_total (ht _ isOpen_interior hi)).mpr ⟨pos, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact interior_subset hx
  filter_upwards [small] with x hx
  have hbad (n : ℕ) : ¬ Q.sector.Sparse (Q.sector.center x) (d n) :=
    fun ht => hx (mem_iUnion.mpr ⟨n, ht⟩)
  have hc : Q.sector.center x ≠ 0 := fun h => hbad 0 ⟨0, fun r => ⟨r, le_rfl, by simp [h]⟩⟩
  have edge : (detector Q.sector hc).edge = sInf D := by
    refine le_antisymm ?_ (hm.1 ⟨_, hc, rfl⟩)
    by_contra! h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
    have hd : d n ≤ (detector Q.sector hc).edge := by unfold d; linarith
    exact hbad n (sparse_of_le_edge Q.sector hc hd)
  exact ⟨hc, fun d hd => edge.symm ▸ gap d hd⟩

/-- For a fixed theory, finite individual budgets on a nonmeagre set of
Hilbert states are equivalent to a unique sharp positive mass. -/
theorem mass_iff_individual_budgets :
    (∃! m : ℝ, Final.AtMass Q m) ↔ ¬ IsMeagre {x : Q.H | IndividualBudget Q.sector x} := by
  simp_rw [individualBudget_iff, ← Final.unique_mass]
  exact Q.massive_iff_nonmeagre continuous_id
    (locallyTotal_of_dense (A := ContinuousLinearMap.id ℂ Q.H) denseRange_id)

/-- One can instead measure a continuous family whose every open patch spans
densely. The finite bounds need only hold on a nonmeagre parameter set. -/
theorem mass_of_individual_budgets {E : Type*} [TopologicalSpace E]
    {A : E → Q.H} (hc : Continuous A) (ht : LocallyTotal A)
    {U : Set E} (hu : ¬ IsMeagre U) (test : ∀ u ∈ U, IndividualBudget Q.sector (A u)) :
    ∃! m : ℝ, Final.AtMass Q m := by
  apply (Final.unique_mass Q).mp
  apply Q.massive_iff.mpr
  apply Q.sector.gap_of_nonmeagre hc ht
  exact fun small => hu (IsMeagre.mono
    (fun u h => (individualBudget_iff Q.sector (A u)).mp (test u h)) small)

/-- The remaining tasks for each prescribed reference are to construct the
theory and to establish nonmeagreness for its own detectors. -/
theorem problem_iff_individual_budgets (tables : (g : Gauge) → Reference g) :
    Final.Problem tables ↔ ∀ g : Gauge, ∃ V : Theory (tables g),
      ¬ IsMeagre {x : V.H | IndividualBudget V.sector x} := by
  simp_rw [Final.Problem, mass_iff_individual_budgets, and_iff_right nonempty_gauge]

end YMMassGap.QuantumRigidity.ReciprocalRigidity
