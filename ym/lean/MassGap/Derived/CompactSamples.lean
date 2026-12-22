module

public import MassGap.AxisContinuum.Density
public import MassGap.ContinuumTarget.Target

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set TopologicalSpace YMMassGap.ContinuumTarget
namespace YMMassGap.ContinuumBridge

theorem compact_samples {g : Gauge} {R : Reference g} (Q : Theory R) :
    ∃ v : ℕ → Q.H, (∀ j, v j ∈ AxisContinuum.compactStates Q.fields) ∧
      Dense (Submodule.span ℂ (Set.range v) : Set Q.H) := by
  have := Q.fields.separable
  obtain ⟨s, hs, hc, hcl⟩ :=
    (IsSeparable.of_separableSpace (AxisContinuum.compactStates Q.fields)).exists_countable_dense_subset
  have h0 : (Q.fields.vacuum : Q.H) ∈ closure s := hcl ⟨_, _, .unit, rfl⟩
  obtain ⟨v, rfl⟩ := hc.exists_eq_range (closure_nonempty_iff.mp ⟨_, h0⟩)
  refine ⟨v, fun j => hs (mem_range_self j), ?_⟩
  let V := Submodule.span ℂ (range v)
  have h : Submodule.span ℂ (AxisContinuum.compactStates Q.fields) ≤ V.topologicalClosure :=
    Submodule.span_le.mpr (hcl.trans (Submodule.closure_subset_topologicalClosure_span _))
  exact fun x => closure_minimal (show _ ⊆ (V.topologicalClosure : Set Q.H) from h)
    V.isClosed_topologicalClosure (AxisContinuum.total Q.fields x)

end YMMassGap.ContinuumBridge
