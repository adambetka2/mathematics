module

public import gromov.curved.atlas_reduction

@[expose] public section

/-! All manifolds and all smooth pseudo-metrics in the classical generic free range. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.FreeMap

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

theorem patch_solver (hn : 0 < n) (hq : slots n + 2*n ≤ q) :
    Atlas.Coordinate n q 2 := by
  intro m hm
  let op := fun z : Tower n 2 (R q) =>
    (sharp m (value n 2 (R q) z)).comp ((response m z).comp (value n 2 (Mat n)))
  have hg := kappa_smooth hm
  refine ⟨test (kappa m),op,open_test hg,?_,?_,?_⟩
  · intro U hU y X hX
    obtain ⟨Y,hy,hd⟩ := dense_patch hq (by omega) hg hU y
    exact ⟨_,inferInstance,Y,hy,hd X hX⟩
  · intro z hz
    exact (hm.raise.comp (value n 2 (R q)).contDiff).contDiffAt.clm_comp
      ((response_smooth hm hz).clm_comp contDiffAt_const)
  · intro U X g hU hX ht hg' hs x hx
    have he : (fun w => op (jet 2 X w) (jet 2 g w)) = raised m X (output m X g) := by
      funext w
      simp only [op,ContinuousLinearMap.comp_apply,value_jet]
      rfl
    rw [he]
    exact output_spec hm hU hX hg' hs ht ⟨x,hx⟩

theorem manifold (hn : 0 < n) (hq : slots n + 2*n ≤ q) (M N : Type)
    [Nonempty M] [Nonempty N] [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N]
    {h : Tensors q N} (hh : PseudoMetric h) :
    ∃ U : Set (M → N), Generic n q U ∧ Inverts n h U :=
  Atlas.local_to_global (patch_solver hn hq) M N hh

end Gromov.Curved.FreeMap
end
