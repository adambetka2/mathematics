module

public import gromov.rounds

@[expose] public section

/-! The two upper conclusions for the same Whitney-open dense family. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Gromov.Universal Gromov.Nash Gromov.Patching

namespace Gromov.Targets

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ,R n) ∞ M]
    {C : Cover n M} {A : Plan.System n q} {b : RingX n q}

theorem locally_open (hA : Plan.Inverts A b)
    (hU : GoodSet n (C.admissible b (Expr.budget A b))) :
    LocallyOpen n (C.admissible b (Expr.budget A b)) := by
  obtain ⟨D,H⟩ := refine_cover C
  obtain ⟨ρ,hρ⟩ := D.split
  intro X hX v
  obtain ⟨w,hw⟩ := hU.2.1 X hX
  have P : Prepared D (fromPlan hA) X := by
    refine ⟨hX.1,?_⟩
    rintro i _ ⟨p,hp,rfl⟩
    rw [H.chart i]
    exact hX.2 (parent i) _ ⟨p,H.inside i hp,rfl⟩
  obtain ⟨u,hu⟩ := nonlinear H hρ P v w
  refine ⟨u,fun h hh hc => ?_⟩
  obtain ⟨Y,hY,hv,hy,he⟩ := hu h hh hc
  exact ⟨Y,hw Y hY hy,hv,he⟩

/-- Uniform infinitesimal inversion and nonlinear local openness in the
original strong Whitney windows. -/
theorem joint : Joint := by
  intro n q hn hq M hM htop hsep hcount hcharts hman
  obtain ⟨C,ρ,A,b,hρ,hA,hU,_⟩ := global_linear hn hq M
  exact ⟨_,hU,infinitesimal hρ hA,locally_open hA hU⟩

end Gromov.Targets
end
