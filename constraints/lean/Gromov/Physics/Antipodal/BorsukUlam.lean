module

public import Gromov.Physics.Antipodal.Tag

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Antipodal

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S T : Submodule ℝ V} {ρ : ℝ} {m n : ℕ}

theorem borsuk_ulam (hρ : 0 < ρ) {v : Fin (m+1) → V} (hv : LinearIndependent ℝ v)
    {f : V → Fin m → ℝ} (hf : ContinuousOn f {x | ‖x‖ = ρ}) :
    ∃ x : V, ‖x‖ = ρ ∧ f x = f (-x) := by
  let S := Submodule.span ℝ (Set.range v)
  let _ : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  have he : (shell S ρ).Nonempty :=
    shell_nonempty hρ (Submodule.subset_span (Set.mem_range_self 0)) (hv.ne_zero 0)
  by_cases hm : m = 0
  · subst m
    obtain ⟨x,hx⟩ := he
    exact ⟨x,hx.2,Subsingleton.elim _ _⟩
  let _ : NeZero m := ⟨hm⟩
  let g (x : V) := f x - f (-x)
  have hc : ContinuousOn f (shell S ρ) := hf.mono fun _ hx => hx.2
  have hg : ContinuousOn g (shell S ρ) :=
    hc.sub (hc.comp continuous_neg.continuousOn (fun x hx => symmetric S ρ x hx))
  obtain ⟨x,hx,heq⟩ := obstruction (flag hρ hv) (compact S ρ) he hg
    (fun x _ => by simp [g])
  exact ⟨x,hx.2,sub_eq_zero.mp heq⟩

theorem finite_outputs (hρ : 0 < ρ) (hr : ¬FiniteDimensional ℝ V)
    {f : V → Fin m → ℝ} (hf : ContinuousOn f {x | ‖x‖ = ρ}) :
    ∃ x : V, ‖x‖ = ρ ∧ f x = f (-x) := by
  have hl : Cardinal.aleph0 ≤ Module.rank ℝ V :=
    le_of_not_gt (fun h => hr (Module.rank_lt_aleph0_iff.mp h))
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_rank
    (Cardinal.natCast_le_aleph0.trans hl : ((m+1:ℕ) : Cardinal) ≤ Module.rank ℝ V)
  exact borsuk_ulam hρ hv hf

end Gromov.Physics.Antipodal
