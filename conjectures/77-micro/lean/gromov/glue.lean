module

public import gromov.piece

@[expose] public section

/-! Locally finite gluing of the chart rules yields a global smooth
solution of the linearized equation for every smooth tensor. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Universal

namespace Gromov.Targets

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {C : Cover n M} {ρ : Partition n M} {A : Plan.System n q} {b : RingX n q}
    {X : M → R q} {h : Tensors n M}

def glue (C : Cover n M) (ρ : Partition n M) (A : Plan.System n q) (b : RingX n q)
    (X : M → R q) (h : Tensors n M) (p : M) : R q :=
  ∑ i ∈ ρ.fintsupport p, piece C ρ A b X h i p

lemma glue_germ (C : Cover n M) (ρ : Partition n M) (A : Plan.System n q) (b : RingX n q)
    (X : M → R q) (h : Tensors n M) (c : Chart n M) {x : R n} (hx : x ∈ c.val.target) :
    localMap (glue C ρ A b X h) c =ᶠ[𝓝 x]
      localMap (∑ i ∈ ρ.fintsupport (c.val.symm x), piece C ρ A b X h i) c := by
  have he := sum_near ρ (c.val.symm.continuousAt hx)
    (fun i y => piece C ρ A b X h i (c.val.symm y))
    (fun _ _ => Eventually.of_forall fun _ h => piece_zero h)
  filter_upwards [he] with y hy
  simp only [localMap,glue,Function.comp_apply,Finset.sum_apply]
  exact hy

variable [T2Space M] [IsManifold 𝓘(ℝ,R n) ∞ M]

theorem glue_smooth (hρ : Inside ρ C) (hX : X ∈ C.admissible b (Expr.budget A b))
    (hh : SmoothTensor h) : SmoothMap n (glue C ρ A b X h) := by
  intro c
  apply (onPatch_iff c.val.open_target _).mp
  intro x
  apply ContDiffAt.congr_of_eventuallyEq _ (glue_germ C ρ A b X h c x.property)
  simp only [localMap,Function.comp_def,Finset.sum_apply]
  exact ContDiffAt.sum fun i _ => patch_of_map (piece_smooth hρ hX hh i) c x

theorem glue_inverse (hρ : Inside ρ C) (hA : Plan.Inverts A b)
    (hX : X ∈ C.admissible b (Expr.budget A b)) (hh : SmoothTensor h) :
    same (linearized X (glue C ρ A b X h)) h := by
  intro c x hx
  funext a d
  rw [linearized_germ (glue_germ C ρ A b X h c hx)]
  have he := fun i (_ : i ∈ ρ.fintsupport (c.val.symm x)) =>
    patch_of_map (piece_smooth hρ hX hh i) c ⟨x,hx⟩
  rw [linearized_sum X _ _ c x he]
  calc
    _ = ∑ i ∈ ρ.fintsupport (c.val.symm x), ρ i (c.val.symm x) * h c x a d :=
      Finset.sum_congr rfl fun _ hi => piece_inverse hρ hA hX hh c x hx hi a d
    _ = h c x a d := by
      rw [← Finset.sum_mul,ρ.sum_finsupport' _ (mem_univ _) (ρ.finsupport_subset_fintsupport _),
        one_mul]

/-- Joint global surjectivity on a strong Whitney-open dense set.
This version shows the explicit partition formula. -/
theorem global_linear (hn : 0 < n) (hq : slots n < q) (M : Type)
    [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ,R n) ∞ M] :
    ∃ (C : Cover n M) (ρ : Partition n M) (A : Plan.System n q) (b : RingX n q),
      Inside ρ C ∧ Plan.Inverts A b ∧ GoodSet n (C.admissible b (Expr.budget A b)) ∧
        ∀ X ∈ C.admissible b (Expr.budget A b), ∀ h : Tensors n M, SmoothTensor h →
          SmoothMap n (glue C ρ A b X h) ∧ same (linearized X (glue C ρ A b X h)) h := by
  obtain ⟨b,_,A,hA,hcov⟩ := Plan.uniform hn hq
  obtain ⟨C⟩ := Cover.exists_cover n M
  obtain ⟨ρ,hρ⟩ := C.split
  exact ⟨C,ρ,A,b,hρ,hA,C.goodSet hn hq hcov hA,fun _ hX _ hh =>
    ⟨glue_smooth hρ hX hh,glue_inverse hρ hA hX hh⟩⟩

end Gromov.Targets
end
