module

public import gromov.curved.surface_glue

@[expose] public section

/-! The finite collection of frame choices gives one smooth differential operator for every smooth metric in dimension four. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface.ChartRing

open Gromov.Jets Gromov.Universal Gromov.Curved.FreeMap

variable {m : R 4 → Mat 4} {F : R 2 → R 4} {g : R 2 → Mat 2} {O : Set (R 2)}
    {p : Pair} {K : Param}

def formula (hm : Metric m) (z : Large) : DataJet →L[ℝ] R 4 := ∑ p, term hm p z

theorem correct (hm : Metric m) (ho : IsOpen O) (hf : OnPatch O F)
    (ht : Whitney.Meets (domain (ambient hm)) F O) (hg : OnPatch O g)
    (hs : SymmetricOn O g) (x : O) :
    change m F (fun y => formula hm (jet orderBound F y) (jet orderBound g y)) x.val = g x.val := by
  let Z := fun p => blockTerm hm p F g
  have he (y) : formula hm (jet orderBound F y) (jet orderBound g y) = ∑ p, Z p y :=
    map_sum (ContinuousLinearMap.apply ℝ (R 4) (jet orderBound g y))
      (fun p => term hm p (jet orderBound F y)) Finset.univ
  have hz (p) : ContDiffAt ℝ ∞ (Z p) x.val :=
    ((term_smooth hm (ht _ x.property) p).comp (f := jet orderBound F) x.val
      (jet_smooth (hf x) orderBound)).clm_apply (jet_smooth (hg x) orderBound)
  simp only [he]
  rw [Atlas.finite _ _ (fun p _ => hz p)]
  calc
    _ = ∑ p, (weights (ambient hm)).w p (jet bound F x.val) • g x.val :=
      Finset.sum_congr rfl fun p _ => term_correct hm ho hf ht hg hs p x
    _ = _ := by
      rw [← Finset.sum_smul,(weights (ambient hm)).sums (jet bound F x.val) (ht _ x.property),one_smul]

theorem solver : Atlas.Coordinate 2 4 orderBound := by
  intro m hm
  refine ⟨domain (ambient hm),formula hm,(open_valid _).preimage restrictJet.continuous,?_,
    fun _ hz => ContDiffAt.sum fun p _ => term_smooth hm hz p,?_⟩
  · intro U ho o X hx
    obtain ⟨ι,hi,Y,hy,hd⟩ := dense_patch (ambient hm) U ho o X hx
    exact ⟨ι,hi,Y,hy,hd⟩
  · exact fun ho hx ht hg hs x hy => correct hm ho hx ht hg hs ⟨x,hy⟩

end Gromov.Curved.Surface.ChartRing
end
