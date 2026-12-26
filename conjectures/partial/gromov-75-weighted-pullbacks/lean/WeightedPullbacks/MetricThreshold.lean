module

public import WeightedPullbacks.Positive

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Pullbacks.Frame

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Module LinearMap
open scoped ContDiff
variable {n a d k : ℕ}
open Wave3.JetDimension (Input pad cutJet agrees product_agrees)

lemma plain_positive (l : Fin n) (c : Assignment 0 d) {u : Pair n 0 d k}
    (hu : u ∈ Suitable l c k) : (atOrigin (rows c (squaredJet (pad u.1)) (pad u.2))).PosDef := by
  have hw : pad u.1 = initial n 0 := funext fun i => Fin.elim0 i
  have h : Ready l c (initial n 0) (pad u.2) := hw ▸ (show Ready l c (pad u.1) (pad u.2) from hu)
  have he := h.onto
  rw [flux_initial,top_directions] at he
  rw [hw]
  have hmat : atOrigin (rows c (squaredJet (initial n 0)) (pad u.2)) =
      normalMatrix (gradient (pad u.2)) := by ext; simp [normalMatrix,atOrigin,metric_zero]
  rw [hmat]
  exact positive_normal he

lemma necessary (hn : 0 < n) {c : Assignment a d} (h : UniversalFormal n c) :
    symDim n 2 ≤ a+d := by
  let l : Fin n := ⟨0,hn⟩
  let k := (a+d+1)*n*2 + 1
  let C : Assignment 0 (symDim n 2) := fun _ => none
  obtain ⟨z,hz⟩ := rich C l (fun i => Fin.elim0 i) (by omega)
  apply gromov75 a d n k c (by unfold k; omega)
  refine ⟨output C n k (seed z 0 k),mem_interior_iff_mem_nhds.mpr ?_⟩
  apply Filter.mem_of_superset (neighborhood hz (show 0 < k by unfold k; omega))
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨w,v,_,he⟩ := h _ (plain_positive l C hu)
  refine ⟨(squaredJet w,v),?_⟩
  funext p
  exact congrFun (congrFun he p.1) (coord p.2)

theorem all_orders : FormalThreshold := by
  intro n a d hn c hc
  refine ⟨⟨necessary hn,universal hn c hc⟩,?_⟩
  intro h g hg O hO p x k
  obtain ⟨w,z,_,he⟩ := universal hn c hc h g hg
  apply actual_superset c hO p x k
  refine ⟨truncate k w z,?_⟩
  rw [output_eq]
  funext i
  exact congrFun (congrFun he i.1) (coord i.2)

end Wave3.Pullbacks.Frame
end
