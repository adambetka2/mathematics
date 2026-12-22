module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Calculus.Implicit

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Module Topology

namespace Gromov.Avoid

variable {E F P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

def regular (f : E → F) : Set E :=
  {x | f x = 0 ∧ ∃ L : E →L[ℝ] F, HasStrictFDerivAt f L x ∧ L.range = ⊤}

theorem regular_dim (f : E → F) :
    dimH (regular f) ≤ ↑(finrank ℝ E - finrank ℝ F) := by
  let := FiniteDimensional.completeSpace ℝ E
  by_contra! h
  obtain ⟨x,⟨hx,L,hL,honto⟩,hbig⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH h
  let e := hL.implicitToOpenPartialHomeomorph f L honto
  let g := hL.implicitFunction f L honto (f x)
  obtain ⟨K,s,hs,hg⟩ := (hL.to_implicitFunction honto).exists_lipschitzOnWith
  have hc : ContinuousAt (fun y => (e y).2) x :=
    (e.continuousAt (hL.mem_implicitToOpenPartialHomeomorph_source honto)).snd
  have hev : ∀ᶠ y in 𝓝 x, (e y).2 ∈ s := by
    apply hc.preimage_mem_nhds
    rw [show e x = (f x,0) from hL.implicitToOpenPartialHomeomorph_self honto]
    exact hs
  have hm : g '' s ∈ 𝓝[regular f] x := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hev,
      mem_nhdsWithin_of_mem_nhds (hL.eq_implicitFunction honto)]
      with y hy hs' he
    exact ⟨(e y).2,hs',by rw [hy.1,← hx] at he; exact he⟩
  have hk := L.toLinearMap.finrank_range_add_finrank_ker
  rw [honto,finrank_top] at hk
  apply (hbig _ hm).not_ge
  refine hg.dimH_image_le.trans ((dimH_mono (subset_univ s)).trans ?_)
  rw [Real.dimH_univ_eq_finrank]
  exact Nat.cast_le.mpr (by omega)

theorem simultaneous {n : ℕ} {ι : Type} [Countable ι] (hp : 0 < finrank ℝ P)
    (S : Set (P × (Fin n → ℝ))) (f : ι → P × (Fin n → ℝ) → Fin (n+1) → ℝ)
    (hf : ∀ x ∈ S, ∃ i, x ∈ regular (f i)) :
    Dense {p : P | ∀ x, (p,x) ∉ S} := by
  have hsub : S ⊆ ⋃ i, regular (f i) := fun x hx => mem_iUnion.mpr (hf x hx)
  have he : {p : P | ∀ x, (p,x) ∉ S} = (Prod.fst '' S)ᶜ := by
    ext p
    simp [Set.image,Prod.exists]
  rw [he]
  apply dense_compl_of_dimH_lt_finrank
  have hd : dimH (Prod.fst '' S) ≤ dimH S :=
    (differentiable_fst (𝕜 := ℝ)).differentiableOn.dimH_image_le
  refine (hd.trans (dimH_mono hsub)).trans_lt ?_
  rw [dimH_iUnion]
  refine lt_of_le_of_lt (b := ↑(finrank ℝ P - 1)) (iSup_le (fun i => ?_))
    (Nat.cast_lt.mpr (by omega))
  refine (regular_dim (f i)).trans ?_
  rw [finrank_prod,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin]
  exact Nat.cast_le.mpr (by omega)

end Gromov.Avoid
end
