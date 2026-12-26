module

public import Gromov.EqualMetrics.LocalWeights
public import Gromov.EqualMetrics.RareDefects

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set Gromov.Targets
open scoped ContDiff
variable {T J : Type} [Fintype T] {B : Set (Set (A T))} {hT : q < Fintype.card T}


namespace Fine

open Module Gromov.Avoid

variable {E F P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

lemma regular_neighborhood (f : E → F) (x : E) (hx : x ∈ regular f) :
    ∃ K : Set E, K ∈ 𝓝[regular f] x ∧ IsCompact K ∧
      dimH K ≤ ↑(finrank ℝ E - finrank ℝ F) := by
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨hx,L,hL,honto⟩ := hx
  let e := hL.implicitToOpenPartialHomeomorph f L honto
  let g := hL.implicitFunction f L honto (f x)
  obtain ⟨D,s,hs,hg⟩ := (hL.to_implicitFunction honto).exists_lipschitzOnWith
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  let K := Metric.closedBall (0 : L.ker) r
  have hc : ContinuousAt (fun y => (e y).2) x :=
    (e.continuousAt (hL.mem_implicitToOpenPartialHomeomorph_source honto)).snd
  have hev : ∀ᶠ y in 𝓝 x, (e y).2 ∈ K := by
    apply hc.preimage_mem_nhds
    rw [show e x = (f x,0) from hL.implicitToOpenPartialHomeomorph_self honto]
    exact Metric.closedBall_mem_nhds _ hr
  have hl : LipschitzOnWith D g K := hg.mono hsub
  refine ⟨g '' K,?_,(isCompact_closedBall _ _).image_of_continuousOn hl.continuousOn,?_⟩
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hev,
      mem_nhdsWithin_of_mem_nhds (hL.eq_implicitFunction honto)] with y hy hs' he
    exact ⟨(e y).2,hs',by rw [hy.1,← hx] at he; exact he⟩
  · have hk := L.toLinearMap.finrank_range_add_finrank_ker
    rw [honto,finrank_top] at hk
    refine hl.dimH_image_le.trans ((dimH_mono (subset_univ K)).trans ?_)
    rw [Real.dimH_univ_eq_finrank]
    exact Nat.cast_le.mpr (by omega)

lemma avoid_regular {X : Type} [TopologicalSpace X] {p : X → P}
    (hp : Continuous p) (ho : IsOpenMap p) (f : P × E → F)
    (hd : finrank ℝ (P × E) - finrank ℝ F < finrank ℝ P) :
    ∀ᶠ z in residual X, p z ∉ Prod.fst '' regular f := by
  choose K hn hc hm using fun x : regular f => regular_neighborhood f x x.property
  have hU (x : regular f) : Subtype.val ⁻¹' K x ∈ 𝓝 x := by
    have hh := hn x
    rw [nhdsWithin_eq_map_subtypeVal x.property] at hh
    exact hh
  obtain ⟨U,hu,hcov⟩ := countable_cover_nhds hU
  have he : ∀ᶠ z in residual X, ∀ x ∈ U, p z ∉ Prod.fst '' K x := by
    refine (eventually_countable_ball hu).mpr fun x _ =>
      residual_avoid hp ho ((hc x).image continuous_fst).isSigmaCompact ?_
    apply dense_compl_of_dimH_lt_finrank
    have hdim : dimH (Prod.fst '' K x) ≤ dimH (K x) :=
      (differentiable_fst (𝕜 := ℝ)).differentiableOn.dimH_image_le
    exact (hdim.trans (hm x)).trans_lt (Nat.cast_lt.mpr hd)
  filter_upwards [he] with z hz
  rintro ⟨x,hx,he⟩
  obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hcov.symm ▸ (mem_univ (⟨x,hx⟩ : regular f)) :
    (⟨x,hx⟩ : regular f) ∈ ⋃ i ∈ U, Subtype.val ⁻¹' K i)
  exact hz y hy ⟨x,hy',he⟩

end Fine

end Gromov.EqualMetrics.Folding
end
