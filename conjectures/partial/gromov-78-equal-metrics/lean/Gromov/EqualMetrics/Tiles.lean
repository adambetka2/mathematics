module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Normed.Affine.AddTorsor

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}

open Set AffineMap
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {K : Set E}

def Piece (f : E → F) (A : Set E) : Prop :=
  IsCompact A ∧ ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) = dist x y

def Tiled (f : E → F) (K : Set E) : Prop :=
  ∃ S : Set (Set E), S.Finite ∧
    (∀ A ∈ S, A ⊆ K ∧ Piece f A) ∧ ∀ x ∈ K, ∃ A ∈ S, x ∈ A

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma Tiled.local_dist (h : Tiled f K) {x : E} :
    ∀ᶠ y in 𝓝[K] x, dist (f y) (f x) = dist y x := by
  obtain ⟨S,hs,hh,hc⟩ := h
  have he : ∀ᶠ y in 𝓝 x, ∀ A ∈ S, y ∈ A → x ∈ A := by
    refine (eventually_all_finite hs).mpr ?_
    intro A ha
    by_cases hz : x ∈ A
    · exact Eventually.of_forall fun _ _ => hz
    · filter_upwards [(hh A ha).2.1.isClosed.isOpen_compl.mem_nhds hz] with y hy
      exact fun ha => (hy ha).elim
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hyk
  obtain ⟨A,ha,hya⟩ := hc y hyk
  exact (hh A ha).2.2 y hya x (hy A ha hya)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma Tiled.cont (h : Tiled f K) : ContinuousOn f K := by
  intro x _
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact (tendsto_iff_dist_tendsto_zero.mp (show Tendsto id (𝓝[K] x) (𝓝 x)
    from nhdsWithin_le_nhds)).congr' ((h.local_dist (x := x)).mono fun _ hy => hy.symm)

lemma line_cont (a y : E) : Continuous (lineMap a y : ℝ → E) := by
  rw [show (lineMap a y : ℝ → E) = fun t : ℝ => (1-t) • a + t • y from
    funext (lineMap_apply_module a y)]
  fun_prop

omit [NormedSpace ℝ F] in
lemma Tiled.short (h : Tiled f K) (hk : Convex ℝ K) {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    dist (f x) (f y) ≤ dist x y := by
  let L : ℝ → E := lineMap x y
  let S := {t : ℝ | dist (f x) (f (L t)) ≤ t * dist x y}
  have hL : MapsTo L (Icc 0 1) K := fun _ h => hk.lineMap_mem hx hy h
  have hc : ContinuousOn (f ∘ L) (Icc 0 1) :=
    h.cont.comp (line_cont _ _).continuousOn hL
  have hs : IsClosed (S ∩ Icc 0 1) := by
    rw [Set.inter_comm]
    exact isClosed_Icc.isClosed_le (continuous_dist.comp_continuousOn ((continuousOn_const (c := f x)).prodMk hc))
      (continuous_id.mul continuous_const).continuousOn
  have hz : (0 : ℝ) ∈ S := by simp [S,L]
  have hi : Icc (0:ℝ) 1 ⊆ S := by
    apply hs.Icc_subset_of_forall_mem_nhdsWithin hz
    rintro t ⟨ht,ht0,ht1⟩
    have H : Tendsto L (𝓝[>] t) (𝓝[K] (L t)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(line_cont x y).continuousAt.continuousWithinAt,?_⟩
      filter_upwards [Ioc_mem_nhdsGT ht1] with s hst
      exact hL ⟨ht0.trans hst.1.le,hst.2⟩
    filter_upwards [Ioc_mem_nhdsGT ht1,
      H.eventually h.local_dist] with s hst hsd
    have he : dist (f (L t)) (f (L s)) = (s-t) * dist x y := by
      rw [dist_comm,hsd]
      exact (dist_lineMap_lineMap x y s t).trans
        (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hst.1)])
    change dist (f x) (f (L t)) ≤ t * dist x y at ht
    change dist (f x) (f (L s)) ≤ s * dist x y
    linarith [dist_triangle (f x) (f (L t)) (f (L s))]
  simpa [S,L] using hi (right_mem_Icc.mpr zero_le_one)

end Gromov.EqualMetrics.Folding
end
