module

public import gromov.curved.surface_local

@[expose] public section

/-! A partition on the open union. Each weight vanishes throughout a neighborhood of every point where its rule is undefined. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface.ChartRing

open Gromov.Jets Gromov.Universal Gromov.Curved.FreeMap

structure Weights (K : Param) where
  w : Pair → Source → ℝ
  smooth : ∀ i y, y ∈ valid K → ContDiffAt ℝ ∞ (w i) y
  sums : ∀ y, y ∈ valid K → ∑ i, w i y = 1
  off : ∀ i y, y ∈ valid K → y ∉ good i K → w i =ᶠ[𝓝 y] 0

def weights (K : Param) : Weights K := Classical.choice (by
  classical
  choose f hs hf hI using fun i => (open_good i K).exists_contDiff_support_eq (n := ⊤)
  let W := fun i => ⋂ j, {y : Source | f j y < 2 * f i y}
  have hw (i) : IsOpen (W i) := isOpen_iInter_of_finite fun j =>
    isOpen_lt (hf j).continuous (continuous_const.mul (hf i).continuous)
  choose g ht hg hJ using fun i => (hw i).exists_contDiff_support_eq (n := ⊤)
  let S := fun y => ∑ i, g i y
  have sm : ContDiff ℝ ∞ S := ContDiff.sum fun i _ => hg i
  have pos (y) (hy : y ∈ valid K) : ∃ j, 0 < f j y := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    rw [← hs j] at hj
    exact ⟨j,lt_of_le_of_ne (hI j ⟨y,rfl⟩).1 (Ne.symm (Function.mem_support.mp hj))⟩
  have hn (y) (hy : y ∈ valid K) : S y ≠ 0 := by
    obtain ⟨j,hj⟩ := pos y hy
    obtain ⟨i,hi,hm⟩ := Finset.univ.exists_max_image (fun i => f i y) ⟨j,Finset.mem_univ _⟩
    have hp : 0 < f i y := hj.trans_le (hm j (Finset.mem_univ _))
    have hh : y ∈ W i := mem_iInter.mpr fun k =>
      (hm k (Finset.mem_univ _)).trans_lt (by linarith)
    rw [← ht i] at hh
    exact ne_of_gt (Finset.sum_pos' (fun l _ => (hJ l ⟨y,rfl⟩).1)
      ⟨i,hi,lt_of_le_of_ne (hJ i ⟨y,rfl⟩).1 (Ne.symm (Function.mem_support.mp hh))⟩)
  refine ⟨⟨fun i y => g i y / S y,fun i y hy => (hg i).contDiffAt.div sm.contDiffAt (hn y hy),
    fun y hy => ?_,fun i y hy hi => ?_⟩⟩
  · rw [← Finset.sum_div]
    exact div_self (hn y hy)
  obtain ⟨j,hj⟩ := pos y hy
  have he : f i y = 0 := by
    by_contra h
    exact hi (by rw [← hs]; exact h)
  have he' : y ∈ {z | 2 * f i z < f j z} := by simpa [he] using hj
  filter_upwards [(isOpen_lt (continuous_const.mul (hf i).continuous)
    (hf j).continuous).eventually_mem he'] with z hz
  have hz' : g i z = 0 := by
    by_contra h
    have h' : z ∈ W i := by rw [← ht]; exact h
    exact (not_lt.mpr (le_of_lt hz)) (mem_iInter.mp h' j)
  simp [hz'])

end Gromov.Curved.Surface.ChartRing
end
