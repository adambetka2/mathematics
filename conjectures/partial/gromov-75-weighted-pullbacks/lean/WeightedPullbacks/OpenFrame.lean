module

public import WeightedPullbacks.JetLimit

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Pullbacks.Frame

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Module LinearMap
open scoped ContDiff
variable {n a d k : ℕ}
open Wave3.JetDimension (Input pad cutJet agrees product_agrees)

lemma continuous_principal (c : Assignment a d) (l : Fin n) (k : ℕ) (u : Source n a d) :
    Continuous (fun x : Pair n a d k => principal l c (pad x.1) (pad x.2) u) := by
  have hr (o : Option (Fin a)) (b : MI n) :
      ContDiff ℝ 1 fun x : Pair n a d k => root (pad x.1) o b := by
    cases o with
    | none => exact contDiff_const
    | some i => exact (smooth_pad i b).comp contDiff_fst
  have hf (r : Fin d) (i : Fin n) (b : MI n) :
      Continuous fun x : Pair n a d k => flux c (pad x.1) (pad x.2) r i b := by
    apply ContDiff.continuous (n := 1) (𝕜 := ℝ)
    unfold flux
    apply smooth_times
    · exact fun m => smooth_times _ _ _ (hr _) (hr _)
    · exact fun m => (smooth_pad r _).comp contDiff_snd
  have hg (r : Fin d) (t : SymSlotP n 2) :
      Continuous fun x : Pair n a d k => gram (pad x.2) r t 0 := by
    simp only [gram,times_zero,delta]
    exact ((smooth_pad r _).continuous.comp continuous_snd).mul
      ((smooth_pad r _).continuous.comp continuous_snd)
  have hc (o : Option (Fin a)) (b : MI n) := (hr o b).continuous
  simp only [principal,LinearMap.coe_mk,AddHom.coe_mk,project,top]
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    exact continuous_finsetSum _ (fun r _ => (hf r i 0).mul continuous_const)
  · apply continuous_pi
    intro t
    simp only [Pi.sub_apply,Pi.add_apply,shapeForm,drift,delta,changeForm]
    fun_prop

def Suitable (l : Fin n) (c : Assignment a d) (k : ℕ) : Set (Pair n a d k) :=
  {u | Ready l c (pad u.1) (pad u.2)}

lemma suitable_open (l : Fin n) (c : Assignment a d) (k : ℕ) : IsOpen (Suitable l c k) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let L (u : Pair n a d k) := principal l c (pad u.1) (pad u.2)
  have hr := rank_open x L (fun v => (continuous_principal c l k v).continuousAt)
  have hh : ∀ᶠ u in 𝓝 x, ∀ i, 0 < pad u.1 i 0 := by
    exact eventually_all.mpr fun i => (isOpen_lt continuous_const
      ((smooth_pad i 0).continuous.comp continuous_fst)).mem_nhds (hx.2 i)
  filter_upwards [hr,hh] with u hu hp
  refine ⟨range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_),hp⟩
  have ht : (L x).range = ⊤ := range_eq_top.mpr hx.1
  rw [ht,finrank_top] at hu
  exact le_antisymm (Submodule.finrank_le _) hu

lemma pad_seed (hk : 0 < k) (w : Maps n a) : Matches (pad (cutJet k w)) w 3 := by
  intro i b hb
  have he (j : Fin n) : b j < k+2 := by
    have hh : b j ≤ deg b := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)
    omega
  simp only [pad,dite_eq_left he]
  rfl

lemma neighborhood {c : Assignment a d} {l : Fin n} {z : Maps n d} (h : Rich c l z) (hk : 0 < k) :
    output c n k '' Suitable l c k ∈ 𝓝 (output c n k (seed z a k)) := by
  have hh : seed z a k ∈ Suitable l c k :=
    (ready_initial h).matches (pad_seed hk (initial n a)) (pad_seed hk z)
  have hd := smooth_output c n k
  have hd' := hd.contDiffAt.hasStrictFDerivAt
    ((hd.differentiable (by simp) (seed z a k)).hasFDerivAt) (by simp)
  rw [← hd'.map_nhds_eq_of_surj (range_eq_top.mpr (onto h k))]
  exact Filter.image_mem_map ((suitable_open l c k).mem_nhds hh)

end Wave3.Pullbacks.Frame
end
