module

public import JetDimension.NormalJets
public import WeightedPullbacks.Projection

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}


lemma separate_rows (hq : Fintype.card (Steps n m) ≤ q) (z : Jet n (Fin q) ℝ) :
    ∃ w : Jet n (Fin q) ℝ, ∀ᶠ t : ℝ in 𝓝[≠] 0, independent m (z + t • w) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Steps n m) ≤ Fintype.card (Fin q) by simpa using hq)
  let w : Jet n (Fin q) ℝ := fun r => Function.extend key
    (fun i => if e i = r then (1:ℝ) else 0) 0
  let L : Module.End ℝ (Steps n m → ℝ) :=
    { toFun := fun g j => ∑ i, g i * z (e j) (key i)
      map_add' := by intros; ext; simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum,mul_assoc] }
  have hc := ((Module.End.finite_spectrum (-L)).sdiff (t := ({0} : Set ℝ))).isClosed
  have hn : (0 : ℝ) ∈ (spectrum ℝ (-L) \ {0})ᶜ := by simp
  refine ⟨w,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.isOpen_compl.mem_nhds hn),
    self_mem_nhdsWithin] with t ht ht'
  have hu : t ∉ spectrum ℝ (-L) := fun h => ht ⟨h,ht'⟩
  have hi := ((Module.End.isUnit_iff _).mp (spectrum.notMem_iff.mp hu)).1
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  have hh : (algebraMap ℝ (Module.End ℝ (Steps n m → ℝ)) t - -L) g = 0 := by
    funext j
    have hr := congrArg (EuclideanSpace.proj (𝕜 := ℝ) (e j)) hg
    rw [map_sum,map_zero] at hr
    simp only [map_smul,smul_eq_mul] at hr
    change ∑ i, g i * (z (e j) (key i) + t * w (e j) (key i)) = 0 at hr
    have hw (i : Steps n m) : w (e j) (key i) = if i = j then 1 else 0 := by
      unfold w
      rw [key_inj.extend_apply]
      simp
    simp only [hw,mul_add,Finset.sum_add_distrib,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hr
    rw [Algebra.algebraMap_eq_smul_one,sub_neg_eq_add]
    change t * g j + ∑ i, g i * z (e j) (key i) = 0
    rw [add_comm,mul_comm t,hr]
  rw [hi (hh.trans (map_zero _).symm)]
  simp

lemma surj_near {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedSpace ℝ V] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {F : V → W} (h : ContDiff ℝ ∞ F) (x : V)
    (hx : Function.Surjective (fderiv ℝ F x)) :
    ∀ᶠ y in 𝓝 x, Function.Surjective (fderiv ℝ F y) := by
  let L := fun t => (fderiv ℝ F t).toLinearMap
  have hr := Pullbacks.Frame.rank_open x L fun v =>
    (h.continuous_fderiv (by simp)).continuousAt.clm_apply continuousAt_const
  filter_upwards [hr] with t ht
  have he : (L x).range = ⊤ := range_eq_top.mpr hx
  rw [he,finrank_top] at ht
  exact range_eq_top.mp (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ht))

lemma free_seed (hn : 0 < n) (hq : count n m ≤ q) (hk : 0 < k) :
    ∃ y : Domain n q k m, independent m (unpack y) ∧
      ∀ S ∈ 𝓝 y, output components k m '' S ∈ 𝓝 (output (components (m := m)) k m y) := by
  obtain ⟨U,hU⟩ := onto (allPattern n m) (q := q) (by rwa [cardinal])
  let z : Jet n (Fin q) ℝ := fun r => wave (U r)
  obtain ⟨w,hw⟩ := separate_rows ((steps_le hn m).trans hq) z
  let F := output (q := q) (components (n := n) (m := m)) k m
  have hf : ContDiff ℝ ∞ F := smooth_output _ _ _ _
  have hc : Tendsto (fun t : ℝ => trim k m (z + t • w)) (𝓝 0) (𝓝 (trim k m z)) := by
    have hd : Continuous (fun t : ℝ => trim k m (z + t • w)) :=
      continuous_pi fun i => continuous_const.add (continuous_id.smul continuous_const)
    simpa using hd.tendsto 0
  obtain ⟨s,hs,hs'⟩ := (hw.and ((hc.eventually (surj_near hf _ (hU k))).filter_mono
    nhdsWithin_le_nhds)).exists
  let y := trim k m (z + s • w)
  refine ⟨y,(cut_independent _ (Nat.lt_add_of_pos_left hk)).mpr hs,?_⟩
  intro S hS
  have hd := hf.contDiffAt.hasStrictFDerivAt
    ((hf.differentiable (by simp) y).hasFDerivAt) (by simp)
  have he := hd.map_nhds_eq_of_surj (range_eq_top.mpr hs')
  change F '' S ∈ 𝓝 (F y)
  rw [← he]
  exact image_mem_map hS

end Wave3.JetDimension.Graded
end
