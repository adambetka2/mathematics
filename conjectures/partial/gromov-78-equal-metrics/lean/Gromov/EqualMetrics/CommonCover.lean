module

public import Gromov.EqualMetrics.Blend

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}


open Set Gromov.Targets
open scoped Manifold ContDiff

variable {E : Type} [NormedAddCommGroup E] {S : Set E} {f : Fin k → E → A (Fin q)}

lemma tiled_cover (hs : IsCompact S) (h : ∀ a, Tiled (f a) S) :
    ∃ (J : Type) (_ : Fintype J) (z : J → E) (U : J → Set E),
      (∀ j, IsOpen (U j)) ∧ S ⊆ ⋃ j, U j ∧
      (∀ a, ∀ x ∈ S, ∀ i, x ∈ U i → dist (f a (z i)) (f a x) ≤ 1) ∧
      ∀ a, ∀ x ∈ S, ∀ i j, x ∈ U i → x ∈ U j →
        dist (f a (z i)) (f a (z j)) = dist (z i) (z j) := by
  classical
  choose L hl hp hc using h
  let V (y : S) := interior {x | dist y.val x ≤ 1 ∧ ∀ a, ∀ B ∈ L a, x ∈ B → y.val ∈ B}
  have hv : S ⊆ ⋃ y : S, V y := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hu : ∀ᶠ u in 𝓝 x, ∀ a, ∀ B ∈ L a, u ∈ B → x ∈ B := by
      refine eventually_all.mpr fun a => (eventually_all_finite (hl a)).mpr ?_
      intro B hB
      by_cases hx : x ∈ B
      · exact Eventually.of_forall fun _ _ => hx
      · filter_upwards [(hp _ _ hB).2.1.isClosed.isOpen_compl.mem_nhds hx] with y hy
        exact fun h => (hy h).elim
    filter_upwards [hu,Metric.ball_mem_nhds x zero_lt_one] with y hy hd
    exact ⟨(dist_comm _ _).trans_le (Metric.mem_ball.mp hd).le,hy⟩
  obtain ⟨s,hS⟩ := hs.elim_finite_subcover V (fun _ => isOpen_interior) hv
  refine ⟨s,inferInstance,fun i => i.val.val,fun i => V i.val,fun _ => isOpen_interior,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,hu⟩ := mem_iUnion₂.mp (hS hx)
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hu⟩
  · intro a x hx i hi
    obtain ⟨B,hB,hxB⟩ := hc a x hx
    obtain ⟨hd,hv⟩ := interior_subset hi
    exact ((hp a B hB).2.2 _ (hv a B hB hxB) _ hxB).trans_le hd
  · intro a x hx i j hi hj
    obtain ⟨B,hB,hxB⟩ := hc a x hx
    exact (hp a B hB).2.2 _ ((interior_subset hi).2 a B hB hxB) _ ((interior_subset hj).2 a B hB hxB)

lemma view_dist {x y : A (Fin q)} {d : ℝ} (hd : dist x y ≤ d) :
    ‖x.ofLp - y.ofLp‖ ≤ d := by
  apply (pi_norm_le_iff_of_nonneg (dist_nonneg.trans hd)).mpr
  intro i
  rw [Pi.sub_apply,← dist_eq_norm]
  exact (PiLp.dist_apply_le x y i).trans hd

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]

lemma smooth_tiles (hs : IsCompact S) (h : ∀ a, Tiled (f a) S)
    {p : M → E} (hp : Continuous p) (hS : ∀ x, p x ∈ S) {μ : ℝ} (hμ : 0 < μ) :
    ∃ G : Fin k → M → R q, (∀ a, ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ (G a)) ∧
      (∀ a b, EqualMetric (n := n) (G a) (G b)) ∧
      ∀ a x, ‖G a x - μ • (f a (p x)).ofLp‖ ≤ μ := by
  obtain ⟨J,t,z,U,ho,hu,hd,he⟩ := tiled_cover hs h
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  have hc : univ ⊆ ⋃ j, p ⁻¹' U j := by
    intro x _
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hu (hS x))
    exact mem_iUnion.mpr ⟨j,hj⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,R n) isClosed_univ
    (fun j => p ⁻¹' U j) (fun j => (ho j).preimage hp) hc
  let v (a : Fin k) (i : J) := μ • f a (z i)
  refine ⟨fun a => blend ρ (v a),fun _ => blend_smooth _ _,?_,?_⟩
  · intro a b
    apply blend_metric
    intro x i j hi hj
    have hd' := he a (p x) (hS x) i j (hρ _ hi) (hρ _ hj)
    have he' := he b (p x) (hS x) i j (hρ _ hi) (hρ _ hj)
    unfold v
    rw [dist_smul₀,dist_smul₀,hd',he']
  · intro a x
    dsimp only [blend]
    rw [transfer]
    apply view_dist (y := μ • f a (p x))
    refine close_mean (total ρ x) (fun i => ρ.nonneg i x) ?_
    intro i hi
    have hxi : x ∈ tsupport (ρ i) := subset_closure (s := Function.support (ρ i)) hi
    unfold v
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos hμ]
    exact mul_le_of_le_one_right hμ.le (hd a _ (hS x) i (hρ _ hxi))

end Gromov.EqualMetrics.Folding
end
