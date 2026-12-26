module

public import Gromov.EqualMetrics.CommonOutputs
public import Gromov.EqualMetrics.Approximate

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set Gromov.Targets
open scoped Manifold ContDiff
variable {T J : Type} [Fintype T] [Fintype J] {d : ℕ}
variable {B : Set (Set (A T))} {Z : Shift T → A T} {W : Set (Shift T)}
  (s : Scheme T J B Z W)
variable {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    {h : M → Shift T} {τ : M → R d} {p : Params T J d} {μ : ℝ} {f g : A T → A (Fin q)}


omit [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ,R n) ∞ M] in
lemma Scheme.output_continuous (hh : Continuous h) (ht : Continuous τ) (μ : ℝ)
    (f : A T → A (Fin q)) :
    Continuous (fun z : Params T J d × M => s.output h τ z.1 μ f z.2) := by
  let L (z : Params T J d × M) := h z.2 + z.1.1
  have hc : Continuous L := (hh.comp continuous_snd).add continuous_fst.fst
  have ha (j : J) : Continuous (fun z : Params T J d × M => s.theta h τ z.1 j z.2) := by
    refine ((s.smooth_β j).continuous.comp hc).mul ?_
    have hw : Continuous (fun z : Params T J d × M => z.1.2 j) :=
      (continuous_apply _).comp continuous_fst.snd
    exact hw.clm_apply (continuous_const.prodMk (ht.comp continuous_snd))
  have hr (i : J ⊕ J) : Continuous (fun z : Params T J d × M => s.weight h τ z.1 μ i z.2) := by
    cases i with
    | inl i => exact (continuous_const (y := μ)).smul (((s.smooth_r i).continuous.comp hc).sub (ha i))
    | inr i => exact (continuous_const (y := μ)).smul (ha i)
  unfold output realizeMap
  exact continuous_finsetSum _ fun i _ => (hr i).smul continuous_const

omit [TopologicalSpace M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ,R n) ∞ M] in
lemma Scheme.initial (h : M → Shift T) (τ : M → R d) (b : Shift T)
    (μ : ℝ) (f : A T → A (Fin q)) (x : M) :
    s.output h τ (b,0) μ f x = μ • (∑ i, s.r i (h x + b) • f (s.u i)).ofLp := by
  rw [← transfer]
  simp [output,realizeMap,weight,nodes,theta,Fintype.sum_sum_type,Finset.smul_sum,mul_smul]

omit [TopologicalSpace M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ,R n) ∞ M] in
lemma Scheme.initial_bound {b : Shift T} (τ : M → R d) {x : M} (hw : h x+b ∈ W)
    (hμ : 0 < μ) (hf : FitsGrid B Z W f) :
    ‖s.output h τ (b,0) μ f x - μ • (f (Z (h x+b))).ofLp‖ ≤ μ := by
  rw [s.initial,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hμ]
  refine mul_le_of_le_one_right hμ.le (view_dist (close_mean (s.total _ hw) (fun i => s.pos_r i _) ?_))
  intro i hi
  obtain ⟨hu,hd⟩ := s.near i _ hi
  exact (hf _ hw _ _ hu (fun _ _ h => h)).trans_le hd.le

variable {F : Fin k → M → R q} {K : Set M} {ε : ℝ}

omit [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ,R n) ∞ M] in
lemma Scheme.open_error (hh : Continuous h) (ht : Continuous τ) (hF : ∀ i, Continuous (F i))
    (hK : IsCompact K) (f : Fin k → A T → A (Fin q))
    (hp : ∀ i, ∀ x ∈ K, ‖s.output h τ p μ (f i) x - F i x‖ < ε) :
    ∃ V : Set (Params T J d), IsOpen V ∧ p ∈ V ∧
      ∀ p' ∈ V, ∀ i, ∀ x ∈ K, ‖s.output h τ p' μ (f i) x - F i x‖ < ε := by
  let U (i : Fin k) := {z : Params T J d × M | ‖s.output h τ z.1 μ (f i) z.2 - F i z.2‖ < ε}
  have ho : IsOpen (⋂ i, U i) :=
    isOpen_iInter_of_finite fun i => isOpen_lt
      (((s.output_continuous hh ht μ (f i)).sub ((hF i).comp continuous_snd)).norm) continuous_const
  have he : {p} ×ˢ K ⊆ ⋂ i, U i := by
    rintro ⟨u,x⟩ ⟨hu,hx⟩
    change u = p at hu
    subst u
    exact mem_iInter.mpr fun i => hp i _ hx
  obtain ⟨V,_,ho,_,hv,hk,hs⟩ := generalized_tube_lemma isCompact_singleton hK ho he
  refine ⟨V,ho,hv (mem_singleton _),?_⟩
  intro u hu i x hx
  exact mem_iInter.mp (hs (show (u,x) ∈ _ from ⟨hu,hk hx⟩)) i

end Gromov.EqualMetrics.Folding
end
