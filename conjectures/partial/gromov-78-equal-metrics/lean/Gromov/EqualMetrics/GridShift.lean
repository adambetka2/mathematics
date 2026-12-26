module

public import Gromov.EqualMetrics.Blend
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set Gromov.Targets
open scoped Manifold ContDiff
variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]
variable {T : Type} [Fintype T]


lemma compact_approx {f : M → T → ℝ} (hf : Continuous f) {K : Set M} (hK : IsCompact K) :
    ∃ h : M → T → ℝ, ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, T → ℝ) ∞ h ∧ IsCompact (range h) ∧
      ∀ x ∈ K, dist (h x) (f x) < 1 := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  obtain ⟨g,hg,_,ht,_⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  obtain ⟨h,hh,hs⟩ := (g.continuous.smul hf).exists_contMDiff_approx 𝓘(ℝ,R n) ⊤
    continuous_const (fun _ => zero_lt_one)
  have hc : HasCompactSupport (⇑h) := by
    refine HasCompactSupport.of_support_subset_isCompact ht ?_
    intro x h'
    apply subset_closure
    change g x ≠ 0
    intro he
    exact hs h' (show g x • f x = 0 by rw [he,zero_smul])
  refine ⟨h,h.contMDiff,hc.isCompact_range h.contMDiff.continuous,fun x hx => ?_⟩
  have he : g x = 1 := hg hx
  simpa [he] using hh x

omit [T2Space M] in
lemma thin_image {h : M → R (n + 1)}
    (hh : ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R (n+1)) ∞ h) : Dense (range h)ᶜ := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  obtain ⟨S,hS,hc⟩ := countable_cover_nhds_of_sigmaCompact
    fun x : M => chart_source_mem_nhds (R n) x
  let c (x : S) : Chart n M := ⟨chartAt (R n) x.val,chart_mem_atlas _ _⟩
  let A (x : S) := (h ∘ (c x).val.symm) '' (c x).val.target
  have he : range h ⊆ ⋃ x : S, A x := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hc.symm ▸ (mem_univ x) :
      x ∈ ⋃ y ∈ S, (chartAt (R n) y).source)
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,chartAt (R n) y x,(chartAt (R n) y).map_source hxy,
      congrArg h ((chartAt (R n) y).left_inv hxy)⟩
  let : Countable S := hS
  apply dense_compl_of_dimH_lt_finrank
  refine (dimH_mono he).trans_lt ?_
  rw [dimH_iUnion,Module.finrank_fin_fun]
  refine lt_of_le_of_lt (iSup_le (fun x => ?_)) (Nat.cast_lt.mpr (Nat.lt_succ_self n))
  have hd : DifferentiableOn ℝ (h ∘ (c x).val.symm) (c x).val.target :=
    fun _ hx => ((local_smooth le_rfl hh (c x) hx).differentiableAt (by simp)).differentiableWithinAt
  exact hd.dimH_image_le.trans ((dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_pi_fin n))

def restrictCoords (e : Fin (n+1) ↪ T) : (T → ℝ) →L[ℝ] R (n+1) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (e i)

def shiftTest (h : M → T → ℝ) (e : Fin (n+1) ↪ T) (z : Fin (n+1) → ℤ)
    (x : M) (i : Fin (n+1)) : ℝ := (z i : ℝ) + 1/2 - h x (e i)

def GoodShift (n : ℕ) (h : M → T → ℝ) (b : T → ℝ) : Prop :=
  ∀ (x : M) (e : Fin (n+1) ↪ T), ∃ i, Int.fract (h x (e i) + b (e i)) ≠ (1:ℝ)/2

omit [T2Space M] in
lemma shift_exists {h : M → T → ℝ} (hh : ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, T → ℝ) ∞ h)
    (hc : IsCompact (range h)) :
    ∃ b : T → ℝ, ‖b‖ < 1 ∧ GoodShift n h b := by
  classical
  let J := (Fin (n+1) ↪ T) × (Fin (n+1) → ℤ)
  let V (j : J) := restrictCoords j.1 ⁻¹' (range (shiftTest h j.1 j.2))ᶜ
  have hd (j : J) : ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R (n+1)) ∞ (shiftTest h j.1 j.2) :=
    contMDiff_pi_module_iff.mpr fun i => contMDiff_const.sub ((contMDiff_pi_module_iff.mp hh) (j.1 i))
  have hv : ∀ j, IsOpen (V j) := by
    intro j
    let L (w : T → ℝ) (i : Fin (n+1)) := (j.2 i : ℝ) + 1/2 - w (j.1 i)
    have hl : Continuous L := continuous_pi fun i => continuous_const.sub (continuous_apply _)
    have he : range (shiftTest h j.1 j.2) = L '' range h := range_comp L h
    exact (he.symm ▸ (hc.image hl) : IsCompact (range (shiftTest h j.1 j.2))).isClosed.isOpen_compl.preimage
      (restrictCoords j.1).continuous
  have hD : ∀ j, Dense (V j) := by
    intro j
    refine (thin_image (hd j)).preimage ((restrictCoords j.1).isOpenMap ?_)
    exact j.1.injective.surjective_comp_right
  obtain ⟨b,hb',hb⟩ := (dense_iInter_of_isOpen hv hD).exists_mem_open
    (Metric.isOpen_ball (x := (0 : T → ℝ))) (Metric.nonempty_ball.mpr zero_lt_one)
  refine ⟨b,by simpa using Metric.mem_ball.mp hb,?_⟩
  intro x e
  by_contra! hbad
  let z (i : Fin (n+1)) := ⌊h x (e i) + b (e i)⌋
  have ht : restrictCoords e b ∉ range (shiftTest h e z) := mem_iInter.mp hb' (e,z)
  apply ht
  refine ⟨x,?_⟩
  funext i
  have hu := hbad i
  unfold Int.fract at hu
  change (z i : ℝ) + 1/2 - h x (e i) = b (e i)
  unfold z
  linarith

end Gromov.EqualMetrics.Folding
end
