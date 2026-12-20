module

public import gromov.gauge

@[expose] public section

/-! Extension by zero of a weighted tensor on one chart. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Patching

variable {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  {C : Cover n M} {ρ : Partition n M} {p : M}

open Gromov.Nash

variable {a b : ℕ} {D : Cover n M} {X Y U : M → R q} {g h : Tensors n M}
  {c d : Chart n M} {x : R n} {i j : ℕ}

def inner (D : Cover n M) (i : ℕ) := (D.chart i).val '' D.K i
def outer (D : Cover n M) (i : ℕ) := (D.chart i).val '' D.L i

lemma outer_compact (D : Cover n M) (i : ℕ) : IsCompact (outer D i) :=
  (D.large i).image_of_continuousOn ((D.chart i).val.continuousOn.mono (D.inside i))

lemma inner_nested (D : Cover n M) (i : ℕ) : inner D i ⊆ interior (outer D i) :=
  (image_mono (D.nested i)).trans (interior_maximal (image_mono interior_subset)
    ((D.chart i).val.isOpen_image_of_subset_source isOpen_interior
      (interior_subset.trans (D.inside i))))

lemma outer_in (D : Cover n M) (i : ℕ) : outer D i ⊆ (D.chart i).val.target := by
  rintro _ ⟨p,hp,rfl⟩
  exact (D.chart i).val.map_source (D.inside i hp)

lemma inner_in (D : Cover n M) (i : ℕ) : inner D i ⊆ (D.chart i).val.target :=
  (inner_nested D i).trans (interior_subset.trans (outer_in D i))

open Classical in
def cut (ρ : Partition n M) (i : ℕ) (g : Tensors n M) (d : Chart n M) (x : R n) : Mat n :=
  if x ∈ d.val.target then weighted ρ i g d x else 0

lemma cut_in (ρ : Partition n M) (i : ℕ) (g : Tensors n M) (hx : x ∈ d.val.target) :
    cut ρ i g d =ᶠ[𝓝 x] weighted ρ i g d := by
  filter_upwards [d.val.open_target.eventually_mem hx] with y hy
  exact ite_eq_left hy

lemma cut_off (hρ : Inside ρ D) (i : ℕ) (g : Tensors n M) :
    Off (inner D i) (cut ρ i g (D.chart i)) := by
  intro x hx
  unfold cut
  split
  · rename_i ht
    have hi : i ∉ ρ.fintsupport ((D.chart i).val.symm x) := fun hi =>
      hx ⟨_,interior_subset (hρ.mem hi),(D.chart i).val.right_inv ht⟩
    simp [weighted,(absent hi).eq_of_nhds]
  · rfl

lemma cut_symm (ρ : Partition n M) (i : ℕ) (hg : SmoothTensor g) (d : Chart n M)
    (x : R n) (a b : Fin n) : cut ρ i g d x a b = cut ρ i g d x b a := by
  unfold cut
  split
  · rename_i hx
    simp [weighted,hg.2.1 d x hx a b]
  · rfl

variable [IsManifold 𝓘(ℝ,R n) ∞ M]

lemma reg_weight (ρ : Partition n M) (i : ℕ) (hx : x ∈ d.val.target) :
    Reg (fun y => ρ i (d.val.symm y)) x :=
  (d.val.open_target.eventually_mem hx).mono fun y hy =>
    scalar_of_smooth (ρ i).contMDiff d ⟨y,hy⟩

lemma cut_smooth (hρ : Inside ρ D) (i : ℕ) (hg : SmoothTensor g) :
    ContDiff ℝ ∞ (cut ρ i g (D.chart i)) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ inner D i
  · have ht := inner_in D i hx
    exact ((reg_weight ρ i ht).atPt.fun_smul (reg_tensor hg ht).atPt).congr_of_eventuallyEq
      (cut_in _ _ _ ht)
  · exact contDiffAt_const.congr_of_eventuallyEq
      ((cut_off hρ i g).near (D.compact_image i).isClosed hx)

theorem cut_small (hρ : Inside ρ D) (i a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : Pos, ∀ {g : Tensors n M}, SmoothTensor g →
      (∀ p ∈ D.L i, Control a (g (D.chart i)) ((D.chart i).val p) r.val) →
      Small a (cut ρ i g (D.chart i)) ε := by
  let L : Lin ℝ (Lin (Mat n) (Mat n)) := ContinuousLinearMap.lsmul ℝ ℝ
  obtain ⟨B,hB,H⟩ := Nash.compact_control (D.compact_image i)
    (u := fun x => ρ i ((D.chart i).val.symm x)) (fun _ hx => (reg_weight ρ i
      (inner_in D i hx)).atPt) a
  have he : ContinuousAt (fun r : ℝ => ‖L‖ * 2^(a+0) * B * r) 0 := by fun_prop
  obtain ⟨r,hr⟩ := soon_pos (P := fun r => ‖L‖ * 2^(a+0) * B * r < ε)
    (he.eventually (gt_mem_nhds (by simpa)))
  refine ⟨r,?_⟩
  intro g hg h x
  by_cases hx : x ∈ inner D i
  · have ht := inner_in D i hx
    have hc : Control a (g (D.chart i)) x r.val := by
      obtain ⟨p,hp,rfl⟩ := interior_subset (inner_nested D i hx)
      exact h p hp
    have hu := ((H x hx).growth (j := 0) (t := 1) le_rfl).bilin
      (hc.growth (j := 0) le_rfl) le_rfl (reg_weight ρ i ht) (reg_tensor hg ht) L
    exact (hu.low.mono le_rfl hr.le).congr (cut_in _ _ _ ht).symm
  · rw [control_iff,jet_zero ((cut_off hρ i g).near (D.compact_image i).isClosed hx),norm_zero]
    exact hε.le

end Gromov.Patching
end
