module

public import gromov.place

@[expose] public section

/-! Simultaneous changes on one disjoint family. Every germ is a single change or zero. -/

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

def Weight (ρ : Partition n M) (a : ℕ) (p : M) : ℝ :=
  ∑ i ∈ ρ.fintsupport p, if color i = a then ρ i p else 0

def partialWeight (ρ : Partition n M) (b : ℕ) (p : M) : ℝ :=
  ∑ a ∈ Finset.range b, Weight ρ a p

lemma large_of_mem (hρ : Inside ρ D) (hi : i ∈ ρ.fintsupport p) : p ∈ D.L i :=
  interior_subset (D.nested i (interior_subset (hρ.mem hi)))

lemma full (H : Refinement C D) (hρ : Inside ρ D) (p : M) :
    partialWeight ρ (n+2) p = 1 := by
  unfold partialWeight Weight
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (ρ.sum_finsupport' _ (mem_univ p) (ρ.finsupport_subset_fintsupport _))
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : color i ∈ Finset.range (n+2) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (H.height i ⟨p,large_of_mem hρ hi⟩))
  simp [h]

def Active (D : Cover n M) (a : ℕ) (p : M) (i : ℕ) := color i = a ∧ p ∈ D.L i

lemma unique_active (H : Refinement C D) (hi : Active D a p i) (hj : Active D a p j) :
    i = j := by
  by_contra he
  exact disjoint_left.mp (H.separate he (hi.1.trans hj.1.symm)) hi.2 hj.2

lemma weight_active (H : Refinement C D) (hρ : Inside ρ D) (hi : Active D a p i) :
    Weight ρ a p = ρ i p := by
  unfold Weight
  rw [Finset.sum_eq_single i,ite_eq_left hi.1]
  · intro j hj he
    exact ite_eq_right fun h => he (unique_active H ⟨h,large_of_mem hρ hj⟩ hi)
  · intro he
    rw [ite_eq_left hi.1]
    exact (absent he).eq_of_nhds

lemma weight_empty (hρ : Inside ρ D) (hn : ¬ ∃ i, Active D a p i) :
    Weight ρ a p = 0 :=
  Finset.sum_eq_zero fun i hi => ite_eq_right fun he => hn ⟨i,he,large_of_mem hρ hi⟩

open Classical in
def batch (D : Cover n M) (a : ℕ) (U : ℕ → M → R q) (p : M) : R q :=
  if h : ∃ i, Active D a p i then U h.choose p else 0

variable [T2Space M] {U₀ : ℕ → M → R q}

lemma batch_germ (H : Refinement C D) (hi : Active D a p i)
    (ho : ∀ i, ∀ p ∉ D.L i, U₀ i p = 0) : batch D a U₀ =ᶠ[𝓝 p] U₀ i := by
  filter_upwards [D.localFinite.iInter_compl_mem_nhds
    (fun j => (D.large j).isClosed) p] with y hy
  unfold batch
  split
  · rename_i h
    have hh := h.choose_spec
    have hp : p ∈ D.L h.choose := by
      by_contra hn
      exact mem_iInter₂.mp hy h.choose hn hh.2
    rw [unique_active H (show Active D a p h.choose from ⟨hh.1,hp⟩) hi]
  · rename_i h
    exact (ho i y (fun he => h ⟨i,hi.1,he⟩)).symm

lemma batch_empty (D : Cover n M) (U₀ : ℕ → M → R q) (hn : ¬ ∃ i, Active D a p i) :
    batch D a U₀ =ᶠ[𝓝 p] 0 := by
  filter_upwards [D.localFinite.iInter_compl_mem_nhds
    (fun j => (D.large j).isClosed) p] with y hy
  have he : ¬ ∃ i, Active D a y i := by
    rintro ⟨i,ha,hp⟩
    exact mem_iInter₂.mp hy i (fun h => hn ⟨i,ha,h⟩) hp
  simp [batch,he]

lemma batch_smooth (H : Refinement C D) (hs : ∀ i, SmoothMap n (U₀ i))
    (ho : ∀ i, ∀ p ∉ D.L i, U₀ i p = 0) (a : ℕ) :
    SmoothMap n (batch D a U₀) := by
  intro c
  apply (onPatch_iff c.val.open_target _).mp
  intro x
  by_cases hh : ∃ i, Active D a (c.val.symm x.val) i
  · obtain ⟨i,hi⟩ := hh
    exact (patch_of_map (hs i) c x).congr_of_eventuallyEq
      (local_congr x.property (batch_germ H hi ho))
  · exact contDiffAt_const.congr_of_eventuallyEq
      (local_congr x.property (batch_empty D U₀ hh))

lemma batch_delta (H : Refinement C D) (hρ : Inside ρ D)
    {r : Gauge} (hu : ∀ i, Change D ρ Y g i b (r i) (U₀ i)) (a : ℕ)
    (hx : x ∈ c.val.target) :
    metric (Y+batch D a U₀) c x = metric Y c x + Weight ρ a (c.val.symm x) • g c x := by
  by_cases hh : ∃ i, Active D a (c.val.symm x) i
  · obtain ⟨i,hi⟩ := hh
    rw [weight_active H hρ hi]
    have he := (hu i).delta c x hx hi.2
    have hg := local_congr hx ((EventuallyEq.refl _ Y).add
      (batch_germ H hi (fun j => (hu j).off)))
    have eq : metric (Y+batch D a U₀) c x = metric (Y+U₀ i) c x := by
      funext a b
      simp only [metric,partialMap,localMap,hg.fderiv_eq]
    rw [eq,← he,Pi.sub_apply,Pi.sub_apply,add_sub_cancel]
  · have hg := local_congr hx ((EventuallyEq.refl _ Y).add (batch_empty D U₀ hh))
    rw [add_zero] at hg
    rw [weight_empty hρ hh,zero_smul,add_zero]
    funext a b
    simp only [metric,partialMap,localMap,hg.fderiv_eq]

end Gromov.Patching
end
