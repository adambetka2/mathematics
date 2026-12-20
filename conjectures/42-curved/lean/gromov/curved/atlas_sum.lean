module

public import gromov.curved.atlas_rule

@[expose] public section

/-! Freeze both finite support lists locally, even when some active weights vanish. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Atlas

variable {n q : ℕ}

variable {k b : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    {C : Cover n M} {D : Cover q N} {f g : M → N}
    {c : Chart n M} {d : Chart q N} {x : M}
    {O : ℕ → Set (Tower n k (R q))}

variable {a : Chart n M} {e : Chart q N} {u : R n}
    {ρ : Partition n M} {σ : Partition q N} {i j : ℕ}
    {h : Tensors q N} {t : Tensors n M} {z : Inputs n q k}

variable {B : Book n k D h}

variable [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N]

lemma region_near (hz : z ∈ region C B ρ σ c d) :
    ∀ᶠ w in 𝓝 z, w ∈ region C B ρ σ c d ∧
      (∀ i ∈ ρ.fintsupport (c.val.symm z.1), ∀ j ∈ σ.fintsupport (d.val.symm (pos z)),
        w ∈ valid C B i j c d) ∧
      rule C B ρ σ c d w = ∑ i ∈ ρ.fintsupport (c.val.symm z.1),
        ∑ j ∈ σ.fintsupport (d.val.symm (pos z)), part C B ρ σ i j c d w := by
  let I := fun w : Inputs n q k => ρ.fintsupport (c.val.symm w.1)
  let J := fun w : Inputs n q k => σ.fintsupport (d.val.symm (pos w))
  have hs : ∀ᶠ w in 𝓝 z, I w ⊆ I z :=
    ((c.val.symm.continuousAt hz.1).comp (f := Prod.fst) continuousAt_fst).eventually
      (ρ.eventually_fintsupport_subset _)
  have ht : ∀ᶠ w in 𝓝 z, J w ⊆ J z :=
    ((d.val.symm.continuousAt hz.2.1).comp (f := pos) pos_smooth.continuous.continuousAt).eventually
      (σ.eventually_fintsupport_subset _)
  have he : ∀ᶠ w in 𝓝 z, ∀ i ∈ I z, ∀ j ∈ J z, w ∈ valid C B i j c d :=
    (Finset.eventually_all _).mpr fun i hi => (Finset.eventually_all _).mpr fun j hj =>
      (valid_open C B i j c d).eventually_mem (hz.2.2 i hi j hj)
  filter_upwards [hs,ht,he,continuousAt_fst.preimage_mem_nhds (c.val.open_target.mem_nhds hz.1),
    pos_smooth.continuous.continuousAt.preimage_mem_nhds
      (d.val.open_target.mem_nhds hz.2.1)] with w hw hv hh hc hd
  refine ⟨⟨hc,hd,fun i hi j hj => hh i (hw hi) j (hv hj)⟩,hh,?_⟩
  let P := fun i j => part C B ρ σ i j c d w
  calc
    _ = ∑ i ∈ I w, ∑ j ∈ J z, P i j := Finset.sum_congr rfl fun i hi =>
      Finset.sum_subset hv fun j hj hn => part_off (hh i (hw hi) j hj) (Or.inr hn)
    _ = _ := Finset.sum_subset hw fun i hi hn => Finset.sum_eq_zero fun j hj =>
      part_off (hh i hi j hj) (Or.inl hn)

lemma smooth_rule (C : Cover n M) (B : Book n k D h) (ρ : Partition n M) (σ : Partition q N)
    (c : Chart n M) (d : Chart q N) :
    IsOpen (region C B ρ σ c d) ∧ ContDiffOn ℝ ∞ (rule C B ρ σ c d) (region C B ρ σ c d) := by
  refine ⟨isOpen_iff_mem_nhds.mpr fun _ hz => (region_near hz).mono fun _ h => h.1,?_⟩
  intro z hz
  have he := (region_near hz).mono fun _ hw => hw.2.2
  exact ((ContDiffAt.sum fun i hi => ContDiffAt.sum fun j hj =>
    part_smooth ρ σ (hz.2.2 i hi j hj)).congr_of_eventuallyEq he).contDiffWithinAt

def assemble (C : Cover n M) (B : Book n k D h) (ρ : Partition n M) (σ : Partition q N)
    (f : M → N) (t : Tensors n M) (d : Chart q N) (x : M) :=
  ∑ i ∈ ρ.fintsupport x, ∑ j ∈ σ.fintsupport (f x), sectionTerm C B ρ σ i j f t d x

omit [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N] in
lemma apply_sum (I : Finset ℕ) (Z : ℕ → Tower n k (Mat n) →L[ℝ] R q) (v : Tower n k (Mat n)) :
    (∑ i ∈ I, Z i) v = ∑ i ∈ I, Z i v := map_sum (ContinuousLinearMap.apply ℝ (R q) v) _ _

lemma assemble_eq (hρ : Inside ρ C) (hσ : Inside σ D)
    (hf : f ∈ B.good C) (ht : SmoothTensor t) (hu : u ∈ domain f c d) :
    assemble C B ρ σ f t d (c.val.symm u) =
      rule C B ρ σ c d (input k f c d u) (jet k (t c) u) := by
  simp only [rule,base_eq hu,assemble,apply_sum]
  exact Finset.sum_congr rfl fun _ hi => Finset.sum_congr rfl fun _ hj =>
    (part_eq ρ σ B hf.1 ht hu (hρ.source hi) (hσ.source hj)).symm

lemma assemble_germ (hρ : Inside ρ C) (hσ : Inside σ D) (hf : f ∈ B.good C)
    (ht : SmoothTensor t) (hu : u ∈ domain f c d) :
    assemble C B ρ σ f t d ∘ c.val.symm =ᶠ[𝓝 u]
      fun w => ∑ i ∈ ρ.fintsupport (c.val.symm u), ∑ j ∈ σ.fintsupport (f (c.val.symm u)),
        sectionTerm C B ρ σ i j f t d (c.val.symm w) := by
  have hc : ContinuousAt (input k f c d) u :=
    continuousAt_id.prodMk (jet_smooth (reg hf.1 hu).atPt k).continuousAt
  have he := hc.eventually (region_near (region_mem hρ hσ hf hu))
  filter_upwards [(dom_open hf.1 c d).eventually_mem hu,he] with w hw hy
  have hn := hy.2.1
  have hm := hy.2.2
  rw [base_eq hu] at hn hm
  rw [Function.comp_apply,assemble_eq hρ hσ hf ht hw,hm]
  simp only [apply_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have hv := hn i hi j hj
  have hs := hv.2.1.2
  change d.val.symm (pos (input k f c d w)) ∈ (D.chart j).val.source at hs
  rw [base_eq hw] at hs
  exact part_eq ρ σ B hf.1 ht hw hv.1.2 hs

end Gromov.Curved.Atlas
end
