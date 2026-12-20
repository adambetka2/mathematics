module

public import gromov.curved.atlas_sum

@[expose] public section

/-! Local differential solutions give a single smooth differential inverse in every chart pair. -/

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

lemma solution (hρ : Inside ρ C) (hσ : Inside σ D) (hh : SmoothTensor h)
    (hf : f ∈ B.good C) (ht : SmoothTensor t) (hu : u ∈ domain f c d) :
    let V := assemble C B ρ σ f t d ∘ c.val.symm
    ContDiffAt ℝ ∞ V u ∧ change (h d) (inCharts f c d) V u = t c u := by
  let p := c.val.symm u
  let I := ρ.fintsupport p
  let J := σ.fintsupport (f p)
  let Z := fun i j => sectionTerm C B ρ σ i j f t d ∘ c.val.symm
  let Y := fun i w => ∑ j ∈ J, Z i j w
  have he := assemble_germ hρ hσ hf ht hu
  have hz : ∀ i ∈ I, ∀ j ∈ J, ContDiffAt ℝ ∞ (Z i j) u :=
    fun _ hi _ hj => (term_spec hρ hσ hh hf ht hu hi hj).1
  have hy : ∀ i ∈ I, ContDiffAt ℝ ∞ (Y i) u :=
    fun _ hi => ContDiffAt.sum (hz _ hi)
  have hc : ContDiffAt ℝ ∞ (fun w => ∑ i ∈ I, Y i w) u := ContDiffAt.sum hy
  refine ⟨hc.congr_of_eventuallyEq he,?_⟩
  let L := fun V => change (h d) (inCharts f c d) V u
  have h1 : ∑ i ∈ I, ρ i p = 1 :=
    ρ.sum_finsupport' _ (mem_univ _) (ρ.finsupport_subset_fintsupport _)
  have h2 : ∑ j ∈ J, σ j (f p) = 1 :=
    σ.sum_finsupport' _ (mem_univ _) (σ.finsupport_subset_fintsupport _)
  calc
    _ = L (fun w => ∑ i ∈ I, Y i w) := germ .rfl he
    _ = ∑ i ∈ I, L (Y i) := finite I Y hy
    _ = ∑ i ∈ I, ρ i p • t c u := by
      refine Finset.sum_congr rfl fun i hi => ?_
      calc
        _ = ∑ j ∈ J, L (Z i j) := finite J _ (hz i hi)
        _ = ∑ j ∈ J, (ρ i p * σ j (f p)) • t c u := Finset.sum_congr rfl fun j hj =>
          (term_spec hρ hσ hh hf ht hu hi hj).2
        _ = _ := by rw [← Finset.sum_smul,← Finset.mul_sum,h2,mul_one]
    _ = _ := by rw [← Finset.sum_smul,h1,one_smul]

theorem inverts (hρ : Inside ρ C) (hσ : Inside σ D) (hh : SmoothTensor h)
    (B : Book n k D h) : Inverts n h (B.good C) := by
  refine ⟨k,k,region C B ρ σ,rule C B ρ σ,smooth_rule C B ρ σ,
    fun _ hf _ _ _ hu => region_mem hρ hσ hf hu,?_⟩
  intro f hf t ht
  refine ⟨assemble C B ρ σ f t,⟨?_,?_⟩,fun _ _ _ hu =>
    ⟨(solution hρ hσ hh hf ht hu).2,assemble_eq hρ hσ hf ht hu⟩⟩
  · exact fun _ _ _ hu => (solution hρ hσ hh hf ht hu).1.contDiffWithinAt
  · intro d e x hd he
    simp only [assemble,map_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun _ hj =>
      term_covariant C B ρ hσ t i hj hd he

variable [Nonempty M] [T2Space M] [SecondCountableTopology M]
    [T2Space N] [SecondCountableTopology N]

theorem of_book (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ,R n) ∞ M]
    (hh : SmoothTensor h) (B : Book n k D h) :
    ∃ U : Set (M → N), Generic n q U ∧ Inverts n h U := by
  obtain ⟨C⟩ := Cover.exists_cover n M
  obtain ⟨ρ,hρ⟩ := C.split
  obtain ⟨σ,hσ⟩ := D.split
  choose T ho hd he using fun j => (B.solver j).dense
  refine ⟨B.good C,⟨fun _ h => h.1,fun _ => strong_open (fun j => (B.solver j).opened),?_⟩,
    inverts hρ hσ hh B⟩
  intro f hf w
  obtain ⟨g,hg,hc⟩ := (generic C D ho hd).2.2 f hf w
  refine ⟨g,⟨hg.1,fun i j x hx hy => he j _ (hg.2 i j x hx hy) ?_⟩,hc⟩
  rw [atPoint,value_jet,inCharts,Function.comp_apply,Function.comp_apply,
    (C.chart i).val.left_inv (C.small_inside i hx)]
  exact ⟨g x,hy,rfl⟩

end Gromov.Curved.Atlas
end
