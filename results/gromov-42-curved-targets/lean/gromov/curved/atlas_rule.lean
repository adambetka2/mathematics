module

public import gromov.curved.atlas_term

@[expose] public section

/-! The simultaneous formula on arbitrary coordinate jets and its open domain. -/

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

def valid (C : Cover n M) (B : Book n k D h) (i j : ℕ) (c : Chart n M) (d : Chart q N) :
    Set (Inputs n q k) :=
  {z | z.1 ∈ overlap c (C.chart i) ∧ pos z ∈ overlap d (D.chart j) ∧
    rebase c (C.chart i) d (D.chart j) z ∈ (B.solver j).test}

def region (C : Cover n M) (B : Book n k D h) (ρ : Partition n M) (σ : Partition q N)
    (c : Chart n M) (d : Chart q N) : Set (Inputs n q k) :=
  {z | z.1 ∈ c.val.target ∧ pos z ∈ d.val.target ∧
    ∀ i ∈ ρ.fintsupport (c.val.symm z.1), ∀ j ∈ σ.fintsupport (d.val.symm (pos z)),
      z ∈ valid C B i j c d}

def part (C : Cover n M) (B : Book n k D h) (ρ : Partition n M) (σ : Partition q N)
    (i j : ℕ) (c : Chart n M) (d : Chart q N) : Rule n q k k := fun z =>
  (fderiv ℝ (changeCoord (D.chart j) d) (changeCoord d (D.chart j) (pos z))).comp
    (((B.solver j).op (rebase c (C.chart i) d (D.chart j) z)).comp
      (data ρ σ i j c (C.chart i) d z))

def rule (C : Cover n M) (B : Book n k D h) (ρ : Partition n M) (σ : Partition q N)
    (c : Chart n M) (d : Chart q N) : Rule n q k k := fun z =>
  ∑ i ∈ ρ.fintsupport (c.val.symm z.1), ∑ j ∈ σ.fintsupport (d.val.symm (pos z)),
    part C B ρ σ i j c d z

lemma pos_smooth : ContDiff ℝ ∞ (pos (n := n) (q := q) (k := k)) :=
  (value n k (R q)).contDiff.comp contDiff_snd

lemma base_eq (hu : u ∈ domain f c d) :
    d.val.symm (pos (input k f c d u)) = f (c.val.symm u) := by
  rw [pos_input]
  exact d.val.left_inv hu.2

lemma part_off (hv : z ∈ valid C B i j c d)
    (hz : i ∉ ρ.fintsupport (c.val.symm z.1) ∨ j ∉ σ.fintsupport (d.val.symm (pos z))) :
    part C B ρ σ i j c d z = 0 := by
  rw [part,data_zero hv.1 hv.2.1.1 hz]
  simp

variable [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N]

lemma part_smooth (ρ : Partition n M) (σ : Partition q N) (hv : z ∈ valid C B i j c d) :
    ContDiffAt ℝ ∞ (part C B ρ σ i j c d) z := by
  have he := (change_smooth hv.2.1).comp (f := pos) z pos_smooth.contDiffAt
  have hd := ((change_smooth (switched hv.2.1)).fderiv_right (m := ∞) (by simp)).comp
    (f := changeCoord d (D.chart j) ∘ pos) z he
  have hb := ((B.solver j).smooth _ hv.2.2).comp (f := rebase c (C.chart i) d (D.chart j))
    z (rebase_smooth hv.1 hv.2.1)
  exact hd.clm_comp (hb.clm_comp (data_smooth ρ σ i j hv.1 hv.2.1.1))

lemma part_eq (ρ : Partition n M) (σ : Partition q N) (B : Book n k D h)
    (hf : Smooth n q f) (ht : SmoothTensor t) (hu : u ∈ domain f c d)
    (hi : c.val.symm u ∈ (C.chart i).val.source) (hj : f (c.val.symm u) ∈ (D.chart j).val.source) :
    part C B ρ σ i j c d (input k f c d u) (jet k (t c) u) =
      sectionTerm C B ρ σ i j f t d (c.val.symm u) := by
  have hs : u ∈ overlap c (C.chart i) := ⟨hu.1,hi⟩
  have he : changeCoord d (D.chart j) (pos (input k f c d u)) =
      (D.chart j).val (f (c.val.symm u)) := congrArg (D.chart j).val (base_eq hu)
  rw [part,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    rebase_eq hf hu hs hj,data_eq ρ σ i j hf ht hu hs,he]
  rfl

lemma valid_open (C : Cover n M) (B : Book n k D h) (i j : ℕ) (c : Chart n M) (d : Chart q N) :
    IsOpen (valid C B i j c d) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  exact inter_mem (continuous_fst.continuousAt.preimage_mem_nhds
    ((overlap_open _ _).mem_nhds hz.1))
    (inter_mem (pos_smooth.continuous.continuousAt.preimage_mem_nhds
      ((overlap_open _ _).mem_nhds hz.2.1))
      ((rebase_smooth hz.1 hz.2.1).continuousAt.preimage_mem_nhds
        ((B.solver j).opened.mem_nhds hz.2.2)))

lemma region_mem (hρ : Inside ρ C) (hσ : Inside σ D)
    (hf : f ∈ B.good C) (hu : u ∈ domain f c d) : input k f c d u ∈ region C B ρ σ c d := by
  refine ⟨hu.1,by rw [pos_input]; exact d.val.map_source hu.2,?_⟩
  intro i hi j hj
  rw [base_eq hu] at hj
  have hs := hρ.overlap hu.1 hi
  refine ⟨hs,by rw [pos_input]; exact to_target hu (hσ.source hj),?_⟩
  rw [rebase_eq hf.1 hu hs (hσ.source hj)]
  exact hf.2 i j _ (interior_subset (hρ.mem hi)) (interior_subset (hσ.mem hj))

end Gromov.Curved.Atlas
end
