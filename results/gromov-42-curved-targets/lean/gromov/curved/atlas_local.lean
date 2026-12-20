module

public import gromov.curved.atlas_data

@[expose] public section

/-! The coordinate hypothesis, and evaluation of a local weighted inverse on a chart pair. -/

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

structure Solver (n k : ℕ) (m : R q → Mat q) where
  test : Set (Tower n k (R q))
  op : Tower n k (R q) → Tower n k (Mat n) →L[ℝ] R q
  opened : IsOpen test
  dense : DenseOnPatches test
  smooth : ∀ z ∈ test, ContDiffAt ℝ ∞ op z
  solves : ∀ {U : Set (R n)} {X : R n → R q} {g : R n → Mat n}, IsOpen U →
    OnPatch U X → Whitney.Meets test X U → OnPatch U g → SymmetricOn U g →
    ∀ x ∈ U, change m X (fun w => op (jet k X w) (jet k g w)) x = g x

/-- A target chart only uses the rule at points in the image of its compact piece.
The auxiliary open test may therefore be larger away from this image. -/
structure ChartSolver (n k : ℕ) (m : R q → Mat q) (L : Set (R q)) where
  test : Set (Tower n k (R q))
  op : Tower n k (R q) → Tower n k (Mat n) →L[ℝ] R q
  opened : IsOpen test
  dense : ∃ T : Set (Tower n k (R q)), IsOpen T ∧ DenseOnPatches T ∧
    ∀ z ∈ T, value n k (R q) z ∈ L → z ∈ test
  smooth : ∀ z ∈ test, ContDiffAt ℝ ∞ op z
  solves : ∀ {U : Set (R n)} {X : R n → R q} {g : R n → Mat n}, IsOpen U →
    OnPatch U X → Whitney.Meets test X U → OnPatch U g → SymmetricOn U g →
    ∀ x ∈ U, change m X (fun w => op (jet k X w) (jet k g w)) x = g x

def Solver.restrictTo {m : R q → Mat q} (A : Solver n k m) (L : Set (R q)) :
    ChartSolver n k m L :=
  ⟨A.test,A.op,A.opened,⟨A.test,A.opened,A.dense,fun _ hz _ => hz⟩,A.smooth,A.solves⟩

structure Book (n k : ℕ) (D : Cover q N) (h : Tensors q N) where
  metric : ℕ → R q → Mat q
  agrees : ∀ j, ∀ y ∈ D.K j, metric j =ᶠ[𝓝 ((D.chart j).val y)] h (D.chart j)
  solver : ∀ j, ChartSolver n k (metric j) ((D.chart j).val '' D.K j)

def Book.good (B : Book n k D h) (C : Cover n M) :=
  classOf C D (fun j => (B.solver j).test)

def localField (C : Cover n M) (B : Book n k D h) (ρ : Partition n M) (σ : Partition q N)
    (i j : ℕ) (f : M → N) (t : Tensors n M) (u : R n) : R q :=
  (B.solver j).op (jet k (inCharts f (C.chart i) (D.chart j)) u)
    (jet k (datum ρ σ i j (C.chart i) f t) u)

def sectionTerm (C : Cover n M) (B : Book n k D h) (ρ : Partition n M) (σ : Partition q N)
    (i j : ℕ) (f : M → N) (t : Tensors n M) (d : Chart q N) (x : M) : R q :=
  fderiv ℝ (changeCoord (D.chart j) d) ((D.chart j).val (f x))
    (localField C B ρ σ i j f t ((C.chart i).val x))

variable {B : Book n k D h}

lemma datum_smooth (ρ : Partition n M) (σ : Partition q N) (i j : ℕ)
    [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N]
    (hf : Smooth n q f) (ht : SmoothTensor t) (hu : u ∈ domain f a e) :
    ContDiffAt ℝ ∞ (datum ρ σ i j a f t) u := by
  have ha := scalar_of_smooth (ρ i).contMDiff a ⟨_,hu.1⟩
  have he := scalar_of_smooth (σ j).contMDiff e
    ⟨inCharts f a e u,e.val.map_source hu.2⟩
  have hσ : ContDiffAt ℝ ∞ (fun w => σ j (f (a.val.symm w))) u := by
    refine (he.comp (f := inCharts f a e) u (reg hf hu).atPt).congr_of_eventuallyEq ?_
    filter_upwards [(dom_open hf a e).eventually_mem hu] with w hw
    exact congrArg (σ j) (e.val.left_inv hw.2).symm
  exact (ha.mul hσ).smul (reg_tensor ht hu.1).atPt

lemma local_solution [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N]
    (ρ : Partition n M) (σ : Partition q N) (hf : f ∈ B.good C)
    (ht : SmoothTensor t) (hi : x ∈ interior (C.K i)) (hj : f x ∈ interior (D.K j)) :
    let a := C.chart i
    let e := D.chart j
    let X := inCharts f a e
    let V := localField C B ρ σ i j f t
    let w := a.val x
    ContDiffAt ℝ ∞ V w ∧ change (h e) X V w = (ρ i x * σ j (f x)) • t a w := by
  let a := C.chart i
  let e := D.chart j
  let X := inCharts f a e
  let V := localField C B ρ σ i j f t
  let w := a.val x
  let g := datum ρ σ i j a f t
  let U := a.val '' (interior (C.K i) ∩ f ⁻¹' interior (D.K j))
  have hs : interior (C.K i) ⊆ a.val.source := interior_subset.trans (C.small_inside i)
  have he : interior (D.K j) ⊆ e.val.source := interior_subset.trans (D.small_inside j)
  have ho : IsOpen U := a.val.isOpen_image_of_subset_source
    (isOpen_interior.inter (hf.1.1.isOpen_preimage _ isOpen_interior)) (inter_subset_left.trans hs)
  have hw : w ∈ U := ⟨x,⟨hi,hj⟩,rfl⟩
  have hd : U ⊆ domain f a e := by
    rintro _ ⟨p,⟨hp,hq⟩,rfl⟩
    exact at_dom (hs hp) (he hq)
  have hm : Whitney.Meets (B.solver j).test X U := by
    rintro _ ⟨p,⟨hp,hq⟩,rfl⟩
    exact hf.2 i j p (interior_subset hp) (interior_subset hq)
  have hx : OnPatch U X := fun y => (reg hf.1 (hd y.property)).atPt
  have hg : OnPatch U g := fun y => datum_smooth ρ σ i j hf.1 ht (hd y.property)
  have hg' : SymmetricOn U g := by
    intro y hy r s
    simp only [g,datum,Pi.smul_apply,ht.2.1 a y (hd hy).1 r s]
  have hv : ContDiffAt ℝ ∞ V w :=
    (((B.solver j).smooth _ (hm w hw)).comp (f := jet k X) w
      (jet_smooth (hx ⟨w,hw⟩) k)).clm_apply (jet_smooth (hg ⟨w,hw⟩) k)
  refine ⟨hv,?_⟩
  have hE : B.metric j =ᶠ[𝓝 (X w)] h e := by
    have H : X w = e.val (f x) := congrArg (e.val ∘ f) (a.val.left_inv (hs hi))
    rw [H]
    exact B.agrees j _ (interior_subset hj)
  have ht' : g w = (ρ i x * σ j (f x)) • t a w := by
    simp only [g,datum,w,a.val.left_inv (hs hi)]
  refine Eq.trans ?_ (((B.solver j).solves ho hx hm hg hg' w hw).trans ht')
  change change (h e) X V w = change (B.metric j) X V w
  funext l r
  simp only [change,hE.eq_of_nhds,hE.fderiv_eq]

end Gromov.Curved.Atlas
end
