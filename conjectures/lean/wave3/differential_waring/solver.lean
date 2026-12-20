module
public import wave3.differential_waring.statement
public import wave3.globalization.algebra
public import higher_order_pde.waring.exact_result.tautological
@[expose] public section
noncomputable section
namespace Wave3.Waring
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact Wave3.Global Wave3.Formal Gromov.Targets Matrix
open scoped Manifold ContDiff
open Set Filter Topology
variable {n p m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]


variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] {x : M}
lemma scalar_prod {ι : Type} {s : Finset ι} {f : ι → M → ℝ}
    (h : ∀ i ∈ s, ContMDiffAt 𝓘(ℝ,R n) 𝓘(ℝ) ∞ (f i) x) :
    ContMDiffAt 𝓘(ℝ,R n) 𝓘(ℝ) ∞ (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contMDiffAt_const
  | @insert a s e ih =>
    simp only [Finset.prod_insert e]
    exact (h a (by simp)).smul (ih fun i hi => h i (by simp [hi]))

lemma det_smooth {A : M → Matrix J J ℝ}
    (h : ∀ i j, ContMDiffAt 𝓘(ℝ,R n) 𝓘(ℝ) ∞ (fun y => A y i j) x) :
    ContMDiffAt 𝓘(ℝ,R n) 𝓘(ℝ) ∞ (fun y => (A y).det) x := by
  simp only [det_apply']
  exact ContMDiffAt.sum fun σ _ => (show ContMDiffAt 𝓘(ℝ,R n) 𝓘(ℝ) ∞ (fun _ : M => ((Equiv.Perm.sign σ : ℤ) : ℝ)) x from contMDiffAt_const).smul
    (scalar_prod (s := Finset.univ) fun i _ => h (σ i) i)

lemma smooth_coeff {A : M → Matrix J K ℝ} {b : M → J → ℝ}
    (h : ∀ i j, ContMDiffAt 𝓘(ℝ,R n) 𝓘(ℝ) ∞ (fun y => A y i j) x)
    (hb : ∀ i, ContMDiffAt 𝓘(ℝ,R n) 𝓘(ℝ) ∞ (fun y => b y i) x)
    (hu : (A x * (A x)ᵀ).det ≠ 0) (k : K) :
    ContMDiffAt 𝓘(ℝ,R n) 𝓘(ℝ) ∞ (fun y => coeff (A y) (b y) k) x := by
  let B := fun y => A y * (A y)ᵀ
  have H (i j) : ContMDiffAt 𝓘(ℝ,R n) 𝓘(ℝ) ∞ (fun y => B y i j) x := by
    simp only [B,Matrix.mul_apply,transpose_apply]
    exact ContMDiffAt.sum fun l _ => (h i l).smul (h j l)
  have D (i j) : ContMDiffAt 𝓘(ℝ,R n) 𝓘(ℝ) ∞ (fun y => (B y)⁻¹ i j) x := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.smul_apply,adjugate_apply]
    apply ((det_smooth H).inv₀ hu).smul
    apply det_smooth
    intro l r
    by_cases e : l = j
    · simp only [updateRow_apply,ite_eq_left e]; exact contMDiffAt_const
    · simp only [updateRow_apply,ite_eq_right e]; exact H l r
  simp only [coeff,mulVec,dotProduct,transpose_apply]
  exact ContMDiffAt.sum fun i _ => (h i k).smul (ContMDiffAt.sum fun j _ =>
    (D i j).smul (hb j))

variable [IsManifold 𝓘(ℝ,R n) ∞ M]
lemma grad_smooth {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ) ∞ f) {a : M}
    (hx : x ∈ (chartAt (R n) a).source) (i : Fin n) :
    ContMDiffAt 𝓘(ℝ,R n) 𝓘(ℝ) ∞ (fun y => gradient f a (chartAt (R n) a y) i) x := by
  let c := chartAt (R n) a
  have hc : ContMDiffOn 𝓘(ℝ,R n) 𝓘(ℝ,R n) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hd := ((hf.comp_contMDiffOn hc).contDiffOn.fderiv_of_isOpen
    (m := ∞) c.open_target (by simp)).clm_apply (contDiffOn_const (c := basisVector i))
  have he : ContMDiffOn 𝓘(ℝ,R n) 𝓘(ℝ,R n) ∞ c c.source := contMDiffOn_chart
  exact (hd.contMDiffOn.contMDiffAt (c.open_target.mem_nhds (c.map_source hx))).comp x
    (he.contMDiffAt (c.open_source.mem_nhds hx))
end Wave3.Waring
