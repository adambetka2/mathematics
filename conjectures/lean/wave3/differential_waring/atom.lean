module
public import wave3.differential_waring.chart
@[expose] public section
noncomputable section
namespace Wave3.Waring
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact Wave3.Global Wave3.Formal Gromov.Targets Matrix
open scoped Manifold ContDiff
open Set Filter Topology
variable {n p m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
variable [IsManifold 𝓘(ℝ,R n) ∞ M]
local notation "I" => 𝓘(ℝ,R n)

lemma frame_entry {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {a x : M}
    (hx : x ∈ (chartAt (R n) a).source) (s : SymSlotP n p) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y => veronese p (gradient f a (chartAt (R n) a y)) s) x :=
  scalar_prod (s := Finset.univ) fun i _ => grad_smooth hf hx (repT s i)

lemma local_atom {z : Fin m → M → ℝ} (hz : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (z i))
    (hs : Spans (n := n) p z) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ c : Fin m → M → ℝ,
      (∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (c i) U) ∧ ∀ y ∈ U, ∀ v : TangentSpace I y,
      (∑ i, c i y * d I (z i) ⟨y,v⟩ ^ p) = d I f ⟨y,v⟩ ^ p := by
  classical
  obtain ⟨a,hx,hsur⟩ := hs x
  let e := chartAt (R n) a
  let A := fun y => Formal.powers p (fun j => gradient (z j) a (e y))
  let b := fun y => veronese p (gradient f a (e y))
  let B := fun y => A y * (A y)ᵀ
  have H (y) (hy : y ∈ e.source) (i j) :
      ContMDiffAt I 𝓘(ℝ) ∞ (fun t => A t i j) y := frame_entry (hz j) hy i
  have S (i j) : ContMDiffAt I 𝓘(ℝ) ∞ (fun t => B t i j) x := by
    simp only [B,Matrix.mul_apply,transpose_apply]
    exact ContMDiffAt.sum fun l _ => (H x hx i l).smul (H x hx j l)
  have he : ∀ᶠ y in 𝓝 x, (B y).det ≠ 0 :=
    (det_smooth S).continuousAt.eventually_ne (gram hsur).ne_zero
  obtain ⟨V,hV,ho,hxV⟩ := mem_nhds_iff.mp he
  refine ⟨e.source ∩ V,e.open_source.inter ho,⟨hx,hxV⟩,
    fun i y => coeff (A y) (b y) i,fun i y hy => ?_,fun y hy v => ?_⟩
  · exact (smooth_coeff (A := A) (b := b) (H y hy.1) (frame_entry hf hy.1)
      (hV hy.2) i).contMDiffWithinAt
  have eq : A y *ᵥ coeff (A y) (b y) = b y := by
    rw [coeff,mulVec_mulVec,mulVec_mulVec,mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (show (B y).det ≠ 0 from hV hy.2)),one_mulVec]
  simp_rw [fun i => chart_d (hz i) hy.1 v,chart_d hf hy.1 v]
  exact read_solution eq _
end Wave3.Waring

