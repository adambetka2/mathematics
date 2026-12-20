module
public import wave3.differential_waring.statement
public import wave3.differential_waring.avoid
public import Mathlib.Topology.Baire.CompleteMetrizable
@[expose] public section
noncomputable section
namespace Wave3.Waring.Patch
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact Gromov.Targets
open TopologicalSpace Topology Set Filter Function Strata
open scoped ContDiff Manifold
variable {n m : ℕ} {M ι : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
local notation "I" => 𝓘(ℝ,R n)
variable (b : SmoothBumpCovering ι 𝓘(ℝ,R n) M)
abbrev Family (ι : Type) (n m : ℕ) := ι → Param n m

def basic (i : ι) (k : Fin n) (y : M) := ((b i y : ℝ) • extChartAt I (b.c i) y) k

def block (A : Family ι n m) (j : Fin m) (i : ι) (y : M) :=
  ∑ k, A i j k * basic b i k y

def z (A : Family ι n m) (j : Fin m) (y : M) := ∑ᶠ i, block b A j i y

lemma local_sum (y : M) : ∃ s : Finset ι, ∀ᶠ x in 𝓝 y,
    ∀ (A : Family ι n m) j, z b A j x = ∑ i ∈ s, block b A j i x := by
  classical
  obtain ⟨U,hU,hs⟩ := b.locallyFinite y
  refine ⟨hs.toFinset,?_⟩
  filter_upwards [hU] with x hx A j
  apply finsum_eq_sum_of_support_subset
  intro i hi
  apply hs.mem_toFinset.mpr
  refine ⟨x,?_,hx⟩
  by_contra he
  have he' : b i x = 0 := not_ne_iff.mp he
  exact hi (by simp [block,basic,he'])

variable [T2Space M] [IsManifold 𝓘(ℝ,R n) ∞ M]
lemma basic_ok (i : ι) (k : Fin n) : ContMDiff I 𝓘(ℝ) ∞ (basic b i k) := by
  have hc : ContMDiff I I ∞ (fun y => (b i y : ℝ) • extChartAt I (b.c i) y) :=
    (b i).contMDiff_smul contMDiffOn_extChartAt
  exact (contMDiff_pi_module_iff.mp hc) k

lemma z_ok (A : Family ι n m) (j : Fin m) : ContMDiff I 𝓘(ℝ) ∞ (z b A j) := by
  intro y
  obtain ⟨s,hs⟩ := local_sum (m := m) b y
  have hc : ContMDiff I 𝓘(ℝ) ∞ (fun x => ∑ i ∈ s, block b A j i x) := by
    classical
    have tsum {α : Type} (t : Finset α) (f : α → M → ℝ)
        (hf : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (f i)) :
        ContMDiff I 𝓘(ℝ) ∞ (fun x => ∑ i ∈ t, f i x) := by
      induction t using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact contMDiff_const
      | @insert i t hi ih =>
        simp only [Finset.sum_insert hi]
        exact (hf i).add ih
    refine tsum s (block b A j) (fun i => ?_)
    exact tsum Finset.univ (fun k x => A i j k * basic b i k x)
      (fun k => (show ContMDiff I 𝓘(ℝ) ∞ (fun _ : M => A i j k) from contMDiff_const).smul (basic_ok b i k))
  exact (hc y).congr_of_eventuallyEq (hs.mono fun x hx => hx A j)

omit [T2Space M] in
lemma chart_ok {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {a : M} {x : R n}
    (hx : x ∈ (chartAt (R n) a).target) :
    ContDiffAt ℝ ∞ (f ∘ (chartAt (R n) a).symm) x := by
  have hc : ContMDiffOn I I ∞ (chartAt (R n) a).symm (chartAt (R n) a).target :=
    contMDiffOn_chart_symm
  exact contMDiffAt_iff_contDiffAt.mp
    ((hf.comp_contMDiffOn hc).contMDiffAt ((chartAt (R n) a).open_target.mem_nhds hx))

omit [T2Space M] in
lemma grad_ok {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {a : M} {x : R n}
    (hx : x ∈ (chartAt (R n) a).target) :
    ContDiffAt ℝ ∞ (gradient f a) x := by
  rw [contDiffAt_pi]
  intro k
  exact ((chart_ok hf hx).fderiv_right (by simp)).clm_apply contDiffAt_const
end Wave3.Waring.Patch
