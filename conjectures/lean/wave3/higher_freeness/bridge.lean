module
public import wave3.higher_freeness.harmonics
public import Mathlib.Analysis.Calculus.Deriv.Prod
@[expose] public section
noncomputable section
namespace Wave3.HigherFreeness
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smoothY {F : ℝ × ℝ → E} (h : ContDiff ℝ ∞ F) (q : ℕ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => iteratedDeriv q (fun v => F (z.1,v)) z.2) := by
  induction q with
  | zero => simpa
  | succ q ih =>
    let G := fun z : ℝ × ℝ => iteratedDeriv q (fun v => F (z.1,v)) z.2
    have hg : ContDiff ℝ ∞ G := ih
    have he (z : ℝ × ℝ) :
        iteratedDeriv (q+1) (fun v => F (z.1,v)) z.2 = fderiv ℝ G z (0,1) := by
      rw [iteratedDeriv_succ]
      exact ((hg.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.2
        ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))).deriv
    simp_rw [he]
    exact (hg.fderiv_right (by simp)).clm_apply contDiff_const

theorem smoothX {F : ℝ × ℝ → E} (h : ContDiff ℝ ∞ F) (q : ℕ) (y : ℝ) :
    ContDiff ℝ ∞ (fun u => iteratedDeriv q (fun v => F (u,v)) y) :=
  (smoothY h q).comp (contDiff_id.prodMk contDiff_const)

theorem read_deriv (L : E →L[ℝ] ℝ) {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (p : ℕ) (t : ℝ) :
    L (iteratedDeriv p f t) = iteratedDeriv p (L ∘ f) t := by
  rw [iteratedDeriv_eq_iteratedFDeriv,iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left hf.contDiffAt (by simp)]
  rfl

theorem read_jet (L : E →L[ℝ] ℝ) {F : ℝ × ℝ → E} (hf : ContDiff ℝ ∞ F)
    (p q : ℕ) (x y : ℝ) :
    L (iteratedDeriv p (fun u => iteratedDeriv q (fun v => F (u,v)) y) x) =
    jet (L ∘ F) p q x y := by
  rw [read_deriv L (smoothX hf q y)]
  have he (u : ℝ) : L (iteratedDeriv q (fun v => F (u,v)) y) =
      iteratedDeriv q (fun v => L (F (u,v))) y :=
    read_deriv L (f := fun v => F (u,v)) (hf.comp (contDiff_const.prodMk contDiff_id)) q y
  simp only [Function.comp_def,he,jet]

theorem existsFree_of_matrix {k : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (hc : Fintype.card R = dimension k) (ix : R ≃ Orders k) (F : R → ℝ × ℝ → ℝ)
    (hf : ∀ i, SmoothRow (F i))
    (hd : ∀ x y, (Matrix.of fun i j : R => jet (F i) (ix j).val.1 (ix j).val.2 x y).det ≠ 0) :
    ExistsFree k := by
  let e := Fintype.equivFinOfCardEq hc
  let G := fun z : ℝ × ℝ => fun i : Fin (dimension k) => F (e.symm i) z
  have hg : ContDiff ℝ ∞ G := contDiff_pi.mpr fun i => (hf _).smooth
  refine ⟨G,hg,fun x y => funext fun i => (hf _).periodX x y,
    fun x y => funext fun i => (hf _).periodY x y,?_⟩
  intro x y
  apply (linearIndependent_equiv ix).mp
  apply LinearIndependent.of_comp (LinearMap.funLeft ℝ ℝ e)
  let A := Matrix.of fun i j : R => jet (F i) (ix j).val.1 (ix j).val.2 x y
  convert Matrix.linearIndependent_cols_of_det_ne_zero (A := A) (hd x y) using 1
  funext j i
  have h := read_jet (ContinuousLinearMap.proj (e i)) hg (ix j).val.1 (ix j).val.2 x y
  simpa [Function.comp_def,G,A,Matrix.col,LinearMap.funLeft] using h

variable {I : Type} [Fintype I]

theorem SmoothRow.sum (F : I → ℝ × ℝ → ℝ) (hf : ∀ i, SmoothRow (F i)) :
    SmoothRow (fun z => ∑ i, F i z) := by
  refine ⟨ContDiff.sum fun i _ => (hf i).smooth,?_,?_⟩
  · intro x y
    exact Finset.sum_congr rfl fun i _ => (hf i).periodX x y
  · intro x y
    exact Finset.sum_congr rfl fun i _ => (hf i).periodY x y

theorem jet_sum (F : I → ℝ × ℝ → ℝ) (hf : ∀ i, SmoothRow (F i)) (p q : ℕ) (x y : ℝ) :
    jet (fun z => ∑ i, F i z) p q x y = ∑ i, jet (F i) p q x y := by
  let G := fun z i => F i z
  have hg : ContDiff ℝ ∞ G := contDiff_pi.mpr fun i => (hf i).smooth
  let L : (I → ℝ) →L[ℝ] ℝ := ∑ i, ContinuousLinearMap.proj i
  have he (i : I) := read_jet (ContinuousLinearMap.proj i) hg p q x y
  have h := read_jet L hg p q x y
  have eq : L ∘ G = fun z => ∑ i, F i z := by funext z; simp [L,G]
  rw [eq] at h
  rw [← h]
  have el (v : I → ℝ) : L v = ∑ i, v i := by simp [L]
  rw [el]
  exact Finset.sum_congr rfl fun i _ => he i
end Wave3.HigherFreeness
