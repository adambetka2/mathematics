module
public import wave3.higher_freeness.low
public import wave3.free_tori.pull
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
@[expose] public section
noncomputable section
namespace Wave3.FreeTori
namespace Two
open HigherFreeness HigherFreeness.Low Matrix
open scoped ContDiff

def coords : Space (Fin 2) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)
variable {f : ℝ × ℝ → ℝ}
theorem reg (h : SmoothRow f) : Periodic (f ∘ coords) := by
  refine ⟨h.smooth.comp coords.contDiff,fun i x => ?_⟩
  fin_cases i
  · simpa [coords,e] using h.periodX (x 0) (x 1)
  · simpa [coords,e] using h.periodY (x 0) (x 1)

theorem dx (h : ContDiff ℝ ∞ f) : D (f ∘ coords) 0 =
    (fun z : ℝ × ℝ => deriv (fun u => f (u,z.2)) z.1) ∘ coords := by
  funext x
  have he : coords (e 0) = (1,0) := by simp [coords,e]
  unfold D
  rw [fderiv_comp _ (h.differentiable (by simp) _) (coords.differentiable _),
    ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,he]
  exact ((h.differentiable (by simp) (coords x)).hasFDerivAt.comp_hasDerivAt (x 0)
    ((hasDerivAt_id' (x 0)).prodMk (hasDerivAt_const (x 0) (x 1)))).deriv.symm

theorem dy (h : ContDiff ℝ ∞ f) : D (f ∘ coords) 1 =
    (fun z : ℝ × ℝ => deriv (fun u => f (z.1,u)) z.2) ∘ coords := by
  funext x
  have he : coords (e 1) = (0,1) := by simp [coords,e]
  unfold D
  rw [fderiv_comp _ (h.differentiable (by simp) _) (coords.differentiable _),
    ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,he]
  exact ((h.differentiable (by simp) (coords x)).hasFDerivAt.comp_hasDerivAt (x 1)
    ((hasDerivAt_const (x 1) (x 0)).prodMk (hasDerivAt_id' (x 1)))).deriv.symm

theorem sx (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => deriv (fun u => f (u,z.2)) z.1) := by
  have he (z : ℝ × ℝ) : deriv (fun u => f (u,z.2)) z.1 = fderiv ℝ f z (1,0) :=
    ((h.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv
  simp_rw [he]
  exact (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem sy (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => deriv (fun u => f (z.1,u)) z.2) := by
  simpa using smoothY h 1

def F (i : Fin 5) := row data2 i ∘ coords

theorem two_free : Free F := by
  refine ⟨fun i => reg (row_ok data2 i),?_⟩
  intro x g h hh
  have ha := nonsingular data2 pairs2 det2 (x 0) (x 1)
  obtain ⟨c,hc⟩ := vecMul_surjective_iff_isUnit.mpr
    ((A data2 (x 0) (x 1)).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr ha))
      ![g 0,g 1,h 0 0,h 0 1,h 1 1]
  have s (i) := (row_ok data2 i).smooth
  refine ⟨c,?_,?_⟩
  · intro i
    fin_cases i
    · simp only [F,Fin.zero_eta,dx (s _)]
      simpa [vecMul,dotProduct,A,jet,show data2.ord 0 = (1,0) by rfl,coords] using congrFun hc 0
    · simp only [F,Fin.mk_one,dy (s _)]
      simpa [vecMul,dotProduct,A,jet,show data2.ord 1 = (0,1) by rfl,coords] using congrFun hc 1
  intro i j
  have xy : ∑ l, c l * H (F l) 0 1 x = h 0 1 := by
    simp only [H,F,dy (s _),dx (sy (s _))]
    simpa [vecMul,dotProduct,A,jet,show data2.ord 3 = (1,1) by rfl,coords] using congrFun hc 3
  fin_cases i <;> fin_cases j
  · simp only [H,F,Fin.zero_eta,dx (s _),dx (sx (s _))]
    simpa [vecMul,dotProduct,A,jet,show data2.ord 2 = (2,0) by rfl,coords,iteratedDeriv_succ] using congrFun hc 2
  · exact xy
  · rw [hh]
    exact (Finset.sum_congr rfl fun l _ => congrArg (fun t => c l * t) (H_sym (reg (row_ok data2 l)).smooth 1 0 x)).trans xy
  · simp only [H,F,Fin.mk_one,dy (s _),dy (sy (s _))]
    simpa [vecMul,dotProduct,A,jet,show data2.ord 4 = (0,2) by rfl,coords,iteratedDeriv_succ] using congrFun hc 4
end Two

theorem free2 : ExistsFree 2 :=
  ⟨Fin 2,Fin 5,inferInstance,inferInstance,inferInstance,by simp,by simp,Two.F,Two.two_free⟩
end Wave3.FreeTori
