module

public import gromov.curved.background.metric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-! A positive periodic conformal metric in all dimensions, including ten into fifty-six. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Background

open scoped ContDiff Manifold
open Gromov.Jets Ambient Gromov.Targets Gromov.Jets.RealChart Gromov.Curved.FreeMap
variable {q : ℕ} {m : R q → Mat q} {A : Subalgebra ℝ (R q → ℝ)}
variable {n : ℕ}

namespace Periodic

def sine (j : Fin q) (y : R q) := Real.sin (y j)
def cosine (j : Fin q) (y : R q) := Real.cos (y j)

def factor (j : Fin q) (y : R q) := 2 + Real.sin (y j)
def form (j : Fin q) (y : R q) : Mat q := fun a b => if a = b then factor j y else 0
def tensor (j : Fin q) : Tensors q (R q) := fun _ => form j

lemma pos (j : Fin q) (y : R q) : 0 < factor j y := by
  unfold factor
  linarith [Real.neg_one_le_sin (y j)]

lemma smooth (j : Fin q) : ContDiff ℝ ∞ (form j) := by
  refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => ?_
  unfold form factor
  split <;> fun_prop

lemma eval (j : Fin q) (y u v : R q) :
    contract (form j y) u v = factor j y * dot u v := by
  simp only [contract,form,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    dot,Finset.mul_sum,mul_assoc]

lemma metric (j : Fin q) : PseudoMetric (tensor j) := by
  refine ⟨⟨fun _ => (smooth j).contDiffOn,?_,?_⟩,?_⟩
  · intro _ _ _ a b
    simp [tensor,form,eq_comm]
  · intro c d y _ _ a b
    rw [Compare.only c,Compare.only d]
    simp only [Compare.jac_id]
    simp [tensor,Compare.std,ite_mul,mul_ite]
  · intro d y _ u hu
    funext a
    have hz : contract (form j y) u (basisVector a) = 0 := hu _
    rw [eval] at hz
    have h := (mul_eq_zero.mp hz).resolve_left (pos j y).ne'
    simpa [dot,basisVector,Pi.single_apply] using h

lemma sine_smooth (j : Fin q) : ContDiff ℝ ∞ (sine j) := by unfold sine; fun_prop
lemma cosine_smooth (j : Fin q) : ContDiff ℝ ∞ (cosine j) := by unfold cosine; fun_prop

lemma rate_sin (i j : Fin q) : partialF i (sine j) =
    cosine j * algebraMap ℝ (R q → ℝ) (basisVector i j) := by
  funext x
  have hh := (apply_component (Curved.line x (basisVector i)) j).sin
  simp only [zero_smul,add_zero] at hh
  exact (partialF_line (sine_smooth j) x i).unique hh

lemma rate_cos (i j : Fin q) : partialF i (cosine j) =
    -(sine j) * algebraMap ℝ (R q → ℝ) (basisVector i j) := by
  funext x
  have hh := (apply_component (Curved.line x (basisVector i)) j).cos
  simp only [zero_smul,add_zero] at hh
  exact (partialF_line (cosine_smooth j) x i).unique hh

theorem finite (j : Fin q) : FiniteMetric (form j) := by
  let S : Set (R q → ℝ) := {sine j,cosine j}
  let A := Algebra.adjoin ℝ S
  have hs : sine j ∈ A := Algebra.subset_adjoin (by simp [S])
  have hc : cosine j ∈ A := Algebra.subset_adjoin (by simp [S])
  apply of_generators (s := S) (by unfold S; simp)
  · intro f hf
    rcases (show f = sine j ∨ f = cosine j from hf) with rfl|rfl
    · exact sine_smooth _
    exact cosine_smooth _
  · intro i f hf
    rcases (show f = sine j ∨ f = cosine j from hf) with rfl|rfl
    · rw [rate_sin]
      exact mul_mem hc (A.algebraMap_mem _)
    rw [rate_cos]
    exact mul_mem (neg_mem hs) (A.algebraMap_mem _)
  intro a b
  by_cases hab : a = b
  · rw [show entry (form j) a b = algebraMap ℝ (R q → ℝ) 2 + sine j by
          funext x; simp [entry,form,hab,factor,sine]]
    exact add_mem (A.algebraMap_mem _) hs
  rw [show entry (form j) a b = 0 by funext x; simp [entry,form,hab]]
  exact zero_mem _

theorem generic (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ,R n) ∞ M]
    (hn : 0 < n) (hq : slots n < q) (j : Fin q) :
    ∃ U : Set (M → R q), Generic n q U ∧ Curved.Inverts n (tensor j) U :=
  finite_metric M hn hq (metric j) (finite j)

theorem ten_fifty_six (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R 10) M] [IsManifold 𝓘(ℝ,R 10) ∞ M] :
    ∃ U : Set (M → R 56), Generic 10 56 U ∧ Curved.Inverts 10 (tensor (0 : Fin 56)) U :=
  generic M (by decide) (by decide) _

end Periodic

end Gromov.Curved.Conormal.Background
end
