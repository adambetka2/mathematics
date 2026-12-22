module

public import Gromov.Physics.Shrinking.Jet

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Shrinking
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace

abbrev DK := Fin 3 → SMat 3
abbrev Param := ℝ × SMat 3 × DK

def entry (a : Fin 5) (i j : Fin 3) : J →L[ℝ] ℝ :=
  (Sym2Tensor.entryCLM i j).comp (ContinuousLinearMap.proj a)

def coeffH (r : ℝ) (K : SMat 3) : J →L[ℝ] ℝ :=
  (2*r) • (∑ i, ∑ j, ((∑ a, K i a * K a j) - (∑ b, K b b) * K i j) • entry 0 i j)
  + (2 : ℝ) • (∑ i, ∑ j, ((∑ a, K a a) * matOne 3 i j - K i j) • entry 1 i j)

def coeffM (r : ℝ) (K : SMat 3) (D : DK) : J →L[ℝ] EuclVec :=
  toE3.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun j : Fin 3 =>
    (2 : ℝ) • (-(r • ∑ i, ∑ a, D a i j • entry 0 i a)
      - (∑ i : Fin 3, ∑ m, K m j • entry i.succ.succ i m)
      + (1/2 : ℝ) • (∑ m : Fin 3, ∑ b, K m j • entry m.succ.succ b b)
      + (1/2 : ℝ) • (∑ i, ∑ b, K i b • entry j.succ.succ i b)
      + r • (∑ i, ∑ b, D j i b • entry 0 i b)))

theorem coeffH_apply (r : ℝ) (K : SMat 3) (u : J) :
    coeffH r K u =
    (2*r) * (∑ i, ∑ j, ((∑ a, K i a * K a j) - (∑ b, K b b) * K i j) * (u 0).val i j)
    + 2 * (∑ i, ∑ j, ((∑ a, K a a) * matOne 3 i j - K i j) * (u 1).val i j) := by
  simp [coeffH, entry]

theorem coeffM_apply (r : ℝ) (K : SMat 3) (D : DK) (u : J) :
    coeffM r K D u = toE3 (fun j =>
    2 * (-(r * ∑ i, ∑ a, D a i j * (u 0).val i a)
      - (∑ i : Fin 3, ∑ m, K m j * (u i.succ.succ).val i m)
      + 1/2 * (∑ m : Fin 3, ∑ b, K m j * (u m.succ.succ).val b b)
      + 1/2 * (∑ i, ∑ b, K i b * (u j.succ.succ).val i b)
      + r * (∑ i, ∑ b, D j i b * (u 0).val i b))) := by
  simp [coeffM, entry]
  funext i
  ring

theorem continuous_coeffH : Continuous (fun p : Param => coeffH p.1 p.2.1) := by
  unfold coeffH
  fun_prop

theorem continuous_coeffM : Continuous (fun p : Param => coeffM p.1 p.2.1 p.2.2) := by
  rw [continuous_clm_apply]
  intro u
  simp only [coeffM_apply]
  fun_prop

end Gromov.Physics.Shrinking
