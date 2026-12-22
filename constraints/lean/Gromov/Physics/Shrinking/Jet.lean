module

public import Gromov.Physics.Shrinking.Flat
public import Gromov.Physics.Shrinking.Multiply

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Shrinking
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace

variable {ι W : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup W] [NormedSpace ℝ W]

def join : (ι → L2R3 W) →L[ℝ] L2B (ι → W) :=
  restrictB.comp (∑ i : ι, (compL2R3 (ContinuousLinearMap.single ℝ (fun _ : ι => W) i)).comp
    (ContinuousLinearMap.proj i))

theorem join_ae (A : ι → L2R3 W) (f : Vec 3 → ι → W)
    (h : ∀ i, (A i : Vec 3 → W) =ᵐ[volume] fun x => f x i) :
    (join (ι := ι) (W := W) A : Vec 3 → ι → W) =ᵐ[μB] f := by
  let B (i : ι) := compL2R3 (ContinuousLinearMap.single ℝ (fun _ : ι => W) i) (A i)
  have he : join (ι := ι) (W := W) A = restrictB (∑ i, B i) := by
    simp [join, B]
  have hs (s : Finset ι) : ((∑ i ∈ s, B i : L2R3 (ι → W)) : Vec 3 → ι → W) =ᵐ[volume]
      fun x => ∑ i ∈ s, Pi.single i (f x i) := by
    induction s using Finset.cons_induction with
    | empty => simp only [sum_empty]; exact Lp.coeFn_zero _ _ _
    | cons i s hi ih =>
      rw [sum_cons]
      filter_upwards [Lp.coeFn_add (B i) (∑ j ∈ s, B j), ih, h i,
        compL2R3_coeFn (ContinuousLinearMap.single ℝ (fun _ : ι => W) i) (A i)] with x he hs hi ha
      rw [he, Pi.add_apply, hs, sum_cons]
      unfold B
      rw [ha,hi]
      rfl
  rw [he]
  filter_upwards [restrictB_coeFn (∑ i, B i), ae_restrict_of_ae (s := unitBall) (hs univ)] with x he hh
  rw [he, hh]
  funext j
  simp [Pi.single_apply]

abbrev J := Fin 5 → Sym2Tensor

def components : X →L[ℝ] (Fin 5 → L2R3 Sym2Tensor) := by
  let H : X →L[ℝ] H2Space Sym2Tensor := (H02Submodule Sym2Tensor).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)
  let P : X →L[ℝ] H1Space Sym2Tensor := (H01Submodule Sym2Tensor).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)
  exact ContinuousLinearMap.pi ![H2Space.valCLM.comp H, H1Space.valCLM.comp P,
    (H2Space.d1CLM 0).comp H, (H2Space.d1CLM 1).comp H, (H2Space.d1CLM 2).comp H]

def jet : X →L[ℝ] L2B J := join.comp components

abbrev Test := CcInfB Sym2Tensor

def test (h k : Test) : X := (embedH02 h, embedH01 k)

def data (h k : Test) (x : Vec 3) : J :=
  ![h.1 x, k.1 x, pderiv 0 h.1 x, pderiv 1 h.1 x, pderiv 2 h.1 x]

theorem jet_test (h k : Test) : (jet (test h k) : Vec 3 → J) =ᵐ[μB] data h k := by
  refine join_ae (components (test h k)) (data h k) ?_
  intro i
  fin_cases i
  · exact embedL2R3_coeFn h
  · exact embedL2R3_coeFn k
  · exact embedL2R3_coeFn (pderivCcInfB 0 h)
  · exact embedL2R3_coeFn (pderivCcInfB 1 h)
  · exact embedL2R3_coeFn (pderivCcInfB 2 h)

theorem data_deriv (h k : Test) (x : Vec 3) (a i j : Fin 3) :
    (data h k x a.succ.succ).val i j = pderiv a (fun y => (h.1 y).val i j) x := by
  have he : data h k x a.succ.succ = pderiv a h.1 x := by fin_cases a <;> rfl
  rw [he]
  let P := Sym2Tensor.entryCLM i j
  change P (fderiv ℝ h.1 x (eVec a)) = fderiv ℝ (P ∘ h.1) x (eVec a)
  rw [(P.hasFDerivAt.comp x ((CcInfB.contDiff h).differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

end Gromov.Physics.Shrinking
