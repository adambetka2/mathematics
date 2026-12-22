module

public import Gromov.Physics.Scaling.Norm

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Scaling
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash

open Gromov.Physics.Shrinking

def profile (ρ : CcInfB ℝ) (j : CcInfB EuclVec) (x : Vec 3) : F := (ρ.1 x,ofE3 (j.1 x))

theorem profile_smooth (ρ : CcInfB ℝ) (j : CcInfB EuclVec) :
    ContDiff ℝ ∞ (profile ρ j) :=
  (CcInfB.contDiff ρ).prodMk (ofE3.contDiff.comp (CcInfB.contDiff j))

variable {δ : ℝ} {w : Q} {p : P} {x : Vec 3}

set_option maxHeartbeats 1300000 in
theorem representation (h : Healthy δ) (hw : (p,x) ∈ region δ)
    (ρ : CcInfB ℝ) (j : CcInfB EuclVec) :
    augEinsteinMachineCoeff vacRows (spaceJet p x)
      (Gromov.Targets.jet 7 (blow p.2 (profile ρ j)) (p.2 • x)) =
    physical p.1 p.2 ρ j (p.2 • x) := by
  let f := blow p.2 (profile ρ j)
  have hc : ContDiff ℝ ∞ f :=
    ((profile_smooth ρ j).comp
      (show ContDiff ℝ ∞ (fun y : Vec 3 => p.2⁻¹ • y) by fun_prop)).const_smul _
  have hh := augEinsteinMachineCoeff_eq_augRightInv vacRows (g := vacMetric3)
    (K := vacK3 p.1) (x := p.2 • x) (ρ := fun y => (f y).1) (J := fun y => (f y).2)
    (vacMetric3_isMetric.atPt _) (reg_K p.1 (h.chart hw)) (h.aug _ hw)
    (Reg.of_global hc.fst) (Reg.of_global hc.snd)
  unfold physical spaceJet
  exact hh

theorem section_match (h : Healthy δ) (hw : (p,x) ∈ region δ) (hr : 0 < p.2)
    (ρ : CcInfB ℝ) (j : CcInfB EuclVec) :
    sectionMap (profile ρ j) p x =
      (p.2^4 • (physical p.1 p.2 ρ j (p.2 • x)).1,
       p.2^5 • (physical p.1 p.2 ρ j (p.2 • x)).2) := by
  have hc : MetricOrder vacRows (spaceJet p x) :=
    metric_order _ (vacMetric3_isMetric.atPt _) (reg_K _ (h.chart hw))
  have hi := weighted_agrees 2 hr (profile_smooth ρ j) x
  have hk := weighted_agrees 3 hr (profile_smooth ρ j) x
  unfold sectionMap
  dsimp only
  rw [order_two _ hi hc,order_three _ hk, map_smul, map_smul, representation h hw]
  rfl

def secH (f : Vec 3 → F) (w : Q) : Sym2Tensor := Sym2Tensor.symPartCLM (sectionMap f w.1 w.2).1
def secK (f : Vec 3 → F) (w : Q) : Sym2Tensor := Sym2Tensor.symPartCLM (sectionMap f w.1 w.2).2

theorem secH_smooth (h : Healthy δ) {f : Vec 3 → F} (hf : ContDiff ℝ ∞ f)
    (w : Q) (hw : w ∈ region δ) : ContDiffAt ℝ ∞ (secH f) w :=
  Sym2Tensor.symPartCLM.contDiff.contDiffAt.comp w (section_smooth h hw hf).fst

theorem secK_smooth (h : Healthy δ) {f : Vec 3 → F} (hf : ContDiff ℝ ∞ f)
    (w : Q) (hw : w ∈ region δ) : ContDiffAt ℝ ∞ (secK f) w :=
  Sym2Tensor.symPartCLM.contDiff.contDiffAt.comp w (section_smooth h hw hf).snd

set_option maxRecDepth 3000 in
theorem match_tests (h : Healthy δ) (ht : |p.1| ≤ 1) (hr : 0 < p.2) (hr' : p.2 ≤ δ)
    (ρ : CcInfB ℝ) (j : CcInfB EuclVec) (u v : Test)
    (hu : field u = rescale 1 p.2 (fun y => (physical p.1 p.2 ρ j y).1))
    (hv : field v = rescale p.2 p.2 (fun y => (physical p.1 p.2 ρ j y).2)) :
    Set.EqOn (p.2^4 • u : Test).1 (fun y => secH (profile ρ j) (p,y)) unitBall ∧
    Set.EqOn (p.2^4 • v : Test).1 (fun y => secK (profile ρ j) (p,y)) unitBall := by
  have he (y) (hy : y ∈ unitBall) := section_match h (p := p) (x := y)
    ⟨⟨abs_le.mp ht,hr.le,hr'⟩,unitBall_subset_closedBallE_one hy⟩ hr ρ j
  constructor
  · intro y hy
    simp only [secH, he y hy]
    have he' : (physical p.1 p.2 ρ j (p.2 • y)).1 = Sym2Tensor.toSMatCLM (u.1 y) := by
      change _ = field u y
      rw [hu,rescale,one_smul]
    rw [he', map_smul, Sym2Tensor.symPartCLM_toSMatCLM]
    rfl
  · intro y hy
    simp only [secK, he y hy]
    have he' : p.2 • (physical p.1 p.2 ρ j (p.2 • y)).2 = Sym2Tensor.toSMatCLM (v.1 y) := by
      change _ = field v y
      rw [hv]
      rfl
    rw [show p.2^5 = p.2^4 * p.2 from pow_succ _ _, mul_smul, he', map_smul,
      Sym2Tensor.symPartCLM_toSMatCLM]
    rfl

end Gromov.Physics.Scaling
