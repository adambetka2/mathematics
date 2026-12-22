module

public import Gromov.Physics.Transition.Param

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Transition
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology

open Scaling Shrinking

def input (ρ : CcInfB ℝ) (j : CcInfB EuclVec) (x : Vec 3) : Readout → ℝ :=
  read (ρ.1 x) (ofE3 (j.1 x))

theorem input_smooth (ρ : CcInfB ℝ) (j : CcInfB EuclVec) :
    ContDiff ℝ ∞ (input ρ j) := by
  refine contDiff_pi.mpr fun a => ?_
  rcases a with ⟨⟩|i
  · exact CcInfB.contDiff ρ
  · exact contDiff_pi.mp (ofE3.contDiff.comp (CcInfB.contDiff j)) i

theorem input_off (ρ : CcInfB ℝ) (j : CcInfB EuclVec) :
    ∀ x ∉ Shrinking.support ρ j, input ρ j x = 0 := by
  intro x hx
  have hc : x ∉ tsupport ρ.1 := fun h => hx (.inl h)
  have hj : x ∉ tsupport j.1 := fun h => hx (.inr h)
  funext a
  rcases a with ⟨⟩|i <;> simp [input, read, image_eq_zero_of_notMem_tsupport hc,
    image_eq_zero_of_notMem_tsupport hj]

def out (ρ : CcInfB ℝ) (j : CcInfB EuclVec) (w : Q) :=
  (op w.1).adj.apply (input ρ j) w.2

abbrev Channel := Fin 3 × Fin 3 → Entry

def result (e : Channel) (ρ : CcInfB ℝ) (j : CcInfB EuclVec) (w : Q) :=
  Sym2Tensor.symPartCLM (fun a b => out ρ j w (e (a,b)))

theorem result_zero (e : Channel) (ρ : CcInfB ℝ) (j : CcInfB EuclVec) (t : ℝ) (x : Vec 3) :
    result e ρ j ((t,0),x) = 0 := by
  have hz : out ρ j ((t,0),x) = 0 := by
    funext a
    change (rescaled t 0).adj.apply (input ρ j) x a = 0
    rw [rescaled_zero]
    simp [DiffOp3.adj, DiffOp3.zero, DiffOp3.apply, pderiv_const]
  unfold result
  rw [hz]
  exact map_zero _

theorem result_smooth {δ : ℝ} (h : Healthy δ) {w : Q} (hw : w ∈ region δ)
    (e : Channel) (ρ : CcInfB ℝ) (j : CcInfB EuclVec) :
    ContDiffAt ℝ ∞ (result e ρ j) w := by
  have ha := (smooth_op h hw).transpose.apply (input_smooth ρ j)
  exact Sym2Tensor.symPartCLM.contDiff.contDiffAt.comp w
    (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun k => contDiffAt_pi.mp ha (e (i,k)))

theorem result_off (p : P) (e : Channel) (ρ : CcInfB ℝ) (j : CcInfB EuclVec) :
    ∀ x ∉ Shrinking.support ρ j, result e ρ j (p,x) = 0 := by
  intro x hx
  have ho : out ρ j (p,x) = 0 :=
    (op p).adj.apply_off_closed (support_compact ρ j).isClosed (input_off ρ j) x hx
  unfold result
  rw [ho]
  exact map_zero _

abbrev Good {δ : ℝ} (_h : Healthy δ) (p : P) :=
  p ∈ Set.Icc (-1) 1 ×ˢ Set.Icc 0 δ

theorem result_test {δ : ℝ} (h : Healthy δ) {p : P} (hp : Good h p)
    (e : Channel) (ρ : CcInfB ℝ) (j : CcInfB EuclVec) :
    ∃ a : Test, a.1 = (fun x => result e ρ j (p,x)) ∧ tsupport a.1 ⊆ Shrinking.support ρ j := by
  let f (x : Vec 3) := result e ρ j (p,x)
  have ho := result_off p e ρ j
  have ht : tsupport f ⊆ Shrinking.support ρ j := by
    refine closure_minimal (fun x hx => ?_) (support_compact ρ j).isClosed
    by_contra hn
    exact hx (ho x hn)
  have hc : ContDiff ℝ ∞ f := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ Shrinking.support ρ j
    · have hw : (p,x) ∈ region δ := ⟨hp, unitBall_subset_closedBallE_one (support_subset ρ j hx)⟩
      exact (result_smooth h hw e ρ j).comp (f := fun y => (p,y)) x (by fun_prop)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((support_compact ρ j).isClosed.isOpen_compl.mem_nhds hx) ho)
  exact ⟨⟨f,hc,(support_compact ρ j).of_isClosed_subset (isClosed_tsupport f) ht,
    ht.trans (support_subset ρ j)⟩, rfl, ht⟩

end Gromov.Physics.Transition
