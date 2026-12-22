module

public import Gromov.Physics.Sensors.State
public import Gromov.Physics.Transition.Estimate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Sensors
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Scaling Shrinking Projected.Channels Transition

def seed (ρ : CcInfB ℝ) (i : Fin 10) (x : Vec 3) : State :=
  Pi.single i (ρ.1 x)

theorem seed_smooth (ρ : CcInfB ℝ) (i : Fin 10) :
    ContDiff ℝ ∞ (seed ρ i) := by
  refine contDiff_pi.mpr fun k => ?_
  by_cases hk : k = i
  · subst k
    simpa [seed] using CcInfB.contDiff ρ
  · simp [seed, hk,contDiff_const]

theorem seed_off (ρ : CcInfB ℝ) (i : Fin 10) :
    ∀ x ∉ tsupport ρ.1, seed ρ i x = 0 := by
  intro x hx
  simp [seed,image_eq_zero_of_notMem_tsupport hx]

def response (fast : Bool) (ρ : CcInfB ℝ) (i : Fin 10) (w : Q) :=
  (res fast w.1).adj.apply (seed ρ i) w.2

def component (e : Channel) (fast : Bool) (ρ : CcInfB ℝ) (i : Fin 10) (w : Q) :=
  Sym2Tensor.symPartCLM (fun a b => response fast ρ i w (e (a,b)))

theorem component_zero (e : Channel) (ρ : CcInfB ℝ) (i : Fin 10) (t : ℝ) (x : Vec 3) :
    component e true ρ i ((t,0),x) = 0 := by
  have hz : response true ρ i ((t,0),x) = 0 := by
    funext a
    change (res true (t,0)).adj.apply (seed ρ i) x a = 0
    rw [res_zero]
    simp [DiffOp3.adj, DiffOp3.zero, DiffOp3.apply, pderiv_const]
  unfold component
  rw [hz]
  exact map_zero _

theorem component_smooth {δ : ℝ} (h : Healthy δ) {w : Q} (hw : w ∈ region δ)
    (e : Channel) (fast : Bool) (ρ : CcInfB ℝ) (i : Fin 10) :
    ContDiffAt ℝ ∞ (component e fast ρ i) w := by
  have ha := (smooth_res h hw fast).transpose.apply (seed_smooth ρ i)
  exact Sym2Tensor.symPartCLM.contDiff.contDiffAt.comp w
    (contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun k => contDiffAt_pi.mp ha (e (a,k)))

theorem component_off (p : P) (e : Channel) (fast : Bool) (ρ : CcInfB ℝ) (i : Fin 10) :
    ∀ x ∉ tsupport ρ.1, component e fast ρ i (p,x) = 0 := by
  intro x hx
  have ho : response fast ρ i (p,x) = 0 :=
    (res fast p).adj.apply_off_closed ((CcInfB.hasCompactSupport ρ).isCompact).isClosed (seed_off ρ i) x hx
  unfold component
  rw [ho]
  exact map_zero _

theorem component_test {δ : ℝ} (h : Healthy δ) {p : P} (hp : Good h p)
    (e : Channel) (fast : Bool) (ρ : CcInfB ℝ) (i : Fin 10) :
    ∃ a : Test, a.1 = (fun x => component e fast ρ i (p,x)) ∧ tsupport a.1 ⊆ tsupport ρ.1 := by
  let f (x : Vec 3) := component e fast ρ i (p,x)
  have ho := component_off p e fast ρ i
  have ht : tsupport f ⊆ tsupport ρ.1 := by
    refine closure_minimal (fun x hx => ?_) ((CcInfB.hasCompactSupport ρ).isCompact).isClosed
    by_contra hn
    exact hx (ho x hn)
  have hc : ContDiff ℝ ∞ f := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport ρ.1
    · have hw : (p,x) ∈ region δ := ⟨hp, unitBall_subset_closedBallE_one (CcInfB.tsupport_subset ρ hx)⟩
      exact (component_smooth h hw e fast ρ i).comp (f := fun y => (p,y)) x (by fun_prop)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (((CcInfB.hasCompactSupport ρ).isCompact).isClosed.isOpen_compl.mem_nhds hx) ho)
  exact ⟨⟨f,hc,((CcInfB.hasCompactSupport ρ).isCompact).of_isClosed_subset (isClosed_tsupport f) ht,
    ht.trans (CcInfB.tsupport_subset ρ)⟩, rfl, ht⟩

end Gromov.Physics.Sensors
