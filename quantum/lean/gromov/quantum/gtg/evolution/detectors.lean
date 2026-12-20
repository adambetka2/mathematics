module

public import gromov.quantum.gtg.evolution.vacuum
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Topology
open Finset Set Real
namespace Gromov.Quantum.GTG.Evolution

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype J]

/-- A detector may change with time and ignore any component in its repair space. -/
def Observed (j : J → H) (U : Submodule ℝ H) (L target cost : ℝ) : Prop :=
  ∃ x u : H, u ∈ U ∧ ‖x-u‖^2 ≤ cost ∧ L * target ≤ power (response j x)

theorem observed_bound {j : J → H} {U : Submodule ℝ H} {L target cost : ℝ}
    (hL : 0 < L) (budget : Overlap j L)
    (null : ∀ i, ∀ y ∈ U, ⟪j i,y⟫ = 0)
    (h : Observed j U L target cost) : target ≤ cost := by
  obtain ⟨x,u,hu,hc,ht⟩ := h
  exact le_of_mul_le_mul_left (ht.trans ((budget.residual hL.le null x hu).trans
    (mul_le_mul_of_nonneg_left hc hL.le))) hL

theorem Flow.detect {E D : ℝ → ℝ} {a b k g : ℝ}
    (hab : a ≤ b) (flow : ∀ t ∈ Icc a b, Flow E D g t)
    (test : ∀ t ∈ Icc a b, ∃ (j : J → H) (U : Submodule ℝ H) (L : ℝ),
      0 < L ∧ Overlap j L ∧ (∀ i, ∀ y ∈ U, ⟪j i,y⟫ = 0) ∧
        Observed j U L (k * E t) (D t)) :
    E b ≤ exp ((g-k)*(b-a)) * E a := by
  have cov (t : ℝ) (ht : t ∈ Icc a b) : k * E t ≤ D t := by
    obtain ⟨_,_,_,hl,hw,hn,ho⟩ := test t ht
    exact observed_bound hl hw hn ho
  obtain ⟨l,hl,h⟩ := Flow.window hab flow cov
  exact (le_add_of_nonneg_right hl).trans_eq h

namespace Vacuum
variable {ι : Type*} [Fintype ι] {m : ℝ}

def amplitude (m : ℝ) (p : ι → Mode) (u : ι → ℝ) (t : ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => u i * √(omega m (p i) * line m (p i) t)

theorem amplitude_sq (m : ℝ) (p : ι → Mode) (u : ι → ℝ) (t : ℝ) :
    ‖amplitude m p u t‖^2 = energy m p u t := by
  rw [EuclideanSpace.real_norm_sq_eq, energy]
  refine sum_congr rfl fun i _ => ?_
  change (u i * √(omega m (p i) * line m (p i) t))^2 = _
  have hn : 0 ≤ omega m (p i) := Real.sqrt_nonneg _
  have hs : 0 ≤ line m (p i) t := by unfold line; positivity
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hn hs)]
  ring

/-- A probe-dependent rate can exceed the bare mass if low modes are absent. -/
theorem detected (p : ι → Mode) (u : ι → ℝ) (hp : ∀ i, 0 < omega m (p i))
    {a b k L : ℝ} (hab : a ≤ b) (hL : 0 < L)
    (j : J → EuclideanSpace ℝ ι) (hw : Overlap j L)
    (hit : ∀ t ∈ Icc a b, L * (k * corr m p u t) ≤ power (response j (amplitude m p u t))) :
    corr m p u b ≤ exp (-k*(b-a)) * corr m p u a := by
  rw [← zero_sub k]
  apply Flow.detect (J := J) (H := EuclideanSpace ℝ ι) hab
    (fun t _ => evolution p u hp t)
  intro t ht
  refine ⟨j,⊥,L,hL,hw,?_,amplitude m p u t,0,Submodule.zero_mem _,?_,hit t ht⟩
  · intro i y hy
    change y = 0 at hy
    rw [hy, inner_zero_right]
  · rw [sub_zero,amplitude_sq]

end Vacuum

end Gromov.Quantum.GTG.Evolution
