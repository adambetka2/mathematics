module

public import gromov.quantum.gtg.collective
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Topology
open Finset Set Real
namespace Gromov.Quantum.GTG.Evolution

/-- Squared energies before and after a time window. The loss is signed. -/
def Step (a b gain loss : ℝ) : Prop := b + loss = gain * a

theorem Step.chain {a b c g h d e : ℝ} (u : Step a b g d) (v : Step b c h e) :
    Step a c (h*g) (h*d+e) := by
  unfold Step at *
  linarith only [v, congrArg (h * ·) u]

theorem Step.iterate {E D : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (step : ∀ n, Step (E n) (E (n+1)) q (D n)) (pos : ∀ n, 0 ≤ D n) (n : ℕ) :
    E n ≤ q^n * E 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (le_add_of_nonneg_right (pos n)).trans
      ((step n).le.trans (mul_le_mul_of_nonneg_left ih hq))

/-- The same annihilating probes work even if a different repair is used in each window. -/
theorem Step.probes {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] {U : Submodule ℝ H} {j : ι → H} {L a b g : ℝ} {u x : H}
    (h : Step a b g (‖x-u‖^2)) (hw : Overlap j L) (hl : 0 ≤ L)
    (null : ∀ i, ∀ y ∈ U, ⟪j i,y⟫ = 0) (hu : u ∈ U) :
    L*b + power (response j x) ≤ L*g*a := by
  unfold Step at h
  linarith only [hw.residual hl null x hu, congrArg (L * ·) h]

/-- Instantaneous balance. The growth rate may have either sign. -/
def Flow (E D : ℝ → ℝ) (g t : ℝ) : Prop :=
  HasDerivAt E (g * E t - D t) t

theorem Flow.window {E D : ℝ → ℝ} {g k a b : ℝ} (hab : a ≤ b)
    (flow : ∀ t ∈ Icc a b, Flow E D g t)
    (cover : ∀ t ∈ Icc a b, k * E t ≤ D t) :
    ∃ loss ≥ 0, Step (E a) (E b) (exp ((g-k)*(b-a))) loss := by
  let w := fun t => exp ((k-g)*(t-a))
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun s => w s * E s) (w t * (k*E t - D t)) t := by
    have he : HasDerivAt (fun s => (k-g)*(s-a)) (k-g) t := by
      simpa using ((hasDerivAt_id' t).sub_const a).const_mul (k-g)
    convert he.exp.mul (flow t ht : HasDerivAt E _ t) using 1
    unfold w
    ring
  have hm : AntitoneOn (fun s => w s * E s) (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
        (sub_nonpos.mpr (cover t (interior_subset ht))))
  have h := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simp only [w, sub_self, mul_zero, exp_zero, one_mul] at h
  rw [show (k-g)*(b-a) = -((g-k)*(b-a)) by ring, exp_neg,
    inv_mul_le_iff₀ (exp_pos _)] at h
  exact ⟨_,sub_nonneg.mpr h,add_sub_cancel _ _⟩

end Gromov.Quantum.GTG.Evolution
