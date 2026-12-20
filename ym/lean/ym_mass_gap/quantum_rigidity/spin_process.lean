module

public import Mathlib.Analysis.Calculus.Deriv.Prod

public import ym_mass_gap.quantum_rigidity.spin_ring
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Continuous time exchange process for shift-bits.md §5

Uniformization sums every sequence of edge exchanges, with Poisson weight
exp(-Nt) t^k/k! per ordered length-k sequence. We extend the formula to
negative times for differentiation. Positivity is only asserted for t ≥ 0.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace YMMassGap.SpinProcess
open SpinRing NormedSpace
variable {N : ℕ} [NeZero N]
abbrev Obs (N : ℕ) := Config N → ℝ

def jumps (N : ℕ) [NeZero N] : Obs N →L[ℝ] Obs N where
  toFun f s := ∑ i : ZMod N, f (exchange i s)
  map_add' f g := by ext s; simp [Finset.sum_add_distrib]
  map_smul' c f := by ext s; simp [Finset.mul_sum]
  cont := by
    apply continuous_pi
    intro s
    exact continuous_finsetSum _ fun i _ => continuous_apply _

def flow (N : ℕ) [NeZero N] (t : ℝ) : Obs N →L[ℝ] Obs N :=
  Real.exp (-(N:ℝ)*t) • exp (t • jumps N)

theorem start (f : Obs N) : flow N 0 f = f := by simp [flow]

theorem rates (f : Obs N) :
    generator f = jumps N f - (N:ℝ) • f := by
  ext s
  simp [generator,jumps,Finset.sum_sub_distrib,ZMod.card]

theorem positive {t : ℝ} (ht : 0 ≤ t) (f : Obs N) (hf : ∀ s, 0 ≤ f s) (s : Config N) :
    0 ≤ flow N t f s := by
  have p (n : ℕ) (x : Config N) : 0 ≤ ((t • jumps N)^n) f x := by
    induction n generalizing x with
    | zero => simpa using hf x
    | succ n ih =>
      rw [pow_succ']
      change 0 ≤ t * ∑ i : ZMod N, ((t • jumps N)^n) f (exchange i x)
      exact mul_nonneg ht (Finset.sum_nonneg fun i _ => ih _)
  let ev : (Obs N →L[ℝ] Obs N) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj s).comp (ContinuousLinearMap.apply ℝ (Obs N) f)
  have h := (exp_series_hasSum_exp' (𝕂 := ℝ) (t • jumps N)).map ev ev.continuous
  apply mul_nonneg (Real.exp_pos _).le
  apply hasSum_le (f := fun _ => (0:ℝ)) _ hasSum_zero h
  intro n
  exact mul_nonneg (by positivity : 0 ≤ (n.factorial:ℝ)⁻¹) (p n s)

theorem evolution (f : Obs N) (t : ℝ) :
    HasDerivAt (fun r => flow N r f) (flow N t (generator f)) t := by
  have d := (((hasDerivAt_id' t).const_mul (-(N:ℝ))).exp.smul
    (hasDerivAt_exp_smul_const (jumps N) t)).clm_apply (hasDerivAt_const t f)
  convert d using 1
  · rfl
  rw [rates,map_sub,map_smul]
  ext s
  simp [flow]
  ring

theorem mass (s : Config N) (t : ℝ) : flow N t (fun _ => 1) s = 1 := by
  have d (r : ℝ) : HasDerivAt (fun u => flow N u (fun _ => 1) s) 0 r := by
    simpa [show generator (fun _ : Config N => (1:ℝ)) = 0 by ext; simp [generator]] using
      hasDerivAt_pi.mp (evolution (fun _ : Config N => 1) r) s
  have h := is_const_of_deriv_eq_zero (fun r => (d r).differentiableAt)
    (fun r => (d r).deriv) t 0
  simpa only [start] using h

theorem compose (t r : ℝ) (f : Obs N) :
    flow N (t+r) f = flow N t (flow N r f) := by
  have hc : Commute (t • jumps N) (r • jumps N) :=
    ((Commute.refl (jumps N)).smul_left t).smul_right r
  unfold flow
  rw [mul_add,Real.exp_add,add_smul,exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hc
    ((expSeries_radius_eq_top ℝ (Obs N →L[ℝ] Obs N)).symm ▸ edist_lt_top _ _)
    ((expSeries_radius_eq_top ℝ (Obs N →L[ℝ] Obs N)).symm ▸ edist_lt_top _ _)]
  simp [mul_smul]
  exact smul_comm _ _ _

theorem stationary (f : Obs N) (t : ℝ) :
    ∑ s, flow N t f s = ∑ s, f s := by
  have d (r : ℝ) : HasDerivAt (fun u => flow N u f) (generator (flow N r f)) r := by
    have e := (((hasDerivAt_id' r).const_mul (-(N:ℝ))).exp.smul
      (hasDerivAt_exp_smul_const' (jumps N) r)).clm_apply (hasDerivAt_const r f)
    convert e using 1
    · rfl
    rw [rates]
    ext s
    simp [flow]
    ring
  have z (g : Obs N) : ∑ s, generator g s = 0 := by
    unfold generator
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [Finset.sum_sub_distrib]
    simpa using sub_eq_zero.mpr (Equiv.sum_comp (twice i).toPerm g)
  have e (r : ℝ) : HasDerivAt (fun u => ∑ s, flow N u f s) 0 r := by
    simpa only [z] using HasDerivAt.fun_sum (u := Finset.univ)
      (fun s _ => hasDerivAt_pi.mp (d r) s)
  simpa only [start] using is_const_of_deriv_eq_zero (fun r => (e r).differentiableAt)
    (fun r => (e r).deriv) t 0

end YMMassGap.SpinProcess
