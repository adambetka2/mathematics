module

public import MassGap.Axis.Charge
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace YMMassGap.Axis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {N : ℕ} (U : Descent.Channel (H →L[ℝ] H) N)

def Low (x : H) : Prop := ∀ j, U.cut.P j x = x

structure Local (Ω : H) (p : H →L[ℝ] H) where
  Label : Type*
  v : Label → H
  w : Label → H → H
  cyclic : DenseRange v
  vacuum : Low U Ω
  ward : ∀ x, Low U x → ∀ i, Tendsto
    (fun j => inner ℝ (U.charge j x) (v i) - inner ℝ (w i x) (U.charge j Ω))
    atTop (𝓝 (inner ℝ (p x) (v i)))

structure Boost (p h : H →L[ℝ] H) where
  act : ℝ → H →L[ℝ] H
  limit : ∀ x, Tendsto (fun u => act u x) (𝓝[>] 0) (𝓝 x)
  covariant : ∀ x, Low U x → ∀ u : ℝ, 0 < u → u < 1 →
    Real.sqrt (1-u^2) * inner ℝ (p x) (act u x) =
      inner ℝ x (act u (p x + u • h x))

variable {U} {B M : ℝ} {Ω : H} {p h : H →L[ℝ] H}

theorem momentum_zero (t : U.BandTest B M) (W : Local U Ω p) {x : H}
    (hx : Low U x) : p x = 0 := by
  have vanish (y : H) : Tendsto (fun j => U.charge j y) atTop (𝓝 0) := by
    have hc : Continuous (fun q : H →L[ℝ] H => q y) :=
      continuous_id.clm_apply continuous_const
    exact (hc.tendsto 0).comp t.charge_zero
  have test (i : W.Label) : inner ℝ (p x) (W.v i) = 0 := by
    have he := ((vanish x).inner (𝕜 := ℝ) (tendsto_const_nhds (x := W.v i))).sub
      ((tendsto_const_nhds (x := W.w i x)).inner (𝕜 := ℝ) (vanish Ω))
    simpa using tendsto_nhds_unique (W.ward x hx i) he
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  exact W.cyclic.induction_on (p x) (p := fun y => inner ℝ (p x) y = 0)
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const) test

theorem Boost.energy_zero (R : Boost U p h) {x : H} (hx : Low U x)
    (hp : p x = 0) : inner ℝ x (h x) = 0 := by
  have ht := (tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) (R.limit (h x))
  refine tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds ?_
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with u hu hu'
  change 0 < u at hu
  have he := R.covariant x hx u hu hu'
  rw [hp, inner_zero_left, mul_zero, zero_add, map_smul, real_inner_smul_right] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hu.ne'

theorem band_energy_zero (t : U.BandTest B M) (W : Local U Ω p) (R : Boost U p h)
    {x : H} (hx : Low U x) : inner ℝ x (h x) = 0 :=
  R.energy_zero hx (momentum_zero t W hx)

end YMMassGap.Axis
