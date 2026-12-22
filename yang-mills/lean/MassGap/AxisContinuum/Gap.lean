module

public import MassGap.AxisContinuum.Vacuum
public import MassGap.Axis.Window

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology Set
open YMMassGap.ContinuumTarget

namespace YMMassGap.AxisContinuum

scoped instance realSpace (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {g : Gauge} {S : Sector H} {N : ℕ} {s : ℝ} {x : H}
  {U : Descent.Channel (H →L[ℝ] H) N}

theorem projection_pair (U : Descent.Channel (H →L[ℝ] H) N) (x : H) (j : ℕ) :
    inner ℝ (U.cut.P j x) x = ‖U.cut.P j x‖^2 := by
  have he := (U.cut.P j).adjoint_inner_left (U.cut.P j x) x
  rw [← ContinuousLinearMap.star_eq_adjoint, U.cut.self, real_inner_self_eq_norm_sq] at he
  change _ = inner ℝ x ((U.cut.P j * U.cut.P j) x) at he
  rw [U.cut.meet j j le_rfl, real_inner_comm] at he
  exact he.symm

theorem half_window (hs : 0 < s) (j : ℕ) : s / 2 ≤ s * Descent.window j := by
  rw [div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ hs.le
  unfold Descent.window
  linarith only [show (0:ℝ) ≤ (3/4:ℝ)^j by positivity]

theorem projection_zero (F : Fields g S)
    (fixed : ∀ y, Axis.Low U y → ∀ z, S.U (space z) y = y)
    (hx : inner ℂ S.Ω x = 0) : Tendsto (fun j => ‖U.cut.P j x‖^2) atTop (𝓝 0) := by
  obtain ⟨y,hy,ht⟩ := Axis.window_limit U x
  have he : inner ℝ y x = 0 := by
    rw [real_inner_eq_re_inner ℂ, vacuum_of_space F (fixed y hy), inner_smul_left, hx, mul_zero]
    rfl
  have h := ht.inner (𝕜 := ℝ) (tendsto_const_nhds (x := x))
  simpa only [he, projection_pair] using h

theorem exclusion (F : Fields g S)
    (inc : ∀ (x : H) (j : ℕ), (S.law x).real {p | p 0 ≤ s/2} ≤ ‖U.cut.P j x‖^2)
    (fixed : ∀ y, Axis.Low U y → ∀ z, S.U (space z) y = y)
    (hx : inner ℂ S.Ω x = 0) : ∀ᵐ p ∂S.law x, s/2 < p 0 := by
  have := S.finite x
  have hz : (S.law x).real {p | p 0 ≤ s/2} = 0 :=
    le_antisymm (ge_of_tendsto (projection_zero F fixed hx)
      (Eventually.of_forall (inc x))) measureReal_nonneg
  simpa only [ae_iff,not_lt] using (measureReal_eq_zero_iff (by finiteness)).mp hz

end YMMassGap.AxisContinuum
