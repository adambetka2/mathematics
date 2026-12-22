module

public import MassGap.AxisContinuum.Ward
public import MassGap.AxisContinuum.Gap

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open YMMassGap.ContinuumTarget

namespace YMMassGap.AxisContinuum

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {g : Gauge} {S : Sector H} {F : Fields g S} {T : Stress F} {P : Profiles}
  {A a : End F} {N : ℕ} {U : Descent.Channel (H →L[ℝ] H) N} {s B M : ℝ} {x : H}

omit [CompleteSpace H] in

theorem weak_unique {v : ℕ → H} {D : Set H} {c : ℂ} (hd : Dense D)
    (hb : ∃ C : ℝ, ∀ᶠ j in atTop, ‖v j‖ ≤ C)
    (hw : ∀ y ∈ D, Tendsto (fun j => inner ℂ y (v j)) atTop (𝓝 0))
    (hl : Tendsto (fun j => inner ℂ x (v j)) atTop (𝓝 c)) : c = 0 := by
  obtain ⟨C,hC⟩ := hb
  let A := {y : H | ‖c‖ ≤ ‖x - y‖ * C}
  have closed : IsClosed A := isClosed_le continuous_const (by fun_prop)
  have incl : D ⊆ A := by
    intro y hy
    have h := (hl.sub (hw y hy)).norm
    rw [sub_zero] at h
    apply le_of_tendsto h
    filter_upwards [hC] with j hj
    rw [← inner_sub_left]
    exact (norm_inner_le_norm (x-y) (v j)).trans
      (mul_le_mul_of_nonneg_left hj (norm_nonneg _))
  have hz : ‖c‖ ≤ ‖x-x‖ * C := closure_minimal incl closed (hd x)
  simpa using hz

end YMMassGap.AxisContinuum
