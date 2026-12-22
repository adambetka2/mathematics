import Gromov.Quantum.SpatialAverage

set_option autoImplicit false
noncomputable section
open Real Gromov.Quantum.Cone Gromov.Quantum.Transfer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : H →L[ℝ] H} {Ω : H} {S : H →ₗᵢ[ℝ] H}

example (B : Block T Ω) (h : Function.Commute T S)
    {M s : ℕ} (hm : 0 < M) (x : H)
    (hf : ∀ j : ℕ, 0 < j → j < M →
      ‖S^[j] (T^[(s+2)*j] x) - T^[(s+2)*j] x‖^2 ≤ 8/((s:ℝ)+1) * ‖x‖^2) :
    let N := (s+2)*(M-1)
    let y := ∑ j ∈ Finset.range N, T^[j] x
    ‖y‖ ≤ (N:ℝ) * ‖x‖ ∧
      ‖x - (y - T y)‖ ≤ ‖(M:ℝ)⁻¹ • ∑ j ∈ Finset.range M, S^[j] x‖ +
        √(8/((s:ℝ)+1)) * ‖x‖ :=
  local_correction B h hm x hf
