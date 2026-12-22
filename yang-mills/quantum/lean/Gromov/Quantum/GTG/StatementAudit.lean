import Gromov.Quantum.GTG

set_option autoImplicit false
open Gromov.Quantum
open scoped RealInnerProductSpace

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {T : H →L[ℝ] H} {Ω : H} (B : Transfer.Block T Ω) :
    (∃ m > 0, YMMassGap.HasTransferGap T Ω m) ↔
      ∃ (n : ℕ) (w j : Fin n → H) (L a : ℝ), 0 < L ∧ 0 < a ∧
        (∀ (c : Fin n → ℝ) (x : H),
          ⟪∑ i, c i • j i, x⟫^2 ≤ ‖∑ i, c i • w i‖^2 / 2 * (‖x‖^2 - ‖T x‖^2)) ∧
        (∀ c : Fin n → ℝ, ‖∑ i, c i • w i‖^2 ≤ L * ∑ i, c i^2) ∧
        ∀ x : H, ⟪x,Ω⟫ = 0 → a * ‖x‖^2 ≤ ∑ i, ⟪j i,x⟫^2 :=
  GTG.gap_iff_certified B

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {Ω : H} (B : Transfer.Block T Ω) {n : ℕ} {w j : Fin n → H} {L a : ℝ}
    (hL : 0 < L)
    (test : ∀ (c : Fin n → ℝ) (x : H),
      ⟪∑ i, c i • j i, x⟫^2 ≤ ‖∑ i, c i • w i‖^2 / 2 * (‖x‖^2 - ‖T x‖^2))
    (size : ∀ c : Fin n → ℝ, ‖∑ i, c i • w i‖^2 ≤ L * ∑ i, c i^2)
    (cover : ∀ x : H, ⟪x,Ω⟫ = 0 → a * ‖x‖^2 ≤ ∑ i, ⟪j i,x⟫^2) (x : H) (hx : ⟪x,Ω⟫ = 0) :
    a / L * ‖x‖^2 ≤ ⟪x,x - T x⟫ :=
  GTG.Certified.coercive ⟨test, size, cover⟩ B hL x hx
