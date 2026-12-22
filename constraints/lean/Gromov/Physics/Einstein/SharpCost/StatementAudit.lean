import Gromov.Physics.Einstein.SharpCost

set_option autoImplicit false
noncomputable section
open Gromov.Physics.Einstein.SharpCost

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

example (t r A D : ℝ) (F : X → Y) (f : Y) :
    CostBounds t r A D F f ↔
      ‖f‖ = 1 ∧ ∀ ε : ℝ, 0 ≤ ε →
      8 * A * Real.sqrt r * D^2 * ε ≤ (r^3 * (|t| + r))^2 →
      (∀ y : Y, ‖y‖ ≤ ε → ∃ x, F x = y ∧
        r^3 * (|t| + r) * ‖x‖ ≤ 2 * D * ‖y‖) ∧
      (∀ x, F x = ε • f → ε ≤ (2 * A + A^2) * (r^3 * (|t| + r)) * ‖x‖) :=
  Iff.rfl

example {t r A D ε : ℝ} {F : X → Y} {f : Y} (h : CostBounds t r A D F f) (he : 0 ≤ ε)
    (hs : 8 * A * Real.sqrt r * D^2 * ε ≤ (r^3 * (|t| + r))^2) :
    ∃ x, F x = ε • f ∧ ε ≤ (2 * A + A^2) * (r^3 * (|t| + r)) * ‖x‖ ∧
      r^3 * (|t| + r) * ‖x‖ ≤ 2 * D * ε := by
  obtain ⟨hu, hl⟩ := h.2 ε he hs
  have hn : ‖ε • f‖ = ε := by rw [norm_smul, h.1, Real.norm_eq_abs, abs_of_nonneg he, mul_one]
  obtain ⟨x, hx, hc⟩ := hu (ε • f) hn.le
  rw [hn] at hc
  exact ⟨x, hx, hl x hx, hc⟩

example {t r A : ℝ} {L : X →L[ℝ] Y} {f : Y} (o : Obstruction t r A L f)
    (hr : 0 < r) (x : X) (hx : L x = f) :
    1 ≤ 2 * A * (r^3 * (|t| + r)) * ‖x‖ :=
  necessary hr L f o.test o.metric o.second o.pairing o.norm_metric o.norm_second o.detects hx

example (w : Fin 10 → ℝ) (t : ℝ) : decode t (sample t w) = t • ![w 0, w 4, w 5, w 6] :=
  decode_exact t w

example {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    CostBounds 0 r 2 4 (Example.model 0 r) 1 :=
  Example.model_cost (by simp) hr hr'

example {t r : ℝ} (x : ℝ × ℝ) :
    4 * Real.sqrt r * (r^3 * t * x.1 + r^4 * x.2 - Real.sqrt r * (x.1^2 + x.2^2))
      ≤ r^6 * (t^2 + r^2) := by
  rw [sub_eq_add_neg]
  exact Example.model_ceiling t r x
