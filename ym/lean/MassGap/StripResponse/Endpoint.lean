module

public import MassGap.StripResponse.Guard
public import MassGap.Final.Boxes

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology
open YMMassGap.ContinuumTarget

namespace YMMassGap.StripResponse

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group
  Final.borelGauge Final.borelSpace

def Reached (g : Gauge) (A : Torus.Action g.G) : Prop :=
  ∃ C : Torus.Calibration A (Torus.haar g.G),
    Tendsto C.b atTop atTop ∧
    (∀ c, 0 ≤ c → ∃ k, Torus.reading A (Torus.haar g.G) k c ≤ 3/2000) ∧
    ∀ {R : Reference g} (Q : Theory R) {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ → ℕ)
      (hn : ∀ k, 3*Torus.rung k ≤ n k) {s τ : ℝ},
      Torus.Match Q.sector (Final.tests Q) (C.cutoff hℓ n hn) s τ →
      ∃ m : ℝ, Final.AtMass Q m ∧ Real.log (125/98) / τ ≤ m

variable (g : Gauge) {A : Torus.Action g.G}

theorem reached (H : Torus.Sized A (Torus.haar g.G))
    (all : ∀ c, 0 ≤ c → (ofAction A (Torus.haar g.G)).Passes c) : Reached g A := by
  obtain ⟨C⟩ := H.calibration
  exact ⟨C,calibration_of_passes C all,all,fun Q _ _ _ _ _ _ M => Final.from_boxes Q M⟩

theorem from_absorbs (H : Torus.Sized A (Torus.haar g.G)) {Δ : ℝ → ℕ → ℝ}
    (nonneg : ∀ B k, 0 ≤ Δ B k) (div : ∀ B, ¬ Summable (Δ B))
    (h : ∀ B, (ofAction A (Torus.haar g.G)).Absorbs B (Δ B)) : Reached g A :=
  reached g H fun c hc =>
    (ofAction A (Torus.haar g.G)).absorbs_pass (nonneg c) (div c) (h c) ⟨hc,le_rfl⟩

theorem from_corridor (H : Torus.Sized A (Torus.haar g.G)) {ρ : ℝ → ℕ → ℝ}
    (pos : ∀ B k, 0 < ρ B k) (div : ∀ B, ¬ Summable fun k => 1/ρ B k)
    (resp : ∀ B, (ofAction A (Torus.haar g.G)).Corridor B (ρ B)) : Reached g A :=
  reached g H (every_coupling A pos div resp)

theorem from_energy (H : Torus.Sized A (Torus.haar g.G)) {C : ℝ → ℝ} (hC : ∀ B, 0 < C B)
    (marginal : ∀ B k (z : ℝ), 0 ≤ z → z ≤ B →
      1/2000 < Torus.reading A (Torus.haar g.G) k z →
      Torus.reading A (Torus.haar g.G) k z ≤ 3/2000 →
        meanEnergy A (Torus.haar g.G) (Torus.rung (k+1)) z -
          81 * meanEnergy A (Torus.haar g.G) (Torus.rung k) z ≤ C B * (k+1)) :
    Reached g A :=
  from_corridor g H (ρ := fun B k => C B * (k+1))
    (fun B k => mul_pos (hC B) (by positivity)) (fun B => not_summable_linear (hC B))
    fun B => corridor_of_energy A (fun k => mul_nonneg (hC B).le (by positivity)) (marginal B)

theorem from_guard (H : Torus.Sized A (Torus.haar g.G)) {r a : ℝ → ℝ} (hr : ∀ B, 0 < r B)
    (ha : ∀ B, 0 < a B)
    (h : ∀ B, Guarded A (Torus.haar g.G) B (fun k => r B/(k+1)) fun _ => a B) :
    Reached g A := by
  refine from_corridor g H (ρ := fun B k => a B/(r B/(k+1)))
    (fun B k => div_pos (ha B) (div_pos (hr B) (by positivity))) (fun B => ?_)
    fun B => (h B).corridor A (fun k => div_pos (hr B) (by positivity)) fun _ => (ha B).le
  have e : (fun k : ℕ => 1/(a B/(r B/((k:ℝ)+1)))) = fun k : ℕ => 1/(a B/r B*((k:ℝ)+1)) := by
    funext k
    have := (hr B).ne'
    field_simp
  rw [e]
  exact not_summable_linear (div_pos (ha B) (hr B))

theorem adjoint_corridor {ρ : ℝ → ℕ → ℝ} (pos : ∀ B k, 0 < ρ B k)
    (div : ∀ B, ¬ Summable fun k => 1/ρ B k)
    (resp : ∀ B, (ofAction (Torus.Lie.adjoint g) (Torus.haar g.G)).Corridor B (ρ B)) :
    Reached g (Torus.Lie.adjoint g) := by
  obtain ⟨H⟩ := Torus.Lie.adjoint_sized g
  exact from_corridor g H pos div resp

end YMMassGap.StripResponse
