import ShiftStress
import DetectorCoupling

/-! In the ShiftStress workspace, compile quantum_rigidity/detector_coupling.lean
as DetectorCoupling first. The finite Wilson pin estimates remain hypotheses. -/
noncomputable section
open YangMills YangMills.Wilson YangMills.Reconstruction Filter
open scoped Topology
namespace YMMassGap.Shift.OpenAI.Ward
open TubeWave YMMassGap.DetectorCoupling
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

theorem stress_edge_of_weighted_pins {ι : Type*} {l : Filter ι} [l.NeBot]
    (r : T.Reconstructed) (tr : T.TraceTest) (ph : Phases T)
    {γ : ℝ} (hg : 0 < γ) {p : ℕ → ℝ} (many : Abundant p)
    (B X : ℕ → ι → ℝ)
    (diag : ∀ n, Tendsto (B n) l (𝓝 (measured (label T) r n)))
    (cross : ∀ n, Tendsto (X n) l (𝓝 (measured (label T) r (n+1))))
    (square : ∀ n, ∀ᶠ i in l, ∀ t : ℝ,
      0 ≤ B (n+2) i - 2*t*X n i + t^2*B n i)
    (pins : ∀ n, ∃ᶠ i in l, ∃ A L V : ℝ, p n * B n i ≤ A ∧ L ≤ Real.exp (-γ)*A ∧
      ∀ t : ℝ, 0 ≤ V-2*t*L+t^2*A ∧ V-2*t*L+t^2*A ≤ B (n+2) i-2*t*X n i+t^2*B n i) :
    Edge T (γ/2) := by
  apply stress_edge r tr ph hg
  exact weighted_drops (stress_pos r tr ph) (measured_order r ph).2 B X diag cross
    (fun n => (square n).mono fun _ h => h _) pins many

end YMMassGap.Shift.OpenAI.Ward

#print axioms YMMassGap.Shift.OpenAI.Ward.stress_edge_of_weighted_pins
