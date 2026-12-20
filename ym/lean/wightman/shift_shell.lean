import ShiftStress
import ym_mass_gap.quantum_rigidity.stress_dilation_shell

/-! Interface in stress-dilation.md. The positive measure absorbs the
spatial difference. Its identification with the measured pair and a
positive lower endpoint of the mass distribution are hypotheses. -/
noncomputable section
set_option autoImplicit false
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Real
namespace YMMassGap.Shift.OpenAI.Ward
open TubeWave

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

theorem shell_edge (r : T.Reconstructed) (tr : T.TraceTest) (ph : Phases T)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (E m : X → ℝ)
    {γ : ℝ} (hg : 0 < γ) (floor : ∀ᵐ q ∂μ, γ ≤ m q) (cone : ∀ᵐ q ∂μ, m q ≤ E q)
    (finite : ∀ n : ℕ, Integrable (fun q => exp (-((n:ℝ)+2)*E q)) μ)
    (reads : ∀ n : ℕ, measured (label T) r n = ∫ q, exp (-((n:ℝ)+2)*E q) ∂μ) :
    Edge T (γ/2) :=
  stress_edge r tr ph hg (DilationShell.drops μ E m floor cone _ finite reads)

end YMMassGap.Shift.OpenAI.Ward

#print axioms YMMassGap.Shift.OpenAI.Ward.shell_edge
