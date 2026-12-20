import ym_mass_gap.quantum_rigidity.deformation_feedback

open YMMassGap.Bending YMMassGap.Vacuum
open YMMassGap.QuantumRigidity.ReciprocalRigidity
open YMMassGap.QuantumRigidity.DeformationFeedback
open YMMassGap.QuantumRigidity.MinimalBridge

variable {S : Spectrum} {T c : ℝ}

example (h : S.Excited) (ht : S.cut < T) (hv : 0 < spectralVar S T) :
    HasDerivAt S.M (-spectralVar S T) T ∧
    HasDerivAt (spectralVar S) (spectralVar S T * (S.M T - deformationEnergy S T)) T :=
  feedback h ht hv

example (h : S.Excited) (ht : S.cut < T) (hc : 0 < c)
    (det : ∀ t ≥ T, 0 < spectralVar S t →
      c * √(spectralVar S t) ≤ deformationEnergy S t - S.M t) :
    S.M T - 2 * √(spectralVar S T) / c ≤ S.edge ∧
    (1 < c * infAngularRigidity S T → 0 < S.edge) :=
  ⟨edge_bound h ht hc det, positive_edge h ht hc det⟩

example (ht : 0 < T) :
    gaplessPowerSpectrum.Excited ∧ gaplessPowerSpectrum.edge = 0 ∧
    Detects gaplessPowerSpectrum T 2 ∧ 2 * infAngularRigidity gaplessPowerSpectrum T = 1 :=
  gapless_saturation ht
