module

public import MassGap.AxisContinuum.Invariant
public import MassGap.Axis.Periodic
public import MassGap.Axis.Mean
public import MassGap.Axis.Ultraviolet
public import MassGap.ContinuumTarget.Target

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open YMMassGap.ContinuumTarget

namespace YMMassGap.AxisContinuum

variable {g : Gauge} {R : Reference g} {Q : Theory R}

theorem massive_of_band {N : ℕ} {s B M : ℝ} {P : Profiles}
    {U : Descent.Channel (Q.H →L[ℝ] Q.H) N} (m : Match Q.stress P U s)
    (test : U.BandTest B M) (vol : Volume Q.stress P) :
    Q.sector.OpenGap (s/2) ∧ Q.sector.Decay (s/2) ∧ Q.Massive := by
  have h := gap_of_band m test vol
  exact ⟨Q.sector.gap_iff_open.mp h, Q.sector.gap_iff_decay.mp h, Q.massive_iff.mpr ⟨_,h⟩⟩

structure Family (Q : Theory R) where
  s₀ : ℝ
  U : ℕ → Descent.Channel (Q.H →L[ℝ] Q.H) 44
  K : ℕ → Q.H →L[ℝ] Q.H
  profile : ℕ → Profiles
  contact : ∀ j, Match Q.stress (profile j) (U j) (s₀ / 2^j)
  volume : ∀ j, Volume Q.stress (profile j)
  generate : ∀ j, (U j).Translation
  slabs : ∀ j, Axis.Slabs (U j) K j
  uv : Axis.Ultraviolet (fun j => (slabs j).tail)

namespace Family
variable (D : Family Q)

theorem of_mean (hm : Axis.SmallMean (fun j => ‖D.K j‖)) :
    ∃ᶠ j in atTop, Q.sector.OpenGap (D.s₀ / 2^j / 2) ∧
      Q.sector.Decay (D.s₀ / 2^j / 2) ∧ Q.Massive :=
  (Axis.select D.slabs D.generate D.uv.vanish hm).mono fun j h =>
    massive_of_band (D.contact j) h (D.volume j)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : ℕ → E →L[ℝ] E} {t : ℕ → ℕ × ℕ → ℝ}

theorem of_periodic (P : ∀ j, Axis.Periodic (V j) (t j))
    (dom : ∀ j, ‖D.K j‖ ≤ ‖V j‖) (hm : Axis.CutoffMean t) :
    ∃ j : ℕ, Q.sector.OpenGap (D.s₀ / 2^j / 2) ∧
      Q.sector.Decay (D.s₀ / 2^j / 2) ∧ Q.Massive :=
  (D.of_mean (Axis.cutoff_mean P dom hm)).exists

theorem obstruction (P : ∀ j, Axis.Periodic (V j) (t j))
    (dom : ∀ j, ‖D.K j‖ ≤ ‖V j‖) (hn : ¬ Q.Massive) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ r : ℕ in atTop, ∀ᶠ a : ℕ in atTop,
      (n:ℝ) / 10^25 < ∑ j ∈ Finset.range n, t j (r,a) := by
  have h : ¬ Axis.CutoffMean t := by
    intro hm
    obtain ⟨_,_,_,hc⟩ := D.of_periodic P dom hm
    exact hn hc
  simpa only [Axis.CutoffMean,Filter.Frequently,not_not,not_le] using h

end Family
end YMMassGap.AxisContinuum
