module

public import ym_mass_gap.holonomy.restriction
public import ym_mass_gap.holonomy.slow
public import ym_mass_gap.holonomy.seam

/-!
# Local curvature and memory in Wilson theory

* `coexistence` proves average flatness and many large rotations in one law.
* `restriction_cost` treats a modification of the entire vacuum law.
* `exclusion` bounds variance-normalized correlations with every other time.
* `slow_exclusion` bounds the part of a persistent signal on exceptional slices.
* `no_wilson_thermal` and `same_pass` describe a different, global obstruction
  produced by an independent discrete gauge factor.

No continuum construction or lower spectral edge is assumed or obtained.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real YMMassGap.SU2 Finset MeasureTheory Filter Topology
namespace YMMassGap.Holonomy

/-- An explicit instance with physical side one and no subleading running. -/
theorem example_run :
    Tendsto (fun n : ℕ => slope * log ((n+3:ℕ):ℝ) / log ((n+3:ℕ):ℝ)) atTop (𝓝 slope) := by
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  have p := log_pos (show (1:ℝ) < ((n+3:ℕ):ℝ) by exact_mod_cast (show 1 < n+3 by omega))
  exact (mul_div_cancel_right₀ _ p.ne').symm

/-- The order of quantifiers is uniform over the chosen time and both
observables. The second may use every other time at once. -/
theorem positive_only {D : ℕ → ℕ} (mono : StrictMono D) {b : ℕ → ℝ}
    (run : Tendsto (fun n => b n / log (D n:ℝ)) atTop (𝓝 (11/(3*π^2)))) :
    ∀ᶠ n in atTop, ∀ {L T : ℕ} [NeZero L] [NeZero T], D n ≤ L → 2 ≤ T →
      ∀ (t : Fin T) (F G : Config4 L T → ℝ), Observable F → Observable G →
      (∀ U, (∃ x ∈ slice L t, normTrace (plaquetteHol4 U x 0 1) < 0) → F U = 0) →
      OffTime t G →
      wilsonCov4 L T (b n) F G ^ 2 ≤ exp (-exp (1/50*log (D n:ℝ))) *
        wilsonCov4 L T (b n) F F * wilsonCov4 L T (b n) G G := by
  filter_upwards [exclusion mono run zero_lt_one concrete_exponent] with n hn
  intro L T _ _ hL hT t F G hf hg supp ext
  refine hn hL hT t (opp 1) F G hf hg ?_ ext
  intro U ht
  apply supp
  by_contra! h
  have none : hits (opp 1) 1 (slice L t) U = 0 := by
    refine sum_eq_zero fun x hx => ?_
    have a : 0 ≤ readFace U (center x) := h x hx
    have e : normTrace (opp 1) = -1 := rfl
    rw [e]
    split
    · rename_i hbad
      linarith [(abs_lt.mp hbad).2]
    · rfl
  rw [none] at ht
  exact (exp_pos _).not_gt ht

end YMMassGap.Holonomy
