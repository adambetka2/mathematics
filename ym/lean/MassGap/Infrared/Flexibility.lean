module

public import MassGap.Final
public import MassGap.Infrared.HessianObstruction

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Real Filter Topology
open YMMassGap.ContinuumTarget YMMassGap.Vacuum YMMassGap.Final

namespace YMMassGap.Infrared

variable {g : Gauge} {R : Reference g} (Q : Theory R)

theorem from_infrared_decomposition (F : Vacuum.Family Q.sector) (p : F.Predictions)
    {s : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (clock : ∀ᶠ n in atTop, 0 < s n ∧ δ ≤ F.κ n / 2)
    (model rem floor : ∀ x, ∀ _ : x ∈ F.probes, ∀ _ : Q.sector.center x ≠ 0, ℕ → ℝ → ℝ)
    (decomp : ∀ x hx h n t, 0 < t →
      (F.read x hx h).split.vacuum n t = model x hx h n t + rem x hx h n t)
    (rem_bound : ∀ x hx h n t, 0 < t → floor x hx h n t ≤ rem x hx h n t)
    (signed_test : ∀ x hx h, ∃ᶠ t : ℝ in atTop, ∃ ht : 0 < t, ∃ᶠ n in atTop,
      0 ≤ (F.read x hx h).split.bend n t + model x hx h n t + floor x hx h n t +
        (F.κ n / 2 - δ) * (p x hx h n t ht).rate (s n)) :
    ∃ m : ℝ, AtMass Q m ∧ δ ≤ m := by
  refine Final.from_flexibility Q F p (spacing := s) hδ ⟨clock, fun x hx h => ?_⟩
  refine (signed_test x hx h).mono ?_
  rintro t ⟨ht, hn⟩
  refine ⟨ht, hn.mono fun n hle => ?_⟩
  have hdec := decomp x hx h n t ht
  have hrb := rem_bound x hx h n t ht
  linarith

theorem positive_model_forces_diverging_negative_remainder
    (F : Vacuum.Family Q.sector) (hk : Tendsto F.κ atTop atTop)
    {x : Q.H} (hx : x ∈ F.probes) (h : Q.sector.center x ≠ 0) {t : ℝ} (ht : 0 < t)
    {model rem : ℕ → ℝ}
    (hdecomp : ∀ n, (F.read x hx h).split.vacuum n t = model n + rem n)
    (hmodel : ∀ n, 0 ≤ model n) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, rem n / F.κ n < -(detector Q.sector h).M t / 2 + ε) ∧
    (∀ᶠ n in atTop, rem n < -(F.κ n * (detector Q.sector h).M t) / 4) := by
  have hcomp := F.compensation hk hx h ht
  have hMpos : 0 < (detector Q.sector h).M t := by
    have hlive := Vacuum.excited Q.sector h
    have hcut : (detector Q.sector h).cut < t := ht
    exact div_pos ((detector Q.sector h).moment_pos hlive hcut) ((detector Q.sector h).pos hcut)
  have hstep : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, rem n / F.κ n < -(detector Q.sector h).M t / 2 + ε := by
    intro ε hε
    have hlt := hcomp.eventually (gt_mem_nhds (show -(detector Q.sector h).M t / 2 <
        -(detector Q.sector h).M t / 2 + ε by linarith))
    filter_upwards [hlt, hk.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hκpos
    have hcut_n : ((F.read x hx h).cutoff n).cut < t :=
      ((F.read x hx h).refinement.cut n).trans_lt ht
    have hbend : 0 ≤ (F.read x hx h).split.bend n t :=
      (F.read x hx h).split.bend_nonneg n t hcut_n
    have hle : rem n ≤ (F.read x hx h).split.bend n t + (F.read x hx h).split.vacuum n t := by
      rw [hdecomp n]; linarith [hmodel n]
    have hdiv : rem n / F.κ n ≤
        ((F.read x hx h).split.bend n t + (F.read x hx h).split.vacuum n t) / F.κ n :=
      div_le_div_of_nonneg_right hle hκpos.le
    exact hdiv.trans_lt hn
  refine ⟨hstep, ?_⟩
  have hquarter := hstep ((detector Q.sector h).M t / 4) (by linarith)
  filter_upwards [hquarter, hk.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hκpos
  have hn' : rem n / F.κ n < -(detector Q.sector h).M t / 4 := by linarith
  rw [div_lt_iff₀ hκpos] at hn'
  linarith

end YMMassGap.Infrared
