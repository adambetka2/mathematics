module

public import MassGap.ScaleAnomaly.LandauBound
public import MassGap.ScaleAnomaly.HaarZeroDefect
public import MassGap.ClayTrack.ClayRoutes
public import MassGap.StripResponse.Endpoint
public import MassGap.RouteAssembly.SU2FaithfulCalibration
public import MassGap.Shift.Calibration

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Real Topology Filter Metric
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep YMMassGap.Torus
open YMMassGap.ClayTrack YMMassGap.StripResponse

namespace YMMassGap.ScaleAnomaly

section CorridorShield

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν]

def ScaleAnomalyShield (A : Action G) (ν : Measure G) (B : ℝ) (D : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 < D k) ∧
  ∀ (k : ℕ) (b : ℝ), 0 ≤ b → b ≤ B →
    1 / 2000 < reading A ν k b → reading A ν k b ≤ 3 / 2000 →
    ∀ x ∈ Icc (b - Real.sqrt (2 * (3 / 2000) / D k)) b, scaleHeatDefect A ν k x ≤ D k

def UniformScaleAnomalyShield (A : Action G) (ν : Measure G) (B D₀ : ℝ) : Prop :=
  0 < D₀ ∧
  ∀ (k : ℕ) (b : ℝ), 0 ≤ b → b ≤ B → reading A ν k b ≤ 3 / 2000 →
    ∀ x ∈ Icc (b - Real.sqrt (2 * (3 / 2000) / D₀)) b, scaleHeatDefect A ν k x ≤ D₀

theorem scaleAnomalyShield_zero_coupling (A : Action G) {D : ℕ → ℝ} (hD : ∀ k, 0 < D k) :
    ScaleAnomalyShield A ν 0 D ∧ ∀ k : ℕ, scaleHeatDefect A ν k 0 = 0 := by
  refine ⟨⟨hD, fun k b hb0 hble hlo _ => ?_⟩, scaleHeatDefect_at_zero_eq_zero (ν := ν) A⟩
  have hb_eq : b = 0 := le_antisymm hble hb0
  rw [hb_eq, reading_zero] at hlo
  norm_num at hlo

variable [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

theorem corridor_of_scale_anomaly_bound (A : Action G) {B : ℝ} {D : ℕ → ℝ}
    (hS : ScaleAnomalyShield A ν B D) :
    (ofAction A ν).Corridor B (fun k => Real.sqrt (3 * D k / 1000)) := by
  refine corridor_of_slopes A (fun k => Real.sqrt_nonneg _)
    fun k z hz hB hlo hhi => ?_
  refine ⟨groupResponse A ν k z, hasDerivAt_reading_general A ν k z, ?_⟩
  exact corridor_slope_of_scaleHeatDefect (ν := ν) A k (hS.1 k) hhi (hS.2 k z hz hB hlo hhi)

theorem passes_of_scale_anomaly_bound (A : Action G) {B : ℝ} {D : ℕ → ℝ}
    (hdiv : ¬ Summable fun k => 1 / Real.sqrt (3 * D k / 1000))
    (hS : ScaleAnomalyShield A ν B D) {b : ℝ} (hb : b ∈ Icc 0 B) :
    b ∈ Torus.Passes A ν := by
  have hpos : ∀ k, 0 < Real.sqrt (3 * D k / 1000) := fun k =>
    Real.sqrt_pos.mpr (by have := hS.1 k; positivity)
  exact gauge_no_soft A hpos hdiv (corridor_of_scale_anomaly_bound (ν := ν) A hS) hb

theorem passes_of_log_sq_scaleHeatDefect (A : Action G) {B C : ℝ} (hC : 0 < C)
    (hS : ScaleAnomalyShield A ν B (fun k => C * ((k : ℝ) + 1) ^ 2))
    {b : ℝ} (hb : b ∈ Icc 0 B) :
    b ∈ Torus.Passes A ν := by
  refine passes_of_scale_anomaly_bound (ν := ν) A ?_ hS hb
  set c₀ := Real.sqrt (3 * C / 1000)
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (by positivity)
  have hrew : (fun k : ℕ => 1 / Real.sqrt (3 * (C * ((k : ℝ) + 1) ^ 2) / 1000)) =
      fun k : ℕ => 1 / (c₀ * ((k : ℝ) + 1)) := by
    funext k
    have hk_pos : 0 ≤ (k : ℝ) + 1 := by positivity
    have hsq : 3 * (C * ((k : ℝ) + 1) ^ 2) / 1000 = (3 * C / 1000) * ((k : ℝ) + 1) ^ 2 := by ring
    rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq hk_pos]
  rw [hrew]
  exact not_summable_linear hc₀

theorem soft_coupling_forces_scaleHeatDefect_blowup (A : Action G) {B b₀ : ℝ}
    (hb₀ : b₀ ∈ Icc 0 B) (hsoft : b₀ ∉ Torus.Passes A ν) (C : ℝ) (hC : 0 < C) :
    ∃ (k : ℕ) (b : ℝ), 0 ≤ b ∧ b ≤ B ∧
      1 / 2000 < reading A ν k b ∧ reading A ν k b ≤ 3 / 2000 ∧
      ∃ x ∈ Icc (b - Real.sqrt (2 * (3 / 2000) / (C * ((k : ℝ) + 1) ^ 2))) b,
        C * ((k : ℝ) + 1) ^ 2 < scaleHeatDefect A ν k x := by
  by_contra! hbound
  have hS : ScaleAnomalyShield A ν B (fun k => C * ((k : ℝ) + 1) ^ 2) :=
    ⟨fun k => by positivity, hbound⟩
  exact hsoft (passes_of_log_sq_scaleHeatDefect (ν := ν) A hC hS hb₀)

end CorridorShield

section ClayEndpoints

open YMMassGap.ContinuumTarget

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group
  Final.borelGauge Final.borelSpace

end ClayEndpoints

section SubscaleShiftBridge

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

private lemma reading_le_add (A : Action G) (m : ℕ) {b : ℝ}
    (h : reading A ν m b ≤ 3 / 2000) : ∀ d : ℕ, reading A ν (m + d) b ≤ 3 / 2000
  | 0 => by simpa using h
  | d + 1 => by
      have ih := reading_le_add A m h d
      have hnext : reading A ν ((m + d) + 1) b ≤ 1 / 2000 := reading_next A ih
      have heq : m + (d + 1) = (m + d) + 1 := by omega
      rw [heq]
      linarith

theorem reading_le_of_le_rung (A : Action G) {m m' : ℕ} {b : ℝ}
    (h : reading A ν m b ≤ 3 / 2000) (hle : m ≤ m') :
    reading A ν m' b ≤ 3 / 2000 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact reading_le_add (ν := ν) A m h d

theorem two_thousand_le_rung_of_six_le {m : ℕ} (hm : 6 ≤ m) : 2000 ≤ rung m := by
  have hpow : 3 ^ 6 ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  unfold rung
  omega

theorem shift_pass_of_subscale_pressure {L : ℕ} (hl : 0 < L) (D : ℕ → ℕ) (b : Shift.Run G)
    (test : ∃ᶠ p in atTop, ∃ᶠ N in atTop,
      ∃ t : ℕ, 2000 ≤ t ∧ t ≤ L * D N ∧
        3 * (L * D N) ≤ b.t p N ∧ 2 * (b.t p N : ℝ) = b.R p * D N ∧
        ThermalBridge.pressure (table (b.action p N) ν) t ≤ 151 / 100000) :
    Shift.Pass b.R (b.cost ν) (Real.log (1900 / 96) / (2 * L)) := by
  refine ⟨1 / 24, test.mono fun p hp => hp.mono fun N hN => ?_⟩
  rcases hN with ⟨t, ht2000, ht_le, hn_LD, he, hpress⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hLD_pos : (0 : ℝ) < ((L : ℝ) * (D N : ℝ)) := by
    have : 2000 ≤ L * D N := le_trans ht2000 ht_le
    have hd : 0 < L * D N := by omega
    exact_mod_cast hd
  have ht_le_real : (t : ℝ) ≤ (L : ℝ) * (D N : ℝ) := by exact_mod_cast ht_le
  have hn_t : 3 * t ≤ b.t p N := le_trans (Nat.mul_le_mul_left 3 ht_le) hn_LD
  have hh := Shift.pressure_defect (ν := ν) (A := b.action p N) ht2000 hn_t hpress (b.shift p N)

  have hlog_pos : 0 < Real.log (1900 / 96) := Real.log_pos (by norm_num)
  have hlog_inv : Real.log (96 / 1900) = -Real.log (1900 / 96) := by
    rw [show (96 / 1900 : ℝ) = (1900 / 96)⁻¹ by norm_num, Real.log_inv]
  have hrate_mono :
      (b.t p N : ℝ) * (Real.log (96 / 1900) / (t : ℝ)) ≤
        (b.t p N : ℝ) * (-Real.log (1900 / 96) / ((L : ℝ) * (D N : ℝ))) := by
    rw [hlog_inv]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hlog_pos.le ht_pos ht_le_real
  have hh' : Shift.defect (b.action p N) ν (b.t p N) (b.shift p N) ≤
      (1 / 24) * Real.exp ((b.t p N : ℝ) * (-Real.log (1900 / 96) / ((L : ℝ) * (D N : ℝ)))) :=
    hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate_mono) (by norm_num))
  apply (mul_le_mul_of_nonneg_left hh' (Real.exp_pos _).le).trans
  rw [mul_left_comm, ← Real.exp_add]
  have hD_ne : (D N : ℝ) ≠ 0 := by
    have : 2000 ≤ L * D N := le_trans ht2000 ht_le
    have hd : 0 < D N := Nat.pos_of_ne_zero (fun e => by rw [e, mul_zero] at this; omega)
    exact_mod_cast hd.ne'
  have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  have hcancel : Real.log (1900 / 96) / (2 * (L : ℝ)) * b.R p +
      (b.t p N : ℝ) * (-Real.log (1900 / 96) / ((L : ℝ) * (D N : ℝ))) = 0 := by
    field_simp [hL_ne, hD_ne]
    linarith only [congrArg (fun x => x * Real.log (1900 / 96)) he]
  rw [hcancel, Real.exp_zero, mul_one]

end SubscaleShiftBridge

end YMMassGap.ScaleAnomaly
