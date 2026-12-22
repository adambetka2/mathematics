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

theorem length_bound_of_uniform_scaleHeatDefect (A : Action G) {B D₀ : ℝ}
    (hU : UniformScaleAnomalyShield A ν B D₀)
    {b : ℝ} (hb : b ∈ Icc 0 B) {m : ℕ}
    (hm : 1000 * b * Real.sqrt (3 * D₀ / 1000) < m) :
    reading A ν m b ≤ 3 / 2000 ∧ Test (table (A.at b) ν) (rung m) := by
  set C := Real.sqrt (3 * D₀ / 1000)
  have hD₀ : 0 < D₀ := hU.1
  have hC : 0 < C := Real.sqrt_pos.mpr (by positivity)
  have hmarginal : ∀ k : ℕ, ∀ z ∈ Icc 0 B, reading A ν k z ≤ 3 / 2000 →
      groupResponse A ν k z ≤ C := fun k z hz hlow =>
    corridor_slope_of_scaleHeatDefect (ν := ν) A k hD₀ hlow (hU.2 k z hz.1 hz.2 hlow)
  have hresp : Torus.Response A ν B (fun _ => C) := by
    intro k x y hx hxy hy low
    refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc x y)
      (fun z _ => (hasDerivAt_reading_general A ν k z).continuousAt.continuousWithinAt)
      (fun z _ => (hasDerivAt_reading_general A ν k z).differentiableAt.differentiableWithinAt)
      (fun z hz => ?_)
      x (left_mem_Icc.mpr hxy) y (right_mem_Icc.mpr hxy) hxy
    rw [interior_Icc] at hz
    rw [(hasDerivAt_reading_general A ν k z).deriv]
    exact hmarginal k z ⟨hx.trans hz.1.le, hz.2.le.trans hy⟩ (low z (Ioo_subset_Icc_self hz))
  have hread : reading A ν m b ≤ 3 / 2000 := by
    by_contra! hgt
    have s := Torus.ladder_cost A (fun _ => hC) hresp m b hb.1 hb.2 hgt.le
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div, div_le_iff₀ hC] at s
    linarith only [s, hm]
  exact ⟨hread, Torus.reading_test A hread⟩

end CorridorShield

section ClayEndpoints

open YMMassGap.ContinuumTarget

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group
  Final.borelGauge Final.borelSpace

theorem reached_of_log_sq_scaleHeatDefect (g : Gauge) {A : Torus.Action g.G}
    (H : Torus.Sized A (Torus.haar g.G))
    {C : ℝ → ℝ} (hC : ∀ B, 0 < C B)
    (hS : ∀ B, ScaleAnomalyShield A (Torus.haar g.G) B
      (fun k => C B * ((k : ℝ) + 1) ^ 2)) :
    StripResponse.Reached g A := by
  refine StripResponse.from_corridor g H
    (ρ := fun B k => Real.sqrt (3 * (C B * ((k : ℝ) + 1) ^ 2) / 1000))
    (fun B k => Real.sqrt_pos.mpr (by have := hC B; positivity))
    (fun B => ?_)
    (fun B => corridor_of_scale_anomaly_bound (ν := Torus.haar g.G) A (hS B))
  set c₀ := Real.sqrt (3 * C B / 1000)
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (by have := hC B; positivity)
  have hrew : (fun k : ℕ => 1 / Real.sqrt (3 * (C B * ((k : ℝ) + 1) ^ 2) / 1000)) =
      fun k : ℕ => 1 / (c₀ * ((k : ℝ) + 1)) := by
    funext k
    have hk_pos : 0 ≤ (k : ℝ) + 1 := by positivity
    have hsq : 3 * (C B * ((k : ℝ) + 1) ^ 2) / 1000 = (3 * C B / 1000) * ((k : ℝ) + 1) ^ 2 := by ring
    rw [hsq, Real.sqrt_mul (by have := hC B; positivity), Real.sqrt_sq hk_pos]
  rw [hrew]
  exact not_summable_linear hc₀

theorem clay_adjoint_reached_of_scale_anomaly (g : Gauge)
    {C : ℝ → ℝ} (hC : ∀ B, 0 < C B)
    (hS : ∀ B, ScaleAnomalyShield (Torus.Lie.adjoint g) (Torus.haar g.G) B
      (fun k => C B * ((k : ℝ) + 1) ^ 2)) :
    StripResponse.Reached g (Torus.Lie.adjoint g) := by
  obtain ⟨H⟩ := Torus.Lie.adjoint_sized g
  exact reached_of_log_sq_scaleHeatDefect g H hC hS

theorem su2Fund_reached_of_scale_anomaly
    {C : ℝ → ℝ} (hC : ∀ B, 0 < C B)
    (hS : ∀ B, ScaleAnomalyShield MasterAssembly.SU2Faithful.su2Fund
      (Torus.haar su2Gauge.G) B (fun k => C B * ((k : ℝ) + 1) ^ 2)) :
    StripResponse.Reached su2Gauge MasterAssembly.SU2Faithful.su2Fund := by
  obtain ⟨H⟩ := MasterAssembly.SU2Faithful.su2Fund_sized
  exact reached_of_log_sq_scaleHeatDefect su2Gauge H hC hS

inductive ScaleAnomalyGroupCompletion {g : Gauge} {R : Reference g} (Q : Theory R) : Prop
  | mk (D : Torus.Action g.G) (D₀ : ℝ)
      (b B a : ℕ → ℝ) (m n : ℕ → ℕ) (s τ : ℝ)
      (hb : ∀ k, b k ∈ Icc 0 (B k))
      (ha : ∀ k, 0 < a k)
      (hm : ∀ k, 1000 * b k * Real.sqrt (3 * D₀ / 1000) < m k)
      (hn : ∀ k, 3 * Torus.rung (m k) ≤ n k)
      (shield : ∀ k, UniformScaleAnomalyShield D (Torus.haar g.G) (B k) D₀)
      (matched : Nonempty (Torus.Match Q.sector (Final.tests Q)
        (fun k =>
          let hD₀ : 0 < D₀ := (shield k).1
          let hC : 0 < Real.sqrt (3 * D₀ / 1000) := Real.sqrt_pos.mpr (by positivity)
          clayCutoffOfLadder g D hC
            (fun j z hz hlow => corridor_slope_of_scaleHeatDefect (ν := Torus.haar g.G) D j hD₀ hlow
              ((shield k).2 j z hz.1 hz.2 hlow))
            (hb k) (ha k) (hm k) (hn k))
        s τ))

theorem clay_problem_of_scale_anomaly_bound
    (tables : (g : Gauge) → Reference g) (present : Nonempty Gauge)
    (build : ∀ g : Gauge, ∃ Q : Theory (tables g), ScaleAnomalyGroupCompletion Q) :
    Final.Problem tables := by
  refine clay_problem_three_tracks tables present fun g => ?_
  obtain ⟨Q, ⟨D, D₀, b, B, a, m, n, s, τ, hb, ha, hm, hn, shield, matched⟩⟩ := build g
  have hD₀ : 0 < D₀ := (shield 0).1
  have hC : 0 < Real.sqrt (3 * D₀ / 1000) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨Q, UniversalGroupCompletion.via_ladder D (Real.sqrt (3 * D₀ / 1000)) hC
    b B a m n hb ha hm hn
    (fun k j z hz hlow => corridor_slope_of_scaleHeatDefect (ν := Torus.haar g.G) D j hD₀ hlow
      ((shield k).2 j z hz.1 hz.2 hlow))
    s τ matched⟩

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

theorem shift_pass_of_rg_scale_anomaly (A : Action G) {L : ℕ} (hl : 0 < L)
    (D : ℕ → ℕ) (b : Shift.Run G) (β : ℕ → ℕ → ℝ) (D₀ : ℝ)
    (hrun : ∃ᶠ p in atTop, ∃ᶠ N in atTop,
      b.action p N = A.at (β p N) ∧
      0 ≤ β p N ∧
      UniformScaleAnomalyShield A ν (β p N) D₀ ∧
      ∃ m_af : ℕ,
        1000 * β p N * Real.sqrt (3 * D₀ / 1000) < m_af ∧
        rung (max 6 m_af) ≤ L * D N ∧
        3 * (L * D N) ≤ b.t p N ∧
        2 * (b.t p N : ℝ) = b.R p * D N) :
    Shift.Pass b.R (b.cost ν) (Real.log (1900 / 96) / (2 * L)) := by
  refine shift_pass_of_subscale_pressure (ν := ν) hl D b (hrun.mono fun p hp => hp.mono fun N hN => ?_)
  rcases hN with ⟨hact, hβ0, hU, m_af, hm_gt, hrung_le, hn_LD, he⟩
  let m_use := max 6 m_af
  have h2000 : 2000 ≤ rung m_use := two_thousand_le_rung_of_six_le (le_max_left 6 m_af)
  have hread_af : reading A ν m_af (β p N) ≤ 3 / 2000 :=
    (length_bound_of_uniform_scaleHeatDefect (ν := ν) A hU ⟨hβ0, le_rfl⟩ hm_gt).1
  have hread_use : reading A ν m_use (β p N) ≤ 3 / 2000 :=
    reading_le_of_le_rung (ν := ν) A hread_af (le_max_right 6 m_af)
  refine ⟨rung m_use, h2000, hrung_le, hn_LD, he, ?_⟩
  rw [hact]
  unfold Torus.reading at hread_use
  linarith

end SubscaleShiftBridge

end YMMassGap.ScaleAnomaly
