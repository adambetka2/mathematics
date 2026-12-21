module

public import ym_mass_gap.scale_anomaly.post_squaring_torus_bridge
public import ym_mass_gap.scale_anomaly.corridor_endpoints
public import ym_mass_gap.final.boxes

/-!
# Zero-Axiom `100×–693×` `log 2` & 4-Corner Torus Continuum Wiring (`continuum_log2_wiring.lean`)

Wires our exact sharp `Ψ < log 2` ceiling (`post_squaring_torus_bridge.lean`) and `100×`
fixed-box `(4t)³ × t` 4-Corner Cross-Axis upgrade (`Ψ ≤ 1 / 10`) — using **ZERO new axioms**
beyond `Gromov.Quantum.Thermal.Tori` — directly into EVERY continuum mass-gap endpoint in the
repository:

1. **Sharp `log 2` Threshold → `RigidityStep.Test` & `ThermalBridge.pressure ≤ 1/2000`
   (`tori_log2_defect_decay`, `defect_and_pressure_of_log2_threshold`,
    `defect_and_pressure_of_log2_threshold_explicit`, `defect_and_pressure_of_any_lt_log2`)**:
   From ANY `x_max < log 2` and `s ≥ 2` satisfying `(2s - 1)³ (exp x_max - 1)^s ≤ (1/2) x_max`
   with `2 Z((2st)³, t) - Z((2st)³, 2t) ≤ x_max`:
   - Proves the sharp all-`K ≥ s` defect bound `defect Z (K * t) ≤ 16 * x_max * exp (-(log 2) * K / s²)`
     (via `tori_post_power_window` + `H.convexBox.grow`),
   - Deduces BOTH `RigidityStep.Test Z (K * t)` (`defect Z (K * t) ≤ 1 / 1000`) AND
     `ThermalBridge.pressure Z (3 * K * t) ≤ 1 / 2000` (with explicit parameter-free witness
     `K = 14 * s²`, and also from the looser `2 * (729 / 8) * exp (-(log 2) * K / (2 s²)) ≤ 1/1000`!).
2. **Direct `100×` Fixed-Box `(4t)³ × t` 4-Corner Upgrade (`Ψ ≤ 1 / 10`)
   (`tori_4corner_window_42`, `defect_and_pressure_of_4corner_tenth`)**:
   Self-contained zero-extra-assumption 4-Corner Cross-Axis Master Inequality on `Gromov.Quantum.Thermal.Tori`:
   `2 Z((4t)³, t) - Z((4t)³, 2t) ≤ 1 / 10` directly implies `RigidityStep.Test Z (64 * t)` AND
   `ThermalBridge.pressure Z (192 * t) ≤ 1 / 2000`!
3. **End-to-End Continuum Wiring (`Torus.Rigid`, `Torus.Passes`, `Final.from_boxes`, `Shift.Pass`)**:
   - `rigid_of_log2_threshold`, `passes_of_log2_threshold`, `rigid_of_4corner_tenth`,
     `passes_of_4corner_tenth` (via `Torus.exists_tori`),
   - `cutoff_of_log2_threshold`, `final_from_log2_boxes`, `cutoff_of_4corner_tenth`,
     `final_from_4corner_boxes` (wiring directly into `Final.from_boxes` → `∃ m, AtMass Q m ∧ log(125/98)/τ ≤ m`),
   - `shift_pass_of_log2_threshold` and `shift_pass_of_4corner_tenth` (wiring directly into
     `Shift.Pass b.R (b.cost ν) (log (1900 / 96) / (2 * L))` via `shift_pass_of_subscale_pressure`,
     since `1 / 2000 ≤ 151 / 100000` — the exact pressure seam input of `OpenAI-YM-20261104`'s
     `pressure_test → seam_edge → Closure.Gapped`!).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Filter Topology Real Set MeasureTheory
open Gromov.Quantum.Thermal
open YMMassGap YMMassGap.ScaleAnomaly.PostSquaringTorus

namespace YMMassGap.ScaleAnomaly.ContinuumLog2Wiring

/-! ## 1. Sharp `log 2` Threshold → `RigidityStep.Test` & `ThermalBridge.pressure ≤ 1/2000` -/

section Log2ToDefectAndPressure

/-- Exact `s`-adic defect bound from ANY `x_max < log 2` on `(2 * s * t)³ × t`:
for EVERY `K ≥ s`, `ThermalBridge.defect Z (K * t) ≤ 16 * x_max * exp (-(log 2) * K / s²)`! -/
theorem tori_log2_defect_decay {Z : ThermalBridge.Table} (H : Tori Z)
    {s t K : ℕ} {x_max : ℝ}
    (hs : 2 ≤ s) (ht : 3 ≤ t) (hK : s ≤ K)
    (hx_pos : 0 < x_max) (_hx_lt : x_max < log 2)
    (hcontract : (2 * (s : ℝ) - 1) ^ 3 * (exp x_max - 1) ^ s ≤ (1 / 2 : ℝ) * x_max)
    (hPsi : 2 * Z (2 * s * t) (2 * s * t) (2 * s * t) t -
        Z (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) ≤ x_max) :
    ThermalBridge.defect Z (K * t) ≤
      16 * x_max * exp (-(log 2) * (K : ℝ) / (s : ℝ) ^ 2) := by
  have hbox := H.box
  have hcb := H.convexBox
  have h2st : 3 ≤ 2 * s * t := by nlinarith
  have hKt : 3 ≤ K * t := ht.trans (Nat.le_mul_of_pos_left t (by omega))
  -- Step 1: Extract `H.thermal (2*s*t)^3 t ≤ x_max` from `hPsi`
  have hPsi_eq : 2 * Z (2 * s * t) (2 * s * t) (2 * s * t) t -
      Z (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) =
      2 * H.thermal (2 * s * t) (2 * s * t) (2 * s * t) t -
        H.thermal (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) := by
    unfold Tori.thermal; push_cast; ring
  have hanti0 := (hbox.first (2 * s * t) (2 * s * t) h2st h2st).anti
    (2 * s * t) t (2 * t) h2st ht (by omega)
  have hx0_le : H.thermal (2 * s * t) (2 * s * t) (2 * s * t) t ≤ x_max := by linarith
  -- Step 2: Convexity secant bound `exp x - 1 ≤ ((exp x_max - 1) / x_max) * x` on `[0, x_max]`
  have hexp_secant : ∀ x : ℝ, 0 ≤ x → x ≤ x_max →
      exp x - 1 ≤ ((exp x_max - 1) / x_max) * x := by
    intro x hx0 hxm
    have hw1 : 0 ≤ 1 - x / x_max := sub_nonneg.mpr ((div_le_one hx_pos).mpr hxm)
    have hw2 : 0 ≤ x / x_max := div_nonneg hx0 hx_pos.le
    have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ x_max) hw1 hw2 (by ring)
    have harg : (1 - x / x_max) • (0 : ℝ) + (x / x_max) • x_max = x := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      exact div_mul_cancel₀ x hx_pos.ne'
    rw [harg, smul_eq_mul, smul_eq_mul, exp_zero, mul_one] at hconv
    have heq : 1 - x / x_max + x / x_max * exp x_max - 1 = ((exp x_max - 1) / x_max) * x := by
      field_simp [hx_pos.ne']; ring
    linarith
  have hu_nn : 0 ≤ exp x_max - 1 := sub_nonneg.mpr (one_le_exp hx_pos.le)
  have hc_nn : 0 ≤ 2 * (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hstep : ∀ x u : ℝ, 0 ≤ x → x ≤ x_max → x ≤ x_max * u →
      (2 * (s : ℝ) - 1) ^ 3 * (exp x - 1) ^ s ≤ (1 / 2 : ℝ) * x_max * u ^ s := by
    intro x u hx0 hxm hxu
    have h1 : exp x - 1 ≤ (exp x_max - 1) * u := by
      have hsec := hexp_secant x hx0 hxm
      have hmul : ((exp x_max - 1) / x_max) * x ≤ ((exp x_max - 1) / x_max) * (x_max * u) :=
        mul_le_mul_of_nonneg_left hxu (div_nonneg hu_nn hx_pos.le)
      have heq : ((exp x_max - 1) / x_max) * (x_max * u) = (exp x_max - 1) * u := by
        field_simp [hx_pos.ne']
      linarith
    have hpow : (exp x - 1) ^ s ≤ (exp x_max - 1) ^ s * u ^ s := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (one_le_exp hx0)) h1 s
    have hu_nn' : 0 ≤ u := by nlinarith
    have hmul1 := mul_le_mul_of_nonneg_left hpow (pow_nonneg hc_nn 3)
    have hmul2 := mul_le_mul_of_nonneg_right hcontract (pow_nonneg hu_nn' s)
    linarith
  -- Step 3: `s`-adic induction on `seed_s(j) = H.thermal (2 * s * s^j * t)^3 (s^j * t)`
  let u_seq : ℕ → ℝ := fun j => if j = 0 then 1 else (1 / 2 : ℝ) ^ (s ^ (j - 1))
  have hu_le1 : ∀ j, u_seq j ≤ 1 := by
    intro j; dsimp only [u_seq]; split_ifs
    · exact le_rfl
    · exact pow_le_one₀ (by norm_num) (by norm_num)
  have hu_step : ∀ j, (1 / 2 : ℝ) * (u_seq j) ^ s ≤ (1 / 2 : ℝ) ^ (s ^ j) := by
    intro j
    cases j with
    | zero => simp [u_seq]
    | succ k =>
      simp only [u_seq, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [← pow_mul, ← pow_succ, ← pow_succ']
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
  have hind : ∀ j : ℕ,
      H.thermal (2 * s * (s ^ j * t)) (2 * s * (s ^ j * t)) (2 * s * (s ^ j * t)) (s ^ j * t) ≤
        x_max * u_seq j := by
    intro j
    induction j with
    | zero => simpa [u_seq] using hx0_le
    | succ j ih =>
      set tj := s ^ j * t
      have htj : 3 ≤ tj := ht.trans (Nat.le_mul_of_pos_left t (by positivity))
      have h2stj : 3 ≤ 2 * s * tj := by nlinarith
      have hnn := (hbox.first (2 * s * tj) (2 * s * tj) h2stj h2stj).pos (2 * s * tj) tj h2stj htj
      have hle_xm : H.thermal (2 * s * tj) (2 * s * tj) (2 * s * tj) tj ≤ x_max :=
        ih.trans (by nlinarith [hu_le1 j])
      have hnext : s ^ (j + 1) * t = s * tj := by dsimp only [tj]; rw [pow_succ']; ring
      rw [hnext]
      have hw := tori_post_power_window H hs htj (n := 2 * s * (s * tj))
        (Nat.mul_le_mul_left (2 * s) (Nat.le_mul_of_pos_left tj (by omega))) le_rfl
      have hst1 := hstep _ (u_seq j) hnn hle_xm ih
      have hst2 := hu_step j
      have huseq : u_seq (j + 1) = (1 / 2 : ℝ) ^ (s ^ j) := by simp [u_seq]
      rw [huseq]
      nlinarith
  -- Step 4: Choose `j` such that `s^(j+1) ≤ K < s^(j+2)`!
  have hs_pos : 0 < s := by omega
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := K / s) (y := s)
    ((Nat.le_div_iff_mul_le hs_pos).mpr (by simpa using hK)) (by omega)
  set tj := s ^ j * t
  have htj : 3 ≤ tj := ht.trans (Nat.le_mul_of_pos_left t (by positivity))
  have hstj : 3 ≤ s * tj := htj.trans (Nat.le_mul_of_pos_left tj (by omega))
  have h2stj : 3 ≤ 2 * s * tj := by nlinarith
  have hK_lo : s ^ (j + 1) ≤ K := by
    have := (Nat.le_div_iff_mul_le hs_pos).mp hj1
    rw [pow_succ']; nlinarith
  have hK_hi : K < s ^ (j + 2) := by
    have := (Nat.div_lt_iff_lt_mul hs_pos).mp hj2
    rw [pow_succ]; exact this
  have hstj_le_Kt : s * tj ≤ K * t := by
    have : s * s ^ j = s ^ (j + 1) := (pow_succ' s j).symm
    dsimp only [tj]; nlinarith
  -- Base bound on `H.thermal p p p (s * tj)` for `p = 2 * s * (s * tj)` (and any `n ∈ [2*s*tj, p]`)
  have hnn_j := (hbox.first (2 * s * tj) (2 * s * tj) h2stj h2stj).pos (2 * s * tj) tj h2stj htj
  have hle_xm_j : H.thermal (2 * s * tj) (2 * s * tj) (2 * s * tj) tj ≤ x_max :=
    (hind j).trans (by nlinarith [hu_le1 j])
  have hwin_at : ∀ n : ℕ, 2 * s * tj ≤ n → n ≤ 2 * s * (s * tj) →
      H.thermal n n n (s * tj) ≤ x_max * (1 / 2 : ℝ) ^ (s ^ j) := fun n hn1 hn2 => by
    have h1 := (tori_post_power_window H hs htj hn1 hn2).trans
      (hstep _ (u_seq j) hnn_j hle_xm_j (hind j))
    have h2 := hu_step j
    nlinarith
  -- Step 5: Bound `seed H.thermal (K * t) = H.thermal (3*K*t)^3 (K*t) ≤ 8 * x_max * (1/2)^(s^j)`!
  have h3Kt3 : 3 ≤ 3 * (K * t) := by omega
  have hanti_time : H.thermal (3 * (K * t)) (3 * (K * t)) (3 * (K * t)) (K * t) ≤
      H.thermal (3 * (K * t)) (3 * (K * t)) (3 * (K * t)) (s * tj) :=
    (hbox.first (3 * (K * t)) (3 * (K * t)) h3Kt3 h3Kt3).anti (3 * (K * t)) (s * tj) (K * t)
      h3Kt3 hstj hstj_le_Kt
  have hseed_le : Gromov.Quantum.Thermal.seed H.thermal (K * t) ≤
      8 * x_max * (1 / 2 : ℝ) ^ (s ^ j) := by
    unfold Gromov.Quantum.Thermal.seed
    set p : ℕ := 2 * s * (s * tj)
    have hp3 : 3 ≤ p := by dsimp only [p]; nlinarith
    have hlo_3Kt : 2 * s * tj ≤ 3 * (K * t) := by nlinarith
    have hpow_nn : 0 ≤ x_max * (1 / 2 : ℝ) ^ (s ^ j) := by positivity
    by_cases hcase : 3 * (K * t) ≤ p
    · have hw := hwin_at (3 * (K * t)) hlo_3Kt hcase
      linarith
    · push Not at hcase
      -- Grow each spatial axis from `p = 2*s*(s*tj)` to `3*K*t ≤ 3*s*(s*tj)` at time `s*tj`, factor ≤ 2 per axis!
      have hupper_3Kt : 3 * (K * t) ≤ 3 * s * (s * tj) := by
        have hpow_eq : s ^ (j + 2) = s * (s * s ^ j) := by rw [pow_succ', pow_succ']
        have hK_le' : K ≤ s * (s * s ^ j) := by omega
        dsimp only [tj]
        have := Nat.mul_le_mul_right t hK_le'
        nlinarith
      have hstj_lt_p : s * tj < p := by dsimp only [p]; nlinarith
      have hstj_pos : (0 : ℝ) < ((s * tj : ℕ) : ℝ) := by
        have : 0 < s * tj := by positivity
        exact_mod_cast this
      have hgrow_2 : ∀ {u v : ℝ}, 0 ≤ v →
          ((p : ℝ) - ((s * tj : ℕ) : ℝ)) * u ≤ ((3 * (K * t) : ℕ) - ((s * tj : ℕ) : ℝ)) * v →
          u ≤ 2 * v := by
        intro u v hv hle
        have hden : (p : ℝ) - ((s * tj : ℕ) : ℝ) = (2 * (s : ℝ) - 1) * ((s * tj : ℕ) : ℝ) := by
          dsimp only [p]; push_cast; ring
        have hnum : ((3 * (K * t) : ℕ) : ℝ) - ((s * tj : ℕ) : ℝ) ≤
            (3 * (s : ℝ) - 1) * ((s * tj : ℕ) : ℝ) := by
          have hc : ((3 * (K * t) : ℕ) : ℝ) ≤ ((3 * s * (s * tj) : ℕ) : ℝ) := by
            exact_mod_cast hupper_3Kt
          push_cast at hc ⊢; linarith
        have h21 : 3 * (s : ℝ) - 1 ≤ 2 * (2 * (s : ℝ) - 1) := by
          have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
          linarith
        have h2s_pos : 0 < (2 * (s : ℝ) - 1) * ((s * tj : ℕ) : ℝ) := by
          have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
          exact mul_pos (by linarith) hstj_pos
        rw [hden] at hle
        have hnum2 : ((3 * (K * t) : ℕ) : ℝ) - ((s * tj : ℕ) : ℝ) ≤
            2 * ((2 * (s : ℝ) - 1) * ((s * tj : ℕ) : ℝ)) := by
          nlinarith
        have hmul := hle.trans (mul_le_mul_of_nonneg_right hnum2 hv)
        have hrhs : 2 * ((2 * (s : ℝ) - 1) * ((s * tj : ℕ) : ℝ)) * v =
            ((2 * (s : ℝ) - 1) * ((s * tj : ℕ) : ℝ)) * (2 * v) := by ring
        rw [hrhs] at hmul
        exact le_of_mul_le_mul_left hmul h2s_pos
      have hg1 := hgrow_2 ((hcb.first p p hp3 hp3).pos p (s * tj) hp3 hstj)
        ((hcb.first p p hp3 hp3).grow hstj hstj_lt_p hcase.le)
      have hg2 := hgrow_2 ((hcb.second (3 * (K * t)) p h3Kt3 hp3).pos p (s * tj) hp3 hstj)
        ((hcb.second (3 * (K * t)) p h3Kt3 hp3).grow hstj hstj_lt_p hcase.le)
      have hg3 := hgrow_2 ((hcb.third (3 * (K * t)) (3 * (K * t)) h3Kt3 h3Kt3).pos p (s * tj) hp3 hstj)
        ((hcb.third (3 * (K * t)) (3 * (K * t)) h3Kt3 h3Kt3).grow hstj hstj_lt_p hcase.le)
      have hwp := hwin_at p (by dsimp only [p]; nlinarith) le_rfl
      linarith
  -- Step 6: Convert `(1/2)^(s^j) ≤ exp(-(log 2) * K / s²)` and apply `ThermalBridge.partition`!
  have hpart := (ThermalBridge.partition H hKt).2
  have hhalf : (1 / 2 : ℝ) ^ (s ^ j) ≤ exp (-(log 2) * (K : ℝ) / (s : ℝ) ^ 2) := by
    have h12 : (1 / 2 : ℝ) = exp (-log 2) := by
      rw [exp_neg, exp_log (by norm_num)]; norm_num
    rw [h12, ← exp_natCast_mul, exp_le_exp]
    have hs2_pos : (0 : ℝ) < (s : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ hs2_pos]
    have hK_cast : (K : ℝ) ≤ (s : ℝ) ^ 2 * ((s ^ j : ℕ) : ℝ) := by
      have hnat : K ≤ s * s * s ^ j := by
        have : s ^ (j + 2) = s * s * s ^ j := by rw [pow_succ', pow_succ']; ring
        omega
      have hc : (K : ℝ) ≤ ((s * s * s ^ j : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hc ⊢; linarith
    have hlog2_nn : 0 ≤ log 2 := log_nonneg (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hK_cast hlog2_nn]
  have hmul16 := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 16 * x_max by positivity)
  linarith

/-- **Zero-Axiom `log 2` Threshold → `RigidityStep.Test` & `ThermalBridge.pressure ≤ 1/2000`
(`defect_and_pressure_of_log2_threshold`)**:
Given `H : Tori Z` and ANY `x_max < log 2`, `s ≥ 2` satisfying the contraction condition of
`tori_universal_log2_threshold` on `(2 * s * t)³ × t`, and ANY `K ≥ 2 * s` with
`2 * (729 / 8) * exp (-(log 2) * K / (2 * s²)) ≤ 1 / 1000` (or the tighter
`16 * x_max * exp (-(log 2) * K / s²) ≤ 1 / 1000`):
1. `RigidityStep.Test Z (K * t)` (`ThermalBridge.defect Z (K * t) ≤ 1 / 1000`), AND
2. `ThermalBridge.pressure Z (3 * K * t) ≤ 1 / 2000`! -/
theorem defect_and_pressure_of_log2_threshold {Z : ThermalBridge.Table} (H : Tori Z)
    {s t K : ℕ} {x_max : ℝ}
    (hs : 2 ≤ s) (ht : 3 ≤ t) (hK : 2 * s ≤ K)
    (hx_pos : 0 < x_max) (hx_lt : x_max < log 2)
    (hcontract : (2 * (s : ℝ) - 1) ^ 3 * (exp x_max - 1) ^ s ≤ (1 / 2 : ℝ) * x_max)
    (hPsi : 2 * Z (2 * s * t) (2 * s * t) (2 * s * t) t -
        Z (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) ≤ x_max)
    (hK_large : 2 * (729 / 8 : ℝ) * exp (-(log 2) * (K : ℝ) / (2 * (s : ℝ) ^ 2)) ≤ 1 / 1000) :
    RigidityStep.Test Z (K * t) ∧ ThermalBridge.pressure Z (3 * (K * t)) ≤ 1 / 2000 := by
  have hKt : 3 ≤ K * t := ht.trans (Nat.le_mul_of_pos_left t (by omega))
  have hdec := tori_log2_defect_decay H hs ht (K := K) (by omega) hx_pos hx_lt hcontract hPsi
  have hlog2_lt1 : log 2 < 1 := by
    have h2e : (2 : ℝ) < exp 1 := by linarith [add_one_le_exp (1 : ℝ), exp_one_gt_d9]
    calc log 2 < log (exp 1) := log_lt_log (by norm_num) h2e
      _ = 1 := log_exp 1
  have hlog2_pos : 0 < log 2 := log_pos (by norm_num)
  have hexp_le : exp (-(log 2) * (K : ℝ) / (s : ℝ) ^ 2) ≤
      exp (-(log 2) * (K : ℝ) / (2 * (s : ℝ) ^ 2)) := by
    apply exp_le_exp.mpr
    have hs2_pos : (0 : ℝ) < (s : ℝ) ^ 2 := by positivity
    rw [div_le_div_iff₀ hs2_pos (by positivity)]
    have hnn : 0 ≤ log 2 * (K : ℝ) * (s : ℝ) ^ 2 := by positivity
    nlinarith
  have hdef : ThermalBridge.defect Z (K * t) ≤ 1 / 1000 := by
    have h16 : 16 * x_max ≤ 2 * (729 / 8 : ℝ) := by linarith
    have hmul : 16 * x_max * exp (-(log 2) * (K : ℝ) / (s : ℝ) ^ 2) ≤
        2 * (729 / 8 : ℝ) * exp (-(log 2) * (K : ℝ) / (2 * (s : ℝ) ^ 2)) :=
      mul_le_mul h16 hexp_le (exp_pos _).le (by norm_num)
    linarith
  exact ⟨hdef, ThermalBridge.symmetric_of_standard H hKt hdef⟩

/-- **Explicit Parameter-Free Choice `K = 14 * s²`** (`defect_and_pressure_of_log2_threshold_explicit`):
No transcendental estimate required by callers: `K = 14 * s²` satisfies
`16 * x_max * exp (-14 * log 2) < 16 / 16384 = 1 / 1024 < 1 / 1000` identically! -/
theorem defect_and_pressure_of_log2_threshold_explicit {Z : ThermalBridge.Table} (H : Tori Z)
    {s t : ℕ} {x_max : ℝ}
    (hs : 2 ≤ s) (ht : 3 ≤ t)
    (hx_pos : 0 < x_max) (hx_lt : x_max < log 2)
    (hcontract : (2 * (s : ℝ) - 1) ^ 3 * (exp x_max - 1) ^ s ≤ (1 / 2 : ℝ) * x_max)
    (hPsi : 2 * Z (2 * s * t) (2 * s * t) (2 * s * t) t -
        Z (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) ≤ x_max) :
    RigidityStep.Test Z (14 * s ^ 2 * t) ∧
    ThermalBridge.pressure Z (3 * (14 * s ^ 2 * t)) ≤ 1 / 2000 := by
  have hKs : s ≤ 14 * s ^ 2 := by nlinarith
  have hKt : 3 ≤ 14 * s ^ 2 * t := ht.trans (Nat.le_mul_of_pos_left t (by nlinarith))
  have hdec := tori_log2_defect_decay H hs ht hKs hx_pos hx_lt hcontract hPsi
  have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have harg : -(log 2) * ((14 * s ^ 2 : ℕ) : ℝ) / (s : ℝ) ^ 2 = -((14 : ℕ) * log 2) := by
    push_cast
    field_simp [hs_ne]
  have hexp14 : exp (-(log 2) * ((14 * s ^ 2 : ℕ) : ℝ) / (s : ℝ) ^ 2) = 1 / 16384 := by
    rw [harg, exp_neg, exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hlog2_lt1 : log 2 < 1 := by
    have h2e : (2 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]
    calc log 2 < log (exp 1) := log_lt_log (by norm_num) h2e
      _ = 1 := log_exp 1
  have hdef : ThermalBridge.defect Z (14 * s ^ 2 * t) ≤ 1 / 1000 := by
    rw [hexp14] at hdec
    linarith
  exact ⟨hdef, ThermalBridge.symmetric_of_standard H hKt hdef⟩

/-- **Universal Any-`Ψ < log 2` Corollary (`defect_and_pressure_of_any_lt_log2`)**:
For EVERY `Ψ_target < log 2`, there exists `s ≥ 2` such that ANY 4D `Tori Z` with
`2 * Z((2st)³, t) - Z((2st)³, 2t) ≤ Ψ_target` immediately certifies BOTH
`RigidityStep.Test Z (14 * s² * t)` AND `ThermalBridge.pressure Z (3 * (14 * s² * t)) ≤ 1 / 2000`! -/
theorem defect_and_pressure_of_any_lt_log2 {Ψ_target : ℝ} (hΨ : Ψ_target < log 2) :
    ∃ s : ℕ, 2 ≤ s ∧ ∀ {Z : ThermalBridge.Table}, Tori Z → ∀ {t : ℕ}, 3 ≤ t →
      2 * Z (2 * s * t) (2 * s * t) (2 * s * t) t -
        Z (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) ≤ Ψ_target →
      RigidityStep.Test Z (14 * s ^ 2 * t) ∧
      ThermalBridge.pressure Z (3 * (14 * s ^ 2 * t)) ≤ 1 / 2000 := by
  let x_max : ℝ := max (log 2 / 2) Ψ_target
  have hlog2_pos : 0 < log 2 := log_pos (by norm_num)
  have hx_pos : 0 < x_max := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hx_lt : x_max < log 2 := max_lt (by linarith) hΨ
  have hΨ_le : Ψ_target ≤ x_max := le_max_right _ _
  let u : ℝ := exp x_max - 1
  have hu_nn : 0 ≤ u := sub_nonneg.mpr (one_le_exp hx_pos.le)
  have hu_lt : u < 1 := by
    have : exp x_max < exp (log 2) := exp_lt_exp.mpr hx_lt
    rw [exp_log (by norm_num)] at this
    dsimp only [u]; linarith
  have htend : Tendsto (fun s : ℕ => 8 * ((s : ℝ) ^ 3 * u ^ s)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one 3 hu_nn hu_lt).const_mul (8 : ℝ)
  have hev : ∀ᶠ s : ℕ in atTop, 8 * ((s : ℝ) ^ 3 * u ^ s) < (1 / 2 : ℝ) * x_max :=
    htend.eventually (gt_mem_nhds (by positivity))
  obtain ⟨s, hs_bound, hs2⟩ := (hev.and (eventually_ge_atTop 2)).exists
  refine ⟨s, hs2, fun H t ht hdef => ?_⟩
  have hpoly : (2 * (s : ℝ) - 1) ^ 3 ≤ 8 * (s : ℝ) ^ 3 := by
    have h0 : 0 ≤ 2 * (s : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
      linarith
    have hle : 2 * (s : ℝ) - 1 ≤ 2 * (s : ℝ) := by linarith
    have hp := pow_le_pow_left₀ h0 hle 3
    linarith
  have hcontract : (2 * (s : ℝ) - 1) ^ 3 * u ^ s ≤ (1 / 2 : ℝ) * x_max := by
    have h1 := mul_le_mul_of_nonneg_right hpoly (pow_nonneg hu_nn s)
    linarith
  exact defect_and_pressure_of_log2_threshold_explicit H hs2 ht hx_pos hx_lt hcontract
    (hdef.trans hΨ_le)

end Log2ToDefectAndPressure

/-! ## 2. Direct `100×` Fixed-Box `(4t)³ × t` 4-Corner Upgrade (`Ψ ≤ 1 / 10`) -/

section FourCornerTenthUpgrade

/-- Exact log-power bound on `Tori Z`: `H.thermal a b d (s*t) ≤ log (1 + (exp (H.thermal a b d t) - 1)^s)`. -/
private lemma tori_thermal_power_log {Z : ThermalBridge.Table} (H : Tori Z)
    {a b d t s : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 3 ≤ d) (ht : 3 ≤ t) (hs : 1 ≤ s) :
    H.thermal a b d (s * t) ≤ log (1 + (exp (H.thermal a b d t) - 1) ^ s) := by
  have hpow := tori_power_bound H ha hb hd ht hs
  have h1 : exp (H.thermal a b d (s * t)) ≤ 1 + (exp (H.thermal a b d t) - 1) ^ s := by linarith
  calc H.thermal a b d (s * t) = log (exp (H.thermal a b d (s * t))) := (log_exp _).symm
    _ ≤ log (1 + (exp (H.thermal a b d t) - 1) ^ s) := log_le_log (exp_pos _) h1

/-- Exact convexity of `a ↦ H.c a b d` directly from `H.convexBox` and `H.axes`! -/
private lemma tori_c_convex_first {Z : ThermalBridge.Table} (H : Tori Z)
    {b d a₁ a₂ a₃ : ℕ} (hb : 3 ≤ b) (hd : 3 ≤ d) (ha₁ : 3 ≤ a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃) :
    ((a₃ : ℝ) - a₁) * H.c a₂ b d ≤
      ((a₃ : ℝ) - a₂) * H.c a₁ b d + ((a₂ : ℝ) - a₁) * H.c a₃ b d := by
  have ha₂ : 3 ≤ a₂ := by omega
  have ha₃ : 3 ≤ a₃ := by omega
  let M : ℝ := ((a₃ : ℝ) - a₂) * H.thermal a₁ b d 3 + ((a₂ : ℝ) - a₁) * H.thermal a₃ b d 3
  have hlim : Tendsto (fun t : ℕ => M / (t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsub : ((a₃ : ℝ) - a₁) * H.c a₂ b d -
      (((a₃ : ℝ) - a₂) * H.c a₁ b d + ((a₂ : ℝ) - a₁) * H.c a₃ b d) ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
    filter_upwards [eventually_ge_atTop 3] with t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    rw [le_div_iff₀ ht_pos]
    have hcs := H.convexBox.first b d hb hd
    have hconv := hcs.convex t a₁ a₂ a₃ ht ha₁ h12.le h23.le
    have hEq : ∀ a, 3 ≤ a →
        H.thermal t b d a + (a : ℝ) * H.c t b d = H.thermal a b d t + (t : ℝ) * H.c a b d :=
      fun a ha => by unfold Tori.thermal; linarith [(H.axes a b d t ha hb hd ht).1]
    have hx1 := hcs.anti a₁ 3 t ha₁ le_rfl ht
    have hx3 := hcs.anti a₃ 3 t ha₃ le_rfl ht
    have hx2 := hcs.pos a₂ t ha₂ ht
    have h32_nn : (0 : ℝ) ≤ (a₃ : ℝ) - a₂ := sub_nonneg.mpr (by exact_mod_cast h23.le)
    have h21_nn : (0 : ℝ) ≤ (a₂ : ℝ) - a₁ := sub_nonneg.mpr (by exact_mod_cast h12.le)
    have h31_nn : (0 : ℝ) ≤ (a₃ : ℝ) - a₁ := sub_nonneg.mpr (by exact_mod_cast (h12.trans h23).le)
    have h1 := hEq a₁ ha₁
    have h2 := hEq a₂ ha₂
    have h3 := hEq a₃ ha₃
    have hcancel : ((a₃ : ℝ) - a₁) * ((a₂ : ℝ) * H.c t b d) =
        ((a₃ : ℝ) - a₂) * ((a₁ : ℝ) * H.c t b d) + ((a₂ : ℝ) - a₁) * ((a₃ : ℝ) * H.c t b d) := by ring
    have hcomb : ((a₃ : ℝ) - a₁) * (H.thermal a₂ b d t + (t : ℝ) * H.c a₂ b d) ≤
        ((a₃ : ℝ) - a₂) * (H.thermal a₁ b d t + (t : ℝ) * H.c a₁ b d) +
        ((a₂ : ℝ) - a₁) * (H.thermal a₃ b d t + (t : ℝ) * H.c a₃ b d) := by
      have hc1 := congrArg (((a₃ : ℝ) - a₂) * ·) h1
      have hc2 := congrArg (((a₃ : ℝ) - a₁) * ·) h2
      have hc3 := congrArg (((a₂ : ℝ) - a₁) * ·) h3
      linarith
    have h1b := mul_le_mul_of_nonneg_left hx1 h32_nn
    have h3b := mul_le_mul_of_nonneg_left hx3 h21_nn
    have h2b := mul_nonneg h31_nn hx2
    dsimp only [M]
    nlinarith
  linarith

/-- 4-Corner Cross-Axis growth along axis 1 directly on `Tori Z`. -/
private lemma tori_4corner_grow_1 {Z : ThermalBridge.Table} (H : Tori Z)
    {b d a₁ a₂ a₃ t₁ t₂ : ℕ}
    (hb : 3 ≤ b) (hd : 3 ≤ d) (ha₁ : 3 ≤ a₁) (h12 : a₁ < a₂) (h23 : a₂ ≤ a₃)
    (ht₁ : 3 ≤ t₁) (ht₂ : 3 ≤ t₂) :
    H.thermal a₃ b d t₁ ≤
      ((a₃ : ℝ) / (a₂ : ℝ)) * H.thermal a₂ b d t₁ +
        ((t₁ : ℝ) / (t₂ : ℝ)) * (((a₃ : ℝ) - a₂) / ((a₂ : ℝ) - a₁)) *
          (((a₁ : ℝ) / (a₂ : ℝ)) * H.thermal a₂ b d t₂ + H.thermal t₂ b d a₁) := by
  rcases eq_or_lt_of_le h23 with rfl | h23_lt
  · have ha₂_ne : (a₂ : ℝ) ≠ 0 := by exact_mod_cast (show a₂ ≠ 0 by omega)
    simp [div_self ha₂_ne]
  have ha₂ : 3 ≤ a₂ := by omega
  have ha₃ : 3 ≤ a₃ := by omega
  have ha₂_pos : (0 : ℝ) < (a₂ : ℝ) := by exact_mod_cast (show 0 < a₂ by omega)
  have ht₂_pos : (0 : ℝ) < (t₂ : ℝ) := by exact_mod_cast (show 0 < t₂ by omega)
  have h21_pos : (0 : ℝ) < (a₂ : ℝ) - a₁ := sub_pos.mpr (by exact_mod_cast h12)
  have h32_nn : (0 : ℝ) ≤ (a₃ : ℝ) - a₂ := sub_nonneg.mpr (by exact_mod_cast h23_lt.le)
  have hconv := tori_c_convex_first H hb hd ha₁ h12 h23_lt
  let α : ℝ := ((t₁ : ℝ) / (t₂ : ℝ)) * (((a₃ : ℝ) - a₂) / ((a₂ : ℝ) - a₁))
  have hα_nn : 0 ≤ α := by
    dsimp only [α]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg t₁) ht₂_pos.le) (div_nonneg h32_nn h21_pos.le)
  have hEq : ∀ a t, 3 ≤ a → 3 ≤ t →
      H.thermal a b d t + (t : ℝ) * H.c a b d = H.thermal t b d a + (a : ℝ) * H.c t b d :=
    fun a t ha ht => by unfold Tori.thermal; linarith [(H.axes a b d t ha hb hd ht).1]
  have h_a3_t1 := hEq a₃ t₁ ha₃ ht₁
  have h_a2_t1 := hEq a₂ t₁ ha₂ ht₁
  have h_a1_t2 := hEq a₁ t₂ ha₁ ht₂
  have h_a2_t2 := hEq a₂ t₂ ha₂ ht₂
  have hmaster :
      (H.thermal a₃ b d t₁ - ((a₃ : ℝ) / (a₂ : ℝ)) * H.thermal a₂ b d t₁ +
        α * H.thermal a₁ b d t₂ - α * ((a₁ : ℝ) / (a₂ : ℝ)) * H.thermal a₂ b d t₂) -
      (H.thermal t₁ b d a₃ - ((a₃ : ℝ) / (a₂ : ℝ)) * H.thermal t₁ b d a₂ +
        α * H.thermal t₂ b d a₁ - α * ((a₁ : ℝ) / (a₂ : ℝ)) * H.thermal t₂ b d a₂) =
      -((t₁ : ℝ) / ((a₂ : ℝ) - a₁)) *
        ((((a₃ : ℝ) - a₂) * H.c a₁ b d + ((a₂ : ℝ) - a₁) * H.c a₃ b d) -
          ((a₃ : ℝ) - a₁) * H.c a₂ b d) := by
    have hc1 : (H.thermal a₃ b d t₁ + (t₁ : ℝ) * H.c a₃ b d) -
        ((a₃ : ℝ) / (a₂ : ℝ)) * (H.thermal a₂ b d t₁ + (t₁ : ℝ) * H.c a₂ b d) =
        (H.thermal t₁ b d a₃ + (a₃ : ℝ) * H.c t₁ b d) -
        ((a₃ : ℝ) / (a₂ : ℝ)) * (H.thermal t₁ b d a₂ + (a₂ : ℝ) * H.c t₁ b d) := by
      rw [h_a3_t1, h_a2_t1]
    have hc2 : α * (H.thermal a₁ b d t₂ + (t₂ : ℝ) * H.c a₁ b d) -
        α * ((a₁ : ℝ) / (a₂ : ℝ)) * (H.thermal a₂ b d t₂ + (t₂ : ℝ) * H.c a₂ b d) =
        α * (H.thermal t₂ b d a₁ + (a₁ : ℝ) * H.c t₂ b d) -
        α * ((a₁ : ℝ) / (a₂ : ℝ)) * (H.thermal t₂ b d a₂ + (a₂ : ℝ) * H.c t₂ b d) := by
      rw [h_a1_t2, h_a2_t2]
    have hcx1 : (a₃ : ℝ) * H.c t₁ b d - ((a₃ : ℝ) / (a₂ : ℝ)) * ((a₂ : ℝ) * H.c t₁ b d) = 0 := by
      field_simp [ha₂_pos.ne']; ring
    have hcx2 : α * ((a₁ : ℝ) * H.c t₂ b d) - α * ((a₁ : ℝ) / (a₂ : ℝ)) * ((a₂ : ℝ) * H.c t₂ b d) = 0 := by
      field_simp [ha₂_pos.ne']; ring
    have hc_comb :
        -((t₁ : ℝ) * H.c a₃ b d) + ((a₃ : ℝ) / (a₂ : ℝ)) * ((t₁ : ℝ) * H.c a₂ b d) -
          α * ((t₂ : ℝ) * H.c a₁ b d) + α * ((a₁ : ℝ) / (a₂ : ℝ)) * ((t₂ : ℝ) * H.c a₂ b d) =
        -((t₁ : ℝ) / ((a₂ : ℝ) - a₁)) *
          ((((a₃ : ℝ) - a₂) * H.c a₁ b d + ((a₂ : ℝ) - a₁) * H.c a₃ b d) -
            ((a₃ : ℝ) - a₁) * H.c a₂ b d) := by
      dsimp only [α]
      field_simp [ha₂_pos.ne', ht₂_pos.ne', h21_pos.ne']
      ring
    linarith
  have hconv_le :
      -((t₁ : ℝ) / ((a₂ : ℝ) - a₁)) *
        ((((a₃ : ℝ) - a₂) * H.c a₁ b d + ((a₂ : ℝ) - a₁) * H.c a₃ b d) -
          ((a₃ : ℝ) - a₁) * H.c a₂ b d) ≤ 0 := by
    have h1 : 0 ≤ (t₁ : ℝ) / ((a₂ : ℝ) - a₁) := div_nonneg (Nat.cast_nonneg t₁) h21_pos.le
    have h2 : 0 ≤ (((a₃ : ℝ) - a₂) * H.c a₁ b d + ((a₂ : ℝ) - a₁) * H.c a₃ b d) -
        ((a₃ : ℝ) - a₁) * H.c a₂ b d := sub_nonneg.mpr hconv
    nlinarith
  have hbox := H.box
  have hanti := (hbox.first b d hb hd).anti t₁ a₂ a₃ ht₁ ha₂ h23
  have hpos_t1_a2 := (hbox.first b d hb hd).pos t₁ a₂ ht₁ ha₂
  have hrat_ge : (1 : ℝ) ≤ (a₃ : ℝ) / (a₂ : ℝ) := (one_le_div ha₂_pos).mpr (by exact_mod_cast h23)
  have hdrop : H.thermal t₁ b d a₃ - ((a₃ : ℝ) / (a₂ : ℝ)) * H.thermal t₁ b d a₂ ≤ 0 := by nlinarith
  have hpos1 : 0 ≤ α * H.thermal a₁ b d t₂ :=
    mul_nonneg hα_nn ((hbox.first b d hb hd).pos a₁ t₂ ha₁ ht₂)
  have hpos2 : 0 ≤ α * ((a₁ : ℝ) / (a₂ : ℝ)) * H.thermal t₂ b d a₂ :=
    mul_nonneg (mul_nonneg hα_nn (div_nonneg (Nat.cast_nonneg a₁) ha₂_pos.le))
      ((hbox.first b d hb hd).pos t₂ a₂ ht₂ ha₂)
  change H.thermal a₃ b d t₁ ≤ ((a₃ : ℝ) / (a₂ : ℝ)) * H.thermal a₂ b d t₁ +
    α * (((a₁ : ℝ) / (a₂ : ℝ)) * H.thermal a₂ b d t₂ + H.thermal t₂ b d a₁)
  linarith

private lemma tori_4corner_grow_2 {Z : ThermalBridge.Table} (H : Tori Z)
    {a d b₁ b₂ b₃ t₁ t₂ : ℕ}
    (ha : 3 ≤ a) (hd : 3 ≤ d) (hb₁ : 3 ≤ b₁) (h12 : b₁ < b₂) (h23 : b₂ ≤ b₃)
    (ht₁ : 3 ≤ t₁) (ht₂ : 3 ≤ t₂) :
    H.thermal a b₃ d t₁ ≤
      ((b₃ : ℝ) / (b₂ : ℝ)) * H.thermal a b₂ d t₁ +
        ((t₁ : ℝ) / (t₂ : ℝ)) * (((b₃ : ℝ) - b₂) / ((b₂ : ℝ) - b₁)) *
          (((b₁ : ℝ) / (b₂ : ℝ)) * H.thermal a b₂ d t₂ + H.thermal a t₂ d b₁) := by
  let Z' : ThermalBridge.Table := fun x y z w => Z y x z w
  let H' : Tori Z' := {
    c := fun x y z => H.c y x z
    r := fun x y z => H.r y x z
    ratios := fun x y z hx hy hz => H.ratios y x z hy hx hz
    trace := fun x y z w hx hy hz hw => H.trace y x z w hy hx hz hw
    axes := fun x y z w hx hy hz hw => by
      dsimp only [Z']; have h1 := H.axes y x z w hy hx hz hw; exact ⟨h1.2.1, h1.1, h1.2.2⟩
  }
  simpa only [H', Tori.thermal, Z'] using tori_4corner_grow_1 H' ha hd hb₁ h12 h23 ht₁ ht₂

private lemma tori_4corner_grow_3 {Z : ThermalBridge.Table} (H : Tori Z)
    {a b d₁ d₂ d₃ t₁ t₂ : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hd₁ : 3 ≤ d₁) (h12 : d₁ < d₂) (h23 : d₂ ≤ d₃)
    (ht₁ : 3 ≤ t₁) (ht₂ : 3 ≤ t₂) :
    H.thermal a b d₃ t₁ ≤
      ((d₃ : ℝ) / (d₂ : ℝ)) * H.thermal a b d₂ t₁ +
        ((t₁ : ℝ) / (t₂ : ℝ)) * (((d₃ : ℝ) - d₂) / ((d₂ : ℝ) - d₁)) *
          (((d₁ : ℝ) / (d₂ : ℝ)) * H.thermal a b d₂ t₂ + H.thermal a b t₂ d₁) := by
  let Z3 : ThermalBridge.Table := fun x y z w => Z z y x w
  let H3 : Tori Z3 := {
    c := fun x y z => H.c z y x
    r := fun x y z => H.r z y x
    ratios := fun x y z hx hy hz => H.ratios z y x hz hy hx
    trace := fun x y z w hx hy hz hw => H.trace z y x w hz hy hx hw
    axes := fun x y z w hx hy hz hw => by
      dsimp only [Z3]; have h1 := H.axes z y x w hz hy hx hw; exact ⟨h1.2.2, h1.2.1, h1.1⟩
  }
  simpa only [H3, Tori.thermal, Z3] using tori_4corner_grow_1 H3 hb ha hd₁ h12 h23 ht₁ ht₂

/-- **Exact 3D 4-Corner Window Bound on `(4t)³ × t`**:
For any `n ∈ [4t, 8t]`, `H.thermal n n n (2t) ≤ 8 φ₂(x) + 150 φ₃(x) + (117/2) φ₄(x)`. -/
theorem tori_4corner_window_42 {Z : ThermalBridge.Table} (H : Tori Z)
    {t n : ℕ} (ht : 3 ≤ t) (hn_lo : 4 * t ≤ n) (hn_hi : n ≤ 8 * t) :
    let x := H.thermal (4 * t) (4 * t) (4 * t) t
    H.thermal n n n (2 * t) ≤
      8 * log (1 + (exp x - 1) ^ 2) +
        150 * log (1 + (exp x - 1) ^ 3) +
        (117 / 2 : ℝ) * log (1 + (exp x - 1) ^ 4) := by
  intro x
  have h2t : 3 ≤ 2 * t := by omega
  have h3t : 3 ≤ 3 * t := by omega
  have h4t : 3 ≤ 4 * t := by omega
  have hn3 : 3 ≤ n := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hbox := H.box
  have hcb := H.convexBox
  set p2 := log (1 + (exp x - 1) ^ 2)
  set p3 := log (1 + (exp x - 1) ^ 3)
  set p4 := log (1 + (exp x - 1) ^ 4)
  have h0_2 : H.thermal (4 * t) (4 * t) (4 * t) (2 * t) ≤ p2 :=
    tori_thermal_power_log H h4t h4t h4t ht (by norm_num)
  have h0_3 : H.thermal (4 * t) (4 * t) (4 * t) (3 * t) ≤ p3 :=
    tori_thermal_power_log H h4t h4t h4t ht (by norm_num)
  have h0_4 : H.thermal (4 * t) (4 * t) (4 * t) (4 * t) ≤ p4 :=
    tori_thermal_power_log H h4t h4t h4t ht (by norm_num)
  have hratio_n : (n : ℝ) / ((4 * t : ℕ) : ℝ) ≤ 2 := by
    push_cast; rw [div_le_iff₀ (by positivity)]
    have : (n : ℝ) ≤ 8 * (t : ℝ) := by exact_mod_cast hn_hi
    linarith
  have h34 : ((3 * t : ℕ) : ℝ) / ((4 * t : ℕ) : ℝ) = 3 / 4 := by
    push_cast; field_simp [ht_pos.ne']
  have hdiff_n : ((n : ℝ) - ((4 * t : ℕ) : ℝ)) / (((4 * t : ℕ) : ℝ) - ((3 * t : ℕ) : ℝ)) ≤ 4 := by
    push_cast
    have hden : 4 * (t : ℝ) - 3 * (t : ℝ) = (t : ℝ) := by ring
    rw [hden, div_le_iff₀ ht_pos]
    have : (n : ℝ) ≤ 8 * (t : ℝ) := by exact_mod_cast hn_hi
    linarith
  have hgrow_step : ∀ {u2 u3 u4 v2 v3 v4 : ℝ},
      0 ≤ u2 → 0 ≤ u3 → 0 ≤ u4 →
      v2 ≤ ((n : ℝ) / ((4 * t : ℕ) : ℝ)) * u2 +
        (((2 * t : ℕ) : ℝ) / ((4 * t : ℕ) : ℝ)) *
          (((n : ℝ) - ((4 * t : ℕ) : ℝ)) / (((4 * t : ℕ) : ℝ) - ((3 * t : ℕ) : ℝ))) *
          ((((3 * t : ℕ) : ℝ) / ((4 * t : ℕ) : ℝ)) * u4 + u3) →
      (((4 * t : ℕ) : ℝ) - ((3 * t : ℕ) : ℝ)) * v3 ≤ ((n : ℝ) - ((3 * t : ℕ) : ℝ)) * u3 →
      v4 ≤ ((n : ℝ) / ((4 * t : ℕ) : ℝ)) * u4 +
        (((4 * t : ℕ) : ℝ) / ((4 * t : ℕ) : ℝ)) *
          (((n : ℝ) - ((4 * t : ℕ) : ℝ)) / (((4 * t : ℕ) : ℝ) - ((3 * t : ℕ) : ℝ))) *
          ((((3 * t : ℕ) : ℝ) / ((4 * t : ℕ) : ℝ)) * u4 + u3) →
      v2 ≤ 2 * u2 + 2 * u3 + (3 / 2 : ℝ) * u4 ∧
      v3 ≤ 5 * u3 ∧
      v4 ≤ 4 * u3 + 5 * u4 := by
    intro u2 u3 u4 v2 v3 v4 hu2 hu3 hu4 hv2 hv3 hv4
    have hc24 : ((2 * t : ℕ) : ℝ) / ((4 * t : ℕ) : ℝ) = 1 / 2 := by
      push_cast; field_simp [ht_pos.ne']; ring
    have hc44 : ((4 * t : ℕ) : ℝ) / ((4 * t : ℕ) : ℝ) = 1 := by
      push_cast; field_simp [ht_pos.ne']
    rw [hc24, h34] at hv2
    rw [hc44, h34] at hv4
    have hinner_nn : 0 ≤ (3 / 4 : ℝ) * u4 + u3 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right hratio_n hu2
      have h2 := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) *
        (((n : ℝ) - ((4 * t : ℕ) : ℝ)) / (((4 * t : ℕ) : ℝ) - ((3 * t : ℕ) : ℝ))) ≤ 2 by linarith) hinner_nn
      linarith
    · have hden : ((4 * t : ℕ) : ℝ) - ((3 * t : ℕ) : ℝ) = (t : ℝ) := by push_cast; ring
      have hnum : (n : ℝ) - ((3 * t : ℕ) : ℝ) ≤ 5 * (t : ℝ) := by
        have : (n : ℝ) ≤ 8 * (t : ℝ) := by exact_mod_cast hn_hi
        push_cast; linarith
      rw [hden] at hv3
      have hmul := mul_le_mul_of_nonneg_right hnum hu3
      exact le_of_mul_le_mul_left (by linarith : (t : ℝ) * v3 ≤ (t : ℝ) * (5 * u3)) ht_pos
    · have h1 := mul_le_mul_of_nonneg_right hratio_n hu4
      have h2 := mul_le_mul_of_nonneg_right (show (1 : ℝ) *
        (((n : ℝ) - ((4 * t : ℕ) : ℝ)) / (((4 * t : ℕ) : ℝ) - ((3 * t : ℕ) : ℝ))) ≤ 4 by linarith) hinner_nn
      linarith
  have hL1 := hgrow_step
    ((hbox.first (4 * t) (4 * t) h4t h4t).pos (4 * t) (2 * t) h4t h2t)
    ((hbox.first (4 * t) (4 * t) h4t h4t).pos (4 * t) (3 * t) h4t h3t)
    ((hbox.first (4 * t) (4 * t) h4t h4t).pos (4 * t) (4 * t) h4t h4t)
    (tori_4corner_grow_1 H h4t h4t h3t (by omega) hn_lo h2t h4t)
    ((hcb.first (4 * t) (4 * t) h4t h4t).grow h3t (by omega) hn_lo)
    (tori_4corner_grow_1 H h4t h4t h3t (by omega) hn_lo h4t h4t)
  have hL2 := hgrow_step
    ((hbox.second n (4 * t) hn3 h4t).pos (4 * t) (2 * t) h4t h2t)
    ((hbox.second n (4 * t) hn3 h4t).pos (4 * t) (3 * t) h4t h3t)
    ((hbox.second n (4 * t) hn3 h4t).pos (4 * t) (4 * t) h4t h4t)
    (tori_4corner_grow_2 H hn3 h4t h3t (by omega) hn_lo h2t h4t)
    ((hcb.second n (4 * t) hn3 h4t).grow h3t (by omega) hn_lo)
    (tori_4corner_grow_2 H hn3 h4t h3t (by omega) hn_lo h4t h4t)
  have hL3 := hgrow_step
    ((hbox.third n n hn3 hn3).pos (4 * t) (2 * t) h4t h2t)
    ((hbox.third n n hn3 hn3).pos (4 * t) (3 * t) h4t h3t)
    ((hbox.third n n hn3 hn3).pos (4 * t) (4 * t) h4t h4t)
    (tori_4corner_grow_3 H hn3 hn3 h3t (by omega) hn_lo h2t h4t)
    ((hcb.third n n hn3 hn3).grow h3t (by omega) hn_lo)
    (tori_4corner_grow_3 H hn3 hn3 h3t (by omega) hn_lo h4t h4t)
  linarith [hL1.1, hL1.2.1, hL1.2.2, hL2.1, hL2.2.1, hL2.2.2, hL3.1, h0_2, h0_3, h0_4]

/-- Exact nonlinear purity-defect inversion on `[0, log 2]`:
`2 X - log (1 + (exp X - 1)²) ≤ Ψ ≤ 2 x_max - log (1 + (exp x_max - 1)²)` implies `X ≤ x_max`. -/
private lemma purity_defect_invert_local {X Ψ x_max : ℝ}
    (hX0 : 0 ≤ X) (hXΨ : X ≤ Ψ) (hΨ_lt : Ψ < log 2)
    (hx_max0 : 0 ≤ x_max) (hx_max_le : x_max ≤ log 2)
    (hdef : 2 * X - log (1 + (exp X - 1) ^ 2) ≤ Ψ)
    (hupper : Ψ ≤ 2 * x_max - log (1 + (exp x_max - 1) ^ 2)) :
    X ≤ x_max := by
  let g : ℝ → ℝ := fun u => 2 * u - log (1 + (exp u - 1) ^ 2)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (2 * (2 - exp u) / (1 + (exp u - 1) ^ 2)) u := by
    intro u
    have hden_pos : 0 < 1 + (exp u - 1) ^ 2 := by positivity
    have h1 : HasDerivAt (fun s => exp s - 1) (exp u) u := (hasDerivAt_exp u).sub_const 1
    have h2 : HasDerivAt (fun s => (exp s - 1) ^ 2) (2 * (exp u - 1) ^ (2 - 1) * exp u) u := h1.pow 2
    have h3 : HasDerivAt (fun s => 1 + (exp s - 1) ^ 2) (2 * (exp u - 1) * exp u) u := by
      refine (h2.const_add 1).congr_deriv ?_; ring
    have h4 : HasDerivAt (fun s => log (1 + (exp s - 1) ^ 2))
        ((2 * (exp u - 1) * exp u) / (1 + (exp u - 1) ^ 2)) u := h3.log hden_pos.ne'
    have h5 : HasDerivAt (fun s => 2 * s) 2 u := by
      simpa using (hasDerivAt_id' u).const_mul (2 : ℝ)
    refine (h5.sub h4).congr_deriv ?_
    field_simp [hden_pos.ne']; ring
  have hg_mono : StrictMonoOn g (Icc 0 (log 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (log 2))
    · exact fun u _ => (hg_deriv u).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hg_deriv u).deriv]
      have hexp : exp u < 2 := by
        calc exp u < exp (log 2) := exp_lt_exp.mpr hu.2
          _ = 2 := exp_log (by norm_num)
      exact div_pos (by linarith) (by positivity)
  by_contra hlt
  push Not at hlt
  have hstrict : g x_max < g X := hg_mono ⟨hx_max0, hx_max_le⟩ ⟨hX0, hXΨ.trans hΨ_lt.le⟩ hlt
  dsimp only [g] at hstrict; linarith

/-- **Direct `100×` Fixed-Box `(4t)³ × t` 4-Corner Upgrade (`defect_and_pressure_of_4corner_tenth`)**:
With **ZERO extra hypotheses** beyond `Gromov.Quantum.Thermal.Tori`, upgrading the required
two-box defect by `100×` (from `1 / 1000` to `1 / 10` on `(4t)³ × t`) directly certifies BOTH:
1. `RigidityStep.Test Z (64 * t)` (`ThermalBridge.defect Z (64 * t) ≤ 1 / 1000`), AND
2. `ThermalBridge.pressure Z (192 * t) ≤ 1 / 2000` (`3 * (64 * t) = 192 * t`)! -/
theorem defect_and_pressure_of_4corner_tenth {Z : ThermalBridge.Table} (H : Tori Z)
    {t : ℕ} (ht : 3 ≤ t)
    (hPsi : 2 * Z (4 * t) (4 * t) (4 * t) t - Z (4 * t) (4 * t) (4 * t) (2 * t) ≤ 1 / 10) :
    RigidityStep.Test Z (64 * t) ∧ ThermalBridge.pressure Z (192 * t) ≤ 1 / 2000 := by
  set x₀ : ℝ := H.thermal (4 * t) (4 * t) (4 * t) t
  have h4t : 3 ≤ 4 * t := by omega
  have hbox := H.box
  have hx₀_nn : 0 ≤ x₀ := (hbox.first (4 * t) (4 * t) h4t h4t).pos (4 * t) t h4t ht
  have hPsi_eq : 2 * Z (4 * t) (4 * t) (4 * t) t - Z (4 * t) (4 * t) (4 * t) (2 * t) =
      2 * x₀ - H.thermal (4 * t) (4 * t) (4 * t) (2 * t) := by
    dsimp only [x₀, Tori.thermal]; push_cast; ring
  have hanti0 := (hbox.first (4 * t) (4 * t) h4t h4t).anti (4 * t) t (2 * t) h4t ht (by omega)
  have hx₀_le_Psi : x₀ ≤ 1 / 10 := by linarith
  have hsq0 : H.thermal (4 * t) (4 * t) (4 * t) (2 * t) ≤ log (1 + (exp x₀ - 1) ^ 2) :=
    tori_thermal_power_log H h4t h4t h4t ht (by norm_num)
  have hdef : 2 * x₀ - log (1 + (exp x₀ - 1) ^ 2) ≤ 1 / 10 := by linarith
  have hlog2 : (1 / 2 : ℝ) < log 2 := by
    have h : exp (1 / 2 : ℝ) < 2 := by
      have h1 : (3 / 4 : ℝ) ^ 2 ≤ exp (-(1 / 2 : ℝ)) := by
        calc (3 / 4 : ℝ) ^ 2 ≤ (exp (-(1 / 4 : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-(1 / 4 : ℝ))]) 2
          _ = exp (-(1 / 2 : ℝ)) := by rw [← exp_natCast_mul]; congr 1; norm_num
      have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (1 / 2 : ℝ)).le
      rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at h2
      norm_num at h2; linarith
    calc (1 / 2 : ℝ) = log (exp (1 / 2 : ℝ)) := (log_exp _).symm
      _ < log 2 := log_lt_log (exp_pos _) h
  have hexp19 : exp (1 / 19 : ℝ) ≤ 2003 / 1900 := by
    have h304 : (303 / 304 : ℝ) ^ 16 ≤ exp (-(1 / 19 : ℝ)) := by
      calc (303 / 304 : ℝ) ^ 16 ≤ (exp (-(1 / 304 : ℝ))) ^ 16 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-(1 / 304 : ℝ))]) 16
        _ = exp (-(1 / 19 : ℝ)) := by rw [← exp_natCast_mul]; congr 1; norm_num
    have hmul := mul_le_mul_of_nonneg_right h304 (exp_pos (1 / 19 : ℝ)).le
    rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at hmul
    have hnum : (1 : ℝ) ≤ (303 / 304 : ℝ) ^ 16 * (2003 / 1900 : ℝ) := by norm_num
    exact le_of_mul_le_mul_left (hmul.trans hnum) (by positivity : (0 : ℝ) < (303 / 304 : ℝ) ^ 16)
  have hupper19 : (1 / 10 : ℝ) ≤ 2 * (1 / 19 : ℝ) - log (1 + (exp (1 / 19 : ℝ) - 1) ^ 2) := by
    have he_nn : 0 ≤ exp (1 / 19 : ℝ) - 1 := sub_nonneg.mpr (one_le_exp (by norm_num))
    have hsq : (exp (1 / 19 : ℝ) - 1) ^ 2 ≤ (103 / 1900 : ℝ) ^ 2 :=
      pow_le_pow_left₀ he_nn (by linarith) 2
    have hlog : log (1 + (exp (1 / 19 : ℝ) - 1) ^ 2) ≤ (exp (1 / 19 : ℝ) - 1) ^ 2 := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + (exp (1 / 19 : ℝ) - 1) ^ 2 by positivity)
      linarith
    norm_num at hsq; linarith
  have hx₀_le19 : x₀ ≤ 1 / 19 :=
    purity_defect_invert_local hx₀_nn hx₀_le_Psi (by linarith) (by norm_num) (by linarith) hdef hupper19
  have hexp_lin : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 19 → exp x - 1 ≤ (103 / 100 : ℝ) * x := by
    intro x hx0 hx19
    have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 / 19 : ℝ))
      (show 0 ≤ 1 - 19 * x by linarith) (show 0 ≤ 19 * x by linarith) (by ring)
    have harg : (1 - 19 * x) • (0 : ℝ) + (19 * x) • (1 / 19 : ℝ) = x := by simp; ring
    rw [harg, smul_eq_mul, smul_eq_mul, exp_zero, mul_one] at hconv
    have hmul : (19 * x) * exp (1 / 19 : ℝ) ≤ (19 * x) * (2003 / 1900 : ℝ) :=
      mul_le_mul_of_nonneg_left hexp19 (by linarith)
    linarith
  have hstep_quad : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 19 →
      8 * log (1 + (exp x - 1) ^ 2) + 150 * log (1 + (exp x - 1) ^ 3) +
        (117 / 2 : ℝ) * log (1 + (exp x - 1) ^ 4) ≤ (173 / 10 : ℝ) * x ^ 2 := by
    intro x hx0 hx19
    have he := hexp_lin x hx0 hx19
    have he_nn : 0 ≤ exp x - 1 := sub_nonneg.mpr (one_le_exp hx0)
    have h2 : (exp x - 1) ^ 2 ≤ ((103 / 100 : ℝ) * x) ^ 2 := pow_le_pow_left₀ he_nn he 2
    have h3 : (exp x - 1) ^ 3 ≤ ((103 / 100 : ℝ) * x) ^ 3 := pow_le_pow_left₀ he_nn he 3
    have h4 : (exp x - 1) ^ 4 ≤ ((103 / 100 : ℝ) * x) ^ 4 := pow_le_pow_left₀ he_nn he 4
    have hl2 : log (1 + (exp x - 1) ^ 2) ≤ (exp x - 1) ^ 2 := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + (exp x - 1) ^ 2 by positivity)]
    have hl3 : log (1 + (exp x - 1) ^ 3) ≤ (exp x - 1) ^ 3 := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + (exp x - 1) ^ 3 by positivity)]
    have hl4 : log (1 + (exp x - 1) ^ 4) ≤ (exp x - 1) ^ 4 := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + (exp x - 1) ^ 4 by positivity)]
    have hx3 : x ^ 3 ≤ (1 / 19 : ℝ) * x ^ 2 := by nlinarith [sq_nonneg x]
    have hx4' : x ^ 4 ≤ (1 / 361 : ℝ) * x ^ 2 := by nlinarith [sq_nonneg x]
    nlinarith
  let K : ℝ := 173 / 10
  have hind : ∀ j : ℕ,
      H.thermal (4 * (2 ^ j * t)) (4 * (2 ^ j * t)) (4 * (2 ^ j * t)) (2 ^ j * t) ≤ 1 / 19 ∧
      K * H.thermal (4 * (2 ^ j * t)) (4 * (2 ^ j * t)) (4 * (2 ^ j * t)) (2 ^ j * t) ≤
        (K * x₀) ^ (2 ^ j) := by
    intro j
    induction j with
    | zero => simpa [x₀, K] using hx₀_le19
    | succ j ih =>
      set tj := 2 ^ j * t
      have htj : 3 ≤ tj := ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
      have h4tj : 3 ≤ 4 * tj := by omega
      have htj_nn : 0 ≤ H.thermal (4 * tj) (4 * tj) (4 * tj) tj :=
        (hbox.first (4 * tj) (4 * tj) h4tj h4tj).pos (4 * tj) tj h4tj htj
      have hnext : 2 ^ (j + 1) * t = 2 * tj := by dsimp only [tj]; ring
      have hnext4 : 4 * (2 * tj) = 8 * tj := by ring
      rw [hnext, hnext4]
      have hw := tori_4corner_window_42 H htj (by omega) le_rfl
      have hq := hstep_quad _ htj_nn ih.1
      have hK_next : K * H.thermal (8 * tj) (8 * tj) (8 * tj) (2 * tj) ≤
          (K * H.thermal (4 * tj) (4 * tj) (4 * tj) tj) ^ 2 := by
        dsimp only [K]; nlinarith
      rw [pow_succ, pow_mul]
      have hpow2 : (K * H.thermal (4 * tj) (4 * tj) (4 * tj) tj) ^ 2 ≤ ((K * x₀) ^ (2 ^ j)) ^ 2 :=
        pow_le_pow_left₀ (by dsimp only [K]; linarith) ih.2 2
      constructor
      · have hle1 : H.thermal (8 * tj) (8 * tj) (8 * tj) (2 * tj) ≤ K * (1 / 19 : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ htj_nn ih.1 2
          dsimp only [K]; nlinarith
        dsimp only [K] at hle1; linarith
      · exact hK_next.trans hpow2
  -- Evaluate at `j = 5` (`tj = 32 * t`, `2 * tj = 64 * t`, `n = 3 * (64 * t) = 192 * t = 6 * tj ∈ [4*tj, 8*tj]`)!
  set t5 : ℕ := 2 ^ 5 * t
  have ht5 : 3 ≤ t5 := by dsimp only [t5]; omega
  have h4t5 : 3 ≤ 4 * t5 := by omega
  have ht5_nn : 0 ≤ H.thermal (4 * t5) (4 * t5) (4 * t5) t5 :=
    (hbox.first (4 * t5) (4 * t5) h4t5 h4t5).pos (4 * t5) t5 h4t5 ht5
  have hw5 := tori_4corner_window_42 H ht5 (n := 6 * t5) (by omega) (by omega)
  have hq5 := hstep_quad _ ht5_nn (hind 5).1
  have hK64 : K * H.thermal (6 * t5) (6 * t5) (6 * t5) (2 * t5) ≤ (173 / 190 : ℝ) ^ 64 := by
    have hmul : K * H.thermal (6 * t5) (6 * t5) (6 * t5) (2 * t5) ≤
        (K * H.thermal (4 * t5) (4 * t5) (4 * t5) t5) ^ 2 := by
      have := hw5.trans hq5
      dsimp only [K] at this ⊢; nlinarith
    have hKx : K * x₀ ≤ 173 / 190 := by dsimp only [K]; linarith
    have hpow2 : (K * H.thermal (4 * t5) (4 * t5) (4 * t5) t5) ^ 2 ≤ ((K * x₀) ^ (2 ^ 5)) ^ 2 :=
      pow_le_pow_left₀ (by dsimp only [K]; exact mul_nonneg (by norm_num) ht5_nn) (hind 5).2 2
    have hpow64 : ((K * x₀) ^ (2 ^ 5)) ^ 2 ≤ (173 / 190 : ℝ) ^ 64 := by
      rw [← pow_mul]
      exact pow_le_pow_left₀ (by dsimp only [K]; linarith) hKx 64
    exact hmul.trans (hpow2.trans hpow64)
  have hpow64_le : (173 / 190 : ℝ) ^ 64 ≤ 1 / 256 := by
    have h8 : (173 / 190 : ℝ) ^ 8 ≤ 1 / 2 := by norm_num
    calc (173 / 190 : ℝ) ^ 64 = ((173 / 190 : ℝ) ^ 8) ^ 8 := by norm_num
      _ ≤ (1 / 2 : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) h8 8
      _ = 1 / 256 := by norm_num
  have hseed64 : Gromov.Quantum.Thermal.seed H.thermal (64 * t) ≤ 1 / (256 * K) := by
    have h1 : 3 * (64 * t) = 6 * t5 := by dsimp only [t5]; ring
    have h2 : 64 * t = 2 * t5 := by dsimp only [t5]; ring
    unfold Gromov.Quantum.Thermal.seed
    rw [h1, h2]
    have hK_pos : 0 < K := by dsimp only [K]; norm_num
    rw [le_div_iff₀ (by positivity)]
    have hK_le : K * H.thermal (6 * t5) (6 * t5) (6 * t5) (2 * t5) ≤ 1 / 256 := hK64.trans hpow64_le
    have hmul256 : 256 * (K * H.thermal (6 * t5) (6 * t5) (6 * t5) (2 * t5)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hK_le (by norm_num : (0 : ℝ) ≤ 256)).trans (by norm_num)
    have heq : H.thermal (6 * t5) (6 * t5) (6 * t5) (2 * t5) * (256 * K) =
        256 * (K * H.thermal (6 * t5) (6 * t5) (6 * t5) (2 * t5)) := by ring
    exact heq.le.trans hmul256
  have hdef64 : ThermalBridge.defect Z (64 * t) ≤ 1 / 1000 := by
    have hpart := (ThermalBridge.partition H (show 3 ≤ 64 * t by omega)).2
    have hnum : 2 * (1 / (256 * K)) ≤ 1 / 1000 := by dsimp only [K]; norm_num
    linarith
  have hpress := ThermalBridge.symmetric_of_standard H (show 3 ≤ 64 * t by omega) hdef64
  rw [show 3 * (64 * t) = 192 * t by ring] at hpress
  exact ⟨hdef64, hpress⟩

/-- **Direct 4-Corner Pressure Activation (`defect_and_pressure_of_pressure_eight_135`)**:
For EVERY `t ≥ 3` (dropping the legacy `2000 ≤ t` requirement completely!) and EVERY 4D `Tori Z`
with `ThermalBridge.pressure Z t ≤ 8 / 135`, combines exact `s = 3` purity inversion with
3-axis 4-Corner Cross-Axis growth `(3t)³ → (4t)³` (`(4/3)³ + O(u₂)`) to certify
`2 * Z (4t)³ t - Z (4t)³ (2t) ≤ 1 / 10`, hence BOTH `RigidityStep.Test Z (64 * t)` AND
`ThermalBridge.pressure Z (192 * t) ≤ 1 / 2000`! -/
theorem defect_and_pressure_of_pressure_eight_135 {Z : ThermalBridge.Table} (H : Tori Z)
    {t : ℕ} (ht : 3 ≤ t) (hp : ThermalBridge.pressure Z t ≤ 8 / 135) :
    RigidityStep.Test Z (64 * t) ∧ ThermalBridge.pressure Z (192 * t) ≤ 1 / 2000 := by
  have h2t : 3 ≤ 2 * t := by omega
  have h3t : 3 ≤ 3 * t := by omega
  have h4t : 3 ≤ 4 * t := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hbox := H.box
  have hcb := H.convexBox
  have hpos_st : ∀ i j k : ℕ, 3 ≤ i → 3 ≤ j → 3 ≤ k → 0 ≤ ThermalBridge.stretch Z i j k t :=
    fun i j k hi hj hk =>
      (mul_nonneg (by norm_num) ((hbox.first j k hj hk).pos i t hi ht)).trans
        (ThermalBridge.stretch_bounds H hi hj hk ht).1
  have hst_le : ThermalBridge.stretch Z (3 * t) (3 * t) (3 * t) t ≤ 8 / 135 := by
    have htel := ThermalBridge.telescope H ht
    linarith [hpos_st t t t ht ht ht, hpos_st (3 * t) t t h3t ht ht,
      hpos_st (3 * t) (3 * t) t h3t h3t ht]
  set u₁ : ℝ := H.thermal (3 * t) (3 * t) (3 * t) t
  set u₂ : ℝ := H.thermal (3 * t) (3 * t) (3 * t) (2 * t)
  set u₃ : ℝ := H.thermal (3 * t) (3 * t) (3 * t) (3 * t)
  have hu₁_nn : 0 ≤ u₁ := (hbox.first (3 * t) (3 * t) h3t h3t).pos (3 * t) t h3t ht
  have hu₁_crude : u₁ ≤ 4 / 135 := by
    linarith [(ThermalBridge.stretch_bounds H h3t h3t h3t ht).1, hst_le]
  have hexp_bound : ∀ {x : ℝ}, x < 1 → exp x - 1 ≤ x / (1 - x) := by
    intro x hx
    have h1 : 1 - x ≤ exp (-x) := by linarith [add_one_le_exp (-x)]
    have hpos : 0 < 1 - x := by linarith
    rw [exp_neg] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos x).le
    rw [mul_inv_cancel₀ (exp_pos x).ne'] at h2
    have h3 : exp x ≤ 1 / (1 - x) := by
      rw [le_div_iff₀ hpos]; linarith
    have h4 : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp [hpos.ne']; ring
    linarith
  have hu₃_le : u₃ ≤ 1 / 32768 := by
    have hpow := tori_power_bound H h3t h3t h3t ht (show 1 ≤ 3 by norm_num)
    have hlog : u₃ ≤ exp u₃ - 1 := by linarith [add_one_le_exp u₃]
    have he1 : exp u₁ - 1 ≤ 1 / 32 := by
      have h1 := hexp_bound (show u₁ < 1 by linarith)
      have h2 : u₁ / (1 - u₁) ≤ (4 / 135 : ℝ) / (1 - 4 / 135) :=
        div_le_div₀ (by norm_num) hu₁_crude (by linarith) (by linarith)
      linarith [h1.trans h2, show (4 / 135 : ℝ) / (1 - 4 / 135) ≤ 1 / 32 by norm_num]
    have he_nn : 0 ≤ exp u₁ - 1 := sub_nonneg.mpr (one_le_exp hu₁_nn)
    have hcub : (exp u₁ - 1) ^ 3 ≤ (1 / 32 : ℝ) ^ 3 := pow_le_pow_left₀ he_nn he1 3
    norm_num at hcub; linarith
  have hu₁_le : u₁ ≤ 198 / 10000 := by
    have hseq := ThermalBridge.stretch_eq H (3 * t) (3 * t) (3 * t) t
    linarith
  have hu₂_le : u₂ ≤ 42 / 100000 := by
    have hpow := tori_power_bound H h3t h3t h3t ht (show 1 ≤ 2 by norm_num)
    have hlog : u₂ ≤ exp u₂ - 1 := by linarith [add_one_le_exp u₂]
    have he1 : exp u₁ - 1 ≤ 203 / 10000 := by
      have h1 := hexp_bound (show u₁ < 1 by linarith)
      have h2 : u₁ / (1 - u₁) ≤ (198 / 10000 : ℝ) / (1 - 198 / 10000) :=
        div_le_div₀ (by norm_num) hu₁_le (by linarith) (by linarith)
      linarith [h1.trans h2, show (198 / 10000 : ℝ) / (1 - 198 / 10000) ≤ 203 / 10000 by norm_num]
    have he_nn : 0 ≤ exp u₁ - 1 := sub_nonneg.mpr (one_le_exp hu₁_nn)
    have hsq : (exp u₁ - 1) ^ 2 ≤ (203 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ he_nn he1 2
    norm_num at hsq; linarith
  -- Grow spatial axes from `3t` to `4t` at time `2t` (factor `≤ 2` per axis via `H.convexBox.grow`)
  have hgrow_2t : ∀ {u v : ℝ},
      ((3 * t : ℕ) - (2 * t : ℕ) : ℝ) * u ≤ ((4 * t : ℕ) - (2 * t : ℕ) : ℝ) * v → u ≤ 2 * v := by
    intro u v hle
    push_cast at hle
    exact le_of_mul_le_mul_left (by linarith : (t : ℝ) * u ≤ (t : ℝ) * (2 * v)) ht_pos
  have h433_2t : H.thermal (4 * t) (3 * t) (3 * t) (2 * t) ≤ 2 * u₂ :=
    hgrow_2t ((hcb.first (3 * t) (3 * t) h3t h3t).grow h2t (by omega) (by omega))
  have h443_2t : H.thermal (4 * t) (4 * t) (3 * t) (2 * t) ≤ 4 * u₂ := by
    have h1 := hgrow_2t ((hcb.second (4 * t) (3 * t) h4t h3t).grow h2t (by omega) (by omega))
    linarith
  -- 3-axis 4-Corner Cross-Axis growth from `(3t, 3t, 3t, t)` to `(4t, 4t, 4t, t)`
  have h43 : ((4 * t : ℕ) : ℝ) / ((3 * t : ℕ) : ℝ) = 4 / 3 := by
    push_cast; field_simp [ht_pos.ne']
  have h13 : ((t : ℕ) : ℝ) / ((3 * t : ℕ) : ℝ) = 1 / 3 := by
    push_cast; field_simp [ht_pos.ne']
  have h23 : ((2 * t : ℕ) : ℝ) / ((3 * t : ℕ) : ℝ) = 2 / 3 := by
    push_cast; field_simp [ht_pos.ne']
  have hdiff1 : (((4 * t : ℕ) : ℝ) - ((3 * t : ℕ) : ℝ)) /
      (((3 * t : ℕ) : ℝ) - ((2 * t : ℕ) : ℝ)) = 1 := by
    push_cast
    have h1 : 4 * (t : ℝ) - 3 * (t : ℝ) = (t : ℝ) := by ring
    have h2 : 3 * (t : ℝ) - 2 * (t : ℝ) = (t : ℝ) := by ring
    rw [h1, h2, div_self ht_pos.ne']
  have hg1 := tori_4corner_grow_1 H h3t h3t (a₁ := 2 * t) (a₂ := 3 * t) (a₃ := 4 * t) h2t (by omega) (by omega) ht h3t
  rw [h43, h13, hdiff1, h23, mul_one] at hg1
  have hanti1 := (hbox.first (3 * t) (3 * t) h3t h3t).anti (3 * t) (2 * t) (3 * t) h3t h2t (by omega)
  have hv1 : H.thermal (4 * t) (3 * t) (3 * t) t ≤ (4 / 3 : ℝ) * u₁ + (5 / 9 : ℝ) * u₂ := by
    linarith [hg1, hanti1]
  have hg2 := tori_4corner_grow_2 H h4t h3t (b₁ := 2 * t) (b₂ := 3 * t) (b₃ := 4 * t) h2t (by omega) (by omega) ht h3t
  rw [h43, h13, hdiff1, h23, mul_one] at hg2
  have hanti2 := (hbox.first (3 * t) (3 * t) h3t h3t).anti (4 * t) (2 * t) (3 * t) h4t h2t (by omega)
  have hv2 : H.thermal (4 * t) (4 * t) (3 * t) t ≤ (16 / 9 : ℝ) * u₁ + (50 / 27 : ℝ) * u₂ := by
    linarith [hg2, hanti2, h433_2t, hv1]
  have hg3 := tori_4corner_grow_3 H h4t h4t (d₁ := 2 * t) (d₂ := 3 * t) (d₃ := 4 * t) h2t (by omega) (by omega) ht h3t
  rw [h43, h13, hdiff1, h23, mul_one] at hg3
  have hanti3 := (hbox.first (4 * t) (3 * t) h4t h3t).anti (4 * t) (2 * t) (3 * t) h4t h2t (by omega)
  have hv3 : H.thermal (4 * t) (4 * t) (4 * t) t ≤ (64 / 27 : ℝ) * u₁ + (380 / 81 : ℝ) * u₂ := by
    linarith [hg3, hanti3, h443_2t, hv2]
  have h444_le : H.thermal (4 * t) (4 * t) (4 * t) t ≤ 1 / 20 := by
    linarith [hv3, hu₁_le, hu₂_le]
  have hPsi_eq : 2 * Z (4 * t) (4 * t) (4 * t) t - Z (4 * t) (4 * t) (4 * t) (2 * t) =
      2 * H.thermal (4 * t) (4 * t) (4 * t) t - H.thermal (4 * t) (4 * t) (4 * t) (2 * t) := by
    unfold Tori.thermal; push_cast; ring
  have h444_2t_nn : 0 ≤ H.thermal (4 * t) (4 * t) (4 * t) (2 * t) :=
    (hbox.first (4 * t) (4 * t) h4t h4t).pos (4 * t) (2 * t) h4t h2t
  have hPsi : 2 * Z (4 * t) (4 * t) (4 * t) t - Z (4 * t) (4 * t) (4 * t) (2 * t) ≤ 1 / 10 := by
    linarith [hPsi_eq, h444_le, h444_2t_nn]
  exact defect_and_pressure_of_4corner_tenth H ht hPsi

end FourCornerTenthUpgrade

/-! ## 3. End-to-End Continuum Wiring (`Torus.Rigid`, `Torus.Passes`, `Final.from_boxes`, `Shift.Pass`) -/

section ContinuumWiring

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

/-- Wires ANY `Ψ < log 2` bound on `(2 * s * t)³ × t` directly into `Torus.Rigid A ν`! -/
theorem rigid_of_log2_threshold (A : Torus.Action G) {s t : ℕ} {x_max : ℝ}
    (hs : 2 ≤ s) (ht : 3 ≤ t)
    (hx_pos : 0 < x_max) (hx_lt : x_max < log 2)
    (hcontract : (2 * (s : ℝ) - 1) ^ 3 * (exp x_max - 1) ^ s ≤ (1 / 2 : ℝ) * x_max)
    (hPsi : 2 * Torus.table A ν (2 * s * t) (2 * s * t) (2 * s * t) t -
        Torus.table A ν (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) ≤ x_max) :
    Torus.Rigid A ν := by
  obtain ⟨H⟩ := Torus.exists_tori (ν := ν) A
  have htest := (defect_and_pressure_of_log2_threshold_explicit H hs ht hx_pos hx_lt hcontract hPsi).1
  exact ⟨14 * s ^ 2 * t, ht.trans (Nat.le_mul_of_pos_left t (by nlinarith)), htest⟩

/-- Wires ANY `Ψ < log 2` bound at coupling `b` directly into `b ∈ Torus.Passes A ν`! -/
theorem passes_of_log2_threshold (A : Torus.Action G) {b : ℝ} {s t : ℕ} {x_max : ℝ}
    (hs : 2 ≤ s) (ht : 3 ≤ t)
    (hx_pos : 0 < x_max) (hx_lt : x_max < log 2)
    (hcontract : (2 * (s : ℝ) - 1) ^ 3 * (exp x_max - 1) ^ s ≤ (1 / 2 : ℝ) * x_max)
    (hPsi : 2 * Torus.table (A.at b) ν (2 * s * t) (2 * s * t) (2 * s * t) t -
        Torus.table (A.at b) ν (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) ≤ x_max) :
    b ∈ Torus.Passes A ν :=
  rigid_of_log2_threshold (A.at b) hs ht hx_pos hx_lt hcontract hPsi

/-- Wires the `100×` fixed-box `(4t)³ × t` (`Ψ ≤ 1 / 10`) criterion directly into `Torus.Rigid A ν`! -/
theorem rigid_of_4corner_tenth (A : Torus.Action G) {t : ℕ} (ht : 3 ≤ t)
    (hPsi : 2 * Torus.table A ν (4 * t) (4 * t) (4 * t) t -
        Torus.table A ν (4 * t) (4 * t) (4 * t) (2 * t) ≤ 1 / 10) :
    Torus.Rigid A ν := by
  obtain ⟨H⟩ := Torus.exists_tori (ν := ν) A
  have htest := (defect_and_pressure_of_4corner_tenth H ht hPsi).1
  exact ⟨64 * t, by omega, htest⟩

/-- Wires the `100×` fixed-box `(4t)³ × t` (`Ψ ≤ 1 / 10`) criterion directly into `b ∈ Torus.Passes A ν`! -/
theorem passes_of_4corner_tenth (A : Torus.Action G) {b : ℝ} {t : ℕ} (ht : 3 ≤ t)
    (hPsi : 2 * Torus.table (A.at b) ν (4 * t) (4 * t) (4 * t) t -
        Torus.table (A.at b) ν (4 * t) (4 * t) (4 * t) (2 * t) ≤ 1 / 10) :
    b ∈ Torus.Passes A ν :=
  rigid_of_4corner_tenth (A.at b) ht hPsi

/-- **Direct Shifted Wilson Seam (`Shift.Pass`) from `Ψ < log 2` Box Bound
(`shift_pass_of_log2_threshold`)**:
Since `1 / 2000 ≤ 151 / 100000`, any sub-scale `(2*s*t)³ × t` box with `Ψ ≤ x_max < log 2`
fitting `3 * (14 * s² * t) ≤ L * D N` (and `2000 ≤ 3 * (14 * s² * t)`) directly certifies
`Shift.Pass b.R (b.cost ν) (log (1900 / 96) / (2 * L))` (the exact pressure input to
`OpenAI-YM-20261104`'s `pressure_test → seam_edge → Closure.Gapped`!). -/
theorem shift_pass_of_log2_threshold {L : ℕ} (hl : 0 < L) (D : ℕ → ℕ) (b : Shift.Run G)
    (hrun : ∃ᶠ p in atTop, ∃ᶠ N in atTop,
      ∃ (s t : ℕ) (x_max : ℝ),
        2 ≤ s ∧ 3 ≤ t ∧ 0 < x_max ∧ x_max < log 2 ∧
        (2 * (s : ℝ) - 1) ^ 3 * (exp x_max - 1) ^ s ≤ (1 / 2 : ℝ) * x_max ∧
        2000 ≤ 3 * (14 * s ^ 2 * t) ∧
        3 * (14 * s ^ 2 * t) ≤ L * D N ∧
        3 * (L * D N) ≤ b.t p N ∧
        2 * (b.t p N : ℝ) = b.R p * D N ∧
        2 * Torus.table (b.action p N) ν (2 * s * t) (2 * s * t) (2 * s * t) t -
          Torus.table (b.action p N) ν (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) ≤ x_max) :
    Shift.Pass b.R (b.cost ν) (Real.log (1900 / 96) / (2 * L)) := by
  refine shift_pass_of_subscale_pressure (ν := ν) hl D b
    (hrun.mono fun p hp => hp.mono fun N hN => ?_)
  rcases hN with ⟨s, t, x_max, hs, ht, hx0, hxlt, hcon, h2000, hle_LD, hn_LD, he, hPsi⟩
  obtain ⟨H⟩ := Torus.exists_tori (ν := ν) (b.action p N)
  have hpress := (defect_and_pressure_of_log2_threshold_explicit H hs ht hx0 hxlt hcon hPsi).2
  exact ⟨3 * (14 * s ^ 2 * t), h2000, hle_LD, hn_LD, he, by linarith⟩

/-- **Direct Shifted Wilson Seam (`Shift.Pass`) from `100×` Fixed-Box `(4t)³ × t` (`Ψ ≤ 1/10`)**:
Any sub-scale `(4t)³ × t` box with `Ψ ≤ 1 / 10` (`11 ≤ t ⇒ 2000 ≤ 192 * t`) fitting
`192 * t ≤ L * D N` directly certifies `Shift.Pass b.R (b.cost ν) (log (1900 / 96) / (2 * L))`! -/
theorem shift_pass_of_4corner_tenth {L : ℕ} (hl : 0 < L) (D : ℕ → ℕ) (b : Shift.Run G)
    (hrun : ∃ᶠ p in atTop, ∃ᶠ N in atTop,
      ∃ t : ℕ, 11 ≤ t ∧ 192 * t ≤ L * D N ∧
        3 * (L * D N) ≤ b.t p N ∧ 2 * (b.t p N : ℝ) = b.R p * D N ∧
        2 * Torus.table (b.action p N) ν (4 * t) (4 * t) (4 * t) t -
          Torus.table (b.action p N) ν (4 * t) (4 * t) (4 * t) (2 * t) ≤ 1 / 10) :
    Shift.Pass b.R (b.cost ν) (Real.log (1900 / 96) / (2 * L)) := by
  refine shift_pass_of_subscale_pressure (ν := ν) hl D b
    (hrun.mono fun p hp => hp.mono fun N hN => ?_)
  rcases hN with ⟨t, ht11, hle_LD, hn_LD, he, hPsi⟩
  obtain ⟨H⟩ := Torus.exists_tori (ν := ν) (b.action p N)
  have hpress := (defect_and_pressure_of_4corner_tenth H (by omega) hPsi).2
  exact ⟨192 * t, by omega, hle_LD, hn_LD, he, by linarith⟩

end ContinuumWiring

section FinalBoxesWiring

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group

local instance borelGauge (g : ContinuumTarget.Gauge) : MeasurableSpace g.G := borel g.G
local instance borelSpace (g : ContinuumTarget.Gauge) : BorelSpace g.G := ⟨rfl⟩

/-- Construct a `Torus.Cutoff (Torus.haar g.G)` directly from a `(2*s*t)³ × t` `Ψ < log 2` bound. -/
def cutoff_of_log2_threshold {g : ContinuumTarget.Gauge} (A : Torus.Action g.G)
    {s t n : ℕ} {a x_max : ℝ}
    (ha : 0 < a) (hs : 2 ≤ s) (ht : 3 ≤ t) (hn : 3 * (14 * s ^ 2 * t) ≤ n)
    (hx_pos : 0 < x_max) (hx_lt : x_max < log 2)
    (hcontract : (2 * (s : ℝ) - 1) ^ 3 * (exp x_max - 1) ^ s ≤ (1 / 2 : ℝ) * x_max)
    (hPsi : 2 * Torus.table A (Torus.haar g.G) (2 * s * t) (2 * s * t) (2 * s * t) t -
        Torus.table A (Torus.haar g.G) (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) ≤ x_max) :
    Torus.Cutoff (Torus.haar g.G) where
  A := A
  t := 14 * s ^ 2 * t
  n := n
  a := a
  ha := ha
  ht := ht.trans (Nat.le_mul_of_pos_left t (by nlinarith))
  hn := hn
  test := by
    obtain ⟨H⟩ := Torus.exists_tori (ν := Torus.haar g.G) A
    exact (defect_and_pressure_of_log2_threshold_explicit H hs ht hx_pos hx_lt hcontract hPsi).1

/-- Construct a `Torus.Cutoff (Torus.haar g.G)` directly from the `100×` `(4t)³ × t` (`Ψ ≤ 1/10`) bound. -/
def cutoff_of_4corner_tenth {g : ContinuumTarget.Gauge} (A : Torus.Action g.G)
    {t n : ℕ} {a : ℝ}
    (ha : 0 < a) (ht : 3 ≤ t) (hn : 192 * t ≤ n)
    (hPsi : 2 * Torus.table A (Torus.haar g.G) (4 * t) (4 * t) (4 * t) t -
        Torus.table A (Torus.haar g.G) (4 * t) (4 * t) (4 * t) (2 * t) ≤ 1 / 10) :
    Torus.Cutoff (Torus.haar g.G) where
  A := A
  t := 64 * t
  n := n
  a := a
  ha := ha
  ht := by omega
  hn := by omega
  test := by
    obtain ⟨H⟩ := Torus.exists_tori (ν := Torus.haar g.G) A
    exact (defect_and_pressure_of_4corner_tenth H ht hPsi).1

/-- **Direct Continuum `Final.AtMass` from `Ψ < log 2` Boxes (`final_from_log2_boxes`)**:
Wires a sequence of `Ψ < log 2` boxes directly into `Final.from_boxes Q`, yielding
`∃ m : ℝ, Final.AtMass Q m ∧ log (125 / 98) / τ ≤ m` for every compact simple gauge group! -/
theorem final_from_log2_boxes {g : ContinuumTarget.Gauge} {R : ContinuumTarget.Reference g}
    (Q : ContinuumTarget.Theory R)
    (A : ℕ → Torus.Action g.G) (s t n : ℕ → ℕ) (a x_max : ℕ → ℝ)
    (ha : ∀ k, 0 < a k) (hs : ∀ k, 2 ≤ s k) (ht : ∀ k, 3 ≤ t k)
    (hn : ∀ k, 3 * (14 * (s k) ^ 2 * t k) ≤ n k)
    (hx_pos : ∀ k, 0 < x_max k) (hx_lt : ∀ k, x_max k < log 2)
    (hcontract : ∀ k, (2 * (s k : ℝ) - 1) ^ 3 * (exp (x_max k) - 1) ^ (s k) ≤ (1 / 2 : ℝ) * x_max k)
    (hPsi : ∀ k, 2 * Torus.table (A k) (Torus.haar g.G) (2 * s k * t k) (2 * s k * t k) (2 * s k * t k) (t k) -
        Torus.table (A k) (Torus.haar g.G) (2 * s k * t k) (2 * s k * t k) (2 * s k * t k) (2 * t k) ≤ x_max k)
    {s₀ τ : ℝ}
    (M : Torus.Match Q.sector (Final.tests Q)
      (fun k => cutoff_of_log2_threshold (A k) (ha k) (hs k) (ht k) (hn k) (hx_pos k) (hx_lt k) (hcontract k) (hPsi k))
      s₀ τ) :
    ∃ m : ℝ, Final.AtMass Q m ∧ Real.log (125 / 98) / τ ≤ m :=
  Final.from_boxes Q M

/-- **Direct Continuum `Final.AtMass` from `100×` `(4t)³ × t` (`Ψ ≤ 1/10`) Boxes (`final_from_4corner_boxes`)**:
Wires a sequence of `Ψ ≤ 1 / 10` `(4t)³ × t` boxes directly into `Final.from_boxes Q`! -/
theorem final_from_4corner_boxes {g : ContinuumTarget.Gauge} {R : ContinuumTarget.Reference g}
    (Q : ContinuumTarget.Theory R)
    (A : ℕ → Torus.Action g.G) (t n : ℕ → ℕ) (a : ℕ → ℝ)
    (ha : ∀ k, 0 < a k) (ht : ∀ k, 3 ≤ t k) (hn : ∀ k, 192 * t k ≤ n k)
    (hPsi : ∀ k, 2 * Torus.table (A k) (Torus.haar g.G) (4 * t k) (4 * t k) (4 * t k) (t k) -
        Torus.table (A k) (Torus.haar g.G) (4 * t k) (4 * t k) (4 * t k) (2 * t k) ≤ 1 / 10)
    {s₀ τ : ℝ}
    (M : Torus.Match Q.sector (Final.tests Q)
      (fun k => cutoff_of_4corner_tenth (A k) (ha k) (ht k) (hn k) (hPsi k))
      s₀ τ) :
    ∃ m : ℝ, Final.AtMass Q m ∧ Real.log (125 / 98) / τ ≤ m :=
  Final.from_boxes Q M

end FinalBoxesWiring

end YMMassGap.ScaleAnomaly.ContinuumLog2Wiring
