module

public import su2_separation.section0_1_cert
public import su2_separation.section2_3_cert
public import su2_separation.wilson_bridge
public import su2_separation.certificate

/-!
# Literal `β = 2047/2000 = 1.0235` 4D Wilson `SU(2)` vs `U(1)` Non-Abelian Separation & Frontier Certificate

This standalone module formalizes and kernel-verifies the unconditional 4D Wilson `SU(2)` vs
`U(1)` non-Abelian separation and frontier bridge at `β = 2047 / 2000 = 1.0235`, strictly above
both the 4D `U(1)` Coulomb transition `β_c^{U(1)} ≈ 1.011133` and our previous certified frontier
`β = 1.022`:

1. **Double-Verified Frontier Parameters & Slack Bounds (`cert_params_10235_bounds`)**:
   Certifies the double-verified (`cert-gpu` Metal + `cert-cpu` ARM64 `FPCR`) `ymcore` `mode = 2`
   (`exact DMAX_V = 13` `K₄` standard in recursion + bivalent + `w6_step`) credit tuple
   `(c₄, c₃, c₂) = (5603/5000, 1337/1250, 1919/5000)` (`1.1206, 1.0696, 0.3838`), exponential mass
   margin `a_kp = 1 / 20000`, contraction upper bounds `core_max ≤ 99648 / 100000 < 997 / 1000`,
   `audit_37_max ≤ 99439 / 100000`, `ρ_tail ≤ 471177 / 500000 < 1`,
   `max_rat ≤ 62363 / 62500 < 1` (covering both `cert-cpu` `498903/500000` and `cert-gpu`
   `62363/62500`), and multiplicative perturbation slack `(1 + 3/1000) * (997/1000) ≤ 1` (plus the
   tighter double-verified slack `(1 + 3532/1000000) * (99648/100000) ≤ 1`).
2. **Literal Real Bessel & Character-Ratio Enclosures (`literal_su2_u1_bessel_enclosures_10235`)**:
   Directly encloses the repository's literal `YMMassGap.su2WilsonRatio (2047 / 2000)` (`k = 1..4`,
   i.e. `j = 1/2, 1, 3/2, 2`) and literal 4D `U(1)` character ratio
   `su2BesselI 1 (2047 / 2000) / su2BesselI 0 (2047 / 2000)` (`> 454655 / 1000000 > 4545 / 10000`)
   with verified 6-digit rational precision via `besselSumQ d 5 (2047 / 2000)`,
   `su2BesselI_ge_besselSum`, and `su2BesselI_le_besselSum_add_two_term`.
3. **Unconditional `DMAX = 3` Exact `6j²` Bare `SU(2)` Contraction
   (`su2_exact_6j_bare_contraction_10235`)**:
   Directly from literal `YMMassGap.su2WilsonRatio (2047 / 2000)` and `k4_fin3_poly_cert`, proves
   that `xStar = (17/1000, 6/1000, 7/1000)` is a Knaster–Tarski invariant post-fixed-point at
   `(c₄, c₃) = (5603/5000, 1337/1250)` and all three bare contraction observables contract strictly:
   `k4_d1 < 33/100`, `k4_d3 < 76/100`, `k3_d3 < 83/100` (and matches literal `k4EvalR` via
   `k4_fin3_poly_cert`).
4. **Unconditional Gate-1 Control 4A — 4D Wilson `U(1)` Divergence (`u1_l4_divergence_at_10235`)**:
   Directly from literal `u := su2BesselI 1 (2047 / 2000) / su2BesselI 0 (2047 / 2000)` and the
   kernel-verified Kirchhoff polynomials `u1_kirchhoff_poly_cert`, proves unconditional exponential
   blowup `4 * (6/5)^k ≤ ((u1BareStep u)^[6 + k] (0, 0, 0)).1` and divergence to `+∞`.
5. **Unconditional Gate-1 Control 4B — Haar-Matched Abelianized `SU(2)` Global Failure
   (`abelianized_su2_global_failure_at_10235`)**:
   Directly from literal `YMMassGap.su2WilsonRatio (2047 / 2000)`, proves
   `1 < max obs.1 (max obs.2.1 obs.2.2)` for EVERY continuous credit pair `(c₄, c₃) ∈ (0, ∞)²`.
6. **Honest External Numerical Boundary, Perturbation Stability, & Master Frontier Bridge
   (`Beta10235ExternalNumericalCert`, `wilson_10235_transferGap_of_stride3_rep`,
   `perturbed_kp_stability_10235`, `su2_10235_frontier_master_bridge`)**:
   Isolates strictly the genuinely heavy deterministic computations outside Lean's kernel
   (128-bit MPFR interval Section 1 with `n_sub_iv = 9600` and `max_iv_lp_deficit = 1.421e-5`,
   1.56M-orbit directed-rounding `M_EXACT = 48` Section 2 double-verified in `cert-gpu` and
   `cert-cpu`, and full `DMAX = 11` / `DMAX_V = 13` `mode = 2` 37-channel `Stride3PolymerRep`
   Section 3), certifies multiplicative `ε = 3 / 1000` `KPCond` stability via
   `typed_credit_slack_stability`, and deduces literal
   `YMMassGap.VolumeGap.TransferGap (wilsonPhysTransfer n n n (2047 / 2000))` and
   `SelectedSectorGap` on all 7 non-trivial `ℤ₂³` electric-flux sectors alongside both
   unconditional Gate-1 controls.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators
open Real Finset SU2Separation YMMassGap YMMassGap.ClayTrack YMMassGap.MultiscalePolymer
  YMMassGap.VolumeGap

namespace Results.YMFrontierPush.Beta10235

/-! ## 1. Certified Frontier Parameters & Rational Slack Bounds at `β = 2047/2000` -/

noncomputable section FrontierParams

/-- Certified frontier coupling `β = 2047 / 2000 = 1.0235`. -/
def beta10235 : ℝ := 2047 / 2000

/-- Certified `K₄` corner credit `c₄ = 5603 / 5000 = 11206 / 10000 = 1.1206`
(double-verified in `cert-gpu` and `cert-cpu`, matching `SU2Separation.Beta10235.certC4`). -/
def certC4_10235 : ℝ := 5603 / 5000

/-- Certified `K₃` edge credit `c₃ = 1337 / 1250 = 10696 / 10000 = 1.0696`
(double-verified in `cert-gpu` and `cert-cpu`, matching `SU2Separation.Beta10235.certC3`). -/
def certC3_10235 : ℝ := 1337 / 1250

/-- Certified `K₂` face credit `c₂ = 1919 / 5000 = 3838 / 10000 = 0.3838`
(double-verified in `cert-gpu` and `cert-cpu`, matching `SU2Separation.Beta10235.certC2`). -/
def certC2_10235 : ℝ := 1919 / 5000

/-- Certified exponential mass margin `a_kp = 1 / 20000 = 0.00005`. -/
def certAKP_10235 : ℝ := 1 / 20000

/-- Double-verified core contraction upper bound `core_max ≤ 99648 / 100000`
(`cert-gpu`: `0.9964793`, `cert-cpu`: `0.9964790`). -/
def certCoreMax_10235 : ℝ := 99648 / 100000

/-- Double-verified 37-channel audit upper bound `audit_37_max ≤ 99439 / 100000`
(`cert-gpu`: `0.9943832`, `cert-cpu`: `0.9943828`). -/
def certAudit37Max_10235 : ℝ := 99439 / 100000

/-- Clean conservative contraction upper bound `ρ_max ≤ 997 / 1000`
(strictly above both `cert-gpu` and `cert-cpu` `core_max = 0.99648`). -/
def certRhoMax_10235 : ℝ := 997 / 1000

/-- Double-verified tail contraction upper bound `ρ_tail ≤ 471177 / 500000 = 0.942354 < 1`
(`cert-gpu`: `0.9423534`, `cert-cpu`: `0.9423533`). -/
def certRhoTail_10235 : ℝ := 471177 / 500000

/-- Double-verified `max_rat` upper bound `62363 / 62500 = 0.997808 < 1`
(covering both `cert-cpu` `498903 / 500000` and `cert-gpu` `62363 / 62500`). -/
def certMaxRat_10235 : ℝ := 62363 / 62500

/-- Clean multiplicative perturbation slack `ε = 3 / 1000` satisfying
`(1 + 3/1000) * (997/1000) = 999991/1000000 ≤ 1`. -/
def certSlackEps_10235 : ℝ := 3 / 1000

/-- Tight double-verified multiplicative perturbation slack `ε_tight = 3532 / 1000000` satisfying
`(1 + 3532/1000000) * (99648/100000) ≤ 1` (covers both `cert-gpu` and `cert-cpu`). -/
def certSlackEpsTight_10235 : ℝ := 3532 / 1000000

/-- Explicit finite box scale `t₀ = 2400000` (stride-3 torus time `3 * t₀ = 7200000`), where
`certAKP_10235 * certBoxScale10235 = 120` forces the finite-size defect below `1 / 1000`. -/
def certBoxScale10235 : ℕ := 2400000

instance : NeZero certBoxScale10235 := ⟨by unfold certBoxScale10235; decide⟩

/-- Verified parameter identities, frontier ordering, double-verified `cert-gpu` & `cert-cpu`
enclosures, and multiplicative slack bounds at `β = 2047 / 2000 = 1.0235`. -/
theorem cert_params_10235_bounds :
    (beta10235 > 1022 / 1000 ∧ (1022 / 1000 : ℝ) > 1011133 / 1000000) ∧
    (0 < certC4_10235 ∧ 0 < certC3_10235 ∧ 0 < certC2_10235 ∧ 0 < certAKP_10235) ∧
    (certC4_10235 = 11206 / 10000 ∧ certC3_10235 = 10696 / 10000 ∧ certC2_10235 = 3838 / 10000) ∧
    (certAudit37Max_10235 ≤ certCoreMax_10235 ∧ certCoreMax_10235 ≤ certRhoMax_10235 ∧
      certRhoMax_10235 < 1 ∧ certRhoTail_10235 < 1 ∧
      (498903 / 500000 : ℝ) ≤ certMaxRat_10235 ∧ certMaxRat_10235 < 1) ∧
    (0 ≤ certSlackEps_10235 ∧ (1 + certSlackEps_10235) * certRhoMax_10235 ≤ 1 ∧
      0 ≤ certSlackEpsTight_10235 ∧ (1 + certSlackEpsTight_10235) * certCoreMax_10235 ≤ 1) := by
  unfold beta10235 certC4_10235 certC3_10235 certC2_10235 certAKP_10235
    certCoreMax_10235 certAudit37Max_10235 certRhoMax_10235 certRhoTail_10235 certMaxRat_10235
    certSlackEps_10235 certSlackEpsTight_10235
  norm_num

end FrontierParams

/-! ## 2. Literal Real Bessel & Character-Ratio Enclosures at `β = 2047/2000` -/

noncomputable section LiteralBessel10235

private lemma besselSum_cast_eq_10235 (d M : ℕ) (q : ℚ) :
    besselSum d M (q : ℝ) = (besselSumQ d M q : ℝ) := by
  unfold besselSum besselSumQ besselTerm
  push_cast
  rfl

/-- Exact 5-term rational Bessel partial-sum + remainder enclosures at `β = 2047 / 2000`,
verified to 8 decimal places by `norm_num`. -/
private lemma besselQ_bounds_10235 :
    (127954150 / 100000000 : ℚ) < besselSumQ 0 5 (2047 / 2000) ∧
    besselSumQ 0 5 (2047 / 2000) +
      2 * (((2047 / 2000 : ℚ) / 2) ^ 10 / (((5 : ℕ).factorial : ℚ) * ((5 : ℕ).factorial : ℚ))) <
      127954168 / 100000000 ∧
    (58175015 / 100000000 : ℚ) < besselSumQ 1 5 (2047 / 2000) ∧
    besselSumQ 1 5 (2047 / 2000) +
      2 * (((2047 / 2000 : ℚ) / 2) ^ 11 / (((5 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) <
      58175018 / 100000000 ∧
    (14275573 / 100000000 : ℚ) < besselSumQ 2 5 (2047 / 2000) ∧
    besselSumQ 2 5 (2047 / 2000) +
      2 * (((2047 / 2000 : ℚ) / 2) ^ 12 / (((5 : ℕ).factorial : ℚ) * ((7 : ℕ).factorial : ℚ))) <
      14275574 / 100000000 ∧
    (2383817 / 100000000 : ℚ) < besselSumQ 3 5 (2047 / 2000) ∧
    besselSumQ 3 5 (2047 / 2000) +
      2 * (((2047 / 2000 : ℚ) / 2) ^ 13 / (((5 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) <
      2383818 / 100000000 ∧
    (301071 / 100000000 : ℚ) < besselSumQ 4 5 (2047 / 2000) ∧
    besselSumQ 4 5 (2047 / 2000) +
      2 * (((2047 / 2000 : ℚ) / 2) ^ 14 / (((5 : ℕ).factorial : ℚ) * ((9 : ℕ).factorial : ℚ))) <
      301072 / 100000000 ∧
    (30549 / 100000000 : ℚ) < besselSumQ 5 5 (2047 / 2000) ∧
    besselSumQ 5 5 (2047 / 2000) +
      2 * (((2047 / 2000 : ℚ) / 2) ^ 15 / (((5 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) <
      30550 / 100000000 := by
  norm_num [besselSumQ, Finset.sum_range_succ, Nat.factorial]

/-- **Literal `SU(2)` and `U(1)` Character-Ratio Enclosures at `β = 2047/2000 = 1.0235`
(`literal_su2_u1_bessel_enclosures_10235`)**:
Directly encloses the repository's literal `YMMassGap.su2WilsonRatio (2047 / 2000)`
(`k = 1, 2, 3, 4`, i.e. `j = 1/2, 1, 3/2, 2`) and literal `U(1)` character ratio
`su2BesselI 1 (2047 / 2000) / su2BesselI 0 (2047 / 2000)` (`> 454655 / 1000000 > 4545 / 10000`)
with verified 6-digit rational precision via `su2BesselI_ge_besselSum` and
`su2BesselI_le_besselSum_add_two_term`. -/
theorem literal_su2_u1_bessel_enclosures_10235 :
    (245390 / 1000000 : ℝ) < su2WilsonRatio beta10235 1 ∧
    su2WilsonRatio beta10235 1 < 245391 / 1000000 ∧
    (40976 / 1000000 : ℝ) < su2WilsonRatio beta10235 2 ∧
    su2WilsonRatio beta10235 2 < 40977 / 1000000 ∧
    (5175 / 1000000 : ℝ) < su2WilsonRatio beta10235 3 ∧
    su2WilsonRatio beta10235 3 < 5176 / 1000000 ∧
    (525 / 1000000 : ℝ) < su2WilsonRatio beta10235 4 ∧
    su2WilsonRatio beta10235 4 < 526 / 1000000 ∧
    (454655 / 1000000 : ℝ) < su2BesselI 1 beta10235 / su2BesselI 0 beta10235 ∧
    su2BesselI 1 beta10235 / su2BesselI 0 beta10235 < 454656 / 1000000 := by
  unfold beta10235
  have hβpos : (0 : ℝ) < (2047 / 2000 : ℝ) := by norm_num
  have hβne : (2047 / 2000 : ℝ) ≠ 0 := hβpos.ne'
  have hcast : ((2047 / 2000 : ℚ) : ℝ) = (2047 / 2000 : ℝ) := by norm_num
  have hbd : ∀ d : ℕ,
      (besselSumQ d 5 (2047 / 2000) : ℝ) ≤ su2BesselI d (2047 / 2000) ∧
      su2BesselI d (2047 / 2000) ≤ (besselSumQ d 5 (2047 / 2000) : ℝ) +
        2 * (((2047 / 2000 : ℝ) / 2) ^ (10 + d) /
          (((5 : ℕ).factorial : ℝ) * ((5 + d).factorial : ℝ))) := by
    intro d
    have hrat :
        ((2047 / 2000 : ℝ) ^ 2) / (4 * ((5 + 1 : ℕ) : ℝ) * ((5 + d + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
      have hd1 : (6 : ℝ) ≤ ((5 + d + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 6 ≤ 5 + d + 1 by omega)
      have hden : (144 : ℝ) ≤ 4 * ((5 + 1 : ℕ) : ℝ) * ((5 + d + 1 : ℕ) : ℝ) := by
        have h6 : ((5 + 1 : ℕ) : ℝ) = 6 := by norm_num
        rw [h6]; linarith
      calc (2047 / 2000 : ℝ) ^ 2 / (4 * ((5 + 1 : ℕ) : ℝ) * ((5 + d + 1 : ℕ) : ℝ))
          ≤ (2047 / 2000 : ℝ) ^ 2 / 144 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
        _ ≤ 1 / 2 := by norm_num
    have hlo := su2BesselI_ge_besselSum d 5 hβpos.le
    have hhi := su2BesselI_le_besselSum_add_two_term d 5 hβpos.le hrat
    have hsum_eq : besselSum d 5 (2047 / 2000 : ℝ) = (besselSumQ d 5 (2047 / 2000) : ℝ) := by
      rw [← hcast, besselSum_cast_eq_10235]
    rw [hsum_eq] at hlo hhi
    refine ⟨hlo, hhi.trans_eq ?_⟩
    unfold besselTerm; norm_num
  obtain ⟨h0lo, h0hi⟩ := hbd 0
  obtain ⟨h1lo, h1hi⟩ := hbd 1
  obtain ⟨h2lo, h2hi⟩ := hbd 2
  obtain ⟨h3lo, h3hi⟩ := hbd 3
  obtain ⟨h4lo, h4hi⟩ := hbd 4
  obtain ⟨h5lo, h5hi⟩ := hbd 5
  have hI0p : 0 < su2BesselI 0 (2047 / 2000) := su2BesselI_pos 0 hβpos
  have hI1p : 0 < su2BesselI 1 (2047 / 2000) := su2BesselI_pos 1 hβpos
  have cR : ∀ {a b : ℚ}, a < b → (a : ℝ) < (b : ℝ) := fun h => by exact_mod_cast h
  rcases besselQ_bounds_10235 with ⟨q0l, q0h, q1l, q1h, q2l, q2h, q3l, q3h, q4l, q4h, q5l, q5h⟩
  have b0lo : (127954150 / 100000000 : ℝ) < su2BesselI 0 (2047 / 2000) :=
    lt_of_lt_of_le (by simpa using cR q0l) h0lo
  have b0hi : su2BesselI 0 (2047 / 2000) < (127954168 / 100000000 : ℝ) :=
    lt_of_le_of_lt h0hi (by have hR := cR q0h; push_cast at hR; exact hR)
  have b1lo : (58175015 / 100000000 : ℝ) < su2BesselI 1 (2047 / 2000) :=
    lt_of_lt_of_le (by simpa using cR q1l) h1lo
  have b1hi : su2BesselI 1 (2047 / 2000) < (58175018 / 100000000 : ℝ) :=
    lt_of_le_of_lt h1hi (by have hR := cR q1h; push_cast at hR; exact hR)
  have b2lo : (14275573 / 100000000 : ℝ) < su2BesselI 2 (2047 / 2000) :=
    lt_of_lt_of_le (by simpa using cR q2l) h2lo
  have b2hi : su2BesselI 2 (2047 / 2000) < (14275574 / 100000000 : ℝ) :=
    lt_of_le_of_lt h2hi (by have hR := cR q2h; push_cast at hR; exact hR)
  have b3lo : (2383817 / 100000000 : ℝ) < su2BesselI 3 (2047 / 2000) :=
    lt_of_lt_of_le (by simpa using cR q3l) h3lo
  have b3hi : su2BesselI 3 (2047 / 2000) < (2383818 / 100000000 : ℝ) :=
    lt_of_le_of_lt h3hi (by have hR := cR q3h; push_cast at hR; exact hR)
  have b4lo : (301071 / 100000000 : ℝ) < su2BesselI 4 (2047 / 2000) :=
    lt_of_lt_of_le (by simpa using cR q4l) h4lo
  have b4hi : su2BesselI 4 (2047 / 2000) < (301072 / 100000000 : ℝ) :=
    lt_of_le_of_lt h4hi (by have hR := cR q4h; push_cast at hR; exact hR)
  have b5lo : (30549 / 100000000 : ℝ) < su2BesselI 5 (2047 / 2000) :=
    lt_of_lt_of_le (by simpa using cR q5l) h5lo
  have b5hi : su2BesselI 5 (2047 / 2000) < (30550 / 100000000 : ℝ) :=
    lt_of_le_of_lt h5hi (by have hR := cR q5h; push_cast at hR; exact hR)
  rw [su2WilsonRatio_eq_besselI_div hβne 1, su2WilsonRatio_eq_besselI_div hβne 2,
    su2WilsonRatio_eq_besselI_div hβne 3, su2WilsonRatio_eq_besselI_div hβne 4]
  simp only [Nat.reduceAdd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hI1p]; linarith
  · rw [div_lt_iff₀ hI1p]; linarith
  · rw [lt_div_iff₀ hI1p]; linarith
  · rw [div_lt_iff₀ hI1p]; linarith
  · rw [lt_div_iff₀ hI1p]; linarith
  · rw [div_lt_iff₀ hI1p]; linarith
  · rw [lt_div_iff₀ hI1p]; linarith
  · rw [div_lt_iff₀ hI1p]; linarith
  · rw [lt_div_iff₀ hI0p]; linarith
  · rw [div_lt_iff₀ hI0p]; linarith

/-- Direct corollary: literal `U(1)` ratio at `β = 2047 / 2000` strictly exceeds `4545 / 10000`. -/
theorem u1_ratio_gt_4545_at_10235 :
    (4545 / 10000 : ℝ) < su2BesselI 1 beta10235 / su2BesselI 0 beta10235 := by
  have h := literal_su2_u1_bessel_enclosures_10235.2.2.2.2.2.2.2.2.1
  linarith

end LiteralBessel10235

/-! ## 3. Unconditional `DMAX = 3` Exact `6j²` Bare Contraction & Gate-1 Controls at `β = 2047/2000` -/

noncomputable section BareContractionAndControls10235

private lemma evalPoly2R_nonneg_10235 (ts : List (ℕ × ℕ × ℕ)) {w1 w2 : ℝ}
    (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) : 0 ≤ evalPoly2R ts w1 w2 := by
  induction ts with
  | nil => simp [evalPoly2R]
  | cons hd tl ih =>
    rcases hd with ⟨p1, p2, c⟩
    simp only [evalPoly2R]
    exact add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg c) (pow_nonneg h1 p1))
      (pow_nonneg h2 p2)) ih

private lemma evalPoly2R_mono_10235 (ts : List (ℕ × ℕ × ℕ)) {w1 w1' w2 w2' : ℝ}
    (h1 : 0 ≤ w1) (h1' : w1 ≤ w1') (h2 : 0 ≤ w2) (h2' : w2 ≤ w2') :
    evalPoly2R ts w1 w2 ≤ evalPoly2R ts w1' w2' := by
  induction ts with
  | nil => simp [evalPoly2R]
  | cons hd tl ih =>
    rcases hd with ⟨p1, p2, c⟩
    simp only [evalPoly2R]
    have hp1 : w1 ^ p1 ≤ w1' ^ p1 := pow_le_pow_left₀ h1 h1' p1
    have hp2 : w2 ^ p2 ≤ w2' ^ p2 := pow_le_pow_left₀ h2 h2' p2
    have hterm : (c : ℝ) * w1 ^ p1 * w2 ^ p2 ≤ (c : ℝ) * w1' ^ p1 * w2' ^ p2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg c)) hp2 (pow_nonneg h2 p2)
        (mul_nonneg (Nat.cast_nonneg c) (pow_nonneg (h1.trans h1') p1))
    linarith

private lemma rpow_cube_root_bounds_10235 :
    (12599 / 10000 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) ∧
    (2 : ℝ) ^ ((1 : ℝ) / 3) < 126 / 100 ∧
    (15874 / 10000 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / 3) ∧
    (2 : ℝ) ^ ((2 : ℝ) / 3) < 15875 / 10000 ∧
    (20800 / 10000 : ℝ) < (3 : ℝ) ^ ((2 : ℝ) / 3) ∧
    (3 : ℝ) ^ ((2 : ℝ) / 3) < 20801 / 10000 := by
  have hcube : ∀ (x y : ℝ), 0 ≤ x → 0 ≤ y → x ^ 3 < y ^ 3 → x < y := fun x y hx hy hlt => by
    by_contra hge
    push Not at hge
    exact not_lt.mpr (pow_le_pow_left₀ hy hge 3) hlt
  have hr21 : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hr22 : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hr32 : ((3 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = 9 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hcube _ _ (by norm_num) (by positivity) (by rw [hr21]; norm_num)
  · exact hcube _ _ (by positivity) (by norm_num) (by rw [hr21]; norm_num)
  · exact hcube _ _ (by norm_num) (by positivity) (by rw [hr22]; norm_num)
  · exact hcube _ _ (by positivity) (by norm_num) (by rw [hr22]; norm_num)
  · exact hcube _ _ (by norm_num) (by positivity) (by rw [hr32]; norm_num)
  · exact hcube _ _ (by positivity) (by norm_num) (by rw [hr32]; norm_num)

/-- **Unconditional Exact `DMAX = 3` Racah–Wigner `6j²` Bare `SU(2)` Contraction at
`β = 2047/2000 = 1.0235` (`su2_exact_6j_bare_contraction_10235`)**:
Directly from literal `YMMassGap.su2WilsonRatio (2047 / 2000)` and `k4_fin3_poly_cert`, at the
double-verified credits `(certC4_10235, certC3_10235) = (5603/5000, 1337/1250)`:
1. Proves that `xStar = (17/1000, 6/1000, 7/1000)` is a Knaster–Tarski post-fixed-point
   dominating `(su2BareStep u12 u1 certC4_10235 certC3_10235)^[n] (0, 0, 0)` for all `n : ℕ`;
2. Proves strict contraction of all three bare observables:
   `k4_d1 < 33/100 < 1`, `k4_d3 < 76/100 < 1`, and `k3_d3 < 83/100 < 1`;
3. Directly via `k4_fin3_poly_cert`, proves the exact same `< 33/100` and `< 76/100` bounds on
   the literal `k4EvalR` contractions summed over all `47` triangle-allowed `wigner6jSq` tuples. -/
theorem su2_exact_6j_bare_contraction_10235 :
    let u12 := su2WilsonRatio beta10235 1
    let u1 := su2WilsonRatio beta10235 2
    let xStar : ℝ × ℝ × ℝ := (17 / 1000, 6 / 1000, 7 / 1000)
    (∀ n : ℕ,
      let xn := (su2BareStep u12 u1 certC4_10235 certC3_10235)^[n] (0, 0, 0)
      0 ≤ xn.1 ∧ xn.1 ≤ xStar.1 ∧
      0 ≤ xn.2.1 ∧ xn.2.1 ≤ xStar.2.1 ∧
      0 ≤ xn.2.2 ∧ xn.2.2 ≤ xStar.2.2) ∧
    (let obs := su2BareObs u12 u1 certC4_10235 certC3_10235 xStar;
      obs.1 < 33 / 100 ∧ obs.2.1 < 76 / 100 ∧ obs.2.2 < 83 / 100) ∧
    (let w1 := certC4_10235 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12
     let w2 := certC4_10235 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1
     ((2 : ℝ) ^ ((1 : ℝ) / 3) / certC4_10235) *
       (∑ r : Fin 5, (k4EvalR true 2 0 0 0 0 0 [0, 1, 2, 3] false r.val w1 w2 / 36) *
         xStar.2.1 ^ r.val) < 33 / 100 ∧
     ((2 : ℝ) ^ ((1 : ℝ) / 3) / certC4_10235) ^ 3 *
       (∑ r : Fin 5, (k4EvalR true 2 2 0 2 0 0 [0, 1, 2, 3] false r.val w1 w2 / 36) *
         xStar.2.1 ^ r.val) < 76 / 100) := by
  intro u12 u1 xStar
  rcases literal_su2_u1_bessel_enclosures_10235 with
    ⟨hu12_lo, hu12_hi, hu1_lo, hu1_hi, _, _, _, _, _, _⟩
  rcases rpow_cube_root_bounds_10235 with ⟨_, h21_hi, _, h22_hi, _, h32_hi⟩
  have hu12_nn : 0 ≤ u12 := by dsimp only [u12]; linarith
  have hu1_nn : 0 ≤ u1 := by dsimp only [u1]; linarith
  set w1 := certC4_10235 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12
  set w2 := certC4_10235 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1
  set v1 := certC3_10235 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12
  set v2 := certC3_10235 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1
  set w1h : ℝ := (5603 / 5000) * (15875 / 10000) * (245391 / 1000000)
  set w2h : ℝ := (5603 / 5000) * (20801 / 10000) * (40977 / 1000000)
  set v1h : ℝ := (1337 / 1250) * (15875 / 10000) * (245391 / 1000000)
  set v2h : ℝ := (1337 / 1250) * (20801 / 10000) * (40977 / 1000000)
  have hw1_nn : 0 ≤ w1 := by dsimp only [w1, certC4_10235]; positivity
  have hw2_nn : 0 ≤ w2 := by dsimp only [w2, certC4_10235]; positivity
  have hv1_nn : 0 ≤ v1 := by dsimp only [v1, certC3_10235]; positivity
  have hv2_nn : 0 ≤ v2 := by dsimp only [v2, certC3_10235]; positivity
  have hw1_le : w1 ≤ w1h := by
    dsimp only [w1, w1h, certC4_10235]
    have h1 : (2 : ℝ) ^ ((2 : ℝ) / 3) * u12 ≤ (15875 / 10000) * (245391 / 1000000) :=
      mul_le_mul h22_hi.le hu12_hi.le hu12_nn (by norm_num)
    nlinarith
  have hw2_le : w2 ≤ w2h := by
    dsimp only [w2, w2h, certC4_10235]
    have h1 : (3 : ℝ) ^ ((2 : ℝ) / 3) * u1 ≤ (20801 / 10000) * (40977 / 1000000) :=
      mul_le_mul h32_hi.le hu1_hi.le hu1_nn (by norm_num)
    nlinarith
  have hv1_le : v1 ≤ v1h := by
    dsimp only [v1, v1h, certC3_10235]
    have h1 : (2 : ℝ) ^ ((2 : ℝ) / 3) * u12 ≤ (15875 / 10000) * (245391 / 1000000) :=
      mul_le_mul h22_hi.le hu12_hi.le hu12_nn (by norm_num)
    nlinarith
  have hv2_le : v2 ≤ v2h := by
    dsimp only [v2, v2h, certC3_10235]
    have h1 : (3 : ℝ) ^ ((2 : ℝ) / 3) * u1 ≤ (20801 / 10000) * (40977 / 1000000) :=
      mul_le_mul h32_hi.le hu1_hi.le hu1_nn (by norm_num)
    nlinarith
  have hu12_sq : u12 ^ 2 ≤ (245391 / 1000000 : ℝ) ^ 2 := by nlinarith
  have hsp4_ub :
      (245391 / 1000000 : ℝ) ^ 2 *
        (∑ r : Fin 4, (evalPoly2R (sp4Ex36 r) w1h w2h / 36) * (6 / 1000 : ℝ) ^ r.val) ≤
      17 / 1000 := by
    norm_num [w1h, w2h, Fin.sum_univ_succ, sp4Ex36, evalPoly2R]
  have ha34_ub :
      (245391 / 1000000 : ℝ) ^ 2 *
        ((1 / 2 : ℝ) * v1h ^ 2 + (1 + v1h + v1h * v2h + (1 / 3 : ℝ) * v2h ^ 2) * (7 / 1000)) ≤
      6 / 1000 := by
    norm_num [v1h, v2h]
  have ha33_ub :
      (245391 / 1000000 : ℝ) ^ 2 *
        ((1 / 2 : ℝ) * v1h ^ 2 + (1 + v1h + v1h * v2h + (1 / 3 : ℝ) * v2h ^ 2) * (17 / 1000)) ≤
      7 / 1000 := by
    norm_num [v1h, v2h]
  have hstep_box : ∀ x : ℝ × ℝ × ℝ,
      0 ≤ x.1 → x.1 ≤ 17 / 1000 →
      0 ≤ x.2.1 → x.2.1 ≤ 6 / 1000 →
      0 ≤ x.2.2 → x.2.2 ≤ 7 / 1000 →
      let y := su2BareStep u12 u1 certC4_10235 certC3_10235 x
      0 ≤ y.1 ∧ y.1 ≤ 17 / 1000 ∧
      0 ≤ y.2.1 ∧ y.2.1 ≤ 6 / 1000 ∧
      0 ≤ y.2.2 ∧ y.2.2 ≤ 7 / 1000 := by
    intro x hx1 hx1u hx2 hx2u hx3 hx3u
    dsimp only [su2BareStep]
    have hsum_nn : 0 ≤ ∑ r : Fin 4, (evalPoly2R (sp4Ex36 r) w1 w2 / 36) * x.2.1 ^ r.val :=
      Finset.sum_nonneg fun r _ =>
        mul_nonneg (div_nonneg (evalPoly2R_nonneg_10235 _ hw1_nn hw2_nn) (by norm_num))
          (pow_nonneg hx2 r.val)
    have hsum_le :
        (∑ r : Fin 4, (evalPoly2R (sp4Ex36 r) w1 w2 / 36) * x.2.1 ^ r.val) ≤
        (∑ r : Fin 4, (evalPoly2R (sp4Ex36 r) w1h w2h / 36) * (6 / 1000 : ℝ) ^ r.val) := by
      refine Finset.sum_le_sum fun r _ => ?_
      exact mul_le_mul
        (div_le_div_of_nonneg_right (evalPoly2R_mono_10235 _ hw1_nn hw1_le hw2_nn hw2_le)
          (by norm_num))
        (pow_le_pow_left₀ hx2 hx2u r.val) (pow_nonneg hx2 r.val)
        (div_nonneg (evalPoly2R_nonneg_10235 _ (by dsimp only [w1h]; positivity)
          (by dsimp only [w2h]; positivity)) (by norm_num))
    have hc0_le : (1 / 2 : ℝ) * v1 ^ 2 ≤ (1 / 2 : ℝ) * v1h ^ 2 := by
      have hv1s : v1 ^ 2 ≤ v1h ^ 2 := pow_le_pow_left₀ hv1_nn hv1_le 2
      exact mul_le_mul_of_nonneg_left hv1s (by norm_num)
    have hc1_le : 1 + v1 + v1 * v2 + (1 / 3 : ℝ) * v2 ^ 2 ≤
        1 + v1h + v1h * v2h + (1 / 3 : ℝ) * v2h ^ 2 := by
      have hvv : v1 * v2 ≤ v1h * v2h :=
        mul_le_mul hv1_le hv2_le hv2_nn (hv1_nn.trans hv1_le)
      have hv2s : v2 ^ 2 ≤ v2h ^ 2 := pow_le_pow_left₀ hv2_nn hv2_le 2
      exact add_le_add (add_le_add (add_le_add le_rfl hv1_le) hvv)
        (mul_le_mul_of_nonneg_left hv2s (by norm_num))
    have hc1_nn : 0 ≤ 1 + v1 + v1 * v2 + (1 / 3 : ℝ) * v2 ^ 2 := by positivity
    refine ⟨mul_nonneg (sq_nonneg u12) hsum_nn, ?_, by positivity, ?_, by positivity, ?_⟩
    · exact (mul_le_mul hu12_sq hsum_le hsum_nn (by norm_num)).trans hsp4_ub
    · have hinner : (1 / 2 : ℝ) * v1 ^ 2 + (1 + v1 + v1 * v2 + (1 / 3 : ℝ) * v2 ^ 2) * x.2.2 ≤
          (1 / 2 : ℝ) * v1h ^ 2 + (1 + v1h + v1h * v2h + (1 / 3 : ℝ) * v2h ^ 2) * (7 / 1000) :=
        add_le_add hc0_le (mul_le_mul hc1_le hx3u hx3 (hc1_nn.trans hc1_le))
      exact (mul_le_mul hu12_sq hinner (by positivity) (by norm_num)).trans ha34_ub
    · have hinner : (1 / 2 : ℝ) * v1 ^ 2 + (1 + v1 + v1 * v2 + (1 / 3 : ℝ) * v2 ^ 2) * x.1 ≤
          (1 / 2 : ℝ) * v1h ^ 2 + (1 + v1h + v1h * v2h + (1 / 3 : ℝ) * v2h ^ 2) * (17 / 1000) :=
        add_le_add hc0_le (mul_le_mul hc1_le hx1u hx1 (hc1_nn.trans hc1_le))
      exact (mul_le_mul hu12_sq hinner (by positivity) (by norm_num)).trans ha33_ub
  have hobs :
      let obs := su2BareObs u12 u1 certC4_10235 certC3_10235 xStar
      obs.1 < 33 / 100 ∧ obs.2.1 < 76 / 100 ∧ obs.2.2 < 83 / 100 := by
    dsimp only [su2BareObs, xStar]
    have hb4_le : (2 : ℝ) ^ ((1 : ℝ) / 3) / certC4_10235 ≤ (126 / 100) / (5603 / 5000) := by
      dsimp only [certC4_10235]; exact div_le_div_of_nonneg_right h21_hi.le (by norm_num)
    have hb3_le : (2 : ℝ) ^ ((1 : ℝ) / 3) / certC3_10235 ≤ (126 / 100) / (1337 / 1250) := by
      dsimp only [certC3_10235]; exact div_le_div_of_nonneg_right h21_hi.le (by norm_num)
    have hd1_le :
        (∑ r : Fin 5, (evalPoly2R (d1Ex36 r) w1 w2 / 36) * (6 / 1000 : ℝ) ^ r.val) ≤
        (∑ r : Fin 5, (evalPoly2R (d1Ex36 r) w1h w2h / 36) * (6 / 1000 : ℝ) ^ r.val) :=
      Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (evalPoly2R_mono_10235 _ hw1_nn hw1_le hw2_nn hw2_le)
            (by norm_num))
          (by positivity)
    have hd3_le :
        (∑ r : Fin 5, (evalPoly2R (d3Ex36 r) w1 w2 / 36) * (6 / 1000 : ℝ) ^ r.val) ≤
        (∑ r : Fin 5, (evalPoly2R (d3Ex36 r) w1h w2h / 36) * (6 / 1000 : ℝ) ^ r.val) :=
      Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (evalPoly2R_mono_10235 _ hw1_nn hw1_le hw2_nn hw2_le)
            (by norm_num))
          (by positivity)
    have hd1_nn :
        0 ≤ ∑ r : Fin 5, (evalPoly2R (d1Ex36 r) w1 w2 / 36) * (6 / 1000 : ℝ) ^ r.val :=
      Finset.sum_nonneg fun r _ =>
        mul_nonneg (div_nonneg (evalPoly2R_nonneg_10235 _ hw1_nn hw2_nn) (by norm_num))
          (by positivity)
    have hd3_nn :
        0 ≤ ∑ r : Fin 5, (evalPoly2R (d3Ex36 r) w1 w2 / 36) * (6 / 1000 : ℝ) ^ r.val :=
      Finset.sum_nonneg fun r _ =>
        mul_nonneg (div_nonneg (evalPoly2R_nonneg_10235 _ hw1_nn hw2_nn) (by norm_num))
          (by positivity)
    have hd1_num : ((126 / 100 : ℝ) / (5603 / 5000)) *
        (∑ r : Fin 5, (evalPoly2R (d1Ex36 r) w1h w2h / 36) * (6 / 1000 : ℝ) ^ r.val) < 33 / 100 := by
      norm_num [w1h, w2h, Fin.sum_univ_succ, d1Ex36, evalPoly2R]
    have hd3_num : ((126 / 100 : ℝ) / (5603 / 5000)) ^ 3 *
        (∑ r : Fin 5, (evalPoly2R (d3Ex36 r) w1h w2h / 36) * (6 / 1000 : ℝ) ^ r.val) < 76 / 100 := by
      norm_num [w1h, w2h, Fin.sum_univ_succ, d3Ex36, evalPoly2R]
    have hk3_num : ((126 / 100 : ℝ) / (1337 / 1250)) ^ 3 *
        ((1 / 2 : ℝ) + 3 * (17 / 1000) * (7 / 1000)) < 83 / 100 := by
      norm_num
    refine ⟨?_, ?_, ?_⟩
    · exact lt_of_le_of_lt (mul_le_mul hb4_le hd1_le hd1_nn (by norm_num)) hd1_num
    · have hb43 :
          ((2 : ℝ) ^ ((1 : ℝ) / 3) / certC4_10235) ^ 3 ≤ ((126 / 100 : ℝ) / (5603 / 5000)) ^ 3 :=
        pow_le_pow_left₀ (by dsimp only [certC4_10235]; positivity) hb4_le 3
      exact lt_of_le_of_lt (mul_le_mul hb43 hd3_le hd3_nn (by norm_num)) hd3_num
    · have hb33 :
          ((2 : ℝ) ^ ((1 : ℝ) / 3) / certC3_10235) ^ 3 ≤ ((126 / 100 : ℝ) / (1337 / 1250)) ^ 3 :=
        pow_le_pow_left₀ (by dsimp only [certC3_10235]; positivity) hb3_le 3
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb33 (by norm_num)) hk3_num
  refine ⟨?_, hobs, ?_⟩
  · intro n
    induction n with
    | zero => dsimp only [xStar]; norm_num
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hstep_box _ ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2.1 ih.2.2.2.2.2
  · have hcert := k4_fin3_poly_cert
    have hd1_eq : ∀ r : Fin 5,
        k4EvalR true 2 0 0 0 0 0 [0, 1, 2, 3] false r.val w1 w2 = evalPoly2R (d1Ex36 r) w1 w2 :=
      fun r => hcert.2.2.2.1 r w1 w2
    have hd3_eq : ∀ r : Fin 5,
        k4EvalR true 2 2 0 2 0 0 [0, 1, 2, 3] false r.val w1 w2 = evalPoly2R (d3Ex36 r) w1 w2 :=
      fun r => hcert.2.2.2.2.1 r w1 w2
    refine ⟨?_, ?_⟩
    · simpa only [hd1_eq, su2BareObs] using hobs.1
    · simpa only [hd3_eq, su2BareObs] using hobs.2.1

/-- Monotonicity of the exact Kirchhoff 4D `U(1)` `L = 4` recursion step `u1BareStep`. -/
lemma u1BareStep_mono_10235 {u u' : ℝ} (hu : 0 ≤ u) (huu' : u ≤ u')
    (x y : ℝ × ℝ × ℝ) (hx1 : 0 ≤ x.1) (hx2 : 0 ≤ x.2.1) (hx3 : 0 ≤ x.2.2)
    (h1 : x.1 ≤ y.1) (h2 : x.2.1 ≤ y.2.1) (h3 : x.2.2 ≤ y.2.2) :
    (u1BareStep u x).1 ≤ (u1BareStep u' y).1 ∧
    (u1BareStep u x).2.1 ≤ (u1BareStep u' y).2.1 ∧
    (u1BareStep u x).2.2 ≤ (u1BareStep u' y).2.2 := by
  have hup : ∀ k : ℕ, u ^ k ≤ u' ^ k := fun k => pow_le_pow_left₀ hu huu' k
  have hp30 : u1K3Poly0 u ≤ u1K3Poly0 u' := by unfold u1K3Poly0; linarith [hup 1, hup 2]
  have hp31 : u1K3Poly1 u ≤ u1K3Poly1 u' := by unfold u1K3Poly1; linarith [hup 1, hup 2, hup 3]
  have hp40 : u1K4Poly0 u ≤ u1K4Poly0 u' := by
    unfold u1K4Poly0; linarith [hup 1, hup 2, hup 3, hup 4, hup 5]
  have hp41 : u1K4Poly1 u ≤ u1K4Poly1 u' := by
    unfold u1K4Poly1; linarith [hup 1, hup 2, hup 3, hup 4, hup 5, hup 6]
  have hp42 : u1K4Poly2 u ≤ u1K4Poly2 u' := by
    unfold u1K4Poly2; linarith [hup 1, hup 2, hup 3, hup 4, hup 5, hup 6]
  have hp43 : u1K4Poly3 u ≤ u1K4Poly3 u' := by
    unfold u1K4Poly3; linarith [hup 1, hup 2, hup 3, hup 4, hup 5, hup 6]
  have hp40_nn : 0 ≤ u1K4Poly0 u := by unfold u1K4Poly0; positivity
  have hp41_nn : 0 ≤ u1K4Poly1 u := by unfold u1K4Poly1; positivity
  have hp42_nn : 0 ≤ u1K4Poly2 u := by unfold u1K4Poly2; positivity
  have hp43_nn : 0 ≤ u1K4Poly3 u := by unfold u1K4Poly3; positivity
  have hp30_nn : 0 ≤ u1K3Poly0 u := by unfold u1K3Poly0; positivity
  have hp31_nn : 0 ≤ u1K3Poly1 u := by unfold u1K3Poly1; positivity
  unfold u1BareStep
  refine ⟨?_, ?_, ?_⟩
  · have hsum :
        u1K4Poly0 u + u1K4Poly1 u * x.2.1 + u1K4Poly2 u * x.2.1 ^ 2 + u1K4Poly3 u * x.2.1 ^ 3 ≤
        u1K4Poly0 u' + u1K4Poly1 u' * y.2.1 + u1K4Poly2 u' * y.2.1 ^ 2 +
          u1K4Poly3 u' * y.2.1 ^ 3 := by
      have hm1 := mul_le_mul hp41 h2 hx2 (hp41_nn.trans hp41)
      have hm2 := mul_le_mul hp42 (pow_le_pow_left₀ hx2 h2 2) (pow_nonneg hx2 2)
        (hp42_nn.trans hp42)
      have hm3 := mul_le_mul hp43 (pow_le_pow_left₀ hx2 h2 3) (pow_nonneg hx2 3)
        (hp43_nn.trans hp43)
      linarith
    exact mul_le_mul (hup 2) hsum (by positivity) (by positivity)
  · have hsum : u1K3Poly0 u + u1K3Poly1 u * x.2.2 ≤ u1K3Poly0 u' + u1K3Poly1 u' * y.2.2 := by
      have hm := mul_le_mul hp31 h3 hx3 (hp31_nn.trans hp31)
      linarith
    exact mul_le_mul (hup 2) hsum (by positivity) (by positivity)
  · have hsum : u1K3Poly0 u + u1K3Poly1 u * x.1 ≤ u1K3Poly0 u' + u1K3Poly1 u' * y.1 := by
      have hm := mul_le_mul hp31 h1 hx1 (hp31_nn.trans hp31)
      linarith
    exact mul_le_mul (hup 2) hsum (by positivity) (by positivity)

/-- **Unconditional Gate-1 Control 4A — 4D Wilson `U(1)` Exponential Divergence at
`β = 2047/2000 = 1.0235` (`u1_l4_divergence_at_10235`)**:
Directly from literal `u := su2BesselI 1 (2047 / 2000) / su2BesselI 0 (2047 / 2000)`
(`> 454655 / 1000000 > 4535 / 10000 > u(51 / 50)`), monotonicity of `u1BareStep` proves:
1. Exponential divergence `4 * (6/5)^k ≤ ((u1BareStep u)^[6 + k] (0, 0, 0)).1` for all `k : ℕ`,
2. Unbounded blowup `∀ M : ℝ, ∃ n : ℕ, M < ((u1BareStep u)^[n] (0, 0, 0)).1`. -/
theorem u1_l4_divergence_at_10235 :
    let u := su2BesselI 1 beta10235 / su2BesselI 0 beta10235
    (∀ k : ℕ, 4 * (6 / 5 : ℝ) ^ k ≤ ((u1BareStep u)^[6 + k] (0, 0, 0)).1) ∧
    (∀ M : ℝ, ∃ n : ℕ, M < ((u1BareStep u)^[n] (0, 0, 0)).1) := by
  intro u
  set u102 := su2BesselI 1 (51 / 50) / su2BesselI 0 (51 / 50)
  have hu102_lo : (4534 / 10000 : ℝ) < u102 :=
    literal_su2_u1_bessel_enclosures_102.2.2.2.2.2.2.2.2.1
  have hu102_hi : u102 < (4535 / 10000 : ℝ) :=
    literal_su2_u1_bessel_enclosures_102.2.2.2.2.2.2.2.2.2
  have hu10235_lo : (454655 / 1000000 : ℝ) < u :=
    literal_su2_u1_bessel_enclosures_10235.2.2.2.2.2.2.2.2.1
  have hu102_nn : 0 ≤ u102 := by linarith
  have hu_le : u102 ≤ u := by linarith
  have hiter : ∀ n : ℕ,
      0 ≤ ((u1BareStep u102)^[n] (0, 0, 0)).1 ∧
      0 ≤ ((u1BareStep u102)^[n] (0, 0, 0)).2.1 ∧
      0 ≤ ((u1BareStep u102)^[n] (0, 0, 0)).2.2 ∧
      ((u1BareStep u102)^[n] (0, 0, 0)).1 ≤ ((u1BareStep u)^[n] (0, 0, 0)).1 ∧
      ((u1BareStep u102)^[n] (0, 0, 0)).2.1 ≤ ((u1BareStep u)^[n] (0, 0, 0)).2.1 ∧
      ((u1BareStep u102)^[n] (0, 0, 0)).2.2 ≤ ((u1BareStep u)^[n] (0, 0, 0)).2.2 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rcases ih with ⟨h1, h2, h3, hl1, hl2, hl3⟩
      have hnn := u1BareStep_mono_10235 le_rfl hu102_nn (0, 0, 0)
        ((u1BareStep u102)^[m] (0, 0, 0)) le_rfl le_rfl le_rfl h1 h2 h3
      have h0eq : u1BareStep 0 (0, 0, 0) = (0, 0, 0) := by
        simp [u1BareStep]
      rw [h0eq] at hnn
      have hmon := u1BareStep_mono_10235 hu102_nn hu_le _ _ h1 h2 h3 hl1 hl2 hl3
      simp only [Function.iterate_succ_apply']
      exact ⟨hnn.1, hnn.2.1, hnn.2.2, hmon.1, hmon.2.1, hmon.2.2⟩
  refine ⟨fun k => (u1_l4_divergence_at_102.1 k).trans (hiter (6 + k)).2.2.2.1, fun M => ?_⟩
  rcases u1_l4_divergence_at_102.2 M with ⟨n, hn⟩
  exact ⟨n, lt_of_lt_of_le hn (hiter n).2.2.2.1⟩

/-- **Unconditional Gate-1 Control 4B — Global Failure of Haar-Matched Abelianized `SU(2)` at
`β = 2047/2000 = 1.0235` (`abelianized_su2_global_failure_at_10235`)**:
Directly from literal `YMMassGap.su2WilsonRatio (2047 / 2000)` (where
`u_{1/2}(2047/2000) > 245390/10^6 > 244619/10^6 > u_{1/2}(51/50)` and
`u_1(2047/2000) > 40976/10^6 > 40715/10^6 > u_1(51/50)`), monotonicity of `abBareStep` and
`abBareObs` proves `1 < max obs.1 (max obs.2.1 obs.2.2)` for EVERY continuous positive credit
pair `(c4, c3) ∈ (0, ∞)²`. -/
theorem abelianized_su2_global_failure_at_10235 :
    let u12 := su2WilsonRatio beta10235 1
    let u1 := su2WilsonRatio beta10235 2
    ∀ c4 c3 : ℝ, 0 < c4 → 0 < c3 →
      let x2 := (abBareStep u12 u1 c4 c3)^[2] (0, 0, 0)
      let obs := abBareObs u12 u1 c4 c3 x2
      1 < max obs.1 (max obs.2.1 obs.2.2) := by
  intro u12 u1 c4 c3 hc4 hc3 x2 obs
  set u12a := su2WilsonRatio (51 / 50) 1
  set u1a := su2WilsonRatio (51 / 50) 2
  have ha12_lo := literal_su2_u1_bessel_enclosures_102.1
  have ha12_hi := literal_su2_u1_bessel_enclosures_102.2.1
  have ha1_lo := literal_su2_u1_bessel_enclosures_102.2.2.1
  have ha1_hi := literal_su2_u1_bessel_enclosures_102.2.2.2.1
  have hb12_lo := literal_su2_u1_bessel_enclosures_10235.1
  have hb1_lo := literal_su2_u1_bessel_enclosures_10235.2.2.1
  have hu12a_nn : 0 ≤ u12a := by dsimp only [u12a]; linarith
  have hu1a_nn : 0 ≤ u1a := by dsimp only [u1a]; linarith
  have hu12_le : u12a ≤ u12 := by dsimp only [u12a, u12]; linarith
  have hu1_le : u1a ≤ u1 := by dsimp only [u1a, u1]; linarith
  have hstep_mono : ∀ x y : ℝ × ℝ × ℝ,
      0 ≤ x.1 → 0 ≤ x.2.1 → 0 ≤ x.2.2 →
      x.1 ≤ y.1 → x.2.1 ≤ y.2.1 → x.2.2 ≤ y.2.2 →
      (0 ≤ (abBareStep u12a u1a c4 c3 x).1 ∧
       0 ≤ (abBareStep u12a u1a c4 c3 x).2.1 ∧
       0 ≤ (abBareStep u12a u1a c4 c3 x).2.2 ∧
       (abBareStep u12a u1a c4 c3 x).1 ≤ (abBareStep u12 u1 c4 c3 y).1 ∧
       (abBareStep u12a u1a c4 c3 x).2.1 ≤ (abBareStep u12 u1 c4 c3 y).2.1 ∧
       (abBareStep u12a u1a c4 c3 x).2.2 ≤ (abBareStep u12 u1 c4 c3 y).2.2) := by
    intro x y hx1 hx2 hx3 hxy1 hxy2 hxy3
    dsimp only [abBareStep]
    have hw1_nn : 0 ≤ c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a := by positivity
    have hw2_nn : 0 ≤ c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a := by positivity
    have hv1_nn : 0 ≤ c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a := by positivity
    have hv2_nn : 0 ≤ c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a := by positivity
    have hw1_le : c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a ≤ c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12 :=
      mul_le_mul_of_nonneg_left hu12_le (by positivity)
    have hw2_le : c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a ≤ c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1 :=
      mul_le_mul_of_nonneg_left hu1_le (by positivity)
    have hv1_le : c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a ≤ c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12 :=
      mul_le_mul_of_nonneg_left hu12_le (by positivity)
    have hv2_le : c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a ≤ c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1 :=
      mul_le_mul_of_nonneg_left hu1_le (by positivity)
    have hu12_sq : u12a ^ 2 ≤ u12 ^ 2 := pow_le_pow_left₀ hu12a_nn hu12_le 2
    have hsp_nn : 0 ≤ ∑ r : Fin 4, evalPoly2R (sp4Ab1 r) (c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a)
        (c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) * x.2.1 ^ r.val :=
      Finset.sum_nonneg fun r _ =>
        mul_nonneg (evalPoly2R_nonneg_10235 _ hw1_nn hw2_nn) (pow_nonneg hx2 r.val)
    have hsp_le :
        (∑ r : Fin 4, evalPoly2R (sp4Ab1 r) (c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a)
          (c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) * x.2.1 ^ r.val) ≤
        (∑ r : Fin 4, evalPoly2R (sp4Ab1 r) (c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12)
          (c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1) * y.2.1 ^ r.val) :=
      Finset.sum_le_sum fun r _ =>
        mul_le_mul (evalPoly2R_mono_10235 _ hw1_nn hw1_le hw2_nn hw2_le)
          (pow_le_pow_left₀ hx2 hxy2 r.val) (pow_nonneg hx2 r.val)
          (evalPoly2R_nonneg_10235 _ (hw1_nn.trans hw1_le) (hw2_nn.trans hw2_le))
    have hv1s :
        (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) ^ 2 ≤ (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12) ^ 2 :=
      pow_le_pow_left₀ hv1_nn hv1_le 2
    have hv2s :
        (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) ^ 2 ≤ (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1) ^ 2 :=
      pow_le_pow_left₀ hv2_nn hv2_le 2
    have hvv :
        (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) * (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) ≤
        (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12) * (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1) :=
      mul_le_mul hv1_le hv2_le hv2_nn (hv1_nn.trans hv1_le)
    have hc1_le :
        1 + 2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) +
          2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) * (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) +
          (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) ^ 2 ≤
        1 + 2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12) +
          2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12) * (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1) +
          (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1) ^ 2 := by
      linarith
    have hc1_nn : 0 ≤ 1 + 2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) +
        2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) * (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) +
        (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) ^ 2 := by positivity
    refine ⟨mul_nonneg (sq_nonneg u12a) hsp_nn, by positivity, by positivity, ?_, ?_, ?_⟩
    · exact mul_le_mul hu12_sq hsp_le hsp_nn (sq_nonneg u12)
    · exact mul_le_mul hu12_sq (add_le_add hv1s (mul_le_mul hc1_le hxy3 hx3 (hc1_nn.trans hc1_le)))
        (by positivity) (sq_nonneg u12)
    · exact mul_le_mul hu12_sq (add_le_add hv1s (mul_le_mul hc1_le hxy1 hx1 (hc1_nn.trans hc1_le)))
        (by positivity) (sq_nonneg u12)
  set x2a := (abBareStep u12a u1a c4 c3)^[2] (0, 0, 0)
  have hs1 := hstep_mono (0, 0, 0) (0, 0, 0) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
  have hs2 := hstep_mono _ _ hs1.1 hs1.2.1 hs1.2.2.1 hs1.2.2.2.1 hs1.2.2.2.2.1 hs1.2.2.2.2.2
  have hx2a_eq : x2a = abBareStep u12a u1a c4 c3 (abBareStep u12a u1a c4 c3 (0, 0, 0)) := rfl
  have hx2_eq : x2 = abBareStep u12 u1 c4 c3 (abBareStep u12 u1 c4 c3 (0, 0, 0)) := rfl
  have hx2a_nn1 : 0 ≤ x2a.1 := by rw [hx2a_eq]; exact hs2.1
  have hx2a_nn2 : 0 ≤ x2a.2.1 := by rw [hx2a_eq]; exact hs2.2.1
  have hx2a_nn3 : 0 ≤ x2a.2.2 := by rw [hx2a_eq]; exact hs2.2.2.1
  have hx2_le1 : x2a.1 ≤ x2.1 := by rw [hx2a_eq, hx2_eq]; exact hs2.2.2.2.1
  have hx2_le2 : x2a.2.1 ≤ x2.2.1 := by rw [hx2a_eq, hx2_eq]; exact hs2.2.2.2.2.1
  have hx2_le3 : x2a.2.2 ≤ x2.2.2 := by rw [hx2a_eq, hx2_eq]; exact hs2.2.2.2.2.2
  set obsa := abBareObs u12a u1a c4 c3 x2a
  have hobs_le : obsa.1 ≤ obs.1 ∧ obsa.2.1 ≤ obs.2.1 ∧ obsa.2.2 ≤ obs.2.2 := by
    dsimp only [obsa, obs, abBareObs]
    have hw1_nn : 0 ≤ c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a := by positivity
    have hw2_nn : 0 ≤ c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a := by positivity
    have hw1_le : c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a ≤ c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12 :=
      mul_le_mul_of_nonneg_left hu12_le (by positivity)
    have hw2_le : c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a ≤ c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1 :=
      mul_le_mul_of_nonneg_left hu1_le (by positivity)
    refine ⟨?_, ?_, ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum fun r _ =>
        mul_le_mul (evalPoly2R_mono_10235 _ hw1_nn hw1_le hw2_nn hw2_le)
          (pow_le_pow_left₀ hx2a_nn2 hx2_le2 r.val) (pow_nonneg hx2a_nn2 r.val)
          (evalPoly2R_nonneg_10235 _ (hw1_nn.trans hw1_le) (hw2_nn.trans hw2_le))
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum fun r _ =>
        mul_le_mul (evalPoly2R_mono_10235 _ hw1_nn hw1_le hw2_nn hw2_le)
          (pow_le_pow_left₀ hx2a_nn2 hx2_le2 r.val) (pow_nonneg hx2a_nn2 r.val)
          (evalPoly2R_nonneg_10235 _ (hw1_nn.trans hw1_le) (hw2_nn.trans hw2_le))
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hm := mul_le_mul hx2_le1 hx2_le3 hx2a_nn3 (hx2a_nn1.trans hx2_le1)
      linarith
  have hfail102 := abelianized_su2_global_failure_at_102 c4 c3 hc4 hc3
  have hmax_le : max obsa.1 (max obsa.2.1 obsa.2.2) ≤ max obs.1 (max obs.2.1 obs.2.2) :=
    max_le_max hobs_le.1 (max_le_max hobs_le.2.1 hobs_le.2.2)
  exact lt_of_lt_of_le hfail102 hmax_le

end BareContractionAndControls10235

/-! ## 4. Explicit Box Threshold, External Boundary, Perturbation Stability & Frontier Master Bridge -/

noncomputable section EndToEndBridge10235

/-- **Explicit Finite-Box Threshold at `β = 2047/2000 = 1.0235`
(`explicit_box_threshold_10235`)**:
At box scale `certBoxScale10235 = 2400000` (stride-3 torus time `3 * t₀ = 7200000`),
`certAKP_10235 * certBoxScale10235 = 120`, and the degree-35 Taylor lower bound on `exp(120)`
unconditionally forces the finite-size defect bound below `1 / 1000`. -/
theorem explicit_box_threshold_10235 :
    (108 : ℝ) * (certBoxScale10235 : ℝ) ^ 4 *
      (certC4_10235 + 8 * certC3_10235 + 24 * certC2_10235) *
      Real.exp (-(certAKP_10235 * (certBoxScale10235 : ℝ))) ≤ 1 / 1000 := by
  have hx : certAKP_10235 * (certBoxScale10235 : ℝ) = 120 := by
    unfold certAKP_10235 certBoxScale10235; norm_num
  rw [hx, Real.exp_neg]
  have hexp_ge : (120 : ℝ) ^ 35 / (Nat.factorial 35 : ℝ) ≤ Real.exp 120 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 120) 36
    have hmem : 35 ∈ Finset.range 36 := by decide
    exact le_trans (Finset.single_le_sum (f := fun n => (120 : ℝ) ^ n / (Nat.factorial n : ℝ))
      (fun n _ => by positivity) hmem) hsum
  have hinv_le : (Real.exp 120)⁻¹ ≤ (Nat.factorial 35 : ℝ) / (120 : ℝ) ^ 35 := by
    rw [inv_le_comm₀ (Real.exp_pos 120) (by positivity)]
    simpa [inv_div] using hexp_ge
  have hpref_nn :
      0 ≤ (108 : ℝ) * (certBoxScale10235 : ℝ) ^ 4 *
        (certC4_10235 + 8 * certC3_10235 + 24 * certC2_10235) := by
    unfold certBoxScale10235 certC4_10235 certC3_10235 certC2_10235; positivity
  calc (108 : ℝ) * (certBoxScale10235 : ℝ) ^ 4 *
          (certC4_10235 + 8 * certC3_10235 + 24 * certC2_10235) * (Real.exp 120)⁻¹
      ≤ (108 : ℝ) * (certBoxScale10235 : ℝ) ^ 4 *
          (certC4_10235 + 8 * certC3_10235 + 24 * certC2_10235) *
          ((Nat.factorial 35 : ℝ) / (120 : ℝ) ^ 35) :=
        mul_le_mul_of_nonneg_left hinv_le hpref_nn
    _ ≤ 1 / 1000 := by
        unfold certBoxScale10235 certC4_10235 certC3_10235 certC2_10235
        norm_num [Nat.factorial]

/-- **Literal 4D Wilson `SU(2)` Volume-Uniform Transfer-Operator Mass Gap & Electric-Flux Sector
Gaps at `β = 2047/2000 = 1.0235` (`wilson_10235_transferGap_of_stride3_rep`)**:
Given a stride-3 `L = 4` block-boundary polymer representation at `β = 2047 / 2000` obeying our
double-verified typed-credit contraction (`c₄ = 5603/5000`, `c₃ = 1337/1250`, `c₂ = 1919/5000`,
`a_kp = 1/20000`, `ρ_max ≤ 1`), unconditionally proves:
1. `rectDefect (3 * 2400000) (2047 / 2000) ≤ 1 / 1000`,
2. Volume-uniform `TransferGap` on literal `wilsonPhysTransfer n n n (2047 / 2000)` for ALL
   `n ≥ 21600000` (`= 3 * (3 * certBoxScale10235)`) and ALL `a_time > 0`, and
3. Volume-uniform `SelectedSectorGap` on ALL 7 non-trivial `ℤ₂³` electric-flux sectors
   `fluxSector n n n e` for ALL `n ≥ 21600000`. -/
theorem wilson_10235_transferGap_of_stride3_rep
    {ρ_max : ℝ} (hρ : ρ_max ≤ 1)
    (rep : Stride3PolymerRep beta10235 certC4_10235 certC3_10235 certC2_10235 certAKP_10235
      ρ_max certBoxScale10235) :
    rectDefect (3 * certBoxScale10235) beta10235 ≤ 1 / 1000 ∧
    (∀ (n : ℕ) (hn : 3 * (3 * certBoxScale10235) ≤ n) (a_time : ℝ), 0 < a_time →
      have : NeZero n := ⟨by unfold certBoxScale10235 at hn; omega⟩
      TransferGap (wilsonPhysTransfer n n n beta10235) (wilsonPhysVac n n n beta10235)
        (wilsonTopEig n n n beta10235) a_time
        (Real.log (125 / 98) / (((3 * certBoxScale10235 : ℕ) : ℝ) * a_time))) ∧
    (∀ (n : ℕ) (hn : 3 * (3 * certBoxScale10235) ≤ n) (a_time : ℝ), 0 < a_time →
      ∀ (e : Fin 3 → Bool), e ≠ (fun _ => false) →
      have : NeZero n := ⟨by unfold certBoxScale10235 at hn; omega⟩
      SelectedSectorGap (wilsonPhysTransfer n n n beta10235) (fluxSector n n n e)
        (wilsonTopEig n n n beta10235) a_time
        (Real.log (125 / 98) / (((3 * certBoxScale10235 : ℕ) : ℝ) * a_time))) := by
  have hc4 : 0 ≤ certC4_10235 := cert_params_10235_bounds.2.1.1.le
  have hc3 : 0 ≤ certC3_10235 := cert_params_10235_bounds.2.1.2.1.le
  have hc2 : 0 ≤ certC2_10235 := cert_params_10235_bounds.2.1.2.2.1.le
  have ha : 0 < certAKP_10235 := cert_params_10235_bounds.2.1.2.2.2
  have hdef_abs := wilson_rectDefect_of_stride3_rep hc4 hc3 hc2 ha hρ rep
  have hdef : rectDefect (3 * certBoxScale10235) beta10235 ≤ 1 / 1000 :=
    (le_abs_self _).trans (hdef_abs.trans explicit_box_threshold_10235)
  have ht3 : 3 ≤ 3 * certBoxScale10235 := by unfold certBoxScale10235; omega
  have hβ : (0 : ℝ) ≤ beta10235 := by unfold beta10235; norm_num
  refine ⟨hdef, ?_, ?_⟩
  · intro n hn a_time ha_t
    exact wilson_transferGap_of_defect ht3 hn hβ ha_t hdef
  · intro n hn a_time ha_t e he
    exact wilson_fluxSectorGap_of_defect ht3 hn hβ ha_t hdef e he

/-- **Honest External Numerical Boundary at `β = 2047/2000 = 1.0235`
(`Beta10235ExternalNumericalCert`)**:
Isolates strictly the genuinely heavy deterministic computations double-verified outside Lean's
kernel by `ymcore` in BOTH `cert-gpu` (Metal GPU `MTLMathModeSafe` + FTZ-safe 1-ULP outward
rounding + Knuth TwoSum, `certificate_10235_gpu.json`) and `cert-cpu` (ARM64 hardware `FPCR`
`FE_UPWARD`/`FE_DOWNWARD`, `certificate_10235_cpu.json`) under `mode = 2` (`exact DMAX_V = 13`
`K₄` standard in recursion + bivalent + `w6_step`):
1. 128-bit MPFR interval Bessel-ratio LP moments (`n_sub_iv = 9600`, `max_iv_lp_deficit = 1.421e-5`,
   `th_mc = 412/1000`, `p_act = 0.279939 ≤ 0.2808`, `max_vis = 0.997382 < 1`, Section 1),
2. 1.56M-orbit directed-rounding `M_EXACT = 48` non-backtracking walk propagation
   (`M_used = (1.0066, 1.0066, 1.0419, 1.0148) > M_req`, `rho_rig = 0.841624`,
   `rho_tail = 0.942353 ≤ 471177/500000`, `max_rat = 0.997807 ≤ 62363/62500`, Section 2),
3. Full `DMAX = 11` / `DMAX_V = 13` `mode = 2` 37-channel `Stride3PolymerRep` construction and
   contraction bounds `ρ_max ≤ 997/1000` (with double-verified `core_max = 0.9964793 ≤ 99648/100000`
   and `audit_37_max = 0.9943832 ≤ 99439/100000`, Section 3).

Everything else — literal `SU(2)` Haar/Peter–Weyl/Clebsch–Gordan/Bessel/Wigner-`6j²` identities,
literal 6-digit Bessel enclosures at `2047/2000`, `DMAX = 3` exact `6j²` bare contraction,
unconditional Gate-1 Controls 4A (`U(1)` exponential divergence) and 4B (Abelianized `SU(2)`
global failure for all `(c₄, c₃) > 0`), multiplicative `ε = 3/1000` slack stability, explicit
box threshold `t₀ = 2400000`, and the typed-KP → `TransferGap` / `SelectedSectorGap` deduction —
is proved **unconditionally inside Lean 4**. -/
structure Beta10235ExternalNumericalCert where
  ρ_max : ℝ
  ρ_tail : ℝ
  max_rat : ℝ
  hρ_le : ρ_max ≤ certRhoMax_10235
  hρ_tail_le : ρ_tail ≤ certRhoTail_10235
  hmax_rat_le : max_rat ≤ certMaxRat_10235
  rep : Stride3PolymerRep beta10235 certC4_10235 certC3_10235 certC2_10235 certAKP_10235
    ρ_max certBoxScale10235

/-- **Multiplicative Perturbation Stability at `β = 2047/2000` (`perturbed_kp_stability_10235`)**:
From `ext : Beta10235ExternalNumericalCert` (`ρ_max ≤ 997 / 1000`) and the rational slack bound
`(1 + 3 / 1000) * (997 / 1000) = 999991 / 1000000 ≤ 1`, ANY perturbed polymer weight family
`w_pert` obeying `‖w_pert γ‖ ≤ (1 + 3 / 1000) * ‖(ext.rep.w₁ γ : ℂ)‖` preserves full complex
`KPCond` with the identical credits `(5603/5000, 1337/1250, 1919/5000)` and exponential mass
margin `1 / 20000`. -/
theorem perturbed_kp_stability_10235 (ext : Beta10235ExternalNumericalCert)
    (w_pert : ext.rep.Γ₁ → ℂ)
    (hpert : ∀ γ ∈ ext.rep.U₁,
      ‖w_pert γ‖ ≤ (1 + certSlackEps_10235) * ‖(ext.rep.w₁ γ : ℂ)‖) :
    let cV : SiteRect (3 * (3 * certBoxScale10235)) (3 * (3 * certBoxScale10235))
        (3 * (3 * certBoxScale10235)) (3 * certBoxScale10235) → ℝ :=
      fun x => typedCredit certC4_10235 certC3_10235 certC2_10235 (torusVertType x)
    let w_a : ext.rep.Γ₁ → ℂ :=
      fun γ => ((Real.exp (certAKP_10235 * ((ext.rep.supp₁ γ).card : ℝ)) : ℝ) : ℂ) * w_pert γ
    KPCond ext.rep.supp₁ ext.rep.U₁ w_a cV := by
  have hparams := cert_params_10235_bounds
  have hprod : (1 + certSlackEps_10235) * ext.ρ_max ≤ 1 := by
    have h1ε : 0 ≤ 1 + certSlackEps_10235 := by linarith [hparams.2.2.2.2.1]
    exact (mul_le_mul_of_nonneg_left ext.hρ_le h1ε).trans hparams.2.2.2.2.2.1
  exact typed_credit_slack_stability ext.rep.supp₁ ext.rep.U₁
    (fun γ => (ext.rep.w₁ γ : ℂ)) w_pert torusVertType
    hparams.2.1.1.le hparams.2.1.2.1.le hparams.2.1.2.2.1.le
    hparams.2.1.2.2.2 hparams.2.2.2.2.1 hprod ext.rep.hne₁ hpert ext.rep.hcontract₁

/-- **End-to-End 4D Wilson `SU(2)` vs `U(1)` Non-Abelian Separation & Frontier Master Bridge at
`β = 2047/2000 = 1.0235` (`su2_10235_frontier_master_bridge`)**:
Assembles the unconditional Lean 4 certificates with `Beta10235ExternalNumericalCert` to yield:
1. Strict frontier separation `2047/2000 > 1022/1000 > 1011133/1000000 ≈ β_c^{U(1)}`,
2. Double-verified rational slack, tail, and `max_rat` bounds `(1 + 3/1000) * ext.ρ_max ≤ 1`,
   `ext.ρ_tail ≤ 471177/500000`, and `ext.max_rat ≤ 62363/62500` (all strictly `< 1`),
3. Unconditional Gate-1 Control 4A: exponential divergence `4 * (6/5)^k` and unbounded blowup
   of 4D Wilson `U(1)` on `L = 4` at `β = 2047 / 2000`,
4. Unconditional Gate-1 Control 4B: global failure `1 < max(k4_d1, k4_d3, k3_d3)` of
   Haar-matched Abelianized `SU(2)` (`6j² ↦ 1`) for ALL continuous `(c4, c3) ∈ (0, ∞)²`,
5. Unconditional `DMAX = 3` exact Racah–Wigner `6j²` bare `SU(2)` contraction strictly `< 1`
   (`k4_d1 < 33/100`, `k4_d3 < 76/100`, `k3_d3 < 83/100`),
6. Literal `rectDefect (3 * certBoxScale10235) (2047 / 2000) ≤ 1 / 1000`,
7. Literal volume-uniform `TransferGap` on `wilsonPhysTransfer n n n (2047 / 2000)` for all
   `n ≥ 21600000` and all `a_time > 0`, and
8. Literal volume-uniform `SelectedSectorGap` on all 7 non-trivial `ℤ₂³` electric-flux sectors
   for all `n ≥ 21600000` and all `a_time > 0`. -/
theorem su2_10235_frontier_master_bridge (ext : Beta10235ExternalNumericalCert) :
    (beta10235 > 1022 / 1000 ∧ (1022 / 1000 : ℝ) > 1011133 / 1000000) ∧
    ((1 + certSlackEps_10235) * ext.ρ_max ≤ 1 ∧ ext.ρ_tail ≤ 471177 / 500000 ∧
      ext.max_rat ≤ 62363 / 62500) ∧
    ((∀ k : ℕ, 4 * (6 / 5 : ℝ) ^ k ≤
        ((u1BareStep (su2BesselI 1 beta10235 / su2BesselI 0 beta10235))^[6 + k] (0, 0, 0)).1) ∧
     (∀ M : ℝ, ∃ n : ℕ,
        M < ((u1BareStep (su2BesselI 1 beta10235 / su2BesselI 0 beta10235))^[n] (0, 0, 0)).1)) ∧
    (∀ c4 c3 : ℝ, 0 < c4 → 0 < c3 →
      let x2 := (abBareStep (su2WilsonRatio beta10235 1) (su2WilsonRatio beta10235 2) c4 c3)^[2] (0, 0, 0)
      let obs := abBareObs (su2WilsonRatio beta10235 1) (su2WilsonRatio beta10235 2) c4 c3 x2
      1 < max obs.1 (max obs.2.1 obs.2.2)) ∧
    (let obs := su2BareObs (su2WilsonRatio beta10235 1) (su2WilsonRatio beta10235 2)
        certC4_10235 certC3_10235 (17 / 1000, 6 / 1000, 7 / 1000);
      obs.1 < 33 / 100 ∧ obs.2.1 < 76 / 100 ∧ obs.2.2 < 83 / 100) ∧
    rectDefect (3 * certBoxScale10235) beta10235 ≤ 1 / 1000 ∧
    (∀ (n : ℕ) (hn : 3 * (3 * certBoxScale10235) ≤ n) (a_time : ℝ), 0 < a_time →
      have : NeZero n := ⟨by unfold certBoxScale10235 at hn; omega⟩
      TransferGap (wilsonPhysTransfer n n n beta10235) (wilsonPhysVac n n n beta10235)
        (wilsonTopEig n n n beta10235) a_time
        (Real.log (125 / 98) / (((3 * certBoxScale10235 : ℕ) : ℝ) * a_time))) ∧
    (∀ (n : ℕ) (hn : 3 * (3 * certBoxScale10235) ≤ n) (a_time : ℝ), 0 < a_time →
      ∀ (e : Fin 3 → Bool), e ≠ (fun _ => false) →
      have : NeZero n := ⟨by unfold certBoxScale10235 at hn; omega⟩
      SelectedSectorGap (wilsonPhysTransfer n n n beta10235) (fluxSector n n n e)
        (wilsonTopEig n n n beta10235) a_time
        (Real.log (125 / 98) / (((3 * certBoxScale10235 : ℕ) : ℝ) * a_time))) := by
  have hparams := cert_params_10235_bounds
  have hρ1 : ext.ρ_max ≤ 1 := ext.hρ_le.trans hparams.2.2.2.1.2.2.1.le
  have hslack : (1 + certSlackEps_10235) * ext.ρ_max ≤ 1 := by
    have h1ε : 0 ≤ 1 + certSlackEps_10235 := by linarith [hparams.2.2.2.2.1]
    exact (mul_le_mul_of_nonneg_left ext.hρ_le h1ε).trans hparams.2.2.2.2.2.1
  have hgap := wilson_10235_transferGap_of_stride3_rep hρ1 ext.rep
  exact ⟨hparams.1, ⟨hslack, ext.hρ_tail_le, ext.hmax_rat_le⟩,
    u1_l4_divergence_at_10235, abelianized_su2_global_failure_at_10235,
    su2_exact_6j_bare_contraction_10235.2.1, hgap.1, hgap.2.1, hgap.2.2⟩

end EndToEndBridge10235

end Results.YMFrontierPush.Beta10235
