module

public import su2_separation.wilson_beta2_roadmap
public import ym_3d_decimation.step0_odd_slice
public import ym_3d_decimation.layer2_convolution

/-!
# 1-Axis Dimensional-Reduction 3D Decimation Frontier at `β ∈ {7/5, 29/20, 3/2}` (`[1.40, 1.50]`)

Formalizes and kernel-verifies (zero `sorry`, zero `native_decide`, standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]` only) the complete mathematical and Gate-1 separation
package for literal pure 4D Wilson `SU(2)` lattice gauge theory across `β = 7/5 = 1.40`,
`β = 29/20 = 1.45`, and `β = 3/2 = 1.50`:

1. **Literal Real Bessel & Character-Ratio Enclosures (`literal_bessel_enclosures_140`, `_145`,
   `_150` and Layer-2 Multiples `3β, 4β, 5β`)**:
   Directly encloses literal `YMMassGap.su2BesselI d β`, `YMMassGap.su2WilsonRatio β m`, and
   `su2BesselI 1 β / su2BesselI 0 β` at `β ∈ {7/5, 29/20, 3/2}` and their exact Layer-2 multiples
   `3β, 4β, 5β`.
2. **100% Pure-Kernel Layer-2 Contraction vs Gate-1 `U(1)` Divergence on the 90-Edge Periodic 2D
   Boundary Skeleton (`layer2_2d_skeleton_su2_vs_u1_140`, `_145`, `_150`)**:
   Combines `halfOpen3D_layer2_vertex_cert`, `skel2D_equitable_quotient_cert`,
   `su2_wilson_conv_ratio_eq_mul`, and `skel2D_cw_upper_pow` / `skel2D_cw_lower_pow` to certify
   100% inside the Lean 4 kernel:
   - `β = 7/5`: `SU(2)` contracts `≤ (77/100)^n`, Gate-1 `U(1)` diverges `≥ (186/100)^n`;
   - `β = 29/20`: `SU(2)` contracts `≤ (81/100)^n`, Gate-1 `U(1)` diverges `≥ (192/100)^n`;
   - `β = 3/2`: `SU(2)` contracts `≤ (84/100)^n`, Gate-1 `U(1)` diverges `≥ (197/100)^n`.
3. **Mandatory Gate-1 Controls (`u1_l4_divergence_at_140/145/150`,
   `abelianized_su2_global_failure_at_140/145/150`)**:
   Proves unconditionally that 4D Wilson `U(1)` diverges to `+∞` and 4D Haar-matched Abelianized
   `SU(2)` fails globally for ALL continuous `(c4, c3) > 0` at every target in `[1.40, 1.50]`.
4. **Unconditional `DMAX = 3` 3D `K₃ + K₂` Bare Contraction vs 3D Abelianized Failure
   (`su2_vs_abelian_3d_bare_140`, `_145`, `_150`)**:
   Directly from literal `su2WilsonRatio`, proves the exact 3D `K₃ + K₂` non-Abelian system
   contracts strictly inside `(12/100, 4/100, 5/100)` with all bare observables `< 53/100, 68/100,
   82/100 < 1`, while the identical 3D system with `1/d → 1` (Abelianized) violates `k3_d3t > 1`
   at every target.
5. **Honest End-to-End 4D Wilson `TransferGap` & `SelectedSectorGap` Bridges
   (`Decimation3DExternalCert`, `wilson_decimation_transferGap_of_cert`,
   `su2_3d_decimation_complete_frontier_140`, `_145`, `_150`)**:
   Plugs directly into `wilson_transferGap_of_coarse_kp_marginal` (zero conditional Hessian
   convexity, zero coarse RP required), cleanly isolating the deterministic `ymcore` heavy
   numerical certificate (`certificate_140.json`, `certificate_145.json`, `certificate_150.json`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open scoped BigOperators Classical
open Real Finset MeasureTheory
open YMMassGap YMMassGap.ClayTrack YMMassGap.MultiscalePolymer YMMassGap.VolumeGap
open YMMassGap.ScaleAnomaly YMMassGap.ScaleAnomaly.PostSquaringTorus
open YMMassGap.ScaleAnomaly.ContinuumLog2Wiring
open SU2Separation

namespace YM3DDecimation

/-! ## 1. Generic Rational Bessel Helpers & Literal Enclosures at `β ∈ {7/5, 29/20, 3/2}` -/

section LiteralBesselFrontier

private lemma besselSum_cast_eq_dec (d M : ℕ) (q : ℚ) :
    besselSum d M (q : ℝ) = (besselSumQ d M q : ℝ) := by
  unfold besselSum besselSumQ besselTerm
  push_cast
  rfl

private lemma su2BesselI_bounds_of_rat (d M : ℕ) (q lo hi : ℚ)
    (hq : (0 : ℚ) ≤ q)
    (hrat : q ^ 2 / (4 * ((M + 1 : ℕ) : ℚ) * ((M + d + 1 : ℕ) : ℚ)) ≤ 1 / 2)
    (hlo : lo < besselSumQ d M q)
    (hhi : besselSumQ d M q +
      2 * ((q / 2) ^ (2 * M + d) / ((M.factorial : ℚ) * ((M + d).factorial : ℚ))) < hi) :
    (lo : ℝ) < su2BesselI d (q : ℝ) ∧ su2BesselI d (q : ℝ) < (hi : ℝ) := by
  have hqR : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hratR : (q : ℝ) ^ 2 / (4 * ((M + 1 : ℕ) : ℝ) * ((M + d + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
    have h : ((q ^ 2 / (4 * ((M + 1 : ℕ) : ℚ) * ((M + d + 1 : ℕ) : ℚ)) : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by
      exact_mod_cast hrat
    push_cast at h ⊢
    exact h
  have h1 := su2BesselI_ge_besselSum d M hqR
  have h2 := su2BesselI_le_besselSum_add_two_term d M hqR hratR
  rw [besselSum_cast_eq_dec] at h1 h2
  have hloR : (lo : ℝ) < (besselSumQ d M q : ℝ) := by exact_mod_cast hlo
  have hhiR : (besselSumQ d M q : ℝ) +
      2 * (((q : ℝ) / 2) ^ (2 * M + d) / ((M.factorial : ℝ) * ((M + d).factorial : ℝ))) < (hi : ℝ) := by
    have h : ((besselSumQ d M q +
      2 * ((q / 2) ^ (2 * M + d) / ((M.factorial : ℚ) * ((M + d).factorial : ℚ))) : ℚ) : ℝ) < (hi : ℝ) := by
      exact_mod_cast hhi
    push_cast at h
    exact h
  refine ⟨lt_of_lt_of_le hloR h1, lt_of_le_of_lt h2 ?_⟩
  simpa [besselTerm] using hhiR

private lemma ratio_bounds_of_iv {a b alo ahi blo bhi : ℝ} (rlo rhi : ℝ)
    (hbp : 0 < b) (halo : alo < a) (hahi : a < ahi) (hblo : blo < b) (hbhi : b < bhi)
    (hrlo : rlo * bhi ≤ alo) (hrhi : ahi ≤ rhi * blo) (hrlo_nn : 0 ≤ rlo) (hrhi_nn : 0 ≤ rhi) :
    rlo < a / b ∧ a / b < rhi := by
  constructor
  · rw [lt_div_iff₀ hbp]
    calc rlo * b ≤ rlo * bhi := mul_le_mul_of_nonneg_left hbhi.le hrlo_nn
      _ ≤ alo := hrlo
      _ < a := halo
  · rw [div_lt_iff₀ hbp]
    calc a < ahi := hahi
      _ ≤ rhi * blo := hrhi
      _ ≤ rhi * b := mul_le_mul_of_nonneg_left hblo.le hrhi_nn

private lemma ratio_lt_of_iv {a b ahi blo rhi : ℝ}
    (hbp : 0 < b) (hahi : a < ahi) (hblo : blo < b)
    (hrhi : ahi ≤ rhi * blo) (hrhi_nn : 0 ≤ rhi) :
    a / b < rhi := by
  rw [div_lt_iff₀ hbp]
  calc a < ahi := hahi
    _ ≤ rhi * blo := hrhi
    _ ≤ rhi * b := mul_le_mul_of_nonneg_left hblo.le hrhi_nn

private lemma lt_ratio_of_iv {a b alo bhi rlo : ℝ}
    (hbp : 0 < b) (halo : alo < a) (hbhi : b < bhi)
    (hrlo : rlo * bhi ≤ alo) (hrlo_nn : 0 ≤ rlo) :
    rlo < a / b := by
  rw [lt_div_iff₀ hbp]
  calc rlo * b ≤ rlo * bhi := mul_le_mul_of_nonneg_left hbhi.le hrlo_nn
    _ ≤ alo := hrlo
    _ < a := halo

/-! ### 1A. Literal Bessel & Character-Ratio Enclosures at `β = 7/5 = 1.40` -/

private lemma besselQ_base_140 :
    (155339 / 100000 : ℚ) < besselSumQ 0 5 (7 / 5) ∧
    besselSumQ 0 5 (7 / 5) + 2 * (((7 / 5 : ℚ) / 2) ^ 10 / (((5 : ℕ).factorial : ℚ) * ((5 : ℕ).factorial : ℚ))) < 155340 / 100000 ∧
    (88609 / 100000 : ℚ) < besselSumQ 1 5 (7 / 5) ∧
    besselSumQ 1 5 (7 / 5) + 2 * (((7 / 5 : ℚ) / 2) ^ 11 / (((5 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) < 88610 / 100000 ∧
    (28754 / 100000 : ℚ) < besselSumQ 2 5 (7 / 5) ∧
    besselSumQ 2 5 (7 / 5) + 2 * (((7 / 5 : ℚ) / 2) ^ 12 / (((5 : ℕ).factorial : ℚ) * ((7 : ℕ).factorial : ℚ))) < 28755 / 100000 ∧
    (6452 / 100000 : ℚ) < besselSumQ 3 5 (7 / 5) ∧
    besselSumQ 3 5 (7 / 5) + 2 * (((7 / 5 : ℚ) / 2) ^ 13 / (((5 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) < 6453 / 100000 ∧
    (1102 / 100000 : ℚ) < besselSumQ 4 5 (7 / 5) ∧
    besselSumQ 4 5 (7 / 5) + 2 * (((7 / 5 : ℚ) / 2) ^ 14 / (((5 : ℕ).factorial : ℚ) * ((9 : ℕ).factorial : ℚ))) < 1103 / 100000 ∧
    (151 / 100000 : ℚ) < besselSumQ 5 5 (7 / 5) ∧
    besselSumQ 5 5 (7 / 5) + 2 * (((7 / 5 : ℚ) / 2) ^ 15 / (((5 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) < 152 / 100000 := by
  norm_num [besselSumQ, Finset.sum_range_succ, Nat.factorial]

private lemma besselQ_mult_140_3 :
    (13442 / 1000 : ℚ) < besselSumQ 0 8 (21 / 5) ∧
    besselSumQ 0 8 (21 / 5) + 2 * (((21 / 5 : ℚ) / 2) ^ 16 / (((8 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) < 13443 / 1000 ∧
    (11705 / 1000 : ℚ) < besselSumQ 1 8 (21 / 5) ∧
    besselSumQ 1 8 (21 / 5) + 2 * (((21 / 5 : ℚ) / 2) ^ 17 / (((8 : ℕ).factorial : ℚ) * ((9 : ℕ).factorial : ℚ))) < 11706 / 1000 ∧
    (7868 / 1000 : ℚ) < besselSumQ 2 8 (21 / 5) ∧
    besselSumQ 2 8 (21 / 5) + 2 * (((21 / 5 : ℚ) / 2) ^ 18 / (((8 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) < 7869 / 1000 := by
  norm_num [besselSumQ, Finset.sum_range_succ, Nat.factorial]

private lemma besselQ_mult_140_4 :
    (46736 / 1000 : ℚ) < besselSumQ 0 9 (28 / 5) ∧
    besselSumQ 0 9 (28 / 5) + 2 * (((28 / 5 : ℚ) / 2) ^ 18 / (((9 : ℕ).factorial : ℚ) * ((9 : ℕ).factorial : ℚ))) < 46739 / 1000 ∧
    (42328 / 1000 : ℚ) < besselSumQ 1 9 (28 / 5) ∧
    besselSumQ 1 9 (28 / 5) + 2 * (((28 / 5 : ℚ) / 2) ^ 19 / (((9 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) < 42329 / 1000 ∧
    (31620 / 1000 : ℚ) < besselSumQ 2 9 (28 / 5) ∧
    besselSumQ 2 9 (28 / 5) + 2 * (((28 / 5 : ℚ) / 2) ^ 20 / (((9 : ℕ).factorial : ℚ) * ((11 : ℕ).factorial : ℚ))) < 31621 / 1000 := by
  norm_num [besselSumQ, Finset.sum_range_succ, Nat.factorial]

private lemma besselQ_mult_140_5 :
    (168587 / 1000 : ℚ) < besselSumQ 0 10 7 ∧
    besselSumQ 0 10 7 + 2 * (((7 : ℚ) / 2) ^ 20 / (((10 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) < 168600 / 1000 ∧
    (156037 / 1000 : ℚ) < besselSumQ 1 10 7 ∧
    besselSumQ 1 10 7 + 2 * (((7 : ℚ) / 2) ^ 21 / (((10 : ℕ).factorial : ℚ) * ((11 : ℕ).factorial : ℚ))) < 156041 / 1000 ∧
    (124010 / 1000 : ℚ) < besselSumQ 2 10 7 ∧
    besselSumQ 2 10 7 + 2 * (((7 : ℚ) / 2) ^ 22 / (((10 : ℕ).factorial : ℚ) * ((12 : ℕ).factorial : ℚ))) < 124012 / 1000 := by
  norm_num [besselSumQ, Finset.sum_range_succ, Nat.factorial]

/-- **Literal Real Bessel & Character-Ratio Enclosures at `β = 7/5 = 1.40`
(`literal_bessel_enclosures_140`)**:
Encloses `su2WilsonRatio (7/5)` (`m = 1..4`) and `U(1)` `I₁/I₀` directly on literal `su2BesselI`. -/
theorem literal_bessel_enclosures_140 :
    (3245 / 10000 : ℝ) < su2WilsonRatio (7 / 5) 1 ∧ su2WilsonRatio (7 / 5) 1 < 3246 / 10000 ∧
    (728 / 10000 : ℝ) < su2WilsonRatio (7 / 5) 2 ∧ su2WilsonRatio (7 / 5) 2 < 729 / 10000 ∧
    (124 / 10000 : ℝ) < su2WilsonRatio (7 / 5) 3 ∧ su2WilsonRatio (7 / 5) 3 < 125 / 10000 ∧
    (17 / 10000 : ℝ) < su2WilsonRatio (7 / 5) 4 ∧ su2WilsonRatio (7 / 5) 4 < 18 / 10000 ∧
    (5704 / 10000 : ℝ) < su2BesselI 1 (7 / 5) / su2BesselI 0 (7 / 5) ∧
    su2BesselI 1 (7 / 5) / su2BesselI 0 (7 / 5) < 5705 / 10000 := by
  rcases besselQ_base_140 with ⟨q0l, q0h, q1l, q1h, q2l, q2h, q3l, q3h, q4l, q4h, q5l, q5h⟩
  have h0 := su2BesselI_bounds_of_rat 0 5 (7/5) (155339/100000) (155340/100000) (by norm_num) (by norm_num) q0l q0h
  have h1 := su2BesselI_bounds_of_rat 1 5 (7/5) (88609/100000) (88610/100000) (by norm_num) (by norm_num) q1l q1h
  have h2 := su2BesselI_bounds_of_rat 2 5 (7/5) (28754/100000) (28755/100000) (by norm_num) (by norm_num) q2l q2h
  have h3 := su2BesselI_bounds_of_rat 3 5 (7/5) (6452/100000) (6453/100000) (by norm_num) (by norm_num) q3l q3h
  have h4 := su2BesselI_bounds_of_rat 4 5 (7/5) (1102/100000) (1103/100000) (by norm_num) (by norm_num) q4l q4h
  have h5 := su2BesselI_bounds_of_rat 5 5 (7/5) (151/100000) (152/100000) (by norm_num) (by norm_num) q5l q5h
  norm_num at h0 h1 h2 h3 h4 h5
  have hI0p : 0 < su2BesselI 0 (7 / 5) := by linarith [h0.1]
  have hI1p : 0 < su2BesselI 1 (7 / 5) := by linarith [h1.1]
  have hne : (7 / 5 : ℝ) ≠ 0 := by norm_num
  rw [su2WilsonRatio_eq_besselI_div hne 1, su2WilsonRatio_eq_besselI_div hne 2,
      su2WilsonRatio_eq_besselI_div hne 3, su2WilsonRatio_eq_besselI_div hne 4]
  simp only [Nat.reduceAdd]
  have r1 := ratio_bounds_of_iv (3245 / 10000) (3246 / 10000) hI1p h2.1 h2.2 h1.1 h1.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r2 := ratio_bounds_of_iv (728 / 10000) (729 / 10000) hI1p h3.1 h3.2 h1.1 h1.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r3 := ratio_bounds_of_iv (124 / 10000) (125 / 10000) hI1p h4.1 h4.2 h1.1 h1.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r4 := ratio_bounds_of_iv (17 / 10000) (18 / 10000) hI1p h5.1 h5.2 h1.1 h1.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have rU := ratio_bounds_of_iv (5704 / 10000) (5705 / 10000) hI0p h1.1 h1.2 h0.1 h0.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨r1.1, r1.2, r2.1, r2.2, r3.1, r3.2, r4.1, r4.2, rU.1, rU.2⟩

/-- Layer-2 multiple enclosures at `3β = 21/5`, `4β = 28/5`, `5β = 7` for `β = 7/5 = 1.40`. -/
theorem literal_layer2_multiples_140 :
    su2WilsonRatio (3 * (7 / 5 : ℝ)) 1 < 6723 / 10000 ∧
    (8707 / 10000 : ℝ) < su2BesselI 1 (3 * (7 / 5 : ℝ)) / su2BesselI 0 (3 * (7 / 5 : ℝ)) ∧
    su2WilsonRatio (4 * (7 / 5 : ℝ)) 1 < 7471 / 10000 ∧
    (9056 / 10000 : ℝ) < su2BesselI 1 (4 * (7 / 5 : ℝ)) / su2BesselI 0 (4 * (7 / 5 : ℝ)) ∧
    su2WilsonRatio (5 * (7 / 5 : ℝ)) 1 < 7948 / 10000 ∧
    (9254 / 10000 : ℝ) < su2BesselI 1 (5 * (7 / 5 : ℝ)) / su2BesselI 0 (5 * (7 / 5 : ℝ)) := by
  rcases besselQ_mult_140_3 with ⟨a0l, a0h, a1l, a1h, a2l, a2h⟩
  rcases besselQ_mult_140_4 with ⟨b0l, b0h, b1l, b1h, b2l, b2h⟩
  rcases besselQ_mult_140_5 with ⟨c0l, c0h, c1l, c1h, c2l, c2h⟩
  have ha0 := su2BesselI_bounds_of_rat 0 8 (21/5) (13442/1000) (13443/1000) (by norm_num) (by norm_num) a0l a0h
  have ha1 := su2BesselI_bounds_of_rat 1 8 (21/5) (11705/1000) (11706/1000) (by norm_num) (by norm_num) a1l a1h
  have ha2 := su2BesselI_bounds_of_rat 2 8 (21/5) (7868/1000) (7869/1000) (by norm_num) (by norm_num) a2l a2h
  have hb0 := su2BesselI_bounds_of_rat 0 9 (28/5) (46736/1000) (46739/1000) (by norm_num) (by norm_num) b0l b0h
  have hb1 := su2BesselI_bounds_of_rat 1 9 (28/5) (42328/1000) (42329/1000) (by norm_num) (by norm_num) b1l b1h
  have hb2 := su2BesselI_bounds_of_rat 2 9 (28/5) (31620/1000) (31621/1000) (by norm_num) (by norm_num) b2l b2h
  have hc0 := su2BesselI_bounds_of_rat 0 10 7 (168587/1000) (168600/1000) (by norm_num) (by norm_num) c0l c0h
  have hc1 := su2BesselI_bounds_of_rat 1 10 7 (156037/1000) (156041/1000) (by norm_num) (by norm_num) c1l c1h
  have hc2 := su2BesselI_bounds_of_rat 2 10 7 (124010/1000) (124012/1000) (by norm_num) (by norm_num) c2l c2h
  norm_num at ha0 ha1 ha2 hb0 hb1 hb2 hc0 hc1 hc2
  rw [show (3 * (7 / 5 : ℝ)) = (21 / 5 : ℝ) by norm_num,
      show (4 * (7 / 5 : ℝ)) = (28 / 5 : ℝ) by norm_num,
      show (5 * (7 / 5 : ℝ)) = (7 : ℝ) by norm_num]
  rw [su2WilsonRatio_eq_besselI_div (by norm_num) 1,
      su2WilsonRatio_eq_besselI_div (by norm_num) 1,
      su2WilsonRatio_eq_besselI_div (by norm_num) 1]
  simp only [Nat.reduceAdd]
  exact ⟨
    ratio_lt_of_iv (by linarith [ha1.1]) ha2.2 ha1.1 (by norm_num) (by norm_num),
    lt_ratio_of_iv (by linarith [ha0.1]) ha1.1 ha0.2 (by norm_num) (by norm_num),
    ratio_lt_of_iv (by linarith [hb1.1]) hb2.2 hb1.1 (by norm_num) (by norm_num),
    lt_ratio_of_iv (by linarith [hb0.1]) hb1.1 hb0.2 (by norm_num) (by norm_num),
    ratio_lt_of_iv (by linarith [hc1.1]) hc2.2 hc1.1 (by norm_num) (by norm_num),
    lt_ratio_of_iv (by linarith [hc0.1]) hc1.1 hc0.2 (by norm_num) (by norm_num)⟩

/-! ### 1B. Literal Bessel & Character-Ratio Enclosures at `β = 29/20 = 1.45` -/

private lemma besselQ_base_145 :
    (159886 / 100000 : ℚ) < besselSumQ 0 5 (29 / 20) ∧
    besselSumQ 0 5 (29 / 20) + 2 * (((29 / 20 : ℚ) / 2) ^ 10 / (((5 : ℕ).factorial : ℚ) * ((5 : ℕ).factorial : ℚ))) < 159887 / 100000 ∧
    (93298 / 100000 : ℚ) < besselSumQ 1 5 (29 / 20) ∧
    besselSumQ 1 5 (29 / 20) + 2 * (((29 / 20 : ℚ) / 2) ^ 11 / (((5 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) < 93299 / 100000 ∧
    (31199 / 100000 : ℚ) < besselSumQ 2 5 (29 / 20) ∧
    besselSumQ 2 5 (29 / 20) + 2 * (((29 / 20 : ℚ) / 2) ^ 12 / (((5 : ℕ).factorial : ℚ) * ((7 : ℕ).factorial : ℚ))) < 31200 / 100000 ∧
    (7231 / 100000 : ℚ) < besselSumQ 3 5 (29 / 20) ∧
    besselSumQ 3 5 (29 / 20) + 2 * (((29 / 20 : ℚ) / 2) ^ 13 / (((5 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) < 7232 / 100000 ∧
    (1277 / 100000 : ℚ) < besselSumQ 4 5 (29 / 20) ∧
    besselSumQ 4 5 (29 / 20) + 2 * (((29 / 20 : ℚ) / 2) ^ 14 / (((5 : ℕ).factorial : ℚ) * ((9 : ℕ).factorial : ℚ))) < 1278 / 100000 ∧
    (182 / 100000 : ℚ) < besselSumQ 5 5 (29 / 20) ∧
    besselSumQ 5 5 (29 / 20) + 2 * (((29 / 20 : ℚ) / 2) ^ 15 / (((5 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) < 183 / 100000 := by
  norm_num [besselSumQ, Finset.sum_range_succ, Nat.factorial]

private lemma besselQ_mult_145_3 :
    (15323 / 1000 : ℚ) < besselSumQ 0 8 (87 / 20) ∧
    besselSumQ 0 8 (87 / 20) + 2 * (((87 / 20 : ℚ) / 2) ^ 16 / (((8 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) < 15325 / 1000 ∧
    (13419 / 1000 : ℚ) < besselSumQ 1 8 (87 / 20) ∧
    besselSumQ 1 8 (87 / 20) + 2 * (((87 / 20 : ℚ) / 2) ^ 17 / (((8 : ℕ).factorial : ℚ) * ((9 : ℕ).factorial : ℚ))) < 13420 / 1000 ∧
    (9153 / 1000 : ℚ) < besselSumQ 2 8 (87 / 20) ∧
    besselSumQ 2 8 (87 / 20) + 2 * (((87 / 20 : ℚ) / 2) ^ 18 / (((8 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) < 9154 / 1000 := by
  norm_num [besselSumQ, Finset.sum_range_succ, Nat.factorial]

private lemma besselQ_mult_145_4 :
    (56036 / 1000 : ℚ) < besselSumQ 0 9 (29 / 5) ∧
    besselSumQ 0 9 (29 / 5) + 2 * (((29 / 5 : ℚ) / 2) ^ 18 / (((9 : ℕ).factorial : ℚ) * ((9 : ℕ).factorial : ℚ))) < 56040 / 1000 ∧
    (50945 / 1000 : ℚ) < besselSumQ 1 9 (29 / 5) ∧
    besselSumQ 1 9 (29 / 5) + 2 * (((29 / 5 : ℚ) / 2) ^ 19 / (((9 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) < 50947 / 1000 ∧
    (38470 / 1000 : ℚ) < besselSumQ 2 9 (29 / 5) ∧
    besselSumQ 2 9 (29 / 5) + 2 * (((29 / 5 : ℚ) / 2) ^ 20 / (((9 : ℕ).factorial : ℚ) * ((11 : ℕ).factorial : ℚ))) < 38471 / 1000 := by
  norm_num [besselSumQ, Finset.sum_range_succ, Nat.factorial]

private lemma besselQ_mult_145_5 :
    (212556 / 1000 : ℚ) < besselSumQ 0 11 (29 / 4) ∧
    besselSumQ 0 11 (29 / 4) + 2 * (((29 / 4 : ℚ) / 2) ^ 22 / (((11 : ℕ).factorial : ℚ) * ((11 : ℕ).factorial : ℚ))) < 212560 / 1000 ∧
    (197301 / 1000 : ℚ) < besselSumQ 1 11 (29 / 4) ∧
    besselSumQ 1 11 (29 / 4) + 2 * (((29 / 4 : ℚ) / 2) ^ 23 / (((11 : ℕ).factorial : ℚ) * ((12 : ℕ).factorial : ℚ))) < 197302 / 1000 ∧
    (158130 / 1000 : ℚ) < besselSumQ 2 11 (29 / 4) ∧
    besselSumQ 2 11 (29 / 4) + 2 * (((29 / 4 : ℚ) / 2) ^ 24 / (((11 : ℕ).factorial : ℚ) * ((13 : ℕ).factorial : ℚ))) < 158131 / 1000 := by
  norm_num [besselSumQ, Finset.sum_range_succ, Nat.factorial]

/-- **Literal Real Bessel & Character-Ratio Enclosures at `β = 29/20 = 1.45`
(`literal_bessel_enclosures_145`)**. -/
theorem literal_bessel_enclosures_145 :
    (3343 / 10000 : ℝ) < su2WilsonRatio (29 / 20) 1 ∧ su2WilsonRatio (29 / 20) 1 < 3345 / 10000 ∧
    (775 / 10000 : ℝ) < su2WilsonRatio (29 / 20) 2 ∧ su2WilsonRatio (29 / 20) 2 < 776 / 10000 ∧
    (136 / 10000 : ℝ) < su2WilsonRatio (29 / 20) 3 ∧ su2WilsonRatio (29 / 20) 3 < 137 / 10000 ∧
    (19 / 10000 : ℝ) < su2WilsonRatio (29 / 20) 4 ∧ su2WilsonRatio (29 / 20) 4 < 20 / 10000 ∧
    (5835 / 10000 : ℝ) < su2BesselI 1 (29 / 20) / su2BesselI 0 (29 / 20) ∧
    su2BesselI 1 (29 / 20) / su2BesselI 0 (29 / 20) < 5836 / 10000 := by
  rcases besselQ_base_145 with ⟨q0l, q0h, q1l, q1h, q2l, q2h, q3l, q3h, q4l, q4h, q5l, q5h⟩
  have h0 := su2BesselI_bounds_of_rat 0 5 (29/20) (159886/100000) (159887/100000) (by norm_num) (by norm_num) q0l q0h
  have h1 := su2BesselI_bounds_of_rat 1 5 (29/20) (93298/100000) (93299/100000) (by norm_num) (by norm_num) q1l q1h
  have h2 := su2BesselI_bounds_of_rat 2 5 (29/20) (31199/100000) (31200/100000) (by norm_num) (by norm_num) q2l q2h
  have h3 := su2BesselI_bounds_of_rat 3 5 (29/20) (7231/100000) (7232/100000) (by norm_num) (by norm_num) q3l q3h
  have h4 := su2BesselI_bounds_of_rat 4 5 (29/20) (1277/100000) (1278/100000) (by norm_num) (by norm_num) q4l q4h
  have h5 := su2BesselI_bounds_of_rat 5 5 (29/20) (182/100000) (183/100000) (by norm_num) (by norm_num) q5l q5h
  norm_num at h0 h1 h2 h3 h4 h5
  have hI0p : 0 < su2BesselI 0 (29 / 20) := by linarith [h0.1]
  have hI1p : 0 < su2BesselI 1 (29 / 20) := by linarith [h1.1]
  have hne : (29 / 20 : ℝ) ≠ 0 := by norm_num
  rw [su2WilsonRatio_eq_besselI_div hne 1, su2WilsonRatio_eq_besselI_div hne 2,
      su2WilsonRatio_eq_besselI_div hne 3, su2WilsonRatio_eq_besselI_div hne 4]
  simp only [Nat.reduceAdd]
  have r1 := ratio_bounds_of_iv (3343 / 10000) (3345 / 10000) hI1p h2.1 h2.2 h1.1 h1.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r2 := ratio_bounds_of_iv (775 / 10000) (776 / 10000) hI1p h3.1 h3.2 h1.1 h1.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r3 := ratio_bounds_of_iv (136 / 10000) (137 / 10000) hI1p h4.1 h4.2 h1.1 h1.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r4 := ratio_bounds_of_iv (19 / 10000) (20 / 10000) hI1p h5.1 h5.2 h1.1 h1.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have rU := ratio_bounds_of_iv (5835 / 10000) (5836 / 10000) hI0p h1.1 h1.2 h0.1 h0.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨r1.1, r1.2, r2.1, r2.2, r3.1, r3.2, r4.1, r4.2, rU.1, rU.2⟩

/-- Layer-2 multiple enclosures at `3β = 87/20`, `4β = 29/5`, `5β = 29/4` for `β = 29/20 = 1.45`. -/
theorem literal_layer2_multiples_145 :
    su2WilsonRatio (3 * (29 / 20 : ℝ)) 1 < 6822 / 10000 ∧
    (8756 / 10000 : ℝ) < su2BesselI 1 (3 * (29 / 20 : ℝ)) / su2BesselI 0 (3 * (29 / 20 : ℝ)) ∧
    su2WilsonRatio (4 * (29 / 20 : ℝ)) 1 < 7552 / 10000 ∧
    (9090 / 10000 : ℝ) < su2BesselI 1 (4 * (29 / 20 : ℝ)) / su2BesselI 0 (4 * (29 / 20 : ℝ)) ∧
    su2WilsonRatio (5 * (29 / 20 : ℝ)) 1 < 8015 / 10000 ∧
    (9282 / 10000 : ℝ) < su2BesselI 1 (5 * (29 / 20 : ℝ)) / su2BesselI 0 (5 * (29 / 20 : ℝ)) := by
  rcases besselQ_mult_145_3 with ⟨a0l, a0h, a1l, a1h, a2l, a2h⟩
  rcases besselQ_mult_145_4 with ⟨b0l, b0h, b1l, b1h, b2l, b2h⟩
  rcases besselQ_mult_145_5 with ⟨c0l, c0h, c1l, c1h, c2l, c2h⟩
  have ha0 := su2BesselI_bounds_of_rat 0 8 (87/20) (15323/1000) (15325/1000) (by norm_num) (by norm_num) a0l a0h
  have ha1 := su2BesselI_bounds_of_rat 1 8 (87/20) (13419/1000) (13420/1000) (by norm_num) (by norm_num) a1l a1h
  have ha2 := su2BesselI_bounds_of_rat 2 8 (87/20) (9153/1000) (9154/1000) (by norm_num) (by norm_num) a2l a2h
  have hb0 := su2BesselI_bounds_of_rat 0 9 (29/5) (56036/1000) (56040/1000) (by norm_num) (by norm_num) b0l b0h
  have hb1 := su2BesselI_bounds_of_rat 1 9 (29/5) (50945/1000) (50947/1000) (by norm_num) (by norm_num) b1l b1h
  have hb2 := su2BesselI_bounds_of_rat 2 9 (29/5) (38470/1000) (38471/1000) (by norm_num) (by norm_num) b2l b2h
  have hc0 := su2BesselI_bounds_of_rat 0 11 (29/4) (212556/1000) (212560/1000) (by norm_num) (by norm_num) c0l c0h
  have hc1 := su2BesselI_bounds_of_rat 1 11 (29/4) (197301/1000) (197302/1000) (by norm_num) (by norm_num) c1l c1h
  have hc2 := su2BesselI_bounds_of_rat 2 11 (29/4) (158130/1000) (158131/1000) (by norm_num) (by norm_num) c2l c2h
  norm_num at ha0 ha1 ha2 hb0 hb1 hb2 hc0 hc1 hc2
  rw [show (3 * (29 / 20 : ℝ)) = (87 / 20 : ℝ) by norm_num,
      show (4 * (29 / 20 : ℝ)) = (29 / 5 : ℝ) by norm_num,
      show (5 * (29 / 20 : ℝ)) = (29 / 4 : ℝ) by norm_num]
  rw [su2WilsonRatio_eq_besselI_div (by norm_num) 1,
      su2WilsonRatio_eq_besselI_div (by norm_num) 1,
      su2WilsonRatio_eq_besselI_div (by norm_num) 1]
  simp only [Nat.reduceAdd]
  exact ⟨
    ratio_lt_of_iv (by linarith [ha1.1]) ha2.2 ha1.1 (by norm_num) (by norm_num),
    lt_ratio_of_iv (by linarith [ha0.1]) ha1.1 ha0.2 (by norm_num) (by norm_num),
    ratio_lt_of_iv (by linarith [hb1.1]) hb2.2 hb1.1 (by norm_num) (by norm_num),
    lt_ratio_of_iv (by linarith [hb0.1]) hb1.1 hb0.2 (by norm_num) (by norm_num),
    ratio_lt_of_iv (by linarith [hc1.1]) hc2.2 hc1.1 (by norm_num) (by norm_num),
    lt_ratio_of_iv (by linarith [hc0.1]) hc1.1 hc0.2 (by norm_num) (by norm_num)⟩

/-! ### 1C. Literal Bessel & Character-Ratio Enclosures at `β = 3/2 = 1.50` -/

private lemma besselQ_base_150 :
    (164671 / 100000 : ℚ) < besselSumQ 0 5 (3 / 2) ∧
    besselSumQ 0 5 (3 / 2) + 2 * (((3 / 2 : ℚ) / 2) ^ 10 / (((5 : ℕ).factorial : ℚ) * ((5 : ℕ).factorial : ℚ))) < 164673 / 100000 ∧
    (98166 / 100000 : ℚ) < besselSumQ 1 5 (3 / 2) ∧
    besselSumQ 1 5 (3 / 2) + 2 * (((3 / 2 : ℚ) / 2) ^ 11 / (((5 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) < 98167 / 100000 ∧
    (33783 / 100000 : ℚ) < besselSumQ 2 5 (3 / 2) ∧
    besselSumQ 2 5 (3 / 2) + 2 * (((3 / 2 : ℚ) / 2) ^ 12 / (((5 : ℕ).factorial : ℚ) * ((7 : ℕ).factorial : ℚ))) < 33784 / 100000 ∧
    (8077 / 100000 : ℚ) < besselSumQ 3 5 (3 / 2) ∧
    besselSumQ 3 5 (3 / 2) + 2 * (((3 / 2 : ℚ) / 2) ^ 13 / (((5 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) < 8078 / 100000 ∧
    (1473 / 100000 : ℚ) < besselSumQ 4 5 (3 / 2) ∧
    besselSumQ 4 5 (3 / 2) + 2 * (((3 / 2 : ℚ) / 2) ^ 14 / (((5 : ℕ).factorial : ℚ) * ((9 : ℕ).factorial : ℚ))) < 1474 / 100000 ∧
    (217 / 100000 : ℚ) < besselSumQ 5 5 (3 / 2) ∧
    besselSumQ 5 5 (3 / 2) + 2 * (((3 / 2 : ℚ) / 2) ^ 15 / (((5 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) < 218 / 100000 := by
  norm_num [besselSumQ, Finset.sum_range_succ, Nat.factorial]

private lemma besselQ_mult_150_3 :
    (17480 / 1000 : ℚ) < besselSumQ 0 8 (9 / 2) ∧
    besselSumQ 0 8 (9 / 2) + 2 * (((9 / 2 : ℚ) / 2) ^ 16 / (((8 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) < 17482 / 1000 ∧
    (15389 / 1000 : ℚ) < besselSumQ 1 8 (9 / 2) ∧
    besselSumQ 1 8 (9 / 2) + 2 * (((9 / 2 : ℚ) / 2) ^ 17 / (((8 : ℕ).factorial : ℚ) * ((9 : ℕ).factorial : ℚ))) < 15390 / 1000 ∧
    (10641 / 1000 : ℚ) < besselSumQ 2 8 (9 / 2) ∧
    besselSumQ 2 8 (9 / 2) + 2 * (((9 / 2 : ℚ) / 2) ^ 18 / (((8 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) < 10642 / 1000 := by
  norm_num [besselSumQ, Finset.sum_range_succ, Nat.factorial]

private lemma besselQ_mult_150_4 :
    (67231 / 1000 : ℚ) < besselSumQ 0 9 6 ∧
    besselSumQ 0 9 6 + 2 * (((6 : ℚ) / 2) ^ 18 / (((9 : ℕ).factorial : ℚ) * ((9 : ℕ).factorial : ℚ))) < 67238 / 1000 ∧
    (61340 / 1000 : ℚ) < besselSumQ 1 9 6 ∧
    besselSumQ 1 9 6 + 2 * (((6 : ℚ) / 2) ^ 19 / (((9 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) < 61343 / 1000 ∧
    (46786 / 1000 : ℚ) < besselSumQ 2 9 6 ∧
    besselSumQ 2 9 6 + 2 * (((6 : ℚ) / 2) ^ 20 / (((9 : ℕ).factorial : ℚ) * ((11 : ℕ).factorial : ℚ))) < 46788 / 1000 := by
  norm_num [besselSumQ, Finset.sum_range_succ, Nat.factorial]

private lemma besselQ_mult_150_5 :
    (268158 / 1000 : ℚ) < besselSumQ 0 11 (15 / 2) ∧
    besselSumQ 0 11 (15 / 2) + 2 * (((15 / 2 : ℚ) / 2) ^ 22 / (((11 : ℕ).factorial : ℚ) * ((11 : ℕ).factorial : ℚ))) < 268164 / 1000 ∧
    (249583 / 1000 : ℚ) < besselSumQ 1 11 (15 / 2) ∧
    besselSumQ 1 11 (15 / 2) + 2 * (((15 / 2 : ℚ) / 2) ^ 23 / (((11 : ℕ).factorial : ℚ) * ((12 : ℕ).factorial : ℚ))) < 249586 / 1000 ∧
    (201605 / 1000 : ℚ) < besselSumQ 2 11 (15 / 2) ∧
    besselSumQ 2 11 (15 / 2) + 2 * (((15 / 2 : ℚ) / 2) ^ 24 / (((11 : ℕ).factorial : ℚ) * ((13 : ℕ).factorial : ℚ))) < 201606 / 1000 := by
  norm_num [besselSumQ, Finset.sum_range_succ, Nat.factorial]

/-- **Literal Real Bessel & Character-Ratio Enclosures at `β = 3/2 = 1.50`
(`literal_bessel_enclosures_150`)**. -/
theorem literal_bessel_enclosures_150 :
    (3441 / 10000 : ℝ) < su2WilsonRatio (3 / 2) 1 ∧ su2WilsonRatio (3 / 2) 1 < 3442 / 10000 ∧
    (822 / 10000 : ℝ) < su2WilsonRatio (3 / 2) 2 ∧ su2WilsonRatio (3 / 2) 2 < 823 / 10000 ∧
    (150 / 10000 : ℝ) < su2WilsonRatio (3 / 2) 3 ∧ su2WilsonRatio (3 / 2) 3 < 151 / 10000 ∧
    (22 / 10000 : ℝ) < su2WilsonRatio (3 / 2) 4 ∧ su2WilsonRatio (3 / 2) 4 < 23 / 10000 ∧
    (5961 / 10000 : ℝ) < su2BesselI 1 (3 / 2) / su2BesselI 0 (3 / 2) ∧
    su2BesselI 1 (3 / 2) / su2BesselI 0 (3 / 2) < 5962 / 10000 := by
  rcases besselQ_base_150 with ⟨q0l, q0h, q1l, q1h, q2l, q2h, q3l, q3h, q4l, q4h, q5l, q5h⟩
  have h0 := su2BesselI_bounds_of_rat 0 5 (3/2) (164671/100000) (164673/100000) (by norm_num) (by norm_num) q0l q0h
  have h1 := su2BesselI_bounds_of_rat 1 5 (3/2) (98166/100000) (98167/100000) (by norm_num) (by norm_num) q1l q1h
  have h2 := su2BesselI_bounds_of_rat 2 5 (3/2) (33783/100000) (33784/100000) (by norm_num) (by norm_num) q2l q2h
  have h3 := su2BesselI_bounds_of_rat 3 5 (3/2) (8077/100000) (8078/100000) (by norm_num) (by norm_num) q3l q3h
  have h4 := su2BesselI_bounds_of_rat 4 5 (3/2) (1473/100000) (1474/100000) (by norm_num) (by norm_num) q4l q4h
  have h5 := su2BesselI_bounds_of_rat 5 5 (3/2) (217/100000) (218/100000) (by norm_num) (by norm_num) q5l q5h
  norm_num at h0 h1 h2 h3 h4 h5
  have hI0p : 0 < su2BesselI 0 (3 / 2) := by linarith [h0.1]
  have hI1p : 0 < su2BesselI 1 (3 / 2) := by linarith [h1.1]
  have hne : (3 / 2 : ℝ) ≠ 0 := by norm_num
  rw [su2WilsonRatio_eq_besselI_div hne 1, su2WilsonRatio_eq_besselI_div hne 2,
      su2WilsonRatio_eq_besselI_div hne 3, su2WilsonRatio_eq_besselI_div hne 4]
  simp only [Nat.reduceAdd]
  have r1 := ratio_bounds_of_iv (3441 / 10000) (3442 / 10000) hI1p h2.1 h2.2 h1.1 h1.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r2 := ratio_bounds_of_iv (822 / 10000) (823 / 10000) hI1p h3.1 h3.2 h1.1 h1.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r3 := ratio_bounds_of_iv (150 / 10000) (151 / 10000) hI1p h4.1 h4.2 h1.1 h1.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r4 := ratio_bounds_of_iv (22 / 10000) (23 / 10000) hI1p h5.1 h5.2 h1.1 h1.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have rU := ratio_bounds_of_iv (5961 / 10000) (5962 / 10000) hI0p h1.1 h1.2 h0.1 h0.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨r1.1, r1.2, r2.1, r2.2, r3.1, r3.2, r4.1, r4.2, rU.1, rU.2⟩

/-- Layer-2 multiple enclosures at `3β = 9/2`, `4β = 6`, `5β = 15/2` for `β = 3/2 = 1.50`. -/
theorem literal_layer2_multiples_150 :
    su2WilsonRatio (3 * (3 / 2 : ℝ)) 1 < 6916 / 10000 ∧
    (8802 / 10000 : ℝ) < su2BesselI 1 (3 * (3 / 2 : ℝ)) / su2BesselI 0 (3 * (3 / 2 : ℝ)) ∧
    su2WilsonRatio (4 * (3 / 2 : ℝ)) 1 < 7628 / 10000 ∧
    (9122 / 10000 : ℝ) < su2BesselI 1 (4 * (3 / 2 : ℝ)) / su2BesselI 0 (4 * (3 / 2 : ℝ)) ∧
    su2WilsonRatio (5 * (3 / 2 : ℝ)) 1 < 8078 / 10000 ∧
    (9307 / 10000 : ℝ) < su2BesselI 1 (5 * (3 / 2 : ℝ)) / su2BesselI 0 (5 * (3 / 2 : ℝ)) := by
  rcases besselQ_mult_150_3 with ⟨a0l, a0h, a1l, a1h, a2l, a2h⟩
  rcases besselQ_mult_150_4 with ⟨b0l, b0h, b1l, b1h, b2l, b2h⟩
  rcases besselQ_mult_150_5 with ⟨c0l, c0h, c1l, c1h, c2l, c2h⟩
  have ha0 := su2BesselI_bounds_of_rat 0 8 (9/2) (17480/1000) (17482/1000) (by norm_num) (by norm_num) a0l a0h
  have ha1 := su2BesselI_bounds_of_rat 1 8 (9/2) (15389/1000) (15390/1000) (by norm_num) (by norm_num) a1l a1h
  have ha2 := su2BesselI_bounds_of_rat 2 8 (9/2) (10641/1000) (10642/1000) (by norm_num) (by norm_num) a2l a2h
  have hb0 := su2BesselI_bounds_of_rat 0 9 6 (67231/1000) (67238/1000) (by norm_num) (by norm_num) b0l b0h
  have hb1 := su2BesselI_bounds_of_rat 1 9 6 (61340/1000) (61343/1000) (by norm_num) (by norm_num) b1l b1h
  have hb2 := su2BesselI_bounds_of_rat 2 9 6 (46786/1000) (46788/1000) (by norm_num) (by norm_num) b2l b2h
  have hc0 := su2BesselI_bounds_of_rat 0 11 (15/2) (268158/1000) (268164/1000) (by norm_num) (by norm_num) c0l c0h
  have hc1 := su2BesselI_bounds_of_rat 1 11 (15/2) (249583/1000) (249586/1000) (by norm_num) (by norm_num) c1l c1h
  have hc2 := su2BesselI_bounds_of_rat 2 11 (15/2) (201605/1000) (201606/1000) (by norm_num) (by norm_num) c2l c2h
  norm_num at ha0 ha1 ha2 hb0 hb1 hb2 hc0 hc1 hc2
  rw [show (3 * (3 / 2 : ℝ)) = (9 / 2 : ℝ) by norm_num,
      show (4 * (3 / 2 : ℝ)) = (6 : ℝ) by norm_num,
      show (5 * (3 / 2 : ℝ)) = (15 / 2 : ℝ) by norm_num]
  rw [su2WilsonRatio_eq_besselI_div (by norm_num) 1,
      su2WilsonRatio_eq_besselI_div (by norm_num) 1,
      su2WilsonRatio_eq_besselI_div (by norm_num) 1]
  simp only [Nat.reduceAdd]
  exact ⟨
    ratio_lt_of_iv (by linarith [ha1.1]) ha2.2 ha1.1 (by norm_num) (by norm_num),
    lt_ratio_of_iv (by linarith [ha0.1]) ha1.1 ha0.2 (by norm_num) (by norm_num),
    ratio_lt_of_iv (by linarith [hb1.1]) hb2.2 hb1.1 (by norm_num) (by norm_num),
    lt_ratio_of_iv (by linarith [hb0.1]) hb1.1 hb0.2 (by norm_num) (by norm_num),
    ratio_lt_of_iv (by linarith [hc1.1]) hc2.2 hc1.1 (by norm_num) (by norm_num),
    lt_ratio_of_iv (by linarith [hc0.1]) hc1.1 hc0.2 (by norm_num) (by norm_num)⟩

end LiteralBesselFrontier

/-! ## 2. Pure-Kernel Layer-2 `SU(2)` Contraction vs Gate-1 `U(1)` Divergence on the 2D Skeleton -/

section PureKernelLayer2

/-- Exact literal Layer-2 `SU(2)` 6-orbit weight on the verified 90-directed-edge 2D boundary
skeleton: owning-cube factor `u_{1/2}(s_own * β)` times 1-link convolution `u_{1/2}(β) * u_{1/2}(5β)`. -/
def skel2DWeightSU2 (β : ℝ) (i : Fin 6) : ℝ :=
  su2WilsonRatio ((skel2DOrbitSOwn i : ℝ) * β) 1 *
    (su2WilsonRatio β 1 * su2WilsonRatio (5 * β) 1)

/-- Exact literal Gate-1 `U(1)` 6-orbit weight on the same 90-directed-edge 2D boundary skeleton. -/
def skel2DWeightU1 (β : ℝ) (i : Fin 6) : ℝ :=
  (su2BesselI 1 ((skel2DOrbitSOwn i : ℝ) * β) / su2BesselI 0 ((skel2DOrbitSOwn i : ℝ) * β)) *
    ((su2BesselI 1 β / su2BesselI 0 β) * (su2BesselI 1 (5 * β) / su2BesselI 0 (5 * β)))

private lemma su2WilsonRatio_nonneg_of_pos {x : ℝ} (hx : 0 < x) (m : ℕ) :
    0 ≤ su2WilsonRatio x m := by
  rw [su2WilsonRatio_eq_besselI_div hx.ne' m]
  exact div_nonneg (su2BesselI_pos (m + 1) hx).le (su2BesselI_pos 1 hx).le

private lemma u1Ratio_nonneg_of_pos {x : ℝ} (hx : 0 < x) :
    0 ≤ su2BesselI 1 x / su2BesselI 0 x :=
  div_nonneg (su2BesselI_pos 1 hx).le (su2BesselI_pos 0 hx).le

private lemma skel2D_su2_step_of_bounds {β u1 u3 u4 u5 ρ : ℝ} {v : Fin 6 → ℝ}
    (hβ : 0 < β) (hv : ∀ i, 0 ≤ v i)
    (hu1 : su2WilsonRatio β 1 ≤ u1)
    (hu3 : su2WilsonRatio (3 * β) 1 ≤ u3)
    (hu4 : su2WilsonRatio (4 * β) 1 ≤ u4)
    (hu5 : su2WilsonRatio (5 * β) 1 ≤ u5)
    (hcw : ∀ i : Fin 6,
      (match skel2DOrbitSOwn i with | 3 => u3 | 4 => u4 | _ => u5) * (u1 * u5) *
        (∑ j : Fin 6, (skel2DQuotMat i j : ℝ) * v j) ≤ ρ * v i) :
    ∀ i : Fin 6, skel2DQuotMul (skel2DWeightSU2 β) v i ≤ ρ * v i := by
  intro i
  unfold skel2DQuotMul skel2DWeightSU2
  have hsum_nn : 0 ≤ ∑ j : Fin 6, (skel2DQuotMat i j : ℝ) * v j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hv j)
  have hu1_nn : 0 ≤ su2WilsonRatio β 1 := su2WilsonRatio_nonneg_of_pos hβ 1
  have hu5_nn : 0 ≤ su2WilsonRatio (5 * β) 1 := su2WilsonRatio_nonneg_of_pos (by linarith) 1
  have hconv_nn : 0 ≤ su2WilsonRatio β 1 * su2WilsonRatio (5 * β) 1 := mul_nonneg hu1_nn hu5_nn
  have hconv_le : su2WilsonRatio β 1 * su2WilsonRatio (5 * β) 1 ≤ u1 * u5 :=
    mul_le_mul hu1 hu5 hu5_nn (hu1_nn.trans hu1)
  have hown_le : su2WilsonRatio ((skel2DOrbitSOwn i : ℝ) * β) 1 ≤
      match skel2DOrbitSOwn i with | 3 => u3 | 4 => u4 | _ => u5 := by
    fin_cases i <;> simp only [skel2DOrbitSOwn, Nat.cast_ofNat]
    · exact hu5
    · exact hu4
    · exact hu5
    · exact hu4
    · exact hu3
    · exact hu4
  have hown_nn : 0 ≤ su2WilsonRatio ((skel2DOrbitSOwn i : ℝ) * β) 1 := by
    fin_cases i <;> simp only [skel2DOrbitSOwn, Nat.cast_ofNat] <;>
      exact su2WilsonRatio_nonneg_of_pos (by linarith) 1
  have hw_le : su2WilsonRatio ((skel2DOrbitSOwn i : ℝ) * β) 1 *
        (su2WilsonRatio β 1 * su2WilsonRatio (5 * β) 1) ≤
      (match skel2DOrbitSOwn i with | 3 => u3 | 4 => u4 | _ => u5) * (u1 * u5) :=
    mul_le_mul hown_le hconv_le hconv_nn (hown_nn.trans hown_le)
  exact (mul_le_mul_of_nonneg_right hw_le hsum_nn).trans (hcw i)

private lemma skel2D_u1_step_of_bounds {β a1 a3 a4 a5 ρ : ℝ} {v : Fin 6 → ℝ}
    (hβ : 0 < β) (hv : ∀ i, 0 ≤ v i)
    (ha1_nn : 0 ≤ a1) (ha5_nn : 0 ≤ a5)
    (ha1 : a1 ≤ su2BesselI 1 β / su2BesselI 0 β)
    (ha3 : a3 ≤ su2BesselI 1 (3 * β) / su2BesselI 0 (3 * β))
    (ha4 : a4 ≤ su2BesselI 1 (4 * β) / su2BesselI 0 (4 * β))
    (ha5 : a5 ≤ su2BesselI 1 (5 * β) / su2BesselI 0 (5 * β))
    (hcw : ∀ i : Fin 6,
      ρ * v i ≤ (match skel2DOrbitSOwn i with | 3 => a3 | 4 => a4 | _ => a5) * (a1 * a5) *
        (∑ j : Fin 6, (skel2DQuotMat i j : ℝ) * v j)) :
    ∀ i : Fin 6, ρ * v i ≤ skel2DQuotMul (skel2DWeightU1 β) v i := by
  intro i
  unfold skel2DQuotMul skel2DWeightU1
  have hsum_nn : 0 ≤ ∑ j : Fin 6, (skel2DQuotMat i j : ℝ) * v j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hv j)
  have hconv_le : a1 * a5 ≤
      (su2BesselI 1 β / su2BesselI 0 β) * (su2BesselI 1 (5 * β) / su2BesselI 0 (5 * β)) :=
    mul_le_mul ha1 ha5 ha5_nn (u1Ratio_nonneg_of_pos hβ)
  have hown_le : (match skel2DOrbitSOwn i with | 3 => a3 | 4 => a4 | _ => a5) ≤
      su2BesselI 1 ((skel2DOrbitSOwn i : ℝ) * β) / su2BesselI 0 ((skel2DOrbitSOwn i : ℝ) * β) := by
    fin_cases i <;> simp only [skel2DOrbitSOwn, Nat.cast_ofNat]
    · exact ha5
    · exact ha4
    · exact ha5
    · exact ha4
    · exact ha3
    · exact ha4
  have hown_nn : 0 ≤ su2BesselI 1 ((skel2DOrbitSOwn i : ℝ) * β) / su2BesselI 0 ((skel2DOrbitSOwn i : ℝ) * β) := by
    fin_cases i <;> simp only [skel2DOrbitSOwn, Nat.cast_ofNat] <;>
      exact u1Ratio_nonneg_of_pos (by linarith)
  have hw_le : (match skel2DOrbitSOwn i with | 3 => a3 | 4 => a4 | _ => a5) * (a1 * a5) ≤
      (su2BesselI 1 ((skel2DOrbitSOwn i : ℝ) * β) / su2BesselI 0 ((skel2DOrbitSOwn i : ℝ) * β)) *
        ((su2BesselI 1 β / su2BesselI 0 β) * (su2BesselI 1 (5 * β) / su2BesselI 0 (5 * β))) :=
    mul_le_mul hown_le hconv_le (mul_nonneg ha1_nn ha5_nn) hown_nn
  exact (hcw i).trans (mul_le_mul_of_nonneg_right hw_le hsum_nn)

/-- Certified positive `Fin 6` Collatz–Wielandt witnesses for `β ∈ {7/5, 29/20, 3/2}`. -/
def vSU2_140 : Fin 6 → ℝ := ![1000, 1360, 903, 1268, 1402, 1234]
def vU1_140  : Fin 6 → ℝ := ![1000, 1412, 892, 1306, 1535, 1248]
def vSU2_145 : Fin 6 → ℝ := ![1000, 1363, 903, 1270, 1410, 1234]
def vU1_145  : Fin 6 → ℝ := ![1000, 1413, 892, 1307, 1538, 1248]
def vSU2_150 : Fin 6 → ℝ := ![1000, 1365, 902, 1272, 1417, 1235]
def vU1_150  : Fin 6 → ℝ := ![1000, 1414, 892, 1308, 1542, 1248]

/-- **Pure-Kernel Layer-2 `SU(2)` Contraction vs Gate-1 `U(1)` Divergence at `β = 7/5 = 1.40`
(`layer2_2d_skeleton_su2_vs_u1_140`)**:
100% verified inside the Lean 4 kernel on the exact 6-orbit equitable quotient of the 90-directed-edge
periodic 2D boundary skeleton of `[0, 3)^3`:
- `SU(2)` decays exponentially at rate `≤ (77/100)^n`,
- Gate-1 `U(1)` diverges exponentially at rate `≥ (186/100)^n`! -/
theorem layer2_2d_skeleton_su2_vs_u1_140 :
    (∀ (n : ℕ) (i : Fin 6), (skel2DQuotMul (skel2DWeightSU2 (7 / 5)))^[n] vSU2_140 i ≤
      (77 / 100 : ℝ) ^ n * vSU2_140 i) ∧
    (∀ (n : ℕ) (i : Fin 6), (186 / 100 : ℝ) ^ n * vU1_140 i ≤
      (skel2DQuotMul (skel2DWeightU1 (7 / 5)))^[n] vU1_140 i) := by
  have hb := literal_bessel_enclosures_140
  have hm := literal_layer2_multiples_140
  have hβ : (0 : ℝ) < 7 / 5 := by norm_num
  have hw_su2 : ∀ i, 0 ≤ skel2DWeightSU2 (7 / 5) i := fun i => by
    unfold skel2DWeightSU2
    fin_cases i <;> simp only [skel2DOrbitSOwn, Nat.cast_ofNat] <;>
      exact mul_nonneg (su2WilsonRatio_nonneg_of_pos (by linarith) 1)
        (mul_nonneg (su2WilsonRatio_nonneg_of_pos hβ 1) (su2WilsonRatio_nonneg_of_pos (by linarith) 1))
  have hw_u1 : ∀ i, 0 ≤ skel2DWeightU1 (7 / 5) i := fun i => by
    unfold skel2DWeightU1
    fin_cases i <;> simp only [skel2DOrbitSOwn, Nat.cast_ofNat] <;>
      exact mul_nonneg (u1Ratio_nonneg_of_pos (by linarith))
        (mul_nonneg (u1Ratio_nonneg_of_pos hβ) (u1Ratio_nonneg_of_pos (by linarith)))
  have hv1 : ∀ i, 0 ≤ vSU2_140 i := fun i => by fin_cases i <;> norm_num [vSU2_140]
  have hv2 : ∀ i, 0 ≤ vU1_140 i := fun i => by fin_cases i <;> norm_num [vU1_140]
  constructor
  · refine skel2D_cw_upper_pow hw_su2 (by norm_num) ?_
    refine skel2D_su2_step_of_bounds hβ hv1 hb.2.1.le hm.1.le hm.2.2.1.le hm.2.2.2.2.1.le ?_
    intro i; fin_cases i <;>
      norm_num [skel2DOrbitSOwn, skel2DQuotMat, vSU2_140, Fin.sum_univ_succ]
  · refine skel2D_cw_lower_pow hw_u1 (by norm_num) ?_
    refine skel2D_u1_step_of_bounds hβ hv2 (by norm_num) (by norm_num)
      hb.2.2.2.2.2.2.2.2.1.le hm.2.1.le hm.2.2.2.1.le hm.2.2.2.2.2.le ?_
    intro i; fin_cases i <;>
      norm_num [skel2DOrbitSOwn, skel2DQuotMat, vU1_140, Fin.sum_univ_succ]

/-- **Pure-Kernel Layer-2 `SU(2)` Contraction vs Gate-1 `U(1)` Divergence at `β = 29/20 = 1.45`
(`layer2_2d_skeleton_su2_vs_u1_145`)**:
`SU(2)` contracts `≤ (81/100)^n`, Gate-1 `U(1)` diverges `≥ (192/100)^n`. -/
theorem layer2_2d_skeleton_su2_vs_u1_145 :
    (∀ (n : ℕ) (i : Fin 6), (skel2DQuotMul (skel2DWeightSU2 (29 / 20)))^[n] vSU2_145 i ≤
      (81 / 100 : ℝ) ^ n * vSU2_145 i) ∧
    (∀ (n : ℕ) (i : Fin 6), (192 / 100 : ℝ) ^ n * vU1_145 i ≤
      (skel2DQuotMul (skel2DWeightU1 (29 / 20)))^[n] vU1_145 i) := by
  have hb := literal_bessel_enclosures_145
  have hm := literal_layer2_multiples_145
  have hβ : (0 : ℝ) < 29 / 20 := by norm_num
  have hw_su2 : ∀ i, 0 ≤ skel2DWeightSU2 (29 / 20) i := fun i => by
    unfold skel2DWeightSU2
    fin_cases i <;> simp only [skel2DOrbitSOwn, Nat.cast_ofNat] <;>
      exact mul_nonneg (su2WilsonRatio_nonneg_of_pos (by linarith) 1)
        (mul_nonneg (su2WilsonRatio_nonneg_of_pos hβ 1) (su2WilsonRatio_nonneg_of_pos (by linarith) 1))
  have hw_u1 : ∀ i, 0 ≤ skel2DWeightU1 (29 / 20) i := fun i => by
    unfold skel2DWeightU1
    fin_cases i <;> simp only [skel2DOrbitSOwn, Nat.cast_ofNat] <;>
      exact mul_nonneg (u1Ratio_nonneg_of_pos (by linarith))
        (mul_nonneg (u1Ratio_nonneg_of_pos hβ) (u1Ratio_nonneg_of_pos (by linarith)))
  have hv1 : ∀ i, 0 ≤ vSU2_145 i := fun i => by fin_cases i <;> norm_num [vSU2_145]
  have hv2 : ∀ i, 0 ≤ vU1_145 i := fun i => by fin_cases i <;> norm_num [vU1_145]
  constructor
  · refine skel2D_cw_upper_pow hw_su2 (by norm_num) ?_
    refine skel2D_su2_step_of_bounds hβ hv1 hb.2.1.le hm.1.le hm.2.2.1.le hm.2.2.2.2.1.le ?_
    intro i; fin_cases i <;>
      norm_num [skel2DOrbitSOwn, skel2DQuotMat, vSU2_145, Fin.sum_univ_succ]
  · refine skel2D_cw_lower_pow hw_u1 (by norm_num) ?_
    refine skel2D_u1_step_of_bounds hβ hv2 (by norm_num) (by norm_num)
      hb.2.2.2.2.2.2.2.2.1.le hm.2.1.le hm.2.2.2.1.le hm.2.2.2.2.2.le ?_
    intro i; fin_cases i <;>
      norm_num [skel2DOrbitSOwn, skel2DQuotMat, vU1_145, Fin.sum_univ_succ]

/-- **Pure-Kernel Layer-2 `SU(2)` Contraction vs Gate-1 `U(1)` Divergence at `β = 3/2 = 1.50`
(`layer2_2d_skeleton_su2_vs_u1_150`)**:
`SU(2)` contracts `≤ (84/100)^n`, Gate-1 `U(1)` diverges `≥ (197/100)^n`. -/
theorem layer2_2d_skeleton_su2_vs_u1_150 :
    (∀ (n : ℕ) (i : Fin 6), (skel2DQuotMul (skel2DWeightSU2 (3 / 2)))^[n] vSU2_150 i ≤
      (84 / 100 : ℝ) ^ n * vSU2_150 i) ∧
    (∀ (n : ℕ) (i : Fin 6), (197 / 100 : ℝ) ^ n * vU1_150 i ≤
      (skel2DQuotMul (skel2DWeightU1 (3 / 2)))^[n] vU1_150 i) := by
  have hb := literal_bessel_enclosures_150
  have hm := literal_layer2_multiples_150
  have hβ : (0 : ℝ) < 3 / 2 := by norm_num
  have hw_su2 : ∀ i, 0 ≤ skel2DWeightSU2 (3 / 2) i := fun i => by
    unfold skel2DWeightSU2
    fin_cases i <;> simp only [skel2DOrbitSOwn, Nat.cast_ofNat] <;>
      exact mul_nonneg (su2WilsonRatio_nonneg_of_pos (by linarith) 1)
        (mul_nonneg (su2WilsonRatio_nonneg_of_pos hβ 1) (su2WilsonRatio_nonneg_of_pos (by linarith) 1))
  have hw_u1 : ∀ i, 0 ≤ skel2DWeightU1 (3 / 2) i := fun i => by
    unfold skel2DWeightU1
    fin_cases i <;> simp only [skel2DOrbitSOwn, Nat.cast_ofNat] <;>
      exact mul_nonneg (u1Ratio_nonneg_of_pos (by linarith))
        (mul_nonneg (u1Ratio_nonneg_of_pos hβ) (u1Ratio_nonneg_of_pos (by linarith)))
  have hv1 : ∀ i, 0 ≤ vSU2_150 i := fun i => by fin_cases i <;> norm_num [vSU2_150]
  have hv2 : ∀ i, 0 ≤ vU1_150 i := fun i => by fin_cases i <;> norm_num [vU1_150]
  constructor
  · refine skel2D_cw_upper_pow hw_su2 (by norm_num) ?_
    refine skel2D_su2_step_of_bounds hβ hv1 hb.2.1.le hm.1.le hm.2.2.1.le hm.2.2.2.2.1.le ?_
    intro i; fin_cases i <;>
      norm_num [skel2DOrbitSOwn, skel2DQuotMat, vSU2_150, Fin.sum_univ_succ]
  · refine skel2D_cw_lower_pow hw_u1 (by norm_num) ?_
    refine skel2D_u1_step_of_bounds hβ hv2 (by norm_num) (by norm_num)
      hb.2.2.2.2.2.2.2.2.1.le hm.2.1.le hm.2.2.2.1.le hm.2.2.2.2.2.le ?_
    intro i; fin_cases i <;>
      norm_num [skel2DOrbitSOwn, skel2DQuotMat, vU1_150, Fin.sum_univ_succ]

end PureKernelLayer2

/-! ## 3. Mandatory Gate-1 Controls: 4D `U(1)` Divergence & 4D Abelianized Global Failure -/

section Gate1Controls4D

private lemma evalPoly2R_nonneg_dec (ts : List (ℕ × ℕ × ℕ)) {w1 w2 : ℝ}
    (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) : 0 ≤ evalPoly2R ts w1 w2 := by
  induction ts with
  | nil => simp [evalPoly2R]
  | cons hd tl ih =>
    rcases hd with ⟨p1, p2, c⟩
    simp only [evalPoly2R]
    exact add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg c) (pow_nonneg h1 p1))
      (pow_nonneg h2 p2)) ih

private lemma evalPoly2R_mono_dec (ts : List (ℕ × ℕ × ℕ)) {w1 w1' w2 w2' : ℝ}
    (h1 : 0 ≤ w1) (h1' : w1 ≤ w1') (h2 : 0 ≤ w2) (h2' : w2 ≤ w2') :
    evalPoly2R ts w1 w2 ≤ evalPoly2R ts w1' w2' := by
  induction ts with
  | nil => simp [evalPoly2R]
  | cons hd tl ih =>
    rcases hd with ⟨p1, p2, c⟩
    simp only [evalPoly2R]
    have hterm : (c : ℝ) * w1 ^ p1 * w2 ^ p2 ≤ (c : ℝ) * w1' ^ p1 * w2' ^ p2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 h1' p1) (Nat.cast_nonneg c))
        (pow_le_pow_left₀ h2 h2' p2) (pow_nonneg h2 p2)
        (mul_nonneg (Nat.cast_nonneg c) (pow_nonneg (h1.trans h1') p1))
    linarith

private lemma u1BareStep_mono_dec {u u' : ℝ} (hu : 0 ≤ u) (huu' : u ≤ u')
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
  · have hsum : u1K4Poly0 u + u1K4Poly1 u * x.2.1 + u1K4Poly2 u * x.2.1 ^ 2 + u1K4Poly3 u * x.2.1 ^ 3 ≤
        u1K4Poly0 u' + u1K4Poly1 u' * y.2.1 + u1K4Poly2 u' * y.2.1 ^ 2 + u1K4Poly3 u' * y.2.1 ^ 3 := by
      have hm1 := mul_le_mul hp41 h2 hx2 (hp41_nn.trans hp41)
      have hm2 := mul_le_mul hp42 (pow_le_pow_left₀ hx2 h2 2) (pow_nonneg hx2 2) (hp42_nn.trans hp42)
      have hm3 := mul_le_mul hp43 (pow_le_pow_left₀ hx2 h2 3) (pow_nonneg hx2 3) (hp43_nn.trans hp43)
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

private theorem u1_l4_divergence_of_ratio_ge {β : ℝ}
    (hge : (4535 / 10000 : ℝ) ≤ su2BesselI 1 β / su2BesselI 0 β) :
    let u := su2BesselI 1 β / su2BesselI 0 β
    (∀ k : ℕ, 4 * (6 / 5 : ℝ) ^ k ≤ ((u1BareStep u)^[6 + k] (0, 0, 0)).1) ∧
    (∀ M : ℝ, ∃ n : ℕ, M < ((u1BareStep u)^[n] (0, 0, 0)).1) := by
  intro u
  set u102 := su2BesselI 1 (51 / 50) / su2BesselI 0 (51 / 50)
  have hu102_lo : (4534 / 10000 : ℝ) < u102 := literal_su2_u1_bessel_enclosures_102.2.2.2.2.2.2.2.2.1
  have hu102_hi : u102 < (4535 / 10000 : ℝ) := literal_su2_u1_bessel_enclosures_102.2.2.2.2.2.2.2.2.2
  have hu102_nn : 0 ≤ u102 := by linarith
  have hu_le : u102 ≤ u := by dsimp only [u]; linarith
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
      have hnn := u1BareStep_mono_dec le_rfl hu102_nn (0, 0, 0) ((u1BareStep u102)^[m] (0, 0, 0))
        le_rfl le_rfl le_rfl h1 h2 h3
      have h0eq : u1BareStep 0 (0, 0, 0) = (0, 0, 0) := by simp [u1BareStep]
      rw [h0eq] at hnn
      have hmon := u1BareStep_mono_dec hu102_nn hu_le _ _ h1 h2 h3 hl1 hl2 hl3
      simp only [Function.iterate_succ_apply']
      exact ⟨hnn.1, hnn.2.1, hnn.2.2, hmon.1, hmon.2.1, hmon.2.2⟩
  refine ⟨fun k => (u1_l4_divergence_at_102.1 k).trans (hiter (6 + k)).2.2.2.1, fun M => ?_⟩
  rcases u1_l4_divergence_at_102.2 M with ⟨n, hn⟩
  exact ⟨n, lt_of_lt_of_le hn (hiter n).2.2.2.1⟩

private theorem abelianized_su2_global_failure_of_ratios_ge {β : ℝ}
    (h12 : (244619 / 1000000 : ℝ) ≤ su2WilsonRatio β 1)
    (h1 : (40715 / 1000000 : ℝ) ≤ su2WilsonRatio β 2) :
    let u12 := su2WilsonRatio β 1
    let u1 := su2WilsonRatio β 2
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
        mul_nonneg (evalPoly2R_nonneg_dec _ hw1_nn hw2_nn) (pow_nonneg hx2 r.val)
    have hsp_le :
        (∑ r : Fin 4, evalPoly2R (sp4Ab1 r) (c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a)
          (c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) * x.2.1 ^ r.val) ≤
        (∑ r : Fin 4, evalPoly2R (sp4Ab1 r) (c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12)
          (c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1) * y.2.1 ^ r.val) :=
      Finset.sum_le_sum fun r _ =>
        mul_le_mul (evalPoly2R_mono_dec _ hw1_nn hw1_le hw2_nn hw2_le)
          (pow_le_pow_left₀ hx2 hxy2 r.val) (pow_nonneg hx2 r.val)
          (evalPoly2R_nonneg_dec _ (hw1_nn.trans hw1_le) (hw2_nn.trans hw2_le))
    have hv1s : (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) ^ 2 ≤ (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12) ^ 2 :=
      pow_le_pow_left₀ hv1_nn hv1_le 2
    have hv2s : (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) ^ 2 ≤ (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1) ^ 2 :=
      pow_le_pow_left₀ hv2_nn hv2_le 2
    have hvv : (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) * (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) ≤
        (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12) * (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1) :=
      mul_le_mul hv1_le hv2_le hv2_nn (hv1_nn.trans hv1_le)
    have hc1_le :
        1 + 2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) +
          2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) * (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) +
          (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) ^ 2 ≤
        1 + 2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12) +
          2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12) * (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1) +
          (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1) ^ 2 := by linarith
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
        mul_le_mul (evalPoly2R_mono_dec _ hw1_nn hw1_le hw2_nn hw2_le)
          (pow_le_pow_left₀ hx2a_nn2 hx2_le2 r.val) (pow_nonneg hx2a_nn2 r.val)
          (evalPoly2R_nonneg_dec _ (hw1_nn.trans hw1_le) (hw2_nn.trans hw2_le))
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum fun r _ =>
        mul_le_mul (evalPoly2R_mono_dec _ hw1_nn hw1_le hw2_nn hw2_le)
          (pow_le_pow_left₀ hx2a_nn2 hx2_le2 r.val) (pow_nonneg hx2a_nn2 r.val)
          (evalPoly2R_nonneg_dec _ (hw1_nn.trans hw1_le) (hw2_nn.trans hw2_le))
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hm := mul_le_mul hx2_le1 hx2_le3 hx2a_nn3 (hx2a_nn1.trans hx2_le1)
      linarith
  have hfail102 := abelianized_su2_global_failure_at_102 c4 c3 hc4 hc3
  have hmax_le : max obsa.1 (max obsa.2.1 obsa.2.2) ≤ max obs.1 (max obs.2.1 obs.2.2) :=
    max_le_max hobs_le.1 (max_le_max hobs_le.2.1 hobs_le.2.2)
  exact lt_of_lt_of_le hfail102 hmax_le

theorem u1_l4_divergence_at_140 :
    let u := su2BesselI 1 (7 / 5) / su2BesselI 0 (7 / 5)
    (∀ k : ℕ, 4 * (6 / 5 : ℝ) ^ k ≤ ((u1BareStep u)^[6 + k] (0, 0, 0)).1) ∧
    (∀ M : ℝ, ∃ n : ℕ, M < ((u1BareStep u)^[n] (0, 0, 0)).1) :=
  u1_l4_divergence_of_ratio_ge (by linarith [literal_bessel_enclosures_140.2.2.2.2.2.2.2.2.1])

theorem u1_l4_divergence_at_145 :
    let u := su2BesselI 1 (29 / 20) / su2BesselI 0 (29 / 20)
    (∀ k : ℕ, 4 * (6 / 5 : ℝ) ^ k ≤ ((u1BareStep u)^[6 + k] (0, 0, 0)).1) ∧
    (∀ M : ℝ, ∃ n : ℕ, M < ((u1BareStep u)^[n] (0, 0, 0)).1) :=
  u1_l4_divergence_of_ratio_ge (by linarith [literal_bessel_enclosures_145.2.2.2.2.2.2.2.2.1])

theorem u1_l4_divergence_at_150 :
    let u := su2BesselI 1 (3 / 2) / su2BesselI 0 (3 / 2)
    (∀ k : ℕ, 4 * (6 / 5 : ℝ) ^ k ≤ ((u1BareStep u)^[6 + k] (0, 0, 0)).1) ∧
    (∀ M : ℝ, ∃ n : ℕ, M < ((u1BareStep u)^[n] (0, 0, 0)).1) :=
  u1_l4_divergence_of_ratio_ge (by linarith [literal_bessel_enclosures_150.2.2.2.2.2.2.2.2.1])

theorem abelianized_su2_global_failure_at_140 :
    let u12 := su2WilsonRatio (7 / 5) 1
    let u1 := su2WilsonRatio (7 / 5) 2
    ∀ c4 c3 : ℝ, 0 < c4 → 0 < c3 →
      let x2 := (abBareStep u12 u1 c4 c3)^[2] (0, 0, 0)
      let obs := abBareObs u12 u1 c4 c3 x2
      1 < max obs.1 (max obs.2.1 obs.2.2) :=
  abelianized_su2_global_failure_of_ratios_ge
    (by linarith [literal_bessel_enclosures_140.1])
    (by linarith [literal_bessel_enclosures_140.2.2.1])

theorem abelianized_su2_global_failure_at_145 :
    let u12 := su2WilsonRatio (29 / 20) 1
    let u1 := su2WilsonRatio (29 / 20) 2
    ∀ c4 c3 : ℝ, 0 < c4 → 0 < c3 →
      let x2 := (abBareStep u12 u1 c4 c3)^[2] (0, 0, 0)
      let obs := abBareObs u12 u1 c4 c3 x2
      1 < max obs.1 (max obs.2.1 obs.2.2) :=
  abelianized_su2_global_failure_of_ratios_ge
    (by linarith [literal_bessel_enclosures_145.1])
    (by linarith [literal_bessel_enclosures_145.2.2.1])

theorem abelianized_su2_global_failure_at_150 :
    let u12 := su2WilsonRatio (3 / 2) 1
    let u1 := su2WilsonRatio (3 / 2) 2
    ∀ c4 c3 : ℝ, 0 < c4 → 0 < c3 →
      let x2 := (abBareStep u12 u1 c4 c3)^[2] (0, 0, 0)
      let obs := abBareObs u12 u1 c4 c3 x2
      1 < max obs.1 (max obs.2.1 obs.2.2) :=
  abelianized_su2_global_failure_of_ratios_ge
    (by linarith [literal_bessel_enclosures_150.1])
    (by linarith [literal_bessel_enclosures_150.2.2.1])

end Gate1Controls4D

/-! ## 4. Unconditional `DMAX = 3` 3D `K₃ + K₂` Bare Contraction vs 3D Abelianized Failure -/

section Bare3DContraction

/-- Exact symbolic `DMAX = 3` 3D `K₃ + K₂` bare Knaster–Tarski step for `SU(2)` (with exact
non-Abelian Peter–Weyl `1/d` factors `1, 1/2, 1/3, 1/4, 1/5`). -/
def su2Bare3DStep (u12 u1 c3 c2 : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let w1 := c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12
  let w2 := c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1
  let v1 := c2 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12
  let v2 := c2 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1
  let a32 := x.1
  let a23 := x.2.1
  let a22 := x.2.2
  let p0 := (1 + a23 ^ 2) + 2 * w1 * a23 + w2 * a23 ^ 2
  let p1 := w1 * (1 + 2 * a23 ^ 2) + 2 * (1 + w2) * a23
  let p2 := (1 + w2) * a23 ^ 2 + 2 * w1 * a23 + w2 * (1 + a23 ^ 2)
  let p3 := w1 * a23 ^ 2 + 2 * w2 * a23
  let p4 := w2 * a23 ^ 2
  let q0 := w1 + a23 * (1 + w2)
  let q1 := (1 + w2) + 2 * w1 * a23
  let q2 := w1 + a23 * (1 + 2 * w2)
  let q3 := w2 + w1 * a23
  let q4 := w2 * a23
  let W32 := p0 ^ 2 * q0 + (1 / 2 : ℝ) * p1 ^ 2 * q1 + (1 / 3 : ℝ) * p2 ^ 2 * q2 +
    (1 / 4 : ℝ) * p3 ^ 2 * q3 + (1 / 5 : ℝ) * p4 ^ 2 * q4
  (u12 ^ 2 * W32, u12 ^ 2 * (v1 + a22 * (1 + v2)), u12 ^ 2 * (v1 + a32 * (1 + v2)))

/-- Exact symbolic `DMAX = 3` 3D `K₃ + K₂` bare observables `(k3_d1, k3_d3t, k2_d1)` for `SU(2)`. -/
def su2Bare3DObs (u12 u1 c3 c2 : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let w1 := c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12
  let w2 := c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1
  let b3 := (2 : ℝ) ^ ((1 : ℝ) / 3) / c3
  let b2 := (2 : ℝ) ^ ((1 : ℝ) / 3) / c2
  let a32 := x.1
  let a23 := x.2.1
  let a22 := x.2.2
  let p0 := (1 + a23 ^ 2) + 2 * w1 * a23 + w2 * a23 ^ 2
  let p1 := w1 * (1 + 2 * a23 ^ 2) + 2 * (1 + w2) * a23
  let p2 := (1 + w2) * a23 ^ 2 + 2 * w1 * a23 + w2 * (1 + a23 ^ 2)
  let p3 := w1 * a23 ^ 2 + 2 * w2 * a23
  let r0 := 2 * a23
  let r1 := 1 + 2 * a23 ^ 2
  let r2 := 2 * a23
  let r3 := a23 ^ 2
  let k3_d1 := b3 * (p0 ^ 2 * r0 + (1 / 2 : ℝ) * p1 ^ 2 * r1 + (1 / 3 : ℝ) * p2 ^ 2 * r2 +
    (1 / 4 : ℝ) * p3 ^ 2 * r3)
  let k3_d3t := b3 ^ 3 * (r0 ^ 3 + (1 / 2 : ℝ) * r1 ^ 3 + (1 / 3 : ℝ) * r2 ^ 3 +
    (1 / 4 : ℝ) * r3 ^ 3)
  let k2_d1 := b2 * (a32 + a22)
  (k3_d1, k3_d3t, k2_d1)

/-- Identical 3D `K₃ + K₂` bare `k3_d3t` observable with Abelianized `1/d → 1` (`abBare3DK3D3t`). -/
def abBare3DK3D3t (c3 a23 : ℝ) : ℝ :=
  ((2 : ℝ) ^ ((1 : ℝ) / 3) / c3) ^ 3 *
    ((2 * a23) ^ 3 + (1 + 2 * a23 ^ 2) ^ 3 + (2 * a23) ^ 3 + (a23 ^ 2) ^ 3)

private lemma rpow_cube_root_bounds_dec :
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

private lemma abBare3DK3D3t_ge {c3 a23 : ℝ} (hc3 : 0 < c3) (ha : 0 ≤ a23) :
    2 / c3 ^ 3 ≤ abBare3DK3D3t c3 a23 := by
  unfold abBare3DK3D3t
  have hr21 : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [div_pow, hr21]
  have hge1 : (1 : ℝ) ≤ (2 * a23) ^ 3 + (1 + 2 * a23 ^ 2) ^ 3 + (2 * a23) ^ 3 + (a23 ^ 2) ^ 3 := by
    have h1 : (1 : ℝ) ≤ (1 + 2 * a23 ^ 2) ^ 3 := one_le_pow₀ (by nlinarith)
    have h2 : 0 ≤ (2 * a23) ^ 3 := by positivity
    have h3 : 0 ≤ (a23 ^ 2) ^ 3 := by positivity
    linarith
  have hc3p : 0 ≤ 2 / c3 ^ 3 := by positivity
  calc 2 / c3 ^ 3 = (2 / c3 ^ 3) * 1 := (mul_one _).symm
    _ ≤ (2 / c3 ^ 3) * ((2 * a23) ^ 3 + (1 + 2 * a23 ^ 2) ^ 3 + (2 * a23) ^ 3 + (a23 ^ 2) ^ 3) :=
      mul_le_mul_of_nonneg_left hge1 hc3p

private theorem su2_3d_bare_of_bounds {u12 u1 u12h u1h c3 c2 k1b k2b k3b : ℝ}
    (hc3 : 0 < c3) (hc2 : 0 < c2)
    (hu12_nn : 0 ≤ u12) (hu12_le : u12 ≤ u12h)
    (hu1_nn : 0 ≤ u1) (hu1_le : u1 ≤ u1h)
    (hstep1 :
      let w1h := c3 * (15875 / 10000 : ℝ) * u12h
      let w2h := c3 * (20801 / 10000 : ℝ) * u1h
      let a : ℝ := 4 / 100
      let p0 := (1 + a ^ 2) + 2 * w1h * a + w2h * a ^ 2
      let p1 := w1h * (1 + 2 * a ^ 2) + 2 * (1 + w2h) * a
      let p2 := (1 + w2h) * a ^ 2 + 2 * w1h * a + w2h * (1 + a ^ 2)
      let p3 := w1h * a ^ 2 + 2 * w2h * a
      let p4 := w2h * a ^ 2
      let q0 := w1h + a * (1 + w2h)
      let q1 := (1 + w2h) + 2 * w1h * a
      let q2 := w1h + a * (1 + 2 * w2h)
      let q3 := w2h + w1h * a
      let q4 := w2h * a
      u12h ^ 2 * (p0 ^ 2 * q0 + (1 / 2 : ℝ) * p1 ^ 2 * q1 + (1 / 3 : ℝ) * p2 ^ 2 * q2 +
        (1 / 4 : ℝ) * p3 ^ 2 * q3 + (1 / 5 : ℝ) * p4 ^ 2 * q4) ≤ 12 / 100)
    (hstep2 :
      let v1h := c2 * (15875 / 10000 : ℝ) * u12h
      let v2h := c2 * (20801 / 10000 : ℝ) * u1h
      u12h ^ 2 * (v1h + (5 / 100 : ℝ) * (1 + v2h)) ≤ 4 / 100)
    (hstep3 :
      let v1h := c2 * (15875 / 10000 : ℝ) * u12h
      let v2h := c2 * (20801 / 10000 : ℝ) * u1h
      u12h ^ 2 * (v1h + (12 / 100 : ℝ) * (1 + v2h)) ≤ 5 / 100)
    (hobs1 :
      let w1h := c3 * (15875 / 10000 : ℝ) * u12h
      let w2h := c3 * (20801 / 10000 : ℝ) * u1h
      let a : ℝ := 4 / 100
      let p0 := (1 + a ^ 2) + 2 * w1h * a + w2h * a ^ 2
      let p1 := w1h * (1 + 2 * a ^ 2) + 2 * (1 + w2h) * a
      let p2 := (1 + w2h) * a ^ 2 + 2 * w1h * a + w2h * (1 + a ^ 2)
      let p3 := w1h * a ^ 2 + 2 * w2h * a
      let r0 := 2 * a; let r1 := 1 + 2 * a ^ 2; let r2 := 2 * a; let r3 := a ^ 2
      ((126 / 100 : ℝ) / c3) * (p0 ^ 2 * r0 + (1 / 2 : ℝ) * p1 ^ 2 * r1 +
        (1 / 3 : ℝ) * p2 ^ 2 * r2 + (1 / 4 : ℝ) * p3 ^ 2 * r3) < k1b)
    (hobs2 :
      let a : ℝ := 4 / 100
      let r0 := 2 * a; let r1 := 1 + 2 * a ^ 2; let r2 := 2 * a; let r3 := a ^ 2
      ((126 / 100 : ℝ) / c3) ^ 3 * (r0 ^ 3 + (1 / 2 : ℝ) * r1 ^ 3 +
        (1 / 3 : ℝ) * r2 ^ 3 + (1 / 4 : ℝ) * r3 ^ 3) < k2b)
    (hobs3 : ((126 / 100 : ℝ) / c2) * ((12 / 100 : ℝ) + (5 / 100 : ℝ)) < k3b) :
    let xStar : ℝ × ℝ × ℝ := (12 / 100, 4 / 100, 5 / 100)
    (∀ n : ℕ,
      let xn := (su2Bare3DStep u12 u1 c3 c2)^[n] (0, 0, 0)
      0 ≤ xn.1 ∧ xn.1 ≤ xStar.1 ∧
      0 ≤ xn.2.1 ∧ xn.2.1 ≤ xStar.2.1 ∧
      0 ≤ xn.2.2 ∧ xn.2.2 ≤ xStar.2.2) ∧
    (let obs := su2Bare3DObs u12 u1 c3 c2 xStar;
      obs.1 < k1b ∧ obs.2.1 < k2b ∧ obs.2.2 < k3b) := by
  intro xStar
  rcases rpow_cube_root_bounds_dec with ⟨_, h21_hi, _, h22_hi, _, h32_hi⟩
  set w1 := c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12
  set w2 := c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1
  set v1 := c2 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12
  set v2 := c2 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1
  set w1h := c3 * (15875 / 10000 : ℝ) * u12h
  set w2h := c3 * (20801 / 10000 : ℝ) * u1h
  set v1h := c2 * (15875 / 10000 : ℝ) * u12h
  set v2h := c2 * (20801 / 10000 : ℝ) * u1h
  have hu12h_nn : 0 ≤ u12h := hu12_nn.trans hu12_le
  have hu1h_nn : 0 ≤ u1h := hu1_nn.trans hu1_le
  have hw1_nn : 0 ≤ w1 := by positivity
  have hw2_nn : 0 ≤ w2 := by positivity
  have hv1_nn : 0 ≤ v1 := by positivity
  have hv2_nn : 0 ≤ v2 := by positivity
  have hw1_le : w1 ≤ w1h := by
    dsimp only [w1, w1h]
    have h1 := mul_le_mul h22_hi.le hu12_le hu12_nn (by norm_num)
    have := mul_le_mul_of_nonneg_left h1 hc3.le
    linarith
  have hw2_le : w2 ≤ w2h := by
    dsimp only [w2, w2h]
    have h1 := mul_le_mul h32_hi.le hu1_le hu1_nn (by norm_num)
    have := mul_le_mul_of_nonneg_left h1 hc3.le
    linarith
  have hv1_le : v1 ≤ v1h := by
    dsimp only [v1, v1h]
    have h1 := mul_le_mul h22_hi.le hu12_le hu12_nn (by norm_num)
    have := mul_le_mul_of_nonneg_left h1 hc2.le
    linarith
  have hv2_le : v2 ≤ v2h := by
    dsimp only [v2, v2h]
    have h1 := mul_le_mul h32_hi.le hu1_le hu1_nn (by norm_num)
    have := mul_le_mul_of_nonneg_left h1 hc2.le
    linarith
  have hu12_sq : u12 ^ 2 ≤ u12h ^ 2 := pow_le_pow_left₀ hu12_nn hu12_le 2
  have hp_le : ∀ a : ℝ, 0 ≤ a → a ≤ 4 / 100 →
      (1 + a ^ 2) + 2 * w1 * a + w2 * a ^ 2 ≤ (1 + (4 / 100 : ℝ) ^ 2) + 2 * w1h * (4 / 100) + w2h * (4 / 100) ^ 2 ∧
      w1 * (1 + 2 * a ^ 2) + 2 * (1 + w2) * a ≤ w1h * (1 + 2 * (4 / 100 : ℝ) ^ 2) + 2 * (1 + w2h) * (4 / 100) ∧
      (1 + w2) * a ^ 2 + 2 * w1 * a + w2 * (1 + a ^ 2) ≤ (1 + w2h) * (4 / 100 : ℝ) ^ 2 + 2 * w1h * (4 / 100) + w2h * (1 + (4 / 100) ^ 2) ∧
      w1 * a ^ 2 + 2 * w2 * a ≤ w1h * (4 / 100 : ℝ) ^ 2 + 2 * w2h * (4 / 100) ∧
      w2 * a ^ 2 ≤ w2h * (4 / 100 : ℝ) ^ 2 := by
    intro a ha hau
    have ha2 : a ^ 2 ≤ (4 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ ha hau 2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · nlinarith [mul_le_mul hw1_le hau ha (hw1_nn.trans hw1_le),
                 mul_le_mul hw2_le ha2 (sq_nonneg a) (hw2_nn.trans hw2_le)]
    · nlinarith [mul_le_mul hw1_le (show 1 + 2 * a ^ 2 ≤ 1 + 2 * (4 / 100 : ℝ) ^ 2 by linarith) (by positivity) (hw1_nn.trans hw1_le),
                 mul_le_mul (show 1 + w2 ≤ 1 + w2h by linarith) hau ha (by positivity)]
    · nlinarith [mul_le_mul (show 1 + w2 ≤ 1 + w2h by linarith) ha2 (sq_nonneg a) (by positivity),
                 mul_le_mul hw1_le hau ha (hw1_nn.trans hw1_le),
                 mul_le_mul hw2_le (show 1 + a ^ 2 ≤ 1 + (4 / 100 : ℝ) ^ 2 by linarith) (by positivity) (hw2_nn.trans hw2_le)]
    · nlinarith [mul_le_mul hw1_le ha2 (sq_nonneg a) (hw1_nn.trans hw1_le),
                 mul_le_mul hw2_le hau ha (hw2_nn.trans hw2_le)]
    · exact mul_le_mul hw2_le ha2 (sq_nonneg a) (hw2_nn.trans hw2_le)
  have hq_le : ∀ a : ℝ, 0 ≤ a → a ≤ 4 / 100 →
      w1 + a * (1 + w2) ≤ w1h + (4 / 100 : ℝ) * (1 + w2h) ∧
      (1 + w2) + 2 * w1 * a ≤ (1 + w2h) + 2 * w1h * (4 / 100) ∧
      w1 + a * (1 + 2 * w2) ≤ w1h + (4 / 100 : ℝ) * (1 + 2 * w2h) ∧
      w2 + w1 * a ≤ w2h + w1h * (4 / 100) ∧
      w2 * a ≤ w2h * (4 / 100) := by
    intro a ha hau
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · nlinarith [mul_le_mul hau (show 1 + w2 ≤ 1 + w2h by linarith) (by positivity) (by norm_num)]
    · nlinarith [mul_le_mul hw1_le hau ha (hw1_nn.trans hw1_le)]
    · nlinarith [mul_le_mul hau (show 1 + 2 * w2 ≤ 1 + 2 * w2h by linarith) (by positivity) (by norm_num)]
    · nlinarith [mul_le_mul hw1_le hau ha (hw1_nn.trans hw1_le)]
    · exact mul_le_mul hw2_le hau ha (hw2_nn.trans hw2_le)
  have hstep_box : ∀ x : ℝ × ℝ × ℝ,
      0 ≤ x.1 → x.1 ≤ 12 / 100 →
      0 ≤ x.2.1 → x.2.1 ≤ 4 / 100 →
      0 ≤ x.2.2 → x.2.2 ≤ 5 / 100 →
      let y := su2Bare3DStep u12 u1 c3 c2 x
      0 ≤ y.1 ∧ y.1 ≤ 12 / 100 ∧
      0 ≤ y.2.1 ∧ y.2.1 ≤ 4 / 100 ∧
      0 ≤ y.2.2 ∧ y.2.2 ≤ 5 / 100 := by
    intro x hx1 hx1u hx2 hx2u hx3 hx3u
    dsimp only [su2Bare3DStep]
    rcases hp_le x.2.1 hx2 hx2u with ⟨hp0, hp1, hp2, hp3, hp4⟩
    rcases hq_le x.2.1 hx2 hx2u with ⟨hq0, hq1, hq2, hq3, hq4⟩
    have hW_nn : 0 ≤ ((1 + x.2.1 ^ 2) + 2 * w1 * x.2.1 + w2 * x.2.1 ^ 2) ^ 2 * (w1 + x.2.1 * (1 + w2)) +
        1 / 2 * (w1 * (1 + 2 * x.2.1 ^ 2) + 2 * (1 + w2) * x.2.1) ^ 2 * ((1 + w2) + 2 * w1 * x.2.1) +
        1 / 3 * ((1 + w2) * x.2.1 ^ 2 + 2 * w1 * x.2.1 + w2 * (1 + x.2.1 ^ 2)) ^ 2 * (w1 + x.2.1 * (1 + 2 * w2)) +
        1 / 4 * (w1 * x.2.1 ^ 2 + 2 * w2 * x.2.1) ^ 2 * (w2 + w1 * x.2.1) +
        1 / 5 * (w2 * x.2.1 ^ 2) ^ 2 * (w2 * x.2.1) := by positivity
    have ht0 := mul_le_mul (pow_le_pow_left₀ (by positivity) hp0 2) hq0 (by positivity) (by positivity)
    have ht1 := mul_le_mul (pow_le_pow_left₀ (by positivity) hp1 2) hq1 (by positivity) (by positivity)
    have ht2 := mul_le_mul (pow_le_pow_left₀ (by positivity) hp2 2) hq2 (by positivity) (by positivity)
    have ht3 := mul_le_mul (pow_le_pow_left₀ (by positivity) hp3 2) hq3 (by positivity) (by positivity)
    have ht4 := mul_le_mul (pow_le_pow_left₀ (by positivity) hp4 2) hq4 (by positivity) (by positivity)
    have hW_le :
        ((1 + x.2.1 ^ 2) + 2 * w1 * x.2.1 + w2 * x.2.1 ^ 2) ^ 2 * (w1 + x.2.1 * (1 + w2)) +
        1 / 2 * (w1 * (1 + 2 * x.2.1 ^ 2) + 2 * (1 + w2) * x.2.1) ^ 2 * ((1 + w2) + 2 * w1 * x.2.1) +
        1 / 3 * ((1 + w2) * x.2.1 ^ 2 + 2 * w1 * x.2.1 + w2 * (1 + x.2.1 ^ 2)) ^ 2 * (w1 + x.2.1 * (1 + 2 * w2)) +
        1 / 4 * (w1 * x.2.1 ^ 2 + 2 * w2 * x.2.1) ^ 2 * (w2 + w1 * x.2.1) +
        1 / 5 * (w2 * x.2.1 ^ 2) ^ 2 * (w2 * x.2.1) ≤
        ((1 + (4 / 100 : ℝ) ^ 2) + 2 * w1h * (4 / 100) + w2h * (4 / 100) ^ 2) ^ 2 * (w1h + (4 / 100) * (1 + w2h)) +
        1 / 2 * (w1h * (1 + 2 * (4 / 100) ^ 2) + 2 * (1 + w2h) * (4 / 100)) ^ 2 * ((1 + w2h) + 2 * w1h * (4 / 100)) +
        1 / 3 * ((1 + w2h) * (4 / 100) ^ 2 + 2 * w1h * (4 / 100) + w2h * (1 + (4 / 100) ^ 2)) ^ 2 * (w1h + (4 / 100) * (1 + 2 * w2h)) +
        1 / 4 * (w1h * (4 / 100) ^ 2 + 2 * w2h * (4 / 100)) ^ 2 * (w2h + w1h * (4 / 100)) +
        1 / 5 * (w2h * (4 / 100) ^ 2) ^ 2 * (w2h * (4 / 100)) := by linarith
    refine ⟨mul_nonneg (sq_nonneg u12) hW_nn, ?_, by positivity, ?_, by positivity, ?_⟩
    · exact (mul_le_mul hu12_sq hW_le hW_nn (sq_nonneg u12h)).trans hstep1
    · have h2 : v1 + x.2.2 * (1 + v2) ≤ v1h + (5 / 100 : ℝ) * (1 + v2h) := by
        have := mul_le_mul hx3u (show 1 + v2 ≤ 1 + v2h by linarith) (by positivity) (by norm_num)
        linarith
      exact (mul_le_mul hu12_sq h2 (by positivity) (sq_nonneg u12h)).trans hstep2
    · have h3 : v1 + x.1 * (1 + v2) ≤ v1h + (12 / 100 : ℝ) * (1 + v2h) := by
        have := mul_le_mul hx1u (show 1 + v2 ≤ 1 + v2h by linarith) (by positivity) (by norm_num)
        linarith
      exact (mul_le_mul hu12_sq h3 (by positivity) (sq_nonneg u12h)).trans hstep3
  constructor
  · intro n
    induction n with
    | zero => dsimp only [xStar]; norm_num
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hstep_box _ ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2.1 ih.2.2.2.2.2
  · dsimp only [su2Bare3DObs, xStar]
    have hb3_le : (2 : ℝ) ^ ((1 : ℝ) / 3) / c3 ≤ (126 / 100 : ℝ) / c3 :=
      div_le_div_of_nonneg_right h21_hi.le hc3.le
    have hb2_le : (2 : ℝ) ^ ((1 : ℝ) / 3) / c2 ≤ (126 / 100 : ℝ) / c2 :=
      div_le_div_of_nonneg_right h21_hi.le hc2.le
    rcases hp_le (4 / 100) (by norm_num) le_rfl with ⟨hp0, hp1, hp2, hp3, _⟩
    have hp0s := pow_le_pow_left₀ (by positivity) hp0 2
    have hp1s := pow_le_pow_left₀ (by positivity) hp1 2
    have hp2s := pow_le_pow_left₀ (by positivity) hp2 2
    have hp3s := pow_le_pow_left₀ (by positivity) hp3 2
    refine ⟨?_, ?_, ?_⟩
    · have hsum_le :
          ((1 + (4 / 100 : ℝ) ^ 2) + 2 * w1 * (4 / 100) + w2 * (4 / 100) ^ 2) ^ 2 * (2 * (4 / 100)) +
          1 / 2 * (w1 * (1 + 2 * (4 / 100) ^ 2) + 2 * (1 + w2) * (4 / 100)) ^ 2 * (1 + 2 * (4 / 100) ^ 2) +
          1 / 3 * ((1 + w2) * (4 / 100) ^ 2 + 2 * w1 * (4 / 100) + w2 * (1 + (4 / 100) ^ 2)) ^ 2 * (2 * (4 / 100)) +
          1 / 4 * (w1 * (4 / 100) ^ 2 + 2 * w2 * (4 / 100)) ^ 2 * (4 / 100) ^ 2 ≤
          ((1 + (4 / 100 : ℝ) ^ 2) + 2 * w1h * (4 / 100) + w2h * (4 / 100) ^ 2) ^ 2 * (2 * (4 / 100)) +
          1 / 2 * (w1h * (1 + 2 * (4 / 100) ^ 2) + 2 * (1 + w2h) * (4 / 100)) ^ 2 * (1 + 2 * (4 / 100) ^ 2) +
          1 / 3 * ((1 + w2h) * (4 / 100) ^ 2 + 2 * w1h * (4 / 100) + w2h * (1 + (4 / 100) ^ 2)) ^ 2 * (2 * (4 / 100)) +
          1 / 4 * (w1h * (4 / 100) ^ 2 + 2 * w2h * (4 / 100)) ^ 2 * (4 / 100) ^ 2 := by
        nlinarith
      exact lt_of_le_of_lt (mul_le_mul hb3_le hsum_le (by positivity) (by positivity)) hobs1
    · have hb33 : ((2 : ℝ) ^ ((1 : ℝ) / 3) / c3) ^ 3 ≤ ((126 / 100 : ℝ) / c3) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hb3_le 3
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb33 (by norm_num)) hobs2
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb2_le (by norm_num)) hobs3

/-- **Unconditional `DMAX = 3` 3D `SU(2)` Contraction vs 3D Abelianized Failure at `β = 7/5 = 1.40`**:
With `(c3, c2) = (5/4, 11/20)`, `SU(2)` stays inside `(12/100, 4/100, 5/100)` with all bare
observables `< (38/100, 53/100, 40/100) < 1`, while 3D Abelianized (`1/d → 1`) obeys
`k3_d3t ≥ 128/125 > 1` for EVERY `a23 ≥ 0`! -/
theorem su2_vs_abelian_3d_bare_140 :
    let u12 := su2WilsonRatio (7 / 5) 1
    let u1 := su2WilsonRatio (7 / 5) 2
    let xStar : ℝ × ℝ × ℝ := (12 / 100, 4 / 100, 5 / 100)
    (∀ n : ℕ,
      let xn := (su2Bare3DStep u12 u1 (5 / 4) (11 / 20))^[n] (0, 0, 0)
      0 ≤ xn.1 ∧ xn.1 ≤ xStar.1 ∧ 0 ≤ xn.2.1 ∧ xn.2.1 ≤ xStar.2.1 ∧ 0 ≤ xn.2.2 ∧ xn.2.2 ≤ xStar.2.2) ∧
    (let obs := su2Bare3DObs u12 u1 (5 / 4) (11 / 20) xStar;
      obs.1 < 38 / 100 ∧ obs.2.1 < 53 / 100 ∧ obs.2.2 < 40 / 100) ∧
    (∀ a23 : ℝ, 0 ≤ a23 → (102 / 100 : ℝ) < abBare3DK3D3t (5 / 4) a23) := by
  have hb := literal_bessel_enclosures_140
  have hmain := su2_3d_bare_of_bounds (u12 := su2WilsonRatio (7 / 5) 1) (u1 := su2WilsonRatio (7 / 5) 2)
    (u12h := 3246 / 10000) (u1h := 729 / 10000) (c3 := 5 / 4) (c2 := 11 / 20)
    (k1b := 38 / 100) (k2b := 53 / 100) (k3b := 40 / 100)
    (by norm_num) (by norm_num) (by linarith [hb.1]) hb.2.1.le (by linarith [hb.2.2.1]) hb.2.2.2.1.le
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hmain.1, hmain.2, fun a23 ha => ?_⟩
  have hge := abBare3DK3D3t_ge (c3 := 5 / 4) (by norm_num) ha
  linarith [show (102 / 100 : ℝ) < 2 / (5 / 4 : ℝ) ^ 3 by norm_num]

/-- **Unconditional `DMAX = 3` 3D `SU(2)` Contraction vs 3D Abelianized Failure at `β = 29/20 = 1.45`**:
With `(c3, c2) = (23/20, 1/2)`, `SU(2)` stays inside `(12/100, 4/100, 5/100)` with all bare
observables `< (39/100, 68/100, 44/100) < 1`, while 3D Abelianized obeys `k3_d3t > 131/100 > 1`! -/
theorem su2_vs_abelian_3d_bare_145 :
    let u12 := su2WilsonRatio (29 / 20) 1
    let u1 := su2WilsonRatio (29 / 20) 2
    let xStar : ℝ × ℝ × ℝ := (12 / 100, 4 / 100, 5 / 100)
    (∀ n : ℕ,
      let xn := (su2Bare3DStep u12 u1 (23 / 20) (1 / 2))^[n] (0, 0, 0)
      0 ≤ xn.1 ∧ xn.1 ≤ xStar.1 ∧ 0 ≤ xn.2.1 ∧ xn.2.1 ≤ xStar.2.1 ∧ 0 ≤ xn.2.2 ∧ xn.2.2 ≤ xStar.2.2) ∧
    (let obs := su2Bare3DObs u12 u1 (23 / 20) (1 / 2) xStar;
      obs.1 < 39 / 100 ∧ obs.2.1 < 68 / 100 ∧ obs.2.2 < 44 / 100) ∧
    (∀ a23 : ℝ, 0 ≤ a23 → (131 / 100 : ℝ) < abBare3DK3D3t (23 / 20) a23) := by
  have hb := literal_bessel_enclosures_145
  have hmain := su2_3d_bare_of_bounds (u12 := su2WilsonRatio (29 / 20) 1) (u1 := su2WilsonRatio (29 / 20) 2)
    (u12h := 3345 / 10000) (u1h := 776 / 10000) (c3 := 23 / 20) (c2 := 1 / 2)
    (k1b := 39 / 100) (k2b := 68 / 100) (k3b := 44 / 100)
    (by norm_num) (by norm_num) (by linarith [hb.1]) hb.2.1.le (by linarith [hb.2.2.1]) hb.2.2.2.1.le
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hmain.1, hmain.2, fun a23 ha => ?_⟩
  have hge := abBare3DK3D3t_ge (c3 := 23 / 20) (by norm_num) ha
  linarith [show (131 / 100 : ℝ) < 2 / (23 / 20 : ℝ) ^ 3 by norm_num]

/-- **Unconditional `DMAX = 3` 3D `SU(2)` Contraction vs 3D Abelianized Failure at `β = 3/2 = 1.50`**:
With `(c3, c2) = (27/25, 43/100)`, `SU(2)` stays inside `(12/100, 4/100, 5/100)` with all bare
observables `< (40/100, 82/100, 51/100) < 1`, while 3D Abelianized obeys `k3_d3t > 158/100 > 1`! -/
theorem su2_vs_abelian_3d_bare_150 :
    let u12 := su2WilsonRatio (3 / 2) 1
    let u1 := su2WilsonRatio (3 / 2) 2
    let xStar : ℝ × ℝ × ℝ := (12 / 100, 4 / 100, 5 / 100)
    (∀ n : ℕ,
      let xn := (su2Bare3DStep u12 u1 (27 / 25) (43 / 100))^[n] (0, 0, 0)
      0 ≤ xn.1 ∧ xn.1 ≤ xStar.1 ∧ 0 ≤ xn.2.1 ∧ xn.2.1 ≤ xStar.2.1 ∧ 0 ≤ xn.2.2 ∧ xn.2.2 ≤ xStar.2.2) ∧
    (let obs := su2Bare3DObs u12 u1 (27 / 25) (43 / 100) xStar;
      obs.1 < 40 / 100 ∧ obs.2.1 < 82 / 100 ∧ obs.2.2 < 51 / 100) ∧
    (∀ a23 : ℝ, 0 ≤ a23 → (158 / 100 : ℝ) < abBare3DK3D3t (27 / 25) a23) := by
  have hb := literal_bessel_enclosures_150
  have hmain := su2_3d_bare_of_bounds (u12 := su2WilsonRatio (3 / 2) 1) (u1 := su2WilsonRatio (3 / 2) 2)
    (u12h := 3442 / 10000) (u1h := 823 / 10000) (c3 := 27 / 25) (c2 := 43 / 100)
    (k1b := 40 / 100) (k2b := 82 / 100) (k3b := 51 / 100)
    (by norm_num) (by norm_num) (by linarith [hb.1]) hb.2.1.le (by linarith [hb.2.2.1]) hb.2.2.2.1.le
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hmain.1, hmain.2, fun a23 ha => ?_⟩
  have hge := abBare3DK3D3t_ge (c3 := 27 / 25) (by norm_num) ha
  linarith [show (158 / 100 : ℝ) < 2 / (27 / 25 : ℝ) ^ 3 by norm_num]

end Bare3DContraction

/-! ## 5. Honest End-to-End 4D Wilson `TransferGap` & `SelectedSectorGap` Bridges -/

section EndToEnd3DDecimationBridge

/-- **Honest External Numerical / Polymer Boundary for 3D Decimation at coupling `β`
(`Decimation3DExternalCert β`)**:
Cleanly isolates the deterministic `ymcore`-verified 3-layer perturbed polymer representation
(`certify_3d_decimation.py` → `certificate_140.json`, `certificate_145.json`, `certificate_150.json`:
Layer 1 half-open `[0, 3)^3` tilted-link audit, Layer 2 boundary `V`-spin 1-link convolution,
Layer 3 `DMAX = 11` MPFR-128 + ARM64 `FE_UPWARD` + Knaster–Tarski + `M_req` audit) yielding a
`Z`-preserving `KPMargin` polymer expansion of literal `wilsonPartitionRect` on `(2*s*t)³ × t`
and `(2*s*t)³ × (2*t)` clearing `x_max < Real.log 2`.
Requires NEITHER conditional Hessian convexity NOR coarse reflection positivity! -/
structure Decimation3DExternalCert (β : ℝ) where
  s : ℕ
  t : ℕ
  L_wrap : ℕ
  hs : 2 ≤ s
  ht : 3 ≤ t
  V₁ : Type
  Γ₁ : Type
  V₂ : Type
  Γ₂ : Type
  [finV₁ : Fintype V₁]
  [decV₁ : DecidableEq V₁]
  [decΓ₁ : DecidableEq Γ₁]
  [finV₂ : Fintype V₂]
  [decV₂ : DecidableEq V₂]
  [decΓ₂ : DecidableEq Γ₂]
  supp₁ : Γ₁ → Finset V₁
  U₁ : Finset Γ₁
  Λ₁ : Finset Γ₁
  w₁ : Γ₁ → ℂ
  supp₂ : Γ₂ → Finset V₂
  U₂ : Finset Γ₂
  Λ₂ : Finset Γ₂
  w₂ : Γ₂ → ℂ
  c : ℝ
  μ : ℝ
  bulk : ℝ
  x_max : ℝ
  hx_pos : 0 < x_max
  hx_lt : x_max < Real.log 2
  hcontract : (2 * (s : ℝ) - 1) ^ 3 * (Real.exp x_max - 1) ^ s ≤ (1 / 2 : ℝ) * x_max
  hM₁ : KPMargin supp₁ U₁ w₁ c μ
  hM₂ : KPMargin supp₂ U₂ w₂ c μ
  hΛ₁ : Λ₁ ⊆ U₁
  hΛ₂ : Λ₂ ⊆ U₂
  hZ₁ :
    have : NeZero (2 * s * t) := ⟨by nlinarith [hs, ht]⟩
    have : NeZero t := ⟨by omega⟩
    Real.log (wilsonPartitionRect (2 * s * t) (2 * s * t) (2 * s * t) t β) =
      bulk + (kpLog supp₁ w₁ Λ₁).re
  hZ₂ :
    have : NeZero (2 * s * t) := ⟨by nlinarith [hs, ht]⟩
    have : NeZero (2 * t) := ⟨by omega⟩
    Real.log (wilsonPartitionRect (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) β) =
      2 * bulk + (kpLog supp₂ w₂ Λ₂).re
  hmatch : ∃ δ₀ > 0, ∀ ζ : ℂ, ‖ζ‖ < δ₀ →
    (2 : ℂ) * ∑ A ∈ (Finset.univ : Finset V₁).powerset.filter (fun A => A.card < L_wrap),
          kpCluster supp₁ (scaleW supp₁ w₁ ζ) Λ₁ A =
    (1 : ℂ) * ∑ A ∈ (Finset.univ : Finset V₂).powerset.filter (fun A => A.card < L_wrap),
          kpCluster supp₂ (scaleW supp₂ w₂ ζ) Λ₂ A
  hclear : (2 * (Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ)) * c *
    Real.exp (-(μ * (L_wrap : ℝ))) ≤ x_max

attribute [instance] Decimation3DExternalCert.finV₁ Decimation3DExternalCert.decV₁
  Decimation3DExternalCert.decΓ₁ Decimation3DExternalCert.finV₂
  Decimation3DExternalCert.decV₂ Decimation3DExternalCert.decΓ₂

/-- **Generic Zero-Hessian All-Volume `TransferGap` & `SelectedSectorGap` Bridge
(`wilson_decimation_transferGap_of_cert`)**:
Direct specialization of `wilson_transferGap_of_coarse_kp_marginal` for any `β ≥ 0` and any
`cert : Decimation3DExternalCert β`. -/
theorem wilson_decimation_transferGap_of_cert {β : ℝ} (hβ : 0 ≤ β)
    (cert : Decimation3DExternalCert β) :
    (have : NeZero (2 * cert.s * cert.t) := ⟨by nlinarith [cert.hs, cert.ht]⟩
     have : NeZero cert.t := ⟨by have := cert.ht; omega⟩
     wilsonTwoBoxDefect (2 * cert.s * cert.t) cert.t β ≤ cert.x_max) ∧
    (∀ (n : ℕ) (_hn : 2 * cert.s * cert.t ≤ n) (a_time : ℝ), 0 < a_time →
      have : NeZero n := ⟨by nlinarith [cert.hs, cert.ht]⟩
      TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
        (wilsonTopEig n n n β) a_time (Real.log 2 / ((cert.s : ℝ) * (cert.t : ℝ) * a_time))) ∧
    (∀ (n : ℕ) (_hn : 2 * cert.s * cert.t ≤ n) (a_time : ℝ), 0 < a_time →
      ∀ (e : Fin 3 → Bool), e ≠ (fun _ => false) →
      have : NeZero n := ⟨by nlinarith [cert.hs, cert.ht]⟩
      SelectedSectorGap (wilsonPhysTransfer n n n β) (fluxSector n n n e)
        (wilsonTopEig n n n β) a_time (Real.log 2 / ((cert.s : ℝ) * (cert.t : ℝ) * a_time))) :=
  wilson_transferGap_of_coarse_kp_marginal cert.hs cert.ht hβ
    cert.hx_pos cert.hx_lt cert.hcontract cert.hM₁ cert.hM₂ cert.hΛ₁ cert.hΛ₂
    cert.hZ₁ cert.hZ₂ cert.hmatch cert.hclear

/-- **Complete 3D-Decimation Frontier Theorem at `β = 7/5 = 1.40` (`stride = 3`)**:
Unifies Step-0 odd-slice slab factorization, kernel-verified half-open `[0, 3)^3` geometry,
pure-kernel Layer-2 `SU(2)` contraction (`≤ 0.77^n`) vs Gate-1 `U(1)` divergence (`≥ 1.86^n`),
unconditional 4D `U(1)` & Abelianized `SU(2)` Gate-1 failure, unconditional `DMAX = 3` 3D bare
`SU(2)` contraction vs 3D Abelianized failure, and conditional all-volume `TransferGap` &
`SelectedSectorGap` on literal `wilsonPhysTransfer n n n (7/5)`. -/
theorem su2_3d_decimation_complete_frontier_140 :
    ((7 / 5 : ℝ) > 209 / 200 ∧ (209 / 200 : ℝ) > 1011133 / 1000000) ∧
    (checkHalfOpen3DGeometry = true ∧ checkLayer2HalfOpenVertexDeg = true ∧
      checkSkel2DEquitableQuotient = true) ∧
    (∀ (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (x z : SpaceRect a b c),
      (∫ y, wilsonKernel a b c (7 / 5) x y * wilsonKernel a b c (7 / 5) y z ∂spaceHaar a b c) =
        Real.exp ((7 / 5 : ℝ) * ((1 / 2 : ℝ) * spAction x + (1 / 2 : ℝ) * spAction z)) *
          twoStepSlabKernel a b c (7 / 5) x z) ∧
    (∀ (n : ℕ) (i : Fin 6), (skel2DQuotMul (skel2DWeightSU2 (7 / 5)))^[n] vSU2_140 i ≤
      (77 / 100 : ℝ) ^ n * vSU2_140 i) ∧
    (∀ (n : ℕ) (i : Fin 6), (186 / 100 : ℝ) ^ n * vU1_140 i ≤
      (skel2DQuotMul (skel2DWeightU1 (7 / 5)))^[n] vU1_140 i) ∧
    (∀ M : ℝ, ∃ n : ℕ, M < ((u1BareStep (su2BesselI 1 (7 / 5) / su2BesselI 0 (7 / 5)))^[n] (0, 0, 0)).1) ∧
    (∀ c4 c3 : ℝ, 0 < c4 → 0 < c3 →
      let x2 := (abBareStep (su2WilsonRatio (7 / 5) 1) (su2WilsonRatio (7 / 5) 2) c4 c3)^[2] (0, 0, 0)
      let obs := abBareObs (su2WilsonRatio (7 / 5) 1) (su2WilsonRatio (7 / 5) 2) c4 c3 x2
      1 < max obs.1 (max obs.2.1 obs.2.2)) ∧
    ((let obs := su2Bare3DObs (su2WilsonRatio (7 / 5) 1) (su2WilsonRatio (7 / 5) 2) (5 / 4) (11 / 20)
        (12 / 100, 4 / 100, 5 / 100);
      obs.1 < 38 / 100 ∧ obs.2.1 < 53 / 100 ∧ obs.2.2 < 40 / 100) ∧
     ∀ a23 : ℝ, 0 ≤ a23 → (102 / 100 : ℝ) < abBare3DK3D3t (5 / 4) a23) ∧
    (∀ (cert : Decimation3DExternalCert (7 / 5)) (n : ℕ) (_hn : 2 * cert.s * cert.t ≤ n) (a_time : ℝ),
      0 < a_time →
      have : NeZero n := ⟨by nlinarith [cert.hs, cert.ht]⟩
      TransferGap (wilsonPhysTransfer n n n (7 / 5)) (wilsonPhysVac n n n (7 / 5))
        (wilsonTopEig n n n (7 / 5)) a_time (Real.log 2 / ((cert.s : ℝ) * (cert.t : ℝ) * a_time)) ∧
      ∀ (e : Fin 3 → Bool), e ≠ (fun _ => false) →
        SelectedSectorGap (wilsonPhysTransfer n n n (7 / 5)) (fluxSector n n n e)
          (wilsonTopEig n n n (7 / 5)) a_time (Real.log 2 / ((cert.s : ℝ) * (cert.t : ℝ) * a_time))) := by
  refine ⟨⟨by norm_num, by norm_num⟩,
    ⟨halfOpen3D_geometry_cert, halfOpen3D_layer2_vertex_cert, skel2D_equitable_quotient_cert⟩,
    fun a b c _ _ _ x z => wilsonKernel_two_step_eq_slab a b c (7 / 5) x z,
    layer2_2d_skeleton_su2_vs_u1_140.1,
    layer2_2d_skeleton_su2_vs_u1_140.2,
    u1_l4_divergence_at_140.2,
    abelianized_su2_global_failure_at_140,
    ⟨su2_vs_abelian_3d_bare_140.2.1, su2_vs_abelian_3d_bare_140.2.2⟩, ?_⟩
  intro cert n hn a_time ha
  have h := wilson_decimation_transferGap_of_cert (by norm_num : (0 : ℝ) ≤ 7 / 5) cert
  exact ⟨h.2.1 n hn a_time ha, fun e he => h.2.2 n hn a_time ha e he⟩

/-- **Complete 3D-Decimation Frontier Theorem at `β = 29/20 = 1.45` (`stride = 3`)**:
Unifies all pure-kernel Layer-2, Gate-1, 3D bare, Step-0, and all-volume `TransferGap` bridges at
`β = 29/20 = 1.45`. -/
theorem su2_3d_decimation_complete_frontier_145 :
    ((29 / 20 : ℝ) > 7 / 5 ∧ (7 / 5 : ℝ) > 1011133 / 1000000) ∧
    (checkHalfOpen3DGeometry = true ∧ checkLayer2HalfOpenVertexDeg = true ∧
      checkSkel2DEquitableQuotient = true) ∧
    (∀ (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (x z : SpaceRect a b c),
      (∫ y, wilsonKernel a b c (29 / 20) x y * wilsonKernel a b c (29 / 20) y z ∂spaceHaar a b c) =
        Real.exp ((29 / 20 : ℝ) * ((1 / 2 : ℝ) * spAction x + (1 / 2 : ℝ) * spAction z)) *
          twoStepSlabKernel a b c (29 / 20) x z) ∧
    (∀ (n : ℕ) (i : Fin 6), (skel2DQuotMul (skel2DWeightSU2 (29 / 20)))^[n] vSU2_145 i ≤
      (81 / 100 : ℝ) ^ n * vSU2_145 i) ∧
    (∀ (n : ℕ) (i : Fin 6), (192 / 100 : ℝ) ^ n * vU1_145 i ≤
      (skel2DQuotMul (skel2DWeightU1 (29 / 20)))^[n] vU1_145 i) ∧
    (∀ M : ℝ, ∃ n : ℕ, M < ((u1BareStep (su2BesselI 1 (29 / 20) / su2BesselI 0 (29 / 20)))^[n] (0, 0, 0)).1) ∧
    (∀ c4 c3 : ℝ, 0 < c4 → 0 < c3 →
      let x2 := (abBareStep (su2WilsonRatio (29 / 20) 1) (su2WilsonRatio (29 / 20) 2) c4 c3)^[2] (0, 0, 0)
      let obs := abBareObs (su2WilsonRatio (29 / 20) 1) (su2WilsonRatio (29 / 20) 2) c4 c3 x2
      1 < max obs.1 (max obs.2.1 obs.2.2)) ∧
    ((let obs := su2Bare3DObs (su2WilsonRatio (29 / 20) 1) (su2WilsonRatio (29 / 20) 2) (23 / 20) (1 / 2)
        (12 / 100, 4 / 100, 5 / 100);
      obs.1 < 39 / 100 ∧ obs.2.1 < 68 / 100 ∧ obs.2.2 < 44 / 100) ∧
     ∀ a23 : ℝ, 0 ≤ a23 → (131 / 100 : ℝ) < abBare3DK3D3t (23 / 20) a23) ∧
    (∀ (cert : Decimation3DExternalCert (29 / 20)) (n : ℕ) (_hn : 2 * cert.s * cert.t ≤ n) (a_time : ℝ),
      0 < a_time →
      have : NeZero n := ⟨by nlinarith [cert.hs, cert.ht]⟩
      TransferGap (wilsonPhysTransfer n n n (29 / 20)) (wilsonPhysVac n n n (29 / 20))
        (wilsonTopEig n n n (29 / 20)) a_time (Real.log 2 / ((cert.s : ℝ) * (cert.t : ℝ) * a_time)) ∧
      ∀ (e : Fin 3 → Bool), e ≠ (fun _ => false) →
        SelectedSectorGap (wilsonPhysTransfer n n n (29 / 20)) (fluxSector n n n e)
          (wilsonTopEig n n n (29 / 20)) a_time (Real.log 2 / ((cert.s : ℝ) * (cert.t : ℝ) * a_time))) := by
  refine ⟨⟨by norm_num, by norm_num⟩,
    ⟨halfOpen3D_geometry_cert, halfOpen3D_layer2_vertex_cert, skel2D_equitable_quotient_cert⟩,
    fun a b c _ _ _ x z => wilsonKernel_two_step_eq_slab a b c (29 / 20) x z,
    layer2_2d_skeleton_su2_vs_u1_145.1,
    layer2_2d_skeleton_su2_vs_u1_145.2,
    u1_l4_divergence_at_145.2,
    abelianized_su2_global_failure_at_145,
    ⟨su2_vs_abelian_3d_bare_145.2.1, su2_vs_abelian_3d_bare_145.2.2⟩, ?_⟩
  intro cert n hn a_time ha
  have h := wilson_decimation_transferGap_of_cert (by norm_num : (0 : ℝ) ≤ 29 / 20) cert
  exact ⟨h.2.1 n hn a_time ha, fun e he => h.2.2 n hn a_time ha e he⟩

/-- **Complete 3D-Decimation Frontier Theorem at `β = 3/2 = 1.50` (`stride = 4`)**:
`14.4×` expansion of the certified gap past `β_c^{U(1)} = 1.011133` over `β = 1.045`, unifying
all pure-kernel Step-0, 3D geometry, Layer-2 `SU(2)` contraction (`≤ 0.84^n`) vs Gate-1 `U(1)`
divergence (`≥ 1.97^n`), mandatory 4D & 3D Gate-1 controls, and all-volume `TransferGap` &
`SelectedSectorGap` bridges on literal `wilsonPhysTransfer n n n (3/2)`. -/
theorem su2_3d_decimation_complete_frontier_150 :
    ((3 / 2 : ℝ) > 29 / 20 ∧ (29 / 20 : ℝ) > 209 / 200 ∧ (209 / 200 : ℝ) > 1011133 / 1000000) ∧
    (checkHalfOpen3DGeometry = true ∧ checkLayer2HalfOpenVertexDeg = true ∧
      checkSkel2DEquitableQuotient = true) ∧
    (∀ (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (x z : SpaceRect a b c),
      (∫ y, wilsonKernel a b c (3 / 2) x y * wilsonKernel a b c (3 / 2) y z ∂spaceHaar a b c) =
        Real.exp ((3 / 2 : ℝ) * ((1 / 2 : ℝ) * spAction x + (1 / 2 : ℝ) * spAction z)) *
          twoStepSlabKernel a b c (3 / 2) x z) ∧
    (∀ (n : ℕ) (i : Fin 6), (skel2DQuotMul (skel2DWeightSU2 (3 / 2)))^[n] vSU2_150 i ≤
      (84 / 100 : ℝ) ^ n * vSU2_150 i) ∧
    (∀ (n : ℕ) (i : Fin 6), (197 / 100 : ℝ) ^ n * vU1_150 i ≤
      (skel2DQuotMul (skel2DWeightU1 (3 / 2)))^[n] vU1_150 i) ∧
    (∀ M : ℝ, ∃ n : ℕ, M < ((u1BareStep (su2BesselI 1 (3 / 2) / su2BesselI 0 (3 / 2)))^[n] (0, 0, 0)).1) ∧
    (∀ c4 c3 : ℝ, 0 < c4 → 0 < c3 →
      let x2 := (abBareStep (su2WilsonRatio (3 / 2) 1) (su2WilsonRatio (3 / 2) 2) c4 c3)^[2] (0, 0, 0)
      let obs := abBareObs (su2WilsonRatio (3 / 2) 1) (su2WilsonRatio (3 / 2) 2) c4 c3 x2
      1 < max obs.1 (max obs.2.1 obs.2.2)) ∧
    ((let obs := su2Bare3DObs (su2WilsonRatio (3 / 2) 1) (su2WilsonRatio (3 / 2) 2) (27 / 25) (43 / 100)
        (12 / 100, 4 / 100, 5 / 100);
      obs.1 < 40 / 100 ∧ obs.2.1 < 82 / 100 ∧ obs.2.2 < 51 / 100) ∧
     ∀ a23 : ℝ, 0 ≤ a23 → (158 / 100 : ℝ) < abBare3DK3D3t (27 / 25) a23) ∧
    (∀ (cert : Decimation3DExternalCert (3 / 2)) (n : ℕ) (_hn : 2 * cert.s * cert.t ≤ n) (a_time : ℝ),
      0 < a_time →
      have : NeZero n := ⟨by nlinarith [cert.hs, cert.ht]⟩
      TransferGap (wilsonPhysTransfer n n n (3 / 2)) (wilsonPhysVac n n n (3 / 2))
        (wilsonTopEig n n n (3 / 2)) a_time (Real.log 2 / ((cert.s : ℝ) * (cert.t : ℝ) * a_time)) ∧
      ∀ (e : Fin 3 → Bool), e ≠ (fun _ => false) →
        SelectedSectorGap (wilsonPhysTransfer n n n (3 / 2)) (fluxSector n n n e)
          (wilsonTopEig n n n (3 / 2)) a_time (Real.log 2 / ((cert.s : ℝ) * (cert.t : ℝ) * a_time))) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨halfOpen3D_geometry_cert, halfOpen3D_layer2_vertex_cert, skel2D_equitable_quotient_cert⟩,
    fun a b c _ _ _ x z => wilsonKernel_two_step_eq_slab a b c (3 / 2) x z,
    layer2_2d_skeleton_su2_vs_u1_150.1,
    layer2_2d_skeleton_su2_vs_u1_150.2,
    u1_l4_divergence_at_150.2,
    abelianized_su2_global_failure_at_150,
    ⟨su2_vs_abelian_3d_bare_150.2.1, su2_vs_abelian_3d_bare_150.2.2⟩, ?_⟩
  intro cert n hn a_time ha
  have h := wilson_decimation_transferGap_of_cert (by norm_num : (0 : ℝ) ≤ 3 / 2) cert
  exact ⟨h.2.1 n hn a_time ha, fun e he => h.2.2 n hn a_time ha e he⟩

end EndToEnd3DDecimationBridge

end YM3DDecimation
