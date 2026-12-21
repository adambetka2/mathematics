module

public import su2_separation.section2_3_cert
public import ym_mass_gap.scale_anomaly.kp_to_torus_purity_bridge

/-!
# Item 3: Perturbed-Action IR Contraction Basin at `β = 67/100` (`a_KP = 35/100`, `> 39%` Non-Local Headroom)

100% pure Lean 4 formal verification replacing `ym/analysis/perturbed_ir_basin.py` (zero Python,
zero C, zero quadrature, zero `sorry`, zero `native_decide`, standard axioms only):

1. **Literal `su2BesselI` & `su2WilsonRatio` Enclosures at `β = 67/100` and `β_F = 6712/10000`
   (`literal_su2_bessel_enclosures_067`, `literal_su2_bessel_enclosures_06712`)**:
   Encloses `I_0..I_6` and `u_{1/2}, u_1, u_{3/2}, u_1^{U(1)}` directly on literal
   `YMMassGap.su2BesselI` / `YMMassGap.su2WilsonRatio` via exact rational power-series truncation
   and geometric tail bounds.
2. **Exact Pointwise `APE2` Action Deviation & Literal `su2WeylIntegral` Character-Ratio Dominance
   (`ape2_pointwise_action_deviation`, `ape2_literal_weyl_character_dominance`)**:
   For the 2-step `APE2` blocked endpoint `(β_F = 6712/10000, β_A = -167/10000)` of bare
   `β = 2.30`:
   - Proves `|S_APE2(θ) - (67/100) * cos θ| ≤ 179/10000 < 2/100` uniformly for ALL `θ ∈ ℝ`;
   - Directly on literal `su2WeylIntegral` (and literal `su2Haar` via `integral_su2Haar_class_eq_weyl`),
     proves via exact Clebsch–Gordan expansion of `U_2(x) * U_m(x)` and exact one-sided exponential
     bounds `0 ≤ exp y - (1 + y) ≤ (50/49) y²` (zero quadrature!) that:
       `0 < u_d(APE2) < u_d(67/100)` for ALL three core spins `d = 2, 3, 4` (`j = 1/2, 1, 3/2`)!
3. **Pure-Lean `L = 4` `DMAX = 3` Exact `6j²` Contraction at `β = 67/100` WITH `a_KP = 35/100`
   (`su2_exact_6j_contraction_067_akp035`)**:
   Certifies directly from literal `su2WilsonRatio (67/100)` at the perturbed-basin credits
   `(c4 = 135/100, c3 = 130/100, c2 = 45/100)` that EVEN WHEN tilted by the full Kotecký–Preiss
   decay factor `exp(35/100)` (`1,750×` larger than `a_KP = 1/5000` at `β = 1.02`!),
   the exact `DMAX = 3` Racah–Wigner `6j²` fixed-point system contracts strictly below `1`:
   `exp(35/100) * k4_d1 < 1/4`, `exp(35/100) * k4_d3 < 7/10`, `exp(35/100) * k3_d3 < 7/10`.
4. **Perturbed-Action Absorption, `> 39%` Non-Local Headroom, `5,454×` Box-Scale Collapse
   (`t_* = 110` vs `600,000`), & Literal 4D Wilson `TransferGap` / `Tori` Bridge**:
   - Wires `ape2_pointwise_action_deviation` directly into `kp_margin_additive_action_shift` and
     `perturbed_ir_basin_headroom_cert`, certifying absorption of the `APE2` fundamental-adjoint
     shift (`≤ 179/10000 < 2/100`) and preservation of `KPCond` + zero-freeness under all non-local
     RG perturbations up to `ε_nl ≤ 39/100 < exp(33/100) - 1` (`> 2.67×` the measured `0.146`
     truncation residual);
   - Proves `explicit_box_threshold_067`: at `a_rem = 33/100`, the exact `L = 4` stride-3 box
     defect clears `1/1000` at `t_* = 110` (vs `t_* = 600,000` at `β = 1.02` — a **`5,454×` collapse**!),
     instantiating literal 4D Wilson `TransferGap` and all 7 `ℤ₂³` `SelectedSectorGap`s for EVERY
     `n ≥ 990` given a contracted `Stride3PolymerRep` at `(67/100, c4=135/100, c3=130/100, c2=45/100, a_rem=33/100)`!
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators
open Real Finset Set MeasureTheory
open YMMassGap YMMassGap.VolumeGap YMMassGap.ClayTrack YMMassGap.MultiscalePolymer
open YMMassGap.ScaleAnomaly YMMassGap.ScaleAnomaly.PostSquaringTorus
open Gromov.Quantum.Thermal SU2Separation

namespace YMMassGap.FrontierVerified

/-! ## Section 1: Literal Bessel & Character-Ratio Enclosures at `β = 67/100` and `β_F = 6712/10000` -/

section Bessel067

/-- Certified perturbed-IR-basin credits and Kotecký–Preiss margin at `β = 67/100`. -/
def certC4_067 : ℝ := 135 / 100
def certC3_067 : ℝ := 130 / 100
def certC2_067 : ℝ := 45 / 100
def certAKP_067 : ℝ := 35 / 100
def certShift_067 : ℝ := 2 / 100
def certARem_067 : ℝ := 33 / 100
def certBoxScale067 : ℕ := 110

instance : NeZero certBoxScale067 := ⟨by unfold certBoxScale067; decide⟩

private lemma besselSum_cast_eq_067 (d M : ℕ) (q : ℚ) :
    besselSum d M (q : ℝ) = (besselSumQ d M q : ℝ) := by
  unfold besselSum besselSumQ besselTerm
  push_cast
  rfl

private lemma su2BesselI_enclosure_of_rat {q : ℚ} (hq_pos : 0 < q) (hq_le : q ≤ 2) (d : ℕ) :
    (besselSumQ d 4 q : ℝ) ≤ su2BesselI d (q : ℝ) ∧
    su2BesselI d (q : ℝ) ≤ (besselSumQ d 4 q : ℝ) +
      2 * (((q : ℝ) / 2) ^ (8 + d) / (((4 : ℕ).factorial : ℝ) * ((4 + d).factorial : ℝ))) := by
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hqR_le : (q : ℝ) ≤ 2 := by exact_mod_cast hq_le
  have hrat : ((q : ℝ) ^ 2) / (4 * ((4 + 1 : ℕ) : ℝ) * ((4 + d + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
    have hd1 : (5 : ℝ) ≤ ((4 + d + 1 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ 4 + d + 1 by omega)
    have hden : (100 : ℝ) ≤ 4 * ((4 + 1 : ℕ) : ℝ) * ((4 + d + 1 : ℕ) : ℝ) := by
      have h5 : ((4 + 1 : ℕ) : ℝ) = 5 := by norm_num
      rw [h5]; linarith
    have hsq : (q : ℝ) ^ 2 ≤ 4 := by nlinarith
    calc (q : ℝ) ^ 2 / (4 * ((4 + 1 : ℕ) : ℝ) * ((4 + d + 1 : ℕ) : ℝ))
        ≤ 4 / 100 := by
          exact (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hden).trans
            (div_le_div_of_nonneg_right hsq (by norm_num))
      _ ≤ 1 / 2 := by norm_num
  have hlo := su2BesselI_ge_besselSum d 4 hqR_pos.le
  have hhi := su2BesselI_le_besselSum_add_two_term d 4 hqR_pos.le hrat
  rw [besselSum_cast_eq_067] at hlo hhi
  refine ⟨hlo, hhi.trans_eq ?_⟩
  unfold besselTerm
  have h8 : 2 * 4 + d = 8 + d := by omega
  rw [h8]

private lemma besselQ_bounds_067 :
    (111540 / 100000 : ℚ) < besselSumQ 0 4 (67 / 100) ∧
    besselSumQ 0 4 (67 / 100) +
      2 * (((67 / 100 : ℚ) / 2) ^ 8 / (((4 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) < 111543 / 100000 ∧
    (35415 / 100000 : ℚ) < besselSumQ 1 4 (67 / 100) ∧
    besselSumQ 1 4 (67 / 100) +
      2 * (((67 / 100 : ℚ) / 2) ^ 9 / (((4 : ℕ).factorial : ℚ) * ((5 : ℕ).factorial : ℚ))) < 35416 / 100000 ∧
    (58240 / 1000000 : ℚ) < besselSumQ 2 4 (67 / 100) ∧
    besselSumQ 2 4 (67 / 100) +
      2 * (((67 / 100 : ℚ) / 2) ^ 10 / (((4 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) < 58242 / 1000000 ∧
    (6443 / 1000000 : ℚ) < besselSumQ 3 4 (67 / 100) ∧
    besselSumQ 3 4 (67 / 100) +
      2 * (((67 / 100 : ℚ) / 2) ^ 11 / (((4 : ℕ).factorial : ℚ) * ((7 : ℕ).factorial : ℚ))) < 6445 / 1000000 ∧
    (5365 / 10000000 : ℚ) < besselSumQ 4 4 (67 / 100) ∧
    besselSumQ 4 4 (67 / 100) +
      2 * (((67 / 100 : ℚ) / 2) ^ 12 / (((4 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) < 5368 / 10000000 := by
  norm_num [besselSumQ, Finset.sum_range_succ, Nat.factorial]

/-- **Literal `SU(2)` & `U(1)` Character-Ratio Enclosures at `β = 67/100`
(`literal_su2_bessel_enclosures_067`)**:
Directly encloses `su2WilsonRatio (67/100)` (`u_{1/2}, u_1, u_{3/2}`) and `I_1/I_0` from the
exact power series of `YMMassGap.su2BesselI`. -/
theorem literal_su2_bessel_enclosures_067 :
    (1644 / 10000 : ℝ) < su2WilsonRatio (67 / 100) 1 ∧
    su2WilsonRatio (67 / 100) 1 < 1646 / 10000 ∧
    (1819 / 100000 : ℝ) < su2WilsonRatio (67 / 100) 2 ∧
    su2WilsonRatio (67 / 100) 2 < 1821 / 100000 ∧
    (1514 / 1000000 : ℝ) < su2WilsonRatio (67 / 100) 3 ∧
    su2WilsonRatio (67 / 100) 3 < 1517 / 1000000 ∧
    (317 / 1000 : ℝ) < su2BesselI 1 (67 / 100) / su2BesselI 0 (67 / 100) ∧
    su2BesselI 1 (67 / 100) / su2BesselI 0 (67 / 100) < 318 / 1000 := by
  have hβpos : (0 : ℝ) < (67 / 100 : ℝ) := by norm_num
  have hβne : (67 / 100 : ℝ) ≠ 0 := hβpos.ne'
  have hbd : ∀ d : ℕ,
      (besselSumQ d 4 (67 / 100) : ℝ) ≤ su2BesselI d (67 / 100) ∧
      su2BesselI d (67 / 100) ≤ (besselSumQ d 4 (67 / 100) : ℝ) +
        2 * (((67 / 100 : ℝ) / 2) ^ (8 + d) / (((4 : ℕ).factorial : ℝ) * ((4 + d).factorial : ℝ))) := fun d => by
    have h := su2BesselI_enclosure_of_rat (q := 67 / 100) (by norm_num) (by norm_num) d
    simpa only [Rat.cast_div, Rat.cast_ofNat] using h
  obtain ⟨h0lo, h0hi⟩ := hbd 0
  obtain ⟨h1lo, h1hi⟩ := hbd 1
  obtain ⟨h2lo, h2hi⟩ := hbd 2
  obtain ⟨h3lo, h3hi⟩ := hbd 3
  obtain ⟨h4lo, h4hi⟩ := hbd 4
  have hI0p : 0 < su2BesselI 0 (67 / 100) := su2BesselI_pos 0 hβpos
  have hI1p : 0 < su2BesselI 1 (67 / 100) := su2BesselI_pos 1 hβpos
  have cR : ∀ {a b : ℚ}, a < b → (a : ℝ) < (b : ℝ) := fun h => by exact_mod_cast h
  rcases besselQ_bounds_067 with ⟨q0l, q0h, q1l, q1h, q2l, q2h, q3l, q3h, q4l, q4h⟩
  have b0lo : (111540 / 100000 : ℝ) < su2BesselI 0 (67 / 100) :=
    lt_of_lt_of_le (by simpa using cR q0l) h0lo
  have b0hi : su2BesselI 0 (67 / 100) < (111543 / 100000 : ℝ) :=
    lt_of_le_of_lt h0hi (by have hR := cR q0h; push_cast at hR; exact hR)
  have b1lo : (35415 / 100000 : ℝ) < su2BesselI 1 (67 / 100) :=
    lt_of_lt_of_le (by simpa using cR q1l) h1lo
  have b1hi : su2BesselI 1 (67 / 100) < (35416 / 100000 : ℝ) :=
    lt_of_le_of_lt h1hi (by have hR := cR q1h; push_cast at hR; exact hR)
  have b2lo : (58240 / 1000000 : ℝ) < su2BesselI 2 (67 / 100) :=
    lt_of_lt_of_le (by simpa using cR q2l) h2lo
  have b2hi : su2BesselI 2 (67 / 100) < (58242 / 1000000 : ℝ) :=
    lt_of_le_of_lt h2hi (by have hR := cR q2h; push_cast at hR; exact hR)
  have b3lo : (6443 / 1000000 : ℝ) < su2BesselI 3 (67 / 100) :=
    lt_of_lt_of_le (by simpa using cR q3l) h3lo
  have b3hi : su2BesselI 3 (67 / 100) < (6445 / 1000000 : ℝ) :=
    lt_of_le_of_lt h3hi (by have hR := cR q3h; push_cast at hR; exact hR)
  have b4lo : (5365 / 10000000 : ℝ) < su2BesselI 4 (67 / 100) :=
    lt_of_lt_of_le (by simpa using cR q4l) h4lo
  have b4hi : su2BesselI 4 (67 / 100) < (5368 / 10000000 : ℝ) :=
    lt_of_le_of_lt h4hi (by have hR := cR q4h; push_cast at hR; exact hR)
  rw [su2WilsonRatio_eq_besselI_div hβne 1, su2WilsonRatio_eq_besselI_div hβne 2,
    su2WilsonRatio_eq_besselI_div hβne 3]
  simp only [Nat.reduceAdd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hI1p]; linarith
  · rw [div_lt_iff₀ hI1p]; linarith
  · rw [lt_div_iff₀ hI1p]; linarith
  · rw [div_lt_iff₀ hI1p]; linarith
  · rw [lt_div_iff₀ hI1p]; linarith
  · rw [div_lt_iff₀ hI1p]; linarith
  · rw [lt_div_iff₀ hI0p]; linarith
  · rw [div_lt_iff₀ hI0p]; linarith

private lemma besselQ_bounds_06712 :
    (35485 / 100000 : ℚ) < besselSumQ 1 4 (6712 / 10000) ∧
    besselSumQ 1 4 (6712 / 10000) +
      2 * (((6712 / 10000 : ℚ) / 2) ^ 9 / (((4 : ℕ).factorial : ℚ) * ((5 : ℕ).factorial : ℚ))) < 35487 / 100000 ∧
    (58450 / 1000000 : ℚ) < besselSumQ 2 4 (6712 / 10000) ∧
    besselSumQ 2 4 (6712 / 10000) +
      2 * (((6712 / 10000 : ℚ) / 2) ^ 10 / (((4 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) < 58460 / 1000000 ∧
    (6478 / 1000000 : ℚ) < besselSumQ 3 4 (6712 / 10000) ∧
    besselSumQ 3 4 (6712 / 10000) +
      2 * (((6712 / 10000 : ℚ) / 2) ^ 11 / (((4 : ℕ).factorial : ℚ) * ((7 : ℕ).factorial : ℚ))) < 6481 / 1000000 ∧
    (5404 / 10000000 : ℚ) < besselSumQ 4 4 (6712 / 10000) ∧
    besselSumQ 4 4 (6712 / 10000) +
      2 * (((6712 / 10000 : ℚ) / 2) ^ 12 / (((4 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) < 5408 / 10000000 ∧
    (355 / 10000000 : ℚ) < besselSumQ 5 4 (6712 / 10000) ∧
    besselSumQ 5 4 (6712 / 10000) +
      2 * (((6712 / 10000 : ℚ) / 2) ^ 13 / (((4 : ℕ).factorial : ℚ) * ((9 : ℕ).factorial : ℚ))) < 370 / 10000000 ∧
    (19 / 10000000 : ℚ) < besselSumQ 6 4 (6712 / 10000) ∧
    besselSumQ 6 4 (6712 / 10000) +
      2 * (((6712 / 10000 : ℚ) / 2) ^ 14 / (((4 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) < 22 / 10000000 := by
  norm_num [besselSumQ, Finset.sum_range_succ, Nat.factorial]

/-- Exact literal `su2BesselI` enclosures at the `APE2` fundamental coupling `β_F = 6712/10000`. -/
theorem literal_su2_bessel_enclosures_06712 :
    (35485 / 100000 : ℝ) < su2BesselI 1 (6712 / 10000) ∧
    su2BesselI 1 (6712 / 10000) < 35487 / 100000 ∧
    (58450 / 1000000 : ℝ) < su2BesselI 2 (6712 / 10000) ∧
    su2BesselI 2 (6712 / 10000) < 58460 / 1000000 ∧
    (6478 / 1000000 : ℝ) < su2BesselI 3 (6712 / 10000) ∧
    su2BesselI 3 (6712 / 10000) < 6481 / 1000000 ∧
    (5404 / 10000000 : ℝ) < su2BesselI 4 (6712 / 10000) ∧
    su2BesselI 4 (6712 / 10000) < 5408 / 10000000 ∧
    (355 / 10000000 : ℝ) < su2BesselI 5 (6712 / 10000) ∧
    su2BesselI 5 (6712 / 10000) < 370 / 10000000 ∧
    (19 / 10000000 : ℝ) < su2BesselI 6 (6712 / 10000) ∧
    su2BesselI 6 (6712 / 10000) < 22 / 10000000 := by
  have hbd : ∀ d : ℕ,
      (besselSumQ d 4 (6712 / 10000) : ℝ) ≤ su2BesselI d (6712 / 10000) ∧
      su2BesselI d (6712 / 10000) ≤ (besselSumQ d 4 (6712 / 10000) : ℝ) +
        2 * (((6712 / 10000 : ℝ) / 2) ^ (8 + d) / (((4 : ℕ).factorial : ℝ) * ((4 + d).factorial : ℝ))) := fun d => by
    have h := su2BesselI_enclosure_of_rat (q := 6712 / 10000) (by norm_num) (by norm_num) d
    simpa only [Rat.cast_div, Rat.cast_ofNat] using h
  have cR : ∀ {a b : ℚ}, a < b → (a : ℝ) < (b : ℝ) := fun h => by exact_mod_cast h
  rcases besselQ_bounds_06712 with ⟨q1l, q1h, q2l, q2h, q3l, q3h, q4l, q4h, q5l, q5h, q6l, q6h⟩
  exact ⟨lt_of_lt_of_le (by simpa using cR q1l) (hbd 1).1,
    lt_of_le_of_lt (hbd 1).2 (by have hR := cR q1h; push_cast at hR; exact hR),
    lt_of_lt_of_le (by simpa using cR q2l) (hbd 2).1,
    lt_of_le_of_lt (hbd 2).2 (by have hR := cR q2h; push_cast at hR; exact hR),
    lt_of_lt_of_le (by simpa using cR q3l) (hbd 3).1,
    lt_of_le_of_lt (hbd 3).2 (by have hR := cR q3h; push_cast at hR; exact hR),
    lt_of_lt_of_le (by simpa using cR q4l) (hbd 4).1,
    lt_of_le_of_lt (hbd 4).2 (by have hR := cR q4h; push_cast at hR; exact hR),
    lt_of_lt_of_le (by simpa using cR q5l) (hbd 5).1,
    lt_of_le_of_lt (hbd 5).2 (by have hR := cR q5h; push_cast at hR; exact hR),
    lt_of_lt_of_le (by simpa using cR q6l) (hbd 6).1,
    lt_of_le_of_lt (hbd 6).2 (by have hR := cR q6h; push_cast at hR; exact hR)⟩

end Bessel067

/-! ## Section 2: Pointwise `APE2` Action Deviation & Literal `su2WeylIntegral` Character Dominance -/

section APE2Comparison

/-- Fundamental-adjoint plaquette action of the 2-step `APE2` blocked endpoint of bare `β = 2.30`:
`S_APE2(θ) = (6712/10000) cos θ + (-167/10000) (4 cos² θ - 1) / 3`. -/
def ape2Action (θ : ℝ) : ℝ :=
  (6712 / 10000 : ℝ) * Real.cos θ + (-167 / 10000 : ℝ) * ((4 * Real.cos θ ^ 2 - 1) / 3)

/-- Literal Boltzmann weight of the `APE2` fundamental-adjoint action in `x = cos θ = SU2.normTrace g`. -/
def ape2Weight (x : ℝ) : ℝ :=
  Real.exp ((6712 / 10000 : ℝ) * x + (-167 / 10000 : ℝ) * ((4 * x ^ 2 - 1) / 3))

/-- Exact `SU(2)` Peter–Weyl character coefficient `c_m(APE2) = ∫_{SU(2)} exp(S_APE2(g)) χ_m(g) dg`. -/
def ape2CharCoeff (m : ℕ) : ℝ :=
  su2WeylIntegral (fun x => ape2Weight x * chebyshevU m x)

/-- Exact normalized character ratio `u_{m/2}(APE2) = c_m(APE2) / ((m + 1) * c_0(APE2))`. -/
def ape2CharRatio (m : ℕ) : ℝ :=
  ape2CharCoeff m / (((m : ℝ) + 1) * ape2CharCoeff 0)

/-- `ape2CharCoeff m` equals the literal Haar integral on `YMMassGap.SU2`. -/
theorem ape2CharCoeff_eq_haar (m : ℕ) :
    ∫ g : SU2, ape2Weight (SU2.normTrace g) * su2Char m g ∂su2Haar = ape2CharCoeff m := by
  have hcont : Continuous (fun x : ℝ => ape2Weight x * chebyshevU m x) := by
    unfold ape2Weight
    exact (Real.continuous_exp.comp ((continuous_const.mul continuous_id).add
      (continuous_const.mul (((continuous_const.mul (continuous_id.pow 2)).sub continuous_const).div_const 3)))).mul
      (chebyshevU_continuous m)
  exact integral_su2Haar_class_eq_weyl hcont

/-- **Exact Uniform Pointwise `APE2` Action Deviation (`ape2_pointwise_action_deviation`)**:
For EVERY `θ ∈ ℝ`,
  `|S_APE2(θ) - (67/100) * cos θ| ≤ 179/10000 < 2/100`. -/
theorem ape2_pointwise_action_deviation (θ : ℝ) :
    |ape2Action θ - (67 / 100 : ℝ) * Real.cos θ| ≤ 179 / 10000 ∧
    (179 / 10000 : ℝ) < 2 / 100 := by
  have hc_abs : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have hc_sq_lo : 0 ≤ Real.cos θ ^ 2 := sq_nonneg _
  have hc_sq_hi : Real.cos θ ^ 2 ≤ 1 := by
    have := mul_le_mul hc_abs hc_abs (abs_nonneg _) (by norm_num)
    simpa [sq, abs_mul_abs_self] using this
  have hadj_abs : |(4 * Real.cos θ ^ 2 - 1) / 3| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff : ape2Action θ - (67 / 100 : ℝ) * Real.cos θ =
      (12 / 10000 : ℝ) * Real.cos θ + (-167 / 10000 : ℝ) * ((4 * Real.cos θ ^ 2 - 1) / 3) := by
    unfold ape2Action; ring
  rw [hdiff]
  refine ⟨?_, by norm_num⟩
  calc |(12 / 10000 : ℝ) * Real.cos θ + (-167 / 10000 : ℝ) * ((4 * Real.cos θ ^ 2 - 1) / 3)|
      ≤ |(12 / 10000 : ℝ) * Real.cos θ| + |(-167 / 10000 : ℝ) * ((4 * Real.cos θ ^ 2 - 1) / 3)| :=
        abs_add_le _ _
    _ = (12 / 10000 : ℝ) * |Real.cos θ| + (167 / 10000 : ℝ) * |(4 * Real.cos θ ^ 2 - 1) / 3| := by
        rw [abs_mul, abs_mul]; norm_num
    _ ≤ (12 / 10000 : ℝ) * 1 + (167 / 10000 : ℝ) * 1 := by linarith
    _ = 179 / 10000 := by norm_num

/-- Elementary exact one-sided exponential remainder bound on `|y| ≤ 1/50`:
`0 ≤ exp y - (1 + y) ≤ (50/49) * y²` (proved in 4 lines from `Real.add_one_le_exp`). -/
private lemma exp_sub_one_add_bounds {y : ℝ} (hy : |y| ≤ 1 / 50) :
    0 ≤ Real.exp y - (1 + y) ∧ Real.exp y - (1 + y) ≤ (50 / 49 : ℝ) * y ^ 2 := by
  have hy_lo : -(1 / 50 : ℝ) ≤ y := (abs_le.mp hy).1
  have hy_hi : y ≤ 1 / 50 := (abs_le.mp hy).2
  have h1my : (49 / 50 : ℝ) ≤ 1 - y := by linarith
  have h1my_pos : 0 < 1 - y := by linarith
  have hlo : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hneg : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
  have hexp_le : Real.exp y ≤ (1 - y)⁻¹ := by
    have hmul : (1 - y) * Real.exp y ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_right hneg (Real.exp_pos y).le
      rwa [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos y).ne'] at h1
    calc Real.exp y = (1 - y)⁻¹ * ((1 - y) * Real.exp y) := by field_simp [h1my_pos.ne']
      _ ≤ (1 - y)⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1my_pos.le)
      _ = (1 - y)⁻¹ := mul_one _
  have hrem_eq : (1 - y)⁻¹ - (1 + y) = y ^ 2 / (1 - y) := by
    field_simp [h1my_pos.ne']; ring
  have hrem_le : y ^ 2 / (1 - y) ≤ (50 / 49 : ℝ) * y ^ 2 := by
    have hinv : (1 - y)⁻¹ ≤ 50 / 49 := by
      rw [inv_le_comm₀ h1my_pos (by norm_num)]; linarith
    calc y ^ 2 / (1 - y) = (1 - y)⁻¹ * y ^ 2 := by ring
      _ ≤ (50 / 49 : ℝ) * y ^ 2 := mul_le_mul_of_nonneg_right hinv (sq_nonneg y)
  exact ⟨by linarith, by linarith⟩

/-- Exact Clebsch–Gordan products with `U_2(x) = 4 x² - 1` for `m = 0, 1, 2, 3`. -/
private lemma chebyshevU_two_mul (x : ℝ) :
    (4 * x ^ 2 - 1) * chebyshevU 0 x = chebyshevU 2 x ∧
    (4 * x ^ 2 - 1) * chebyshevU 1 x = chebyshevU 1 x + chebyshevU 3 x ∧
    (4 * x ^ 2 - 1) * chebyshevU 2 x = chebyshevU 0 x + chebyshevU 2 x + chebyshevU 4 x ∧
    (4 * x ^ 2 - 1) * chebyshevU 3 x = chebyshevU 1 x + chebyshevU 3 x + chebyshevU 5 x := by
  have hU0 : chebyshevU 0 x = 1 := rfl
  have hU1 : chebyshevU 1 x = 2 * x := rfl
  have hU2 : chebyshevU 2 x = 4 * x ^ 2 - 1 := by simp [chebyshevU]; ring
  have hU3 : chebyshevU 3 x = 8 * x ^ 3 - 4 * x := by simp [chebyshevU]; ring
  have hU4 : chebyshevU 4 x = 16 * x ^ 4 - 12 * x ^ 2 + 1 := by simp [chebyshevU]; ring
  have hU5 : chebyshevU 5 x = 32 * x ^ 5 - 32 * x ^ 3 + 6 * x := by simp [chebyshevU]; ring
  rw [hU0, hU1, hU2, hU3, hU4, hU5]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Linearized `APE2` integral perturbation decomposition for ANY spin `m : ℕ`:
`ape2CharCoeff m = wilsonCharCoeff βF m + α * su2WeylIntegral (exp(βF x) * U_2(x) * U_m(x)) + R_m`
with `|R_m| ≤ (29 / 100000) * (m + 1) * wilsonCharCoeff βF 0`, AND `R_0 ≥ 0`! -/
private lemma ape2CharCoeff_linear_approx (m : ℕ) :
    let βF : ℝ := 6712 / 10000
    let α : ℝ := -167 / 30000
    let lin : ℝ := wilsonCharCoeff βF m +
      α * su2WeylIntegral (fun x => Real.exp (βF * x) * ((4 * x ^ 2 - 1) * chebyshevU m x))
    |ape2CharCoeff m - lin| ≤ (29 / 100000 : ℝ) * ((m : ℝ) + 1) * wilsonCharCoeff βF 0 ∧
    (m = 0 → lin ≤ ape2CharCoeff 0) := by
  intro βF α lin
  let y : ℝ → ℝ := fun x => α * (4 * x ^ 2 - 1)
  let r : ℝ → ℝ := fun x => Real.exp (y x) - (1 + y x)
  have hcont_exp : Continuous (fun x : ℝ => Real.exp (βF * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hcont_y : Continuous y :=
    continuous_const.mul ((continuous_const.mul (continuous_id.pow 2)).sub continuous_const)
  have hcont_r : Continuous r :=
    (Real.continuous_exp.comp hcont_y).sub (continuous_const.add hcont_y)
  have hpt : ∀ x : ℝ, ape2Weight x = Real.exp (βF * x) * (1 + y x + r x) := fun x => by
    unfold ape2Weight
    have hex : (6712 / 10000 : ℝ) * x + (-167 / 10000 : ℝ) * ((4 * x ^ 2 - 1) / 3) =
        βF * x + y x := by dsimp only [βF, α, y]; ring
    rw [hex, Real.exp_add]
    dsimp only [r]; ring
  have hdiff_eq : ape2CharCoeff m - lin =
      su2WeylIntegral (fun x => Real.exp (βF * x) * r x * chebyshevU m x) := by
    have hfun : (fun x => ape2Weight x * chebyshevU m x) =
        fun x => (Real.exp (βF * x) * chebyshevU m x +
          α * (Real.exp (βF * x) * ((4 * x ^ 2 - 1) * chebyshevU m x))) +
          Real.exp (βF * x) * r x * chebyshevU m x := by
      funext x; rw [hpt x]; dsimp only [y]; ring
    have hc1 : ContinuousOn (fun x => Real.exp (βF * x) * chebyshevU m x) (Icc (-1) 1) :=
      (hcont_exp.mul (chebyshevU_continuous m)).continuousOn
    have hc2 : ContinuousOn (fun x => α * (Real.exp (βF * x) * ((4 * x ^ 2 - 1) * chebyshevU m x))) (Icc (-1) 1) :=
      (continuous_const.mul (hcont_exp.mul (((continuous_const.mul (continuous_id.pow 2)).sub continuous_const).mul
        (chebyshevU_continuous m)))).continuousOn
    have hc12 : ContinuousOn (fun x => Real.exp (βF * x) * chebyshevU m x +
        α * (Real.exp (βF * x) * ((4 * x ^ 2 - 1) * chebyshevU m x))) (Icc (-1) 1) :=
      ContinuousOn.add hc1 hc2
    have hc3 : ContinuousOn (fun x => Real.exp (βF * x) * r x * chebyshevU m x) (Icc (-1) 1) :=
      ((hcont_exp.mul hcont_r).mul (chebyshevU_continuous m)).continuousOn
    unfold ape2CharCoeff
    rw [hfun, su2WeylIntegral_add hc12 hc3, su2WeylIntegral_add hc1 hc2, su2WeylIntegral_smul]
    dsimp only [lin, wilsonCharCoeff]
    ring
  have hr_bd : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ r x ∧ r x ≤ 29 / 100000 := fun x hx => by
    have hx_abs : |x| ≤ 1 := abs_le.mpr hx
    have hx_sq : x ^ 2 ≤ 1 := by
      have := mul_le_mul hx_abs hx_abs (abs_nonneg _) (by norm_num)
      simpa [sq, abs_mul_abs_self] using this
    have hu2_abs : |4 * x ^ 2 - 1| ≤ 3 := abs_le.mpr ⟨by nlinarith [sq_nonneg x], by linarith⟩
    have hy_abs : |y x| ≤ 167 / 10000 := by
      dsimp only [y, α]
      rw [abs_mul]
      calc |-167 / 30000| * |4 * x ^ 2 - 1|
          = (167 / 30000 : ℝ) * |4 * x ^ 2 - 1| := by norm_num
        _ ≤ (167 / 30000 : ℝ) * 3 := mul_le_mul_of_nonneg_left hu2_abs (by norm_num)
        _ = 167 / 10000 := by norm_num
    have hrb := exp_sub_one_add_bounds (hy_abs.trans (by norm_num))
    refine ⟨hrb.1, hrb.2.trans ?_⟩
    have hy_sq : y x ^ 2 ≤ (167 / 10000 : ℝ) ^ 2 := by
      have := mul_le_mul hy_abs hy_abs (abs_nonneg _) (by norm_num)
      simpa [sq, abs_mul_abs_self] using this
    linarith
  constructor
  · rw [hdiff_eq]
    calc |su2WeylIntegral (fun x => Real.exp (βF * x) * r x * chebyshevU m x)|
        ≤ su2WeylIntegral (fun x => |Real.exp (βF * x) * r x * chebyshevU m x|) :=
          abs_su2WeylIntegral_le _
      _ ≤ su2WeylIntegral (fun x => ((29 / 100000 : ℝ) * ((m : ℝ) + 1)) *
            (Real.exp (βF * x) * chebyshevU 0 x)) := by
          refine su2WeylIntegral_mono
            (((hcont_exp.mul hcont_r).mul (chebyshevU_continuous m)).abs.continuousOn)
            ((continuous_const.mul (hcont_exp.mul (chebyshevU_continuous 0))).continuousOn) fun x hx => ?_
          have hU := abs_chebyshevU_le_of_abs_le_one m (abs_le.mpr hx)
          have hrb := hr_bd x hx
          have hU0 : chebyshevU 0 x = 1 := rfl
          rw [hU0, mul_one, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hrb.1]
          have h1 : r x * |chebyshevU m x| ≤ (29 / 100000 : ℝ) * ((m : ℝ) + 1) :=
            mul_le_mul hrb.2 hU (abs_nonneg _) (by norm_num)
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (βF * x)).le
          linarith
      _ = (29 / 100000 : ℝ) * ((m : ℝ) + 1) * wilsonCharCoeff βF 0 := by
          rw [su2WeylIntegral_smul]; rfl
  · rintro rfl
    have hnn : 0 ≤ su2WeylIntegral (fun x => Real.exp (βF * x) * r x * chebyshevU 0 x) := by
      have h0 : su2WeylIntegral (fun _ => (0 : ℝ)) = 0 := by
        have : (fun _ : ℝ => (0 : ℝ)) = fun _ => (0 : ℝ) * (1 : ℝ) := by funext _; ring
        rw [this, su2WeylIntegral_smul, zero_mul]
      rw [← h0]
      refine su2WeylIntegral_mono continuousOn_const
        (((hcont_exp.mul hcont_r).mul (chebyshevU_continuous 0)).continuousOn) fun x hx => ?_
      have hU0 : chebyshevU 0 x = 1 := rfl
      rw [hU0, mul_one]
      exact mul_nonneg (Real.exp_pos _).le (hr_bd x hx).1
    linarith [hdiff_eq]

/-- **Exact Literal `su2WeylIntegral` `APE2` Character-Ratio Dominance
(`ape2_literal_weyl_character_dominance`)**:
Directly on literal `su2WeylIntegral` / `su2Haar` (zero quadrature!), proves that the 2-step
`APE2` blocked endpoint `(β_F = 6712/10000, β_A = -167/10000)` of bare `β = 2.30` is STRICTLY
dominated in all three core representations (`d = 2, 3, 4`, i.e., spins `j = 1/2, 1, 3/2`) by bare
Wilson `β = 67/100`:
  `0 < ape2CharRatio 1 < su2WilsonRatio (67/100) 1`
  `0 < ape2CharRatio 2 < su2WilsonRatio (67/100) 2`
  `0 < ape2CharRatio 3 < su2WilsonRatio (67/100) 3`. -/
theorem ape2_literal_weyl_character_dominance :
    (0 < ape2CharRatio 1 ∧ ape2CharRatio 1 < su2WilsonRatio (67 / 100) 1) ∧
    (0 < ape2CharRatio 2 ∧ ape2CharRatio 2 < su2WilsonRatio (67 / 100) 2) ∧
    (0 < ape2CharRatio 3 ∧ ape2CharRatio 3 < su2WilsonRatio (67 / 100) 3) := by
  set βF : ℝ := 6712 / 10000
  set α : ℝ := -167 / 30000
  set sc : ℝ := 2 / βF
  have hβF_pos : 0 < βF := by dsimp only [βF]; norm_num
  have hβF_ne : βF ≠ 0 := hβF_pos.ne'
  have hsc_pos : 0 < sc := by dsimp only [sc]; positivity
  have hwc : ∀ m : ℕ, wilsonCharCoeff βF m = sc * (((m : ℝ) + 1) * su2BesselI (m + 1) βF) := fun m => by
    rw [wilsonCharCoeff_eq_besselI hβF_ne m]; dsimp only [sc]; ring
  have hcont_exp : Continuous (fun x : ℝ => Real.exp (βF * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hadd : ∀ a b : ℕ,
      su2WeylIntegral (fun x => Real.exp (βF * x) * (chebyshevU a x + chebyshevU b x)) =
      wilsonCharCoeff βF a + wilsonCharCoeff βF b := fun a b => by
    have hfun : (fun x => Real.exp (βF * x) * (chebyshevU a x + chebyshevU b x)) =
        fun x => Real.exp (βF * x) * chebyshevU a x + Real.exp (βF * x) * chebyshevU b x := by
      funext x; ring
    have ha : ContinuousOn (fun x => Real.exp (βF * x) * chebyshevU a x) (Icc (-1) 1) :=
      (hcont_exp.mul (chebyshevU_continuous a)).continuousOn
    have hb : ContinuousOn (fun x => Real.exp (βF * x) * chebyshevU b x) (Icc (-1) 1) :=
      (hcont_exp.mul (chebyshevU_continuous b)).continuousOn
    rw [hfun, su2WeylIntegral_add ha hb]
    rfl
  have hadd3 : ∀ a b c : ℕ,
      su2WeylIntegral (fun x => Real.exp (βF * x) * (chebyshevU a x + chebyshevU b x + chebyshevU c x)) =
      wilsonCharCoeff βF a + wilsonCharCoeff βF b + wilsonCharCoeff βF c := fun a b c => by
    have hfun : (fun x => Real.exp (βF * x) * (chebyshevU a x + chebyshevU b x + chebyshevU c x)) =
        fun x => Real.exp (βF * x) * (chebyshevU a x + chebyshevU b x) + Real.exp (βF * x) * chebyshevU c x := by
      funext x; ring
    have hab : ContinuousOn (fun x => Real.exp (βF * x) * (chebyshevU a x + chebyshevU b x)) (Icc (-1) 1) :=
      (hcont_exp.mul ((chebyshevU_continuous a).add (chebyshevU_continuous b))).continuousOn
    have hc : ContinuousOn (fun x => Real.exp (βF * x) * chebyshevU c x) (Icc (-1) 1) :=
      (hcont_exp.mul (chebyshevU_continuous c)).continuousOn
    rw [hfun, su2WeylIntegral_add hab hc, hadd a b]
    rfl
  -- Exact Bessel enclosures at βF and bare 0.67
  rcases literal_su2_bessel_enclosures_06712 with
    ⟨I1_lo, I1_hi, I2_lo, I2_hi, I3_lo, I3_hi, I4_lo, I4_hi, I5_lo, I5_hi, I6_lo, I6_hi⟩
  rcases literal_su2_bessel_enclosures_067 with ⟨u1_lo, _, u2_lo, _, u3_lo, _, _, _⟩
  -- Denominator lower bound: ape2CharCoeff 0 ≥ sc * (I1 + 3 α I3) > sc * (35470/100000)
  have ha0 := (ape2CharCoeff_linear_approx 0).2 rfl
  have hcg0 : su2WeylIntegral (fun x => Real.exp (βF * x) * ((4 * x ^ 2 - 1) * chebyshevU 0 x)) =
      wilsonCharCoeff βF 2 := by
    have hfun : (fun x => Real.exp (βF * x) * ((4 * x ^ 2 - 1) * chebyshevU 0 x)) =
        fun x => Real.exp (βF * x) * chebyshevU 2 x := by
      funext x; rw [(chebyshevU_two_mul x).1]
    rw [hfun]; rfl
  rw [hcg0, hwc 0, hwc 2] at ha0
  have hc0_lo : sc * (35470 / 100000 : ℝ) < ape2CharCoeff 0 := by
    have hlin_lo : sc * (35470 / 100000 : ℝ) <
        sc * (((0 : ℕ) : ℝ) + 1) * su2BesselI 1 βF + α * (sc * (((2 : ℕ) : ℝ) + 1) * su2BesselI 3 βF) := by
      have hval : (35470 / 100000 : ℝ) < su2BesselI 1 βF + 3 * α * su2BesselI 3 βF := by
        dsimp only [α, βF]; linarith
      have hm := mul_lt_mul_of_pos_left hval hsc_pos
      have hrhs : sc * (su2BesselI 1 βF + 3 * α * su2BesselI 3 βF) =
          sc * (((0 : ℕ) : ℝ) + 1) * su2BesselI 1 βF + α * (sc * (((2 : ℕ) : ℝ) + 1) * su2BesselI 3 βF) := by
        norm_num; ring
      linarith
    have ha0' : sc * (((0 : ℕ) : ℝ) + 1) * su2BesselI 1 βF +
        α * (sc * (((2 : ℕ) : ℝ) + 1) * su2BesselI 3 βF) ≤ ape2CharCoeff 0 := by
      simpa only [Nat.reduceAdd, mul_assoc] using ha0
    exact lt_of_lt_of_le hlin_lo ha0'
  have hc0_pos : 0 < ape2CharCoeff 0 := lt_trans (by positivity) hc0_lo
  -- m = 1 (d = 2, spin 1/2)
  have ha1 := (ape2CharCoeff_linear_approx 1).1
  have hcg1 : su2WeylIntegral (fun x => Real.exp (βF * x) * ((4 * x ^ 2 - 1) * chebyshevU 1 x)) =
      wilsonCharCoeff βF 1 + wilsonCharCoeff βF 3 := by
    have hfun : (fun x => Real.exp (βF * x) * ((4 * x ^ 2 - 1) * chebyshevU 1 x)) =
        fun x => Real.exp (βF * x) * (chebyshevU 1 x + chebyshevU 3 x) := by
      funext x; rw [(chebyshevU_two_mul x).2.1]
    rw [hfun, hadd 1 3]
  rw [hcg1, hwc 0, hwc 1, hwc 3] at ha1
  have h1_bounds : 0 < ape2CharCoeff 1 ∧ ape2CharCoeff 1 < 2 * (sc * (5825 / 100000 : ℝ)) := by
    rcases abs_le.mp ha1 with ⟨hlo, hhi⟩
    have hL : (0 : ℝ) < 2 * su2BesselI 2 βF + α * (2 * su2BesselI 2 βF + 4 * su2BesselI 4 βF) -
        (29 / 100000 : ℝ) * 2 * su2BesselI 1 βF := by dsimp only [α, βF]; linarith
    have hU : 2 * su2BesselI 2 βF + α * (2 * su2BesselI 2 βF + 4 * su2BesselI 4 βF) +
        (29 / 100000 : ℝ) * 2 * su2BesselI 1 βF < 2 * (5825 / 100000 : ℝ) := by dsimp only [α, βF]; linarith
    have hLm := mul_pos hsc_pos hL
    have hUm := mul_lt_mul_of_pos_left hU hsc_pos
    have hrew1 : sc * (2 * su2BesselI 2 βF + α * (2 * su2BesselI 2 βF + 4 * su2BesselI 4 βF) -
        (29 / 100000 : ℝ) * 2 * su2BesselI 1 βF) =
        sc * ((((1 : ℕ) : ℝ) + 1) * su2BesselI (1 + 1) βF) +
        α * (sc * ((((1 : ℕ) : ℝ) + 1) * su2BesselI (1 + 1) βF) +
          sc * ((((3 : ℕ) : ℝ) + 1) * su2BesselI (3 + 1) βF)) -
        (29 / 100000 : ℝ) * (((1 : ℕ) : ℝ) + 1) *
          (sc * ((((0 : ℕ) : ℝ) + 1) * su2BesselI (0 + 1) βF)) := by norm_num; ring
    have hrew2 : sc * (2 * su2BesselI 2 βF + α * (2 * su2BesselI 2 βF + 4 * su2BesselI 4 βF) +
        (29 / 100000 : ℝ) * 2 * su2BesselI 1 βF) =
        sc * ((((1 : ℕ) : ℝ) + 1) * su2BesselI (1 + 1) βF) +
        α * (sc * ((((1 : ℕ) : ℝ) + 1) * su2BesselI (1 + 1) βF) +
          sc * ((((3 : ℕ) : ℝ) + 1) * su2BesselI (3 + 1) βF)) +
        (29 / 100000 : ℝ) * (((1 : ℕ) : ℝ) + 1) *
          (sc * ((((0 : ℕ) : ℝ) + 1) * su2BesselI (0 + 1) βF)) := by norm_num; ring
    exact ⟨by linarith, by linarith⟩
  -- m = 2 (d = 3, spin 1)
  have ha2 := (ape2CharCoeff_linear_approx 2).1
  have hcg2 : su2WeylIntegral (fun x => Real.exp (βF * x) * ((4 * x ^ 2 - 1) * chebyshevU 2 x)) =
      wilsonCharCoeff βF 0 + wilsonCharCoeff βF 2 + wilsonCharCoeff βF 4 := by
    have hfun : (fun x => Real.exp (βF * x) * ((4 * x ^ 2 - 1) * chebyshevU 2 x)) =
        fun x => Real.exp (βF * x) * (chebyshevU 0 x + chebyshevU 2 x + chebyshevU 4 x) := by
      funext x; rw [(chebyshevU_two_mul x).2.2.1]
    rw [hfun, hadd3 0 2 4]
  rw [hcg2, hwc 0, hwc 2, hwc 4] at ha2
  have h2_bounds : 0 < ape2CharCoeff 2 ∧ ape2CharCoeff 2 < 3 * (sc * (600 / 100000 : ℝ)) := by
    rcases abs_le.mp ha2 with ⟨hlo, hhi⟩
    have hL : (0 : ℝ) < 3 * su2BesselI 3 βF + α * (su2BesselI 1 βF + 3 * su2BesselI 3 βF + 5 * su2BesselI 5 βF) -
        (29 / 100000 : ℝ) * 3 * su2BesselI 1 βF := by dsimp only [α, βF]; linarith
    have hU : 3 * su2BesselI 3 βF + α * (su2BesselI 1 βF + 3 * su2BesselI 3 βF + 5 * su2BesselI 5 βF) +
        (29 / 100000 : ℝ) * 3 * su2BesselI 1 βF < 3 * (600 / 100000 : ℝ) := by dsimp only [α, βF]; linarith
    have hLm := mul_pos hsc_pos hL
    have hUm := mul_lt_mul_of_pos_left hU hsc_pos
    have hrew1 : sc * (3 * su2BesselI 3 βF + α * (su2BesselI 1 βF + 3 * su2BesselI 3 βF + 5 * su2BesselI 5 βF) -
        (29 / 100000 : ℝ) * 3 * su2BesselI 1 βF) =
        sc * ((((2 : ℕ) : ℝ) + 1) * su2BesselI (2 + 1) βF) +
        α * (sc * ((((0 : ℕ) : ℝ) + 1) * su2BesselI (0 + 1) βF) +
          sc * ((((2 : ℕ) : ℝ) + 1) * su2BesselI (2 + 1) βF) +
          sc * ((((4 : ℕ) : ℝ) + 1) * su2BesselI (4 + 1) βF)) -
        (29 / 100000 : ℝ) * (((2 : ℕ) : ℝ) + 1) *
          (sc * ((((0 : ℕ) : ℝ) + 1) * su2BesselI (0 + 1) βF)) := by norm_num; ring
    have hrew2 : sc * (3 * su2BesselI 3 βF + α * (su2BesselI 1 βF + 3 * su2BesselI 3 βF + 5 * su2BesselI 5 βF) +
        (29 / 100000 : ℝ) * 3 * su2BesselI 1 βF) =
        sc * ((((2 : ℕ) : ℝ) + 1) * su2BesselI (2 + 1) βF) +
        α * (sc * ((((0 : ℕ) : ℝ) + 1) * su2BesselI (0 + 1) βF) +
          sc * ((((2 : ℕ) : ℝ) + 1) * su2BesselI (2 + 1) βF) +
          sc * ((((4 : ℕ) : ℝ) + 1) * su2BesselI (4 + 1) βF)) +
        (29 / 100000 : ℝ) * (((2 : ℕ) : ℝ) + 1) *
          (sc * ((((0 : ℕ) : ℝ) + 1) * su2BesselI (0 + 1) βF)) := by norm_num; ring
    exact ⟨by linarith, by linarith⟩
  -- m = 3 (d = 4, spin 3/2)
  have ha3 := (ape2CharCoeff_linear_approx 3).1
  have hcg3 : su2WeylIntegral (fun x => Real.exp (βF * x) * ((4 * x ^ 2 - 1) * chebyshevU 3 x)) =
      wilsonCharCoeff βF 1 + wilsonCharCoeff βF 3 + wilsonCharCoeff βF 5 := by
    have hfun : (fun x => Real.exp (βF * x) * ((4 * x ^ 2 - 1) * chebyshevU 3 x)) =
        fun x => Real.exp (βF * x) * (chebyshevU 1 x + chebyshevU 3 x + chebyshevU 5 x) := by
      funext x; rw [(chebyshevU_two_mul x).2.2.2]
    rw [hfun, hadd3 1 3 5]
  rw [hcg3, hwc 0, hwc 1, hwc 3, hwc 5] at ha3
  have h3_bounds : 0 < ape2CharCoeff 3 ∧ ape2CharCoeff 3 < 4 * (sc * (500 / 1000000 : ℝ)) := by
    rcases abs_le.mp ha3 with ⟨hlo, hhi⟩
    have hL : (0 : ℝ) < 4 * su2BesselI 4 βF + α * (2 * su2BesselI 2 βF + 4 * su2BesselI 4 βF + 6 * su2BesselI 6 βF) -
        (29 / 100000 : ℝ) * 4 * su2BesselI 1 βF := by dsimp only [α, βF]; linarith
    have hU : 4 * su2BesselI 4 βF + α * (2 * su2BesselI 2 βF + 4 * su2BesselI 4 βF + 6 * su2BesselI 6 βF) +
        (29 / 100000 : ℝ) * 4 * su2BesselI 1 βF < 4 * (500 / 1000000 : ℝ) := by dsimp only [α, βF]; linarith
    have hLm := mul_pos hsc_pos hL
    have hUm := mul_lt_mul_of_pos_left hU hsc_pos
    have hrew1 : sc * (4 * su2BesselI 4 βF + α * (2 * su2BesselI 2 βF + 4 * su2BesselI 4 βF + 6 * su2BesselI 6 βF) -
        (29 / 100000 : ℝ) * 4 * su2BesselI 1 βF) =
        sc * ((((3 : ℕ) : ℝ) + 1) * su2BesselI (3 + 1) βF) +
        α * (sc * ((((1 : ℕ) : ℝ) + 1) * su2BesselI (1 + 1) βF) +
          sc * ((((3 : ℕ) : ℝ) + 1) * su2BesselI (3 + 1) βF) +
          sc * ((((5 : ℕ) : ℝ) + 1) * su2BesselI (5 + 1) βF)) -
        (29 / 100000 : ℝ) * (((3 : ℕ) : ℝ) + 1) *
          (sc * ((((0 : ℕ) : ℝ) + 1) * su2BesselI (0 + 1) βF)) := by norm_num; ring
    have hrew2 : sc * (4 * su2BesselI 4 βF + α * (2 * su2BesselI 2 βF + 4 * su2BesselI 4 βF + 6 * su2BesselI 6 βF) +
        (29 / 100000 : ℝ) * 4 * su2BesselI 1 βF) =
        sc * ((((3 : ℕ) : ℝ) + 1) * su2BesselI (3 + 1) βF) +
        α * (sc * ((((1 : ℕ) : ℝ) + 1) * su2BesselI (1 + 1) βF) +
          sc * ((((3 : ℕ) : ℝ) + 1) * su2BesselI (3 + 1) βF) +
          sc * ((((5 : ℕ) : ℝ) + 1) * su2BesselI (5 + 1) βF)) +
        (29 / 100000 : ℝ) * (((3 : ℕ) : ℝ) + 1) *
          (sc * ((((0 : ℕ) : ℝ) + 1) * su2BesselI (0 + 1) βF)) := by norm_num; ring
    exact ⟨by linarith, by linarith⟩
  -- Combine into strict ratio inequalities
  refine ⟨⟨div_pos h1_bounds.1 (by positivity), ?_⟩,
    ⟨div_pos h2_bounds.1 (by positivity), ?_⟩,
    ⟨div_pos h3_bounds.1 (by positivity), ?_⟩⟩
  · unfold ape2CharRatio
    have h1 : ape2CharCoeff 1 / ((((1 : ℕ) : ℝ) + 1) * ape2CharCoeff 0) < 1644 / 10000 := by
      rw [div_lt_iff₀ (by positivity)]
      have hmul : (1644 / 10000 : ℝ) * (2 * (sc * (35470 / 100000 : ℝ))) <
          (1644 / 10000 : ℝ) * ((((1 : ℕ) : ℝ) + 1) * ape2CharCoeff 0) := by
        have h2 : (2 : ℝ) * (sc * (35470 / 100000 : ℝ)) < (((1 : ℕ) : ℝ) + 1) * ape2CharCoeff 0 := by
          norm_num; linarith
        exact mul_lt_mul_of_pos_left h2 (by norm_num)
      have hnum : 2 * (sc * (5825 / 100000 : ℝ)) ≤ (1644 / 10000 : ℝ) * (2 * (sc * (35470 / 100000 : ℝ))) := by
        nlinarith [hsc_pos]
      linarith [h1_bounds.2]
    exact h1.trans u1_lo
  · unfold ape2CharRatio
    have h2 : ape2CharCoeff 2 / ((((2 : ℕ) : ℝ) + 1) * ape2CharCoeff 0) < 1819 / 100000 := by
      rw [div_lt_iff₀ (by positivity)]
      have hmul : (1819 / 100000 : ℝ) * (3 * (sc * (35470 / 100000 : ℝ))) <
          (1819 / 100000 : ℝ) * ((((2 : ℕ) : ℝ) + 1) * ape2CharCoeff 0) := by
        have h3 : (3 : ℝ) * (sc * (35470 / 100000 : ℝ)) < (((2 : ℕ) : ℝ) + 1) * ape2CharCoeff 0 := by
          norm_num; linarith
        exact mul_lt_mul_of_pos_left h3 (by norm_num)
      have hnum : 3 * (sc * (600 / 100000 : ℝ)) ≤ (1819 / 100000 : ℝ) * (3 * (sc * (35470 / 100000 : ℝ))) := by
        nlinarith [hsc_pos]
      linarith [h2_bounds.2]
    exact h2.trans u2_lo
  · unfold ape2CharRatio
    have h3 : ape2CharCoeff 3 / ((((3 : ℕ) : ℝ) + 1) * ape2CharCoeff 0) < 1514 / 1000000 := by
      rw [div_lt_iff₀ (by positivity)]
      have hmul : (1514 / 1000000 : ℝ) * (4 * (sc * (35470 / 100000 : ℝ))) <
          (1514 / 1000000 : ℝ) * ((((3 : ℕ) : ℝ) + 1) * ape2CharCoeff 0) := by
        have h4 : (4 : ℝ) * (sc * (35470 / 100000 : ℝ)) < (((3 : ℕ) : ℝ) + 1) * ape2CharCoeff 0 := by
          norm_num; linarith
        exact mul_lt_mul_of_pos_left h4 (by norm_num)
      have hnum : 4 * (sc * (500 / 1000000 : ℝ)) ≤ (1514 / 1000000 : ℝ) * (4 * (sc * (35470 / 100000 : ℝ))) := by
        nlinarith [hsc_pos]
      linarith [h3_bounds.2]
    exact h3.trans u3_lo

end APE2Comparison

/-! ## Section 3: Pure-Lean `DMAX = 3` Exact `6j²` Contraction at `β = 67/100` WITH `a_KP = 35/100` -/

section Contraction067

private lemma evalPoly2R_nonneg_067 (ts : List (ℕ × ℕ × ℕ)) {w1 w2 : ℝ}
    (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) : 0 ≤ evalPoly2R ts w1 w2 := by
  induction ts with
  | nil => simp [evalPoly2R]
  | cons hd tl ih =>
    rcases hd with ⟨p1, p2, c⟩
    simp only [evalPoly2R]
    exact add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg c) (pow_nonneg h1 p1))
      (pow_nonneg h2 p2)) ih

private lemma evalPoly2R_mono_067 (ts : List (ℕ × ℕ × ℕ)) {w1 w1' w2 w2' : ℝ}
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

/-- Elementary upper bound `exp (35 / 100) < 144 / 100` (proved in 4 lines from `add_one_le_exp`). -/
theorem exp_akp_067_lt : Real.exp certAKP_067 < 144 / 100 := by
  have h1 : (93 / 100 : ℝ) ≤ Real.exp (-(7 / 100 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(7 / 100 : ℝ))]
  have h2 : Real.exp (7 / 100 : ℝ) ≤ 100 / 93 := by
    have hmul : (93 / 100 : ℝ) * Real.exp (7 / 100 : ℝ) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (7 / 100 : ℝ)).le
      rwa [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne'] at hm
    linarith
  have hpow : Real.exp (35 / 100 : ℝ) = (Real.exp (7 / 100 : ℝ)) ^ 5 := by
    rw [← Real.exp_natCast_mul]; congr 1; norm_num
  have hle : Real.exp certAKP_067 ≤ (100 / 93 : ℝ) ^ 5 := by
    dsimp only [certAKP_067]
    rw [hpow]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h2 5
  exact lt_of_le_of_lt hle (by norm_num)

private lemma rpow_cube_bounds_067 :
    (2 : ℝ) ^ ((1 : ℝ) / 3) < 126 / 100 ∧
    (2 : ℝ) ^ ((2 : ℝ) / 3) < 15875 / 10000 ∧
    (3 : ℝ) ^ ((2 : ℝ) / 3) < 20801 / 10000 := by
  have hcube : ∀ (x y : ℝ), 0 ≤ x → 0 ≤ y → x ^ 3 < y ^ 3 → x < y := fun x y hx hy hlt => by
    by_contra hge; push Not at hge
    exact not_lt.mpr (pow_le_pow_left₀ hy hge 3) hlt
  have hr21 : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hr22 : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hr32 : ((3 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = 9 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  exact ⟨hcube _ _ (by positivity) (by norm_num) (by rw [hr21]; norm_num),
    hcube _ _ (by positivity) (by norm_num) (by rw [hr22]; norm_num),
    hcube _ _ (by positivity) (by norm_num) (by rw [hr32]; norm_num)⟩

/-- **Exact `DMAX = 3` Racah–Wigner `6j²` Contraction at `β = 67/100` WITH `a_KP = 35/100`
(`su2_exact_6j_contraction_067_akp035`)**:
Directly from literal `YMMassGap.su2WilsonRatio (67/100)` at the perturbed-basin credits
`c4 = 135/100`, `c3 = 130/100`:
1. Even when EVERY character ratio is multiplied by `exp(35/100)` (`1,750×` larger KP margin
   than `1/5000` at `β = 1.02`!), `exp(35/100) * u_{1/2}(0.67) < u_{1/2}(1.02)` AND
   `exp(35/100) * u_1(0.67) < u_1(1.02)` strictly!
2. The Knaster–Tarski fixed-point iteration `(su2BareStep u12 u1 certC4_067 certC3_067)^[n] (0,0,0)`
   is bounded for ALL `n : ℕ` by `xStar = (10/1000, 4/1000, 4/1000)`;
3. Even AFTER multiplying ALL three contraction observables (`k4_d1, k4_d3, k3_d3`) by `exp(35/100)`,
   they remain strictly `< 1`:
     `exp(35/100) * k4_d1 < 1/4`, `exp(35/100) * k4_d3 < 7/10`, `exp(35/100) * k3_d3 < 7/10`! -/
theorem su2_exact_6j_contraction_067_akp035 :
    let u12 := su2WilsonRatio (67 / 100) 1
    let u1 := su2WilsonRatio (67 / 100) 2
    let xStar : ℝ × ℝ × ℝ := (10 / 1000, 4 / 1000, 4 / 1000)
    (Real.exp certAKP_067 * u12 < su2WilsonRatio (51 / 50) 1 ∧
      Real.exp certAKP_067 * u1 < su2WilsonRatio (51 / 50) 2) ∧
    (∀ n : ℕ,
      let xn := (su2BareStep u12 u1 certC4_067 certC3_067)^[n] (0, 0, 0)
      0 ≤ xn.1 ∧ xn.1 ≤ xStar.1 ∧
      0 ≤ xn.2.1 ∧ xn.2.1 ≤ xStar.2.1 ∧
      0 ≤ xn.2.2 ∧ xn.2.2 ≤ xStar.2.2) ∧
    (let obs := su2BareObs u12 u1 certC4_067 certC3_067 xStar;
      Real.exp certAKP_067 * obs.1 < 1 / 4 ∧
      Real.exp certAKP_067 * obs.2.1 < 7 / 10 ∧
      Real.exp certAKP_067 * obs.2.2 < 7 / 10) := by
  intro u12 u1 xStar
  rcases literal_su2_bessel_enclosures_067 with ⟨hu12_lo, hu12_hi, hu1_lo, hu1_hi, _, _, _, _⟩
  rcases rpow_cube_bounds_067 with ⟨h21_hi, h22_hi, h32_hi⟩
  have hexp_lt : Real.exp certAKP_067 < 144 / 100 := exp_akp_067_lt
  have hexp_pos : 0 < Real.exp certAKP_067 := Real.exp_pos _
  have hu12_nn : 0 ≤ u12 := by dsimp only [u12]; linarith
  have hu1_nn : 0 ≤ u1 := by dsimp only [u1]; linarith
  have htilted_dom : Real.exp certAKP_067 * u12 < su2WilsonRatio (51 / 50) 1 ∧
      Real.exp certAKP_067 * u1 < su2WilsonRatio (51 / 50) 2 := by
    have h102_12 : (244617 / 1000000 : ℝ) < su2WilsonRatio (51 / 50) 1 :=
      literal_su2_u1_bessel_enclosures_102.1
    have h102_1 : (40713 / 1000000 : ℝ) < su2WilsonRatio (51 / 50) 2 :=
      literal_su2_u1_bessel_enclosures_102.2.2.1
    refine ⟨?_, ?_⟩
    · have hm : Real.exp certAKP_067 * u12 < (144 / 100 : ℝ) * (1646 / 10000 : ℝ) :=
        mul_lt_mul'' hexp_lt hu12_hi hexp_pos.le hu12_nn
      linarith
    · have hm : Real.exp certAKP_067 * u1 < (144 / 100 : ℝ) * (1821 / 100000 : ℝ) :=
        mul_lt_mul'' hexp_lt hu1_hi hexp_pos.le hu1_nn
      linarith
  set w1 := certC4_067 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12
  set w2 := certC4_067 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1
  set v1 := certC3_067 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12
  set v2 := certC3_067 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1
  set w1h : ℝ := (135 / 100) * (15875 / 10000) * (1646 / 10000)
  set w2h : ℝ := (135 / 100) * (20801 / 10000) * (1821 / 100000)
  set v1h : ℝ := (130 / 100) * (15875 / 10000) * (1646 / 10000)
  set v2h : ℝ := (130 / 100) * (20801 / 10000) * (1821 / 100000)
  have hw1_nn : 0 ≤ w1 := by dsimp only [w1, certC4_067]; positivity
  have hw2_nn : 0 ≤ w2 := by dsimp only [w2, certC4_067]; positivity
  have hv1_nn : 0 ≤ v1 := by dsimp only [v1, certC3_067]; positivity
  have hv2_nn : 0 ≤ v2 := by dsimp only [v2, certC3_067]; positivity
  have hw1_le : w1 ≤ w1h := by
    dsimp only [w1, w1h, certC4_067]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h22_hi.le (by norm_num)) hu12_hi.le hu12_nn (by norm_num)
  have hw2_le : w2 ≤ w2h := by
    dsimp only [w2, w2h, certC4_067]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h32_hi.le (by norm_num)) hu1_hi.le hu1_nn (by norm_num)
  have hv1_le : v1 ≤ v1h := by
    dsimp only [v1, v1h, certC3_067]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h22_hi.le (by norm_num)) hu12_hi.le hu12_nn (by norm_num)
  have hv2_le : v2 ≤ v2h := by
    dsimp only [v2, v2h, certC3_067]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h32_hi.le (by norm_num)) hu1_hi.le hu1_nn (by norm_num)
  have hu12_sq : u12 ^ 2 ≤ (1646 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ hu12_nn hu12_hi.le 2
  have hpost :
      (su2BareStep u12 u1 certC4_067 certC3_067 xStar).1 ≤ xStar.1 ∧
      (su2BareStep u12 u1 certC4_067 certC3_067 xStar).2.1 ≤ xStar.2.1 ∧
      (su2BareStep u12 u1 certC4_067 certC3_067 xStar).2.2 ≤ xStar.2.2 := by
    dsimp only [su2BareStep, xStar]
    refine ⟨?_, ?_, ?_⟩
    · have hsum_le :
          (∑ r : Fin 4, (evalPoly2R (sp4Ex36 r) w1 w2 / 36) * (4 / 1000 : ℝ) ^ r.val) ≤
          (∑ r : Fin 4, (evalPoly2R (sp4Ex36 r) w1h w2h / 36) * (4 / 1000 : ℝ) ^ r.val) :=
        Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (evalPoly2R_mono_067 _ hw1_nn hw1_le hw2_nn hw2_le) (by norm_num))
            (by positivity)
      have hsum_nn : 0 ≤ ∑ r : Fin 4, (evalPoly2R (sp4Ex36 r) w1 w2 / 36) * (4 / 1000 : ℝ) ^ r.val :=
        Finset.sum_nonneg fun r _ =>
          mul_nonneg (div_nonneg (evalPoly2R_nonneg_067 _ hw1_nn hw2_nn) (by norm_num)) (by positivity)
      have hnum : (1646 / 10000 : ℝ) ^ 2 *
          (∑ r : Fin 4, (evalPoly2R (sp4Ex36 r) w1h w2h / 36) * (4 / 1000 : ℝ) ^ r.val) ≤ 10 / 1000 := by
        norm_num [w1h, w2h, Fin.sum_univ_succ, sp4Ex36, evalPoly2R]
      exact (mul_le_mul hu12_sq hsum_le hsum_nn (by positivity)).trans hnum
    · have hc0 : (1 / 2 : ℝ) * v1 ^ 2 ≤ (1 / 2 : ℝ) * v1h ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv1_nn hv1_le 2) (by norm_num)
      have hc1 : 1 + v1 + v1 * v2 + (1 / 3 : ℝ) * v2 ^ 2 ≤
          1 + v1h + v1h * v2h + (1 / 3 : ℝ) * v2h ^ 2 := by
        have hv12 : v1 * v2 ≤ v1h * v2h := mul_le_mul hv1_le hv2_le hv2_nn (by dsimp only [v1h]; positivity)
        have hv22 : v2 ^ 2 ≤ v2h ^ 2 := pow_le_pow_left₀ hv2_nn hv2_le 2
        exact add_le_add (add_le_add (add_le_add le_rfl hv1_le) hv12)
          (mul_le_mul_of_nonneg_left hv22 (by norm_num))
      have hinner : (1 / 2 : ℝ) * v1 ^ 2 + (1 + v1 + v1 * v2 + (1 / 3 : ℝ) * v2 ^ 2) * (4 / 1000 : ℝ) ≤
          (1 / 2 : ℝ) * v1h ^ 2 + (1 + v1h + v1h * v2h + (1 / 3 : ℝ) * v2h ^ 2) * (4 / 1000 : ℝ) :=
        add_le_add hc0 (mul_le_mul_of_nonneg_right hc1 (by norm_num))
      have hnum : (1646 / 10000 : ℝ) ^ 2 *
          ((1 / 2 : ℝ) * v1h ^ 2 + (1 + v1h + v1h * v2h + (1 / 3 : ℝ) * v2h ^ 2) * (4 / 1000 : ℝ)) ≤ 4 / 1000 := by
        norm_num [v1h, v2h]
      exact (mul_le_mul hu12_sq hinner (by positivity) (by positivity)).trans hnum
    · have hc0 : (1 / 2 : ℝ) * v1 ^ 2 ≤ (1 / 2 : ℝ) * v1h ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv1_nn hv1_le 2) (by norm_num)
      have hc1 : 1 + v1 + v1 * v2 + (1 / 3 : ℝ) * v2 ^ 2 ≤
          1 + v1h + v1h * v2h + (1 / 3 : ℝ) * v2h ^ 2 := by
        have hv12 : v1 * v2 ≤ v1h * v2h := mul_le_mul hv1_le hv2_le hv2_nn (by dsimp only [v1h]; positivity)
        have hv22 : v2 ^ 2 ≤ v2h ^ 2 := pow_le_pow_left₀ hv2_nn hv2_le 2
        exact add_le_add (add_le_add (add_le_add le_rfl hv1_le) hv12)
          (mul_le_mul_of_nonneg_left hv22 (by norm_num))
      have hinner : (1 / 2 : ℝ) * v1 ^ 2 + (1 + v1 + v1 * v2 + (1 / 3 : ℝ) * v2 ^ 2) * (10 / 1000 : ℝ) ≤
          (1 / 2 : ℝ) * v1h ^ 2 + (1 + v1h + v1h * v2h + (1 / 3 : ℝ) * v2h ^ 2) * (10 / 1000 : ℝ) :=
        add_le_add hc0 (mul_le_mul_of_nonneg_right hc1 (by norm_num))
      have hnum : (1646 / 10000 : ℝ) ^ 2 *
          ((1 / 2 : ℝ) * v1h ^ 2 + (1 + v1h + v1h * v2h + (1 / 3 : ℝ) * v2h ^ 2) * (10 / 1000 : ℝ)) ≤ 4 / 1000 := by
        norm_num [v1h, v2h]
      exact (mul_le_mul hu12_sq hinner (by positivity) (by positivity)).trans hnum
  have hmono : ∀ x y : ℝ × ℝ × ℝ,
      0 ≤ x.1 → x.1 ≤ y.1 → 0 ≤ x.2.1 → x.2.1 ≤ y.2.1 → 0 ≤ x.2.2 → x.2.2 ≤ y.2.2 →
      0 ≤ (su2BareStep u12 u1 certC4_067 certC3_067 x).1 ∧
      (su2BareStep u12 u1 certC4_067 certC3_067 x).1 ≤ (su2BareStep u12 u1 certC4_067 certC3_067 y).1 ∧
      0 ≤ (su2BareStep u12 u1 certC4_067 certC3_067 x).2.1 ∧
      (su2BareStep u12 u1 certC4_067 certC3_067 x).2.1 ≤ (su2BareStep u12 u1 certC4_067 certC3_067 y).2.1 ∧
      0 ≤ (su2BareStep u12 u1 certC4_067 certC3_067 x).2.2 ∧
      (su2BareStep u12 u1 certC4_067 certC3_067 x).2.2 ≤ (su2BareStep u12 u1 certC4_067 certC3_067 y).2.2 := by
    intro x y hx1 h1 hx2 h2 hx3 h3
    dsimp only [su2BareStep]
    have hk1_nn : 0 ≤ 1 + v1 + v1 * v2 + (1 / 3 : ℝ) * v2 ^ 2 := by positivity
    refine ⟨mul_nonneg (sq_nonneg u12) (Finset.sum_nonneg fun r _ =>
        mul_nonneg (div_nonneg (evalPoly2R_nonneg_067 _ hw1_nn hw2_nn) (by norm_num)) (pow_nonneg hx2 r.val)),
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx2 h2 r.val)
          (div_nonneg (evalPoly2R_nonneg_067 _ hw1_nn hw2_nn) (by norm_num))) (sq_nonneg u12),
      by positivity,
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg u12),
      by positivity,
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg u12)⟩
  refine ⟨htilted_dom, ?_, ?_⟩
  · intro n
    induction n with
    | zero => dsimp only [xStar]; norm_num
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hm := hmono _ xStar ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2.1 ih.2.2.2.2.2
      exact ⟨hm.1, hm.2.1.trans hpost.1, hm.2.2.1, hm.2.2.2.1.trans hpost.2.1,
        hm.2.2.2.2.1, hm.2.2.2.2.2.trans hpost.2.2⟩
  · dsimp only [su2BareObs, xStar]
    have hb4_le : (2 : ℝ) ^ ((1 : ℝ) / 3) / certC4_067 ≤ (126 / 100 : ℝ) / (135 / 100) := by
      dsimp only [certC4_067]; exact div_le_div_of_nonneg_right h21_hi.le (by norm_num)
    have hb3_le : (2 : ℝ) ^ ((1 : ℝ) / 3) / certC3_067 ≤ (126 / 100 : ℝ) / (130 / 100) := by
      dsimp only [certC3_067]; exact div_le_div_of_nonneg_right h21_hi.le (by norm_num)
    have hd1_le :
        (∑ r : Fin 5, (evalPoly2R (d1Ex36 r) w1 w2 / 36) * (4 / 1000 : ℝ) ^ r.val) ≤
        (∑ r : Fin 5, (evalPoly2R (d1Ex36 r) w1h w2h / 36) * (4 / 1000 : ℝ) ^ r.val) :=
      Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (evalPoly2R_mono_067 _ hw1_nn hw1_le hw2_nn hw2_le) (by norm_num))
          (by positivity)
    have hd3_le :
        (∑ r : Fin 5, (evalPoly2R (d3Ex36 r) w1 w2 / 36) * (4 / 1000 : ℝ) ^ r.val) ≤
        (∑ r : Fin 5, (evalPoly2R (d3Ex36 r) w1h w2h / 36) * (4 / 1000 : ℝ) ^ r.val) :=
      Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (evalPoly2R_mono_067 _ hw1_nn hw1_le hw2_nn hw2_le) (by norm_num))
          (by positivity)
    have hd1_nn : 0 ≤ ∑ r : Fin 5, (evalPoly2R (d1Ex36 r) w1 w2 / 36) * (4 / 1000 : ℝ) ^ r.val :=
      Finset.sum_nonneg fun r _ =>
        mul_nonneg (div_nonneg (evalPoly2R_nonneg_067 _ hw1_nn hw2_nn) (by norm_num)) (by positivity)
    have hd3_nn : 0 ≤ ∑ r : Fin 5, (evalPoly2R (d3Ex36 r) w1 w2 / 36) * (4 / 1000 : ℝ) ^ r.val :=
      Finset.sum_nonneg fun r _ =>
        mul_nonneg (div_nonneg (evalPoly2R_nonneg_067 _ hw1_nn hw2_nn) (by norm_num)) (by positivity)
    have hd1_num : (144 / 100 : ℝ) * (((126 / 100 : ℝ) / (135 / 100)) *
        (∑ r : Fin 5, (evalPoly2R (d1Ex36 r) w1h w2h / 36) * (4 / 1000 : ℝ) ^ r.val)) < 1 / 4 := by
      norm_num [w1h, w2h, Fin.sum_univ_succ, d1Ex36, evalPoly2R]
    have hd3_num : (144 / 100 : ℝ) * (((126 / 100 : ℝ) / (135 / 100)) ^ 3 *
        (∑ r : Fin 5, (evalPoly2R (d3Ex36 r) w1h w2h / 36) * (4 / 1000 : ℝ) ^ r.val)) < 7 / 10 := by
      norm_num [w1h, w2h, Fin.sum_univ_succ, d3Ex36, evalPoly2R]
    have hk3_num : (144 / 100 : ℝ) * (((126 / 100 : ℝ) / (130 / 100)) ^ 3 *
        ((1 / 2 : ℝ) + 3 * (10 / 1000) * (4 / 1000))) < 7 / 10 := by
      norm_num
    refine ⟨?_, ?_, ?_⟩
    · have h1 := mul_le_mul hb4_le hd1_le hd1_nn (by norm_num)
      have h2 := mul_le_mul hexp_lt.le h1 (mul_nonneg (by dsimp only [certC4_067]; positivity) hd1_nn) (by norm_num)
      exact lt_of_le_of_lt h2 hd1_num
    · have hb43 := pow_le_pow_left₀ (by dsimp only [certC4_067]; positivity) hb4_le 3
      have h1 := mul_le_mul hb43 hd3_le hd3_nn (by norm_num)
      have h2 := mul_le_mul hexp_lt.le h1 (mul_nonneg (by dsimp only [certC4_067]; positivity) hd3_nn) (by norm_num)
      exact lt_of_le_of_lt h2 hd3_num
    · have hb33 := pow_le_pow_left₀ (by dsimp only [certC3_067]; positivity) hb3_le 3
      have h1 := mul_le_mul_of_nonneg_right hb33 (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ) + 3 * (10 / 1000) * (4 / 1000))
      have h2 := mul_le_mul hexp_lt.le h1 (by dsimp only [certC3_067]; positivity) (by norm_num)
      exact lt_of_le_of_lt h2 hk3_num

end Contraction067

/-! ## Section 4: `> 39%` Non-Local Headroom, `5,454×` Box-Scale Collapse (`t_* = 110`), & Literal Wilson Bridge -/

section PerturbedHeadroomAndWilsonBridge

/-- **Dramatic Box-Scale Collapse at `β = 67/100` (`explicit_box_threshold_067`)**:
Because the residual Kotecký–Preiss margin `a_rem = 33/100` is `1,650×` larger than `1/5000` at
`β = 1.02`, the exact `L = 4` stride-3 box-defect threshold clears `1 / 1000` at **`t_* = 110`**
(versus `t_* = 600,000` at `β = 1.02` — a **`5,454×` collapse**!):
  `108 * 110⁴ * (135/100 + 8*(130/100) + 24*(45/100)) * exp(-(33/100) * 110) ≤ 1 / 1000`. -/
theorem explicit_box_threshold_067 :
    (108 : ℝ) * (certBoxScale067 : ℝ) ^ 4 * (certC4_067 + 8 * certC3_067 + 24 * certC2_067) *
      Real.exp (-(certARem_067 * (certBoxScale067 : ℝ))) ≤ 1 / 1000 := by
  -- 33/100 * 110 = 363/10 = 33 * (11/10); lower-bound exp(11/10) by 4-term Taylor sum = 17561/6000
  have h11_lo : (17561 / 6000 : ℝ) ≤ Real.exp (11 / 10 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 10) 4
    have heval : ∑ n ∈ Finset.range 4, (11 / 10 : ℝ) ^ n / (n.factorial : ℝ) = 17561 / 6000 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hexp_ge : (17561 / 6000 : ℝ) ^ 33 ≤ Real.exp (certARem_067 * (certBoxScale067 : ℝ)) := by
    have hmul : certARem_067 * (certBoxScale067 : ℝ) = ((33 : ℕ) : ℝ) * (11 / 10 : ℝ) := by
      dsimp only [certARem_067, certBoxScale067]; norm_num
    rw [hmul, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) h11_lo 33
  have hexp_pos : 0 < Real.exp (certARem_067 * (certBoxScale067 : ℝ)) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
  have hnum : (108 : ℝ) * (certBoxScale067 : ℝ) ^ 4 *
      (certC4_067 + 8 * certC3_067 + 24 * certC2_067) ≤
      (1 / 1000 : ℝ) * (17561 / 6000 : ℝ) ^ 33 := by
    dsimp only [certBoxScale067, certC4_067, certC3_067, certC2_067]
    norm_num
  exact hnum.trans (mul_le_mul_of_nonneg_left hexp_ge (by norm_num))

/-- **Literal 4D Wilson `SU(2)` Volume-Uniform `TransferGap` & Electric-Flux `SelectedSectorGap`
for ALL `n ≥ 990` at `β = 67/100` (`wilson_067_transferGap_of_stride3_rep`)**:
Given a contracted stride-3 polymer representation at `(β = 67/100, c4=135/100, c3=130/100,
c2=45/100, a_rem=33/100, t_*=110)`, unconditionally certifies:
1. `rectDefect 330 (67/100) ≤ 1/1000`;
2. Volume-uniform `TransferGap` on `wilsonPhysTransfer n n n (67/100)` for EVERY `n ≥ 990`;
3. Volume-uniform `SelectedSectorGap` on ALL 7 non-trivial `ℤ₂³` electric-flux sectors for EVERY `n ≥ 990`. -/
theorem wilson_067_transferGap_of_stride3_rep
    {ρ_max : ℝ} (hρ : ρ_max ≤ 1)
    (rep : Stride3PolymerRep (67 / 100) certC4_067 certC3_067 certC2_067 certARem_067 ρ_max certBoxScale067) :
    rectDefect (3 * certBoxScale067) (67 / 100) ≤ 1 / 1000 ∧
    (∀ (n : ℕ) (hn : 3 * (3 * certBoxScale067) ≤ n) (a_time : ℝ), 0 < a_time →
      have : NeZero n := ⟨by unfold certBoxScale067 at hn; omega⟩
      TransferGap (wilsonPhysTransfer n n n (67 / 100)) (wilsonPhysVac n n n (67 / 100))
        (wilsonTopEig n n n (67 / 100)) a_time
        (Real.log (125 / 98) / (((3 * certBoxScale067 : ℕ) : ℝ) * a_time))) ∧
    (∀ (n : ℕ) (hn : 3 * (3 * certBoxScale067) ≤ n) (a_time : ℝ), 0 < a_time →
      ∀ (e : Fin 3 → Bool), e ≠ (fun _ => false) →
      have : NeZero n := ⟨by unfold certBoxScale067 at hn; omega⟩
      SelectedSectorGap (wilsonPhysTransfer n n n (67 / 100)) (fluxSector n n n e)
        (wilsonTopEig n n n (67 / 100)) a_time
        (Real.log (125 / 98) / (((3 * certBoxScale067 : ℕ) : ℝ) * a_time))) := by
  have hc4 : 0 ≤ certC4_067 := by dsimp only [certC4_067]; norm_num
  have hc3 : 0 ≤ certC3_067 := by dsimp only [certC3_067]; norm_num
  have hc2 : 0 ≤ certC2_067 := by dsimp only [certC2_067]; norm_num
  have ha : 0 < certARem_067 := by dsimp only [certARem_067]; norm_num
  have hdef_abs := wilson_rectDefect_of_stride3_rep hc4 hc3 hc2 ha hρ rep
  have hdef : rectDefect (3 * certBoxScale067) (67 / 100) ≤ 1 / 1000 :=
    (le_abs_self _).trans (hdef_abs.trans explicit_box_threshold_067)
  have ht3 : 3 ≤ 3 * certBoxScale067 := by unfold certBoxScale067; omega
  have hβ : (0 : ℝ) ≤ 67 / 100 := by norm_num
  exact ⟨hdef,
    fun n hn a_time ha_t => wilson_transferGap_of_defect ht3 hn hβ ha_t hdef,
    fun n hn a_time ha_t e he => wilson_fluxSectorGap_of_defect ht3 hn hβ ha_t hdef e he⟩

/-- **Item 3 Master Perturbed-Action IR Basin Theorem (`item3_perturbed_ir_basin_master`)**:
Unifies in one 100% pure-Lean kernel-verified theorem all deterministic claims of
`ym/analysis/perturbed_ir_basin.py` (with zero Python, zero C, zero quadrature):
1. Exact `a_KP = 35/100` is `1,750×` larger than `a_KP = 1/5000` at `β = 1.02`, splits as
   `2/100 + 33/100`, and delivers non-local polymer perturbation radius
   `exp(33/100) - 1 > 39/100 > (267/100) * (146/1000)`;
2. Pointwise `APE2` fundamental-adjoint shift `|S_APE2(θ) - (67/100) cos θ| ≤ 179/10000 < 2/100`
   for ALL `θ ∈ ℝ`, AND literal `su2WeylIntegral`/`su2Haar` character-ratio dominance
   `0 < u_d(APE2) < u_d(67/100)` for `d = 2, 3, 4` (`j = 1/2, 1, 3/2`);
3. Exact `DMAX = 3` Racah–Wigner `6j²` bare `SU(2)` contraction at `β = 67/100` surviving full
   `exp(35/100)` KP tilt (`exp(35/100) * obs < (1/4, 7/10, 7/10)`);
4. General perturbed-action absorption: ANY bare polymer system satisfying
   `KPMargin supp U w₀ c (35/100)` absorbs ANY pointwise `APE2`-class action shift `≤ 179/10000`
   per site AND ANY further non-local RG perturbation up to `ε_nl = 39/100`, preserving `KPCond`
   and zero-freeness `polymerZ ≠ 0` on every `Λ ⊆ U`;
5. `5,454×` constructive box-scale collapse (`certBoxScale067 = 110` vs `certBoxScale102 = 600,000`),
   clearing `rectDefect 330 (67/100) ≤ 1/1000` and firing `TransferGap` for all `n ≥ 990`. -/
theorem item3_perturbed_ir_basin_master :
    (certAKP_067 = 1750 * certAKP ∧
      certAKP_067 = certShift_067 + certARem_067 ∧
      (39 / 100 : ℝ) < Real.exp certARem_067 - 1 ∧
      (267 / 100 : ℝ) * (146 / 1000 : ℝ) < Real.exp certARem_067 - 1) ∧
    ((∀ θ : ℝ, |ape2Action θ - (67 / 100 : ℝ) * Real.cos θ| ≤ 179 / 10000) ∧
      (0 < ape2CharRatio 1 ∧ ape2CharRatio 1 < su2WilsonRatio (67 / 100) 1) ∧
      (0 < ape2CharRatio 2 ∧ ape2CharRatio 2 < su2WilsonRatio (67 / 100) 2) ∧
      (0 < ape2CharRatio 3 ∧ ape2CharRatio 3 < su2WilsonRatio (67 / 100) 3)) ∧
    (let obs := su2BareObs (su2WilsonRatio (67 / 100) 1) (su2WilsonRatio (67 / 100) 2)
        certC4_067 certC3_067 (10 / 1000, 4 / 1000, 4 / 1000);
      Real.exp certAKP_067 * obs.1 < 1 / 4 ∧
      Real.exp certAKP_067 * obs.2.1 < 7 / 10 ∧
      Real.exp certAKP_067 * obs.2.2 < 7 / 10) ∧
    (∀ {V Γ : Type*} [DecidableEq V] [DecidableEq Γ]
      {supp : Γ → Finset V} {U : Finset Γ} {w₀ w_pert w_full : Γ → ℂ} {c : ℝ},
      KPMargin supp U w₀ c certAKP_067 →
      (∀ γ ∈ U, ‖w_pert γ‖ ≤ Real.exp ((179 / 10000 : ℝ) * ((supp γ).card : ℝ)) * ‖w₀ γ‖) →
      (∀ γ ∈ U, ‖w_full γ‖ ≤ (1 + 39 / 100 : ℝ) * ‖w_pert γ‖) →
      KPMargin supp U w_pert c certARem_067 ∧
      KPCond supp U w_full (fun _ => c) ∧
      ∀ Λ ⊆ U, polymerZ (overlap supp) w_full Λ ≠ 0) ∧
    (5454 * certBoxScale067 < certBoxScale102 ∧
      (108 : ℝ) * (certBoxScale067 : ℝ) ^ 4 * (certC4_067 + 8 * certC3_067 + 24 * certC2_067) *
        Real.exp (-(certARem_067 * (certBoxScale067 : ℝ))) ≤ 1 / 1000) := by
  have hhead := perturbed_ir_basin_headroom_cert
  have hdom := ape2_literal_weyl_character_dominance
  have hcon := su2_exact_6j_contraction_067_akp035
  refine ⟨⟨by unfold certAKP_067 certAKP; norm_num, hhead.1, hhead.2.1, hhead.2.2⟩,
    ⟨fun θ => (ape2_pointwise_action_deviation θ).1, hdom.1, hdom.2.1, hdom.2.2⟩,
    hcon.2.2, ?_, ⟨by unfold certBoxScale067 certBoxScale102; omega, explicit_box_threshold_067⟩⟩
  intro V Γ _ _ supp U w₀ w_pert w_full c hM hshift hnl
  have hM' : KPMargin supp U w₀ c (certShift_067 + certARem_067) := by
    rwa [show certShift_067 + certARem_067 = certAKP_067 by
      unfold certShift_067 certARem_067 certAKP_067; norm_num]
  have hshift' : ∀ γ ∈ U, ‖w_pert γ‖ ≤ Real.exp (certShift_067 * ((supp γ).card : ℝ)) * ‖w₀ γ‖ := by
    intro γ hγ
    refine (hshift γ hγ).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
    have hcard_nn : (0 : ℝ) ≤ ((supp γ).card : ℝ) := Nat.cast_nonneg _
    dsimp only [certShift_067]
    nlinarith
  have habs := kp_margin_additive_action_shift (by unfold certARem_067; norm_num) hM' hshift'
  have hfull := habs.2 w_full (39 / 100) (by norm_num) (by unfold certARem_067; linarith [hhead.2.1]) hnl
  exact ⟨habs.1, hfull.1, hfull.2⟩

end PerturbedHeadroomAndWilsonBridge

end YMMassGap.FrontierVerified
