module

public import su2_separation.su2_haar
public import su2_separation.geometry
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Section 0 & Section 1 Formal Certificates: Literal Bessel Enclosures, `K = 7` Hölder
# Decoupling, 5-Moment Dual LP Soundness, `4 × 7` Boundary Coloring, and Bollobás–Leader DP

This module formalizes and kernel-verifies (zero `sorry`, zero `native_decide`) the analytic
and combinatorial foundations of Sections 0 and 1 at `β = 51/50 = 1.02`:

1. **Literal `YMMassGap.su2BesselI` Power Series & Rational Enclosures**:
   - `su2BesselI_eq_tsum_besselTerm`: exact power series `su2BesselI n β = ∑' m, besselTerm n m β`
     for every `n : ℕ` and `β : ℝ`.
   - `su2BesselI_ge_besselSum`, `su2BesselI_le_besselSum_add_two_term`, `su2BesselI_le_exp_upper`,
     `su2BesselI_mono`: exact two-sided truncation bounds, universal exponential upper bound, and
     monotonicity for literal `su2BesselI`.
   - `literal_su2_u1_bessel_enclosures_102`: tight rational enclosures directly on literal
     `YMMassGap.su2BesselI d (51 / 50)` (`d = 0..5`) and `YMMassGap.su2WilsonRatio (51 / 50) m`
     (`u_{1/2}, u_1, u_{3/2}, u_2`) plus the 4D `U(1)` character ratio `I_1(1.02) / I_0(1.02)`.
2. **Generalized `K`-Way Hölder Decoupling (`holder_decoupling_ennreal`,
   `holder_decoupling_real`, `holder_decoupling_seven`)**:
   Proves `∫ (∏_{i < K} f_i) dμ ≤ ∏_{i < K} (∫ f_i^K dμ)^(1/K)` for any measure `μ` and
   specifically `K = 7`.
3. **5-Moment Dual LP Soundness (`lp_5mom_dual_sound`)**:
   Proves the dual polynomial moment upper bound for arbitrary probability measures and monotone
   Bessel-ratio subinterval enclosures (`bessel_ratio_subinterval_le`).
4. **Kernel-Verified `4 × 7` Proper Decoupling Coloring of `[0, 3]^4` Boundary Links**:
   Verifies by pure kernel `decide` (zero `native_decide`) all `768` links, `672` boundary links,
   `864` plaquettes, pairwise plaquette-disjoint `I*(e)` blocks with `e ∉ I*(e)`, proper 4-coloring
   `col4` of plaquette adjacency, and proper `4 × 7 = 28` coloring with `I*(u) ∩ st(w) = ∅` on
   every color class (via an audited `OwnerQTree` certificate).
5. **Kernel-Verified Bollobás–Leader 3D Edge-Isoperimetric DP (`bollobas_leader_cmBL_cert`)
   & Hypercubic Jump-Graph Structure (`box_bipartite`, `box_common_neighbors_le_two`)**:
   Computes the exact 70 shapes of `[0, 3]^2` and 4-layer DP, certifying all 65 values
   `cmBL 0 .. cmBL 64` (including `cmBL 4 = 0, cmBL 6 = 1, cmBL 8 = 4, cmBL 27 = 27, cmBL 64 = 80`).
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

open scoped BigOperators ENNReal
open MeasureTheory Set Real Finset YMMassGap

namespace SU2Separation

/-! ## 1. Literal `su2BesselI` Power Series & Rational Enclosures at `β = 51/50` -/

noncomputable section LiteralBessel

def cosMomentFormula (k n : ℕ) : ℝ :=
  if k < n ∨ (k - n) % 2 = 1 then 0 else (Nat.choose k ((k - n) / 2) : ℝ) / (2 : ℝ) ^ k

private lemma integral_cos_nat_mul_zero_pi (n : ℕ) :
    (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * θ) =
      if n = 0 then 1 else 0 := by
  cases n with
  | zero =>
    simp [Real.pi_ne_zero]
  | succ m =>
    have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hd : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t => Real.sin (((m + 1 : ℕ) : ℝ) * t) / ((m + 1 : ℕ) : ℝ))
          (Real.cos (((m + 1 : ℕ) : ℝ) * θ)) θ := fun θ _ => by
      have h1 : HasDerivAt (fun t => ((m + 1 : ℕ) : ℝ) * t) ((m + 1 : ℕ) : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul ((m + 1 : ℕ) : ℝ)
      have h2 := (h1.sin).div_const ((m + 1 : ℕ) : ℝ)
      convert h2 using 1
      field_simp [hm]
    have hint : IntervalIntegrable (fun θ => Real.cos (((m + 1 : ℕ) : ℝ) * θ)) volume 0 Real.pi :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    rw [Real.sin_nat_mul_pi]
    simp

/-- Exact trigonometric Fourier moment:
`(1 / π) ∫_0^π (cos θ)^k cos(n θ) dθ = cosMomentFormula k n`. -/
theorem cos_pow_mul_cos_integral (k : ℕ) :
    ∀ n : ℕ,
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ k * Real.cos ((n : ℝ) * θ) =
        cosMomentFormula k n := by
  induction k with
  | zero =>
    intro n
    simp only [pow_zero, one_mul, integral_cos_nat_mul_zero_pi]
    unfold cosMomentFormula
    cases n with
    | zero => simp
    | succ m => simp
  | succ k ih =>
    intro n
    cases n with
    | zero =>
      have hrew : (fun θ : ℝ => Real.cos θ ^ (k + 1) * Real.cos (((0 : ℕ) : ℝ) * θ)) =
          fun θ => Real.cos θ ^ k * Real.cos (((1 : ℕ) : ℝ) * θ) := by
        funext θ; simp [pow_succ]
      rw [hrew, ih 1]
      unfold cosMomentFormula
      by_cases hk : k % 2 = 0
      · have h1 : k < 1 ∨ (k - 1) % 2 = 1 := by omega
        have h2 : k + 1 < 0 ∨ (k + 1 - 0) % 2 = 1 := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
      · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
        have h1 : ¬(2 * m + 1 < 1 ∨ (2 * m + 1 - 1) % 2 = 1) := by omega
        have h2 : ¬(2 * m + 1 + 1 < 0 ∨ (2 * m + 1 + 1 - 0) % 2 = 1) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
        have hd1 : (2 * m + 1 - 1) / 2 = m := by omega
        have hd2 : (2 * m + 1 + 1 - 0) / 2 = m + 1 := by omega
        rw [hd1, hd2, pow_succ]
        have hch : Nat.choose (2 * m + 1 + 1) (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
          rw [Nat.choose_succ_succ]
          have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
            have := Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)
            rw [show 2 * m + 1 - m = m + 1 by omega] at this
            exact this
          rw [hsym]; omega
        have hchR : (Nat.choose (2 * m + 1 + 1) (m + 1) : ℝ) =
            2 * (Nat.choose (2 * m + 1) m : ℝ) := by exact_mod_cast hch
        rw [hchR]
        have hp : (2 : ℝ) ^ (2 * m + 1) ≠ 0 := by positivity
        field_simp [hp]; ring
    | succ m =>
      have htrig : ∀ θ : ℝ,
          Real.cos θ ^ (k + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) =
            (1 / 2 : ℝ) * (Real.cos θ ^ k * Real.cos ((m : ℝ) * θ)) +
            (1 / 2 : ℝ) * (Real.cos θ ^ k * Real.cos (((m + 2 : ℕ) : ℝ) * θ)) := fun θ => by
        have hadd : Real.cos (((m + 2 : ℕ) : ℝ) * θ) =
            Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos θ -
              Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
          rw [← Real.cos_add]; congr 1; push_cast; ring
        have hsub : Real.cos ((m : ℝ) * θ) =
            Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos θ +
              Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
          rw [← Real.cos_sub]; congr 1; push_cast; ring
        rw [pow_succ, hadd, hsub]; ring
      have hint1 : IntervalIntegrable
          (fun θ => (1 / 2 : ℝ) * (Real.cos θ ^ k * Real.cos ((m : ℝ) * θ))) volume 0 Real.pi :=
        (continuous_const.mul ((Real.continuous_cos.pow k).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 Real.pi
      have hint2 : IntervalIntegrable
          (fun θ => (1 / 2 : ℝ) * (Real.cos θ ^ k * Real.cos (((m + 2 : ℕ) : ℝ) * θ))) volume 0 Real.pi :=
        (continuous_const.mul ((Real.continuous_cos.pow k).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 Real.pi
      simp_rw [htrig]
      rw [intervalIntegral.integral_add hint1 hint2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        mul_add, ← mul_assoc, mul_comm (1 / Real.pi) (1 / 2), mul_assoc,
        ← mul_assoc (1 / Real.pi) (1 / 2), mul_comm (1 / Real.pi) (1 / 2), mul_assoc,
        ih m, ih (m + 2)]
      unfold cosMomentFormula
      by_cases hlt : k < m
      · have h1 : k < m ∨ (k - m) % 2 = 1 := Or.inl hlt
        have h2 : k < m + 2 ∨ (k - (m + 2)) % 2 = 1 := Or.inl (by omega)
        have h3 : k + 1 < m + 1 ∨ (k + 1 - (m + 1)) % 2 = 1 := Or.inl (by omega)
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
          ite_eq_left_of_eq_true _ _ (eq_true h3)]
        ring
      · by_cases hpar : (k - m) % 2 = 1
        · have h1 : k < m ∨ (k - m) % 2 = 1 := Or.inr hpar
          have h2 : k < m + 2 ∨ (k - (m + 2)) % 2 = 1 := by omega
          have h3 : k + 1 < m + 1 ∨ (k + 1 - (m + 1)) % 2 = 1 := by omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
            ite_eq_left_of_eq_true _ _ (eq_true h3)]
          ring
        · obtain ⟨r, hr⟩ : ∃ r, k = m + 2 * r := ⟨(k - m) / 2, by omega⟩
          subst hr
          cases r with
          | zero =>
            have h1 : ¬(m + 2 * 0 < m ∨ (m + 2 * 0 - m) % 2 = 1) := by omega
            have h2 : m + 2 * 0 < m + 2 ∨ (m + 2 * 0 - (m + 2)) % 2 = 1 := Or.inl (by omega)
            have h3 : ¬(m + 2 * 0 + 1 < m + 1 ∨ (m + 2 * 0 + 1 - (m + 1)) % 2 = 1) := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
              ite_eq_right_of_eq_false _ _ (eq_false h3)]
            simp only [mul_zero, add_zero, Nat.sub_self, Nat.zero_div,
              Nat.choose_zero_right, Nat.cast_one]
            rw [pow_succ]; ring
          | succ j =>
            have h1 : ¬(m + 2 * (j + 1) < m ∨ (m + 2 * (j + 1) - m) % 2 = 1) := by omega
            have h2 : ¬(m + 2 * (j + 1) < m + 2 ∨ (m + 2 * (j + 1) - (m + 2)) % 2 = 1) := by omega
            have h3 : ¬(m + 2 * (j + 1) + 1 < m + 1 ∨ (m + 2 * (j + 1) + 1 - (m + 1)) % 2 = 1) := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
              ite_eq_right_of_eq_false _ _ (eq_false h3)]
            have hd1 : (m + 2 * (j + 1) - m) / 2 = j + 1 := by omega
            have hd2 : (m + 2 * (j + 1) - (m + 2)) / 2 = j := by omega
            have hd3 : (m + 2 * (j + 1) + 1 - (m + 1)) / 2 = j + 1 := by omega
            rw [hd1, hd2, hd3, Nat.choose_succ_succ, pow_succ]
            push_cast
            have hp : (2 : ℝ) ^ (m + 2 * (j + 1)) ≠ 0 := by positivity
            field_simp [hp]; ring

/-- **Exact Power Series Identity for Literal `YMMassGap.su2BesselI` (`su2BesselI_eq_tsum_besselTerm`)**:
For every `n : ℕ` and every `β : ℝ`, `su2BesselI n β = ∑' m : ℕ, besselTerm n m β`. -/
theorem su2BesselI_eq_tsum_besselTerm (n : ℕ) (β : ℝ) :
    su2BesselI n β = ∑' m : ℕ, besselTerm n m β := by
  unfold su2BesselI
  let F : ℕ → ℝ → ℝ := fun k θ =>
    (β ^ k / (k.factorial : ℝ)) * (Real.cos θ ^ k * Real.cos ((n : ℝ) * θ))
  let bound : ℕ → ℝ := fun k => |β| ^ k / (k.factorial : ℝ)
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) (volume.restrict (uIoc (0 : ℝ) Real.pi)) := fun k =>
    (continuous_const.mul ((Real.continuous_cos.pow k).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
  have hbound_sum : Summable bound := (NormedSpace.expSeries_div_hasSum_exp |β|).summable
  have hF_pt : ∀ θ : ℝ, HasSum (fun k => F k θ) (Real.exp (β * Real.cos θ) * Real.cos ((n : ℝ) * θ)) := by
    intro θ
    have hexp : HasSum (fun k => (β * Real.cos θ) ^ k / (k.factorial : ℝ)) (Real.exp (β * Real.cos θ)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (β * Real.cos θ)
    have hmul := hexp.mul_right (Real.cos ((n : ℝ) * θ))
    refine hmul.congr_fun fun k => ?_
    dsimp only [F]; rw [mul_pow]; ring
  have hswap : HasSum (fun k => ∫ θ in (0 : ℝ)..Real.pi, F k θ)
      (∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.cos ((n : ℝ) * θ)) := by
    exact intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ => bound k) hF_meas (fun k => ae_of_all _ fun θ _ => by
        dsimp only [F, bound]
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < k.factorial),
          abs_mul, abs_pow]
        have h1 : |Real.cos θ| ^ k * |Real.cos ((n : ℝ) * θ)| ≤ 1 := by
          calc |Real.cos θ| ^ k * |Real.cos ((n : ℝ) * θ)|
              ≤ 1 ^ k * 1 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one θ) k)
                (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
            _ = 1 := by simp
        calc |β| ^ k / (k.factorial : ℝ) * (|Real.cos θ| ^ k * |Real.cos ((n : ℝ) * θ)|)
            ≤ |β| ^ k / (k.factorial : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = |β| ^ k / (k.factorial : ℝ) := mul_one _)
      (ae_of_all _ fun _ _ => hbound_sum)
      (intervalIntegrable_const)
      (ae_of_all _ fun θ _ => hF_pt θ)
  have hscaled := hswap.mul_left (1 / Real.pi)
  have hterm : ∀ k : ℕ,
      (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, F k θ) =
        (β ^ k / (k.factorial : ℝ)) * cosMomentFormula k n := fun k => by
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul]
    calc (1 / Real.pi) * ((β ^ k / (k.factorial : ℝ)) *
            ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ k * Real.cos ((n : ℝ) * θ))
        = (β ^ k / (k.factorial : ℝ)) *
            ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ k * Real.cos ((n : ℝ) * θ)) := by ring
      _ = (β ^ k / (k.factorial : ℝ)) * cosMomentFormula k n := by rw [cos_pow_mul_cos_integral k n]
  have hmatch : ∀ m : ℕ,
      (β ^ (2 * m + n) / ((2 * m + n).factorial : ℝ)) * cosMomentFormula (2 * m + n) n =
        besselTerm n m β := fun m => by
    unfold cosMomentFormula besselTerm
    have hn : ¬(2 * m + n < n ∨ (2 * m + n - n) % 2 = 1) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hn), show (2 * m + n - n) / 2 = m by omega]
    have hfac := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + n by omega)
    rw [show 2 * m + n - m = m + n by omega] at hfac
    have hfacR : (Nat.choose (2 * m + n) m : ℝ) * (m.factorial : ℝ) * ((m + n).factorial : ℝ) =
        ((2 * m + n).factorial : ℝ) := by exact_mod_cast hfac
    rw [div_pow, ← hfacR]
    have hch : (Nat.choose (2 * m + n) m : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hch_pos : (0 : ℝ) < (Nat.choose (2 * m + n) m : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [div_mul_div_comm, div_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [← hscaled.tsum_eq]
  simp_rw [hterm]
  refine tsum_eq_tsum_of_ne_zero_bij (fun m => 2 * m.val + n) ?_ ?_ ?_
  · intro a b hab; dsimp only at hab; exact Subtype.ext (by omega)
  · intro k hk
    rw [Function.mem_support] at hk
    have hnot : ¬(k < n ∨ (k - n) % 2 = 1) := by
      intro hbad; apply hk; unfold cosMomentFormula
      rw [ite_eq_left_of_eq_true _ _ (eq_true hbad), mul_zero]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, 2 * m + n = k := ⟨(k - n) / 2, by omega⟩
    have hm_ne : besselTerm n m β ≠ 0 := by
      rw [← hmatch m]; exact hk
    exact ⟨⟨m, hm_ne⟩, rfl⟩
  · intro m; exact hmatch m.val

lemma besselTerm_summable (d : ℕ) (x : ℝ) : Summable (fun m => besselTerm d m x) := by
  have hdom : Summable (fun m =>
      ((|x| / 2) ^ d / (d.factorial : ℝ)) *
        ((|x| ^ 2 / (4 * ((d + 1 : ℕ) : ℝ))) ^ m / (m.factorial : ℝ))) :=
    (NormedSpace.expSeries_div_hasSum_exp (|x| ^ 2 / (4 * ((d + 1 : ℕ) : ℝ)))).summable.mul_left _
  refine Summable.of_norm_bounded hdom fun m => ?_
  have hnorm : ‖besselTerm d m x‖ = besselTerm d m |x| := by
    unfold besselTerm
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : (0 : ℝ) < (m.factorial : ℝ) * ((m + d).factorial : ℝ))]
  rw [hnorm]
  exact besselTerm_le_exp_term d m (abs_nonneg x)

lemma besselTerm_nonneg (d m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ besselTerm d m x := by
  unfold besselTerm; positivity

/-- Lower bound: `besselSum d M x ≤ su2BesselI d x` for all `d, M : ℕ` and `x ≥ 0`. -/
theorem su2BesselI_ge_besselSum (d M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    besselSum d M x ≤ su2BesselI d x := by
  rw [su2BesselI_eq_tsum_besselTerm]
  exact (besselTerm_summable d x).sum_le_tsum (Finset.range M) fun m _ => besselTerm_nonneg d m hx

/-- Upper bound: `su2BesselI d x ≤ besselSum d M x + 2 * besselTerm d M x` whenever
`x ≥ 0` and `x^2 / (4 (M+1)(M+d+1)) ≤ 1/2`. -/
theorem su2BesselI_le_besselSum_add_two_term (d M : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hrat : x ^ 2 / (4 * ((M + 1 : ℕ) : ℝ) * ((M + d + 1 : ℕ) : ℝ)) ≤ 1 / 2) :
    su2BesselI d x ≤ besselSum d M x + 2 * besselTerm d M x := by
  rw [su2BesselI_eq_tsum_besselTerm]
  have hs := besselTerm_summable d x
  have hlim : Filter.Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, besselTerm d m x) Filter.atTop
      (nhds (∑' m : ℕ, besselTerm d m x)) := hs.hasSum.tendsto_sum_nat
  refine le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨M, fun N hMN => ?_⟩)
  have hsplit : ∑ m ∈ Finset.range N, besselTerm d m x =
      besselSum d M x + ∑ m ∈ Finset.Ico M N, besselTerm d m x := by
    unfold besselSum
    exact (Finset.sum_range_add_sum_Ico (fun m => besselTerm d m x) hMN).symm
  rw [hsplit]
  gcongr
  exact bessel_tail_le_two_mul_term d M N hx hrat

/-- Universal exponential upper bound on literal `su2BesselI d x` for all `d : ℕ, x ≥ 0`. -/
theorem su2BesselI_le_exp_upper (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    su2BesselI d x ≤ ((x / 2) ^ d / (d.factorial : ℝ)) * Real.exp (x ^ 2 / (4 * ((d + 1 : ℕ) : ℝ))) := by
  rw [su2BesselI_eq_tsum_besselTerm]
  have hlim := (besselTerm_summable d x).hasSum.tendsto_sum_nat
  exact le_of_tendsto hlim (Filter.Eventually.of_forall fun M => besselSum_le_exp_upper d M hx)

/-- Monotonicity of literal `su2BesselI d` on `[0, ∞)`. -/
theorem su2BesselI_mono (d : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    su2BesselI d x ≤ su2BesselI d y := by
  rw [su2BesselI_eq_tsum_besselTerm, su2BesselI_eq_tsum_besselTerm]
  refine (besselTerm_summable d x).tsum_le_tsum (fun m => ?_) (besselTerm_summable d y)
  unfold besselTerm
  gcongr

private lemma besselSum_cast_eq (d M : ℕ) (q : ℚ) :
    besselSum d M (q : ℝ) = (besselSumQ d M q : ℝ) := by
  unfold besselSum besselSumQ besselTerm
  push_cast
  rfl

/-- Computable 5-term rational Bessel sum + remainder bounds at `β = 51/50`, verified by
`norm_num` in under 1 second. -/
private lemma besselQ_bounds_102 :
    (12775097 / 10000000 : ℚ) < besselSumQ 0 5 (51 / 50) ∧
    besselSumQ 0 5 (51 / 50) + 2 * (((51 / 50 : ℚ) / 2) ^ 10 / (((5 : ℕ).factorial : ℚ) * ((5 : ℕ).factorial : ℚ))) < 12775100 / 10000000 ∧
    (5792638 / 10000000 : ℚ) < besselSumQ 1 5 (51 / 50) ∧
    besselSumQ 1 5 (51 / 50) + 2 * (((51 / 50 : ℚ) / 2) ^ 11 / (((5 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) < 5792639 / 10000000 ∧
    (1416983 / 10000000 : ℚ) < besselSumQ 2 5 (51 / 50) ∧
    besselSumQ 2 5 (51 / 50) + 2 * (((51 / 50 : ℚ) / 2) ^ 12 / (((5 : ℕ).factorial : ℚ) * ((7 : ℕ).factorial : ℚ))) < 1416984 / 10000000 ∧
    (235840 / 10000000 : ℚ) < besselSumQ 3 5 (51 / 50) ∧
    besselSumQ 3 5 (51 / 50) + 2 * (((51 / 50 : ℚ) / 2) ^ 13 / (((5 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) < 235841 / 10000000 ∧
    (29686 / 10000000 : ℚ) < besselSumQ 4 5 (51 / 50) ∧
    besselSumQ 4 5 (51 / 50) + 2 * (((51 / 50 : ℚ) / 2) ^ 14 / (((5 : ℕ).factorial : ℚ) * ((9 : ℕ).factorial : ℚ))) < 29688 / 10000000 ∧
    (3002 / 10000000 : ℚ) < besselSumQ 5 5 (51 / 50) ∧
    besselSumQ 5 5 (51 / 50) + 2 * (((51 / 50 : ℚ) / 2) ^ 15 / (((5 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) < 3003 / 10000000 := by
  norm_num [besselSumQ, Finset.sum_range_succ, Nat.factorial]

/-- **Literal `SU(2)` and `U(1)` Character-Ratio Enclosures at `β = 51/50 = 1.02`
(`literal_su2_u1_bessel_enclosures_102`)**:
Directly encloses the repository's literal `YMMassGap.su2WilsonRatio (51 / 50)` (`u_{1/2}, u_1,
u_{3/2}, u_2`) and literal `U(1)` character ratio `su2BesselI 1 (51/50) / su2BesselI 0 (51/50)`
with verified 6-digit rational precision via `su2BesselI_eq_tsum_besselTerm`! -/
theorem literal_su2_u1_bessel_enclosures_102 :
    (244617 / 1000000 : ℝ) < su2WilsonRatio (51 / 50) 1 ∧
    su2WilsonRatio (51 / 50) 1 < 244619 / 1000000 ∧
    (40713 / 1000000 : ℝ) < su2WilsonRatio (51 / 50) 2 ∧
    su2WilsonRatio (51 / 50) 2 < 40715 / 1000000 ∧
    (5124 / 1000000 : ℝ) < su2WilsonRatio (51 / 50) 3 ∧
    su2WilsonRatio (51 / 50) 3 < 5126 / 1000000 ∧
    (518 / 1000000 : ℝ) < su2WilsonRatio (51 / 50) 4 ∧
    su2WilsonRatio (51 / 50) 4 < 519 / 1000000 ∧
    (4534 / 10000 : ℝ) < su2BesselI 1 (51 / 50) / su2BesselI 0 (51 / 50) ∧
    su2BesselI 1 (51 / 50) / su2BesselI 0 (51 / 50) < 4535 / 10000 := by
  have hβpos : (0 : ℝ) < (51 / 50 : ℝ) := by norm_num
  have hβne : (51 / 50 : ℝ) ≠ 0 := hβpos.ne'
  have hcast : ((51 / 50 : ℚ) : ℝ) = (51 / 50 : ℝ) := by norm_num
  have hbd : ∀ d : ℕ,
      (besselSumQ d 5 (51 / 50) : ℝ) ≤ su2BesselI d (51 / 50) ∧
      su2BesselI d (51 / 50) ≤ (besselSumQ d 5 (51 / 50) : ℝ) +
        2 * (((51 / 50 : ℝ) / 2) ^ (10 + d) / (((5 : ℕ).factorial : ℝ) * ((5 + d).factorial : ℝ))) := by
    intro d
    have hrat : ((51 / 50 : ℝ) ^ 2) / (4 * ((5 + 1 : ℕ) : ℝ) * ((5 + d + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
      have hd1 : (6 : ℝ) ≤ ((5 + d + 1 : ℕ) : ℝ) := by exact_mod_cast (show 6 ≤ 5 + d + 1 by omega)
      have hden : (144 : ℝ) ≤ 4 * ((5 + 1 : ℕ) : ℝ) * ((5 + d + 1 : ℕ) : ℝ) := by
        have h6 : ((5 + 1 : ℕ) : ℝ) = 6 := by norm_num
        rw [h6]; linarith
      calc (51 / 50 : ℝ) ^ 2 / (4 * ((5 + 1 : ℕ) : ℝ) * ((5 + d + 1 : ℕ) : ℝ))
          ≤ (51 / 50 : ℝ) ^ 2 / 144 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
        _ ≤ 1 / 2 := by norm_num
    have hlo := su2BesselI_ge_besselSum d 5 hβpos.le
    have hhi := su2BesselI_le_besselSum_add_two_term d 5 hβpos.le hrat
    have hsum_eq : besselSum d 5 (51 / 50 : ℝ) = (besselSumQ d 5 (51 / 50) : ℝ) := by
      rw [← hcast, besselSum_cast_eq]
    rw [hsum_eq] at hlo hhi
    refine ⟨hlo, hhi.trans_eq ?_⟩
    unfold besselTerm; norm_num
  obtain ⟨h0lo, h0hi⟩ := hbd 0
  obtain ⟨h1lo, h1hi⟩ := hbd 1
  obtain ⟨h2lo, h2hi⟩ := hbd 2
  obtain ⟨h3lo, h3hi⟩ := hbd 3
  obtain ⟨h4lo, h4hi⟩ := hbd 4
  obtain ⟨h5lo, h5hi⟩ := hbd 5
  have hI0p : 0 < su2BesselI 0 (51 / 50) := su2BesselI_pos 0 hβpos
  have hI1p : 0 < su2BesselI 1 (51 / 50) := su2BesselI_pos 1 hβpos
  have cR : ∀ {a b : ℚ}, a < b → (a : ℝ) < (b : ℝ) := fun h => by exact_mod_cast h
  rcases besselQ_bounds_102 with ⟨q0l, q0h, q1l, q1h, q2l, q2h, q3l, q3h, q4l, q4h, q5l, q5h⟩
  have b0lo : (12775097 / 10000000 : ℝ) < su2BesselI 0 (51 / 50) :=
    lt_of_lt_of_le (by simpa using cR q0l) h0lo
  have b0hi : su2BesselI 0 (51 / 50) < (12775100 / 10000000 : ℝ) :=
    lt_of_le_of_lt h0hi (by have hR := cR q0h; push_cast at hR; exact hR)
  have b1lo : (5792638 / 10000000 : ℝ) < su2BesselI 1 (51 / 50) :=
    lt_of_lt_of_le (by simpa using cR q1l) h1lo
  have b1hi : su2BesselI 1 (51 / 50) < (5792639 / 10000000 : ℝ) :=
    lt_of_le_of_lt h1hi (by have hR := cR q1h; push_cast at hR; exact hR)
  have b2lo : (1416983 / 10000000 : ℝ) < su2BesselI 2 (51 / 50) :=
    lt_of_lt_of_le (by simpa using cR q2l) h2lo
  have b2hi : su2BesselI 2 (51 / 50) < (1416984 / 10000000 : ℝ) :=
    lt_of_le_of_lt h2hi (by have hR := cR q2h; push_cast at hR; exact hR)
  have b3lo : (235840 / 10000000 : ℝ) < su2BesselI 3 (51 / 50) :=
    lt_of_lt_of_le (by simpa using cR q3l) h3lo
  have b3hi : su2BesselI 3 (51 / 50) < (235841 / 10000000 : ℝ) :=
    lt_of_le_of_lt h3hi (by have hR := cR q3h; push_cast at hR; exact hR)
  have b4lo : (29686 / 10000000 : ℝ) < su2BesselI 4 (51 / 50) :=
    lt_of_lt_of_le (by simpa using cR q4l) h4lo
  have b4hi : su2BesselI 4 (51 / 50) < (29688 / 10000000 : ℝ) :=
    lt_of_le_of_lt h4hi (by have hR := cR q4h; push_cast at hR; exact hR)
  have b5lo : (3002 / 10000000 : ℝ) < su2BesselI 5 (51 / 50) :=
    lt_of_lt_of_le (by simpa using cR q5l) h5lo
  have b5hi : su2BesselI 5 (51 / 50) < (3003 / 10000000 : ℝ) :=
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

end LiteralBessel

/-! ## 2. Generalized `K`-Way Hölder Decoupling & 5-Moment Dual LP Soundness -/

noncomputable section HolderAndLP

private lemma ennreal_finset_prod_rpow {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ≥0∞) {p : ℝ} (hp : 0 ≤ p) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  induction s using Finset.induction with
  | empty => simp [ENNReal.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.mul_rpow_of_nonneg _ _ hp, ih]

/-- **Generalized `K`-Way Hölder Decoupling (`holder_decoupling_ennreal`)**:
For any measure `μ`, any `K ≥ 1`, and `AEMeasurable` functions `f : Fin K → Ω → ℝ≥0∞`:
`∫⁻ ω, (∏ i : Fin K, f i ω) ∂μ ≤ ∏ i : Fin K, (∫⁻ ω, f i ω ^ (K : ℝ) ∂μ) ^ (1 / (K : ℝ))`. -/
theorem holder_decoupling_ennreal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K : ℕ} (hK : 1 ≤ K) (f : Fin K → Ω → ℝ≥0∞) (hf : ∀ i, AEMeasurable (f i) μ) :
    ∫⁻ ω, (∏ i : Fin K, f i ω) ∂μ ≤
      ∏ i : Fin K, (∫⁻ ω, f i ω ^ (K : ℝ) ∂μ) ^ (1 / (K : ℝ)) := by
  revert f hf
  induction K with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro f hf
      simp
    | succ k =>
      intro f hf
      have hn : 1 ≤ k + 1 := by omega
      have hn_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hn1_pos : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by positivity
      let p : ℝ := ((k + 1 + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)
      let q : ℝ := ((k + 1 + 1 : ℕ) : ℝ)
      have hp_pos : 0 < p := div_pos hn1_pos hn_pos
      have hpq : p.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        refine ⟨?_, ?_⟩
        · dsimp only [p]; rw [one_lt_div hn_pos]; push_cast; linarith
        · dsimp only [p, q]; field_simp; push_cast; ring
      have hsplit : (fun ω => ∏ i : Fin (k + 1 + 1), f i ω) =
          (fun ω => (∏ j : Fin (k + 1), f (Fin.castSucc j) ω) * f (Fin.last (k + 1)) ω) :=
        funext fun ω => Fin.prod_univ_castSucc (fun i => f i ω)
      have hmeas_prod : AEMeasurable (fun ω => ∏ j : Fin (k + 1), f (Fin.castSucc j) ω) μ :=
        Finset.aemeasurable_fun_prod _ fun j _ => hf (Fin.castSucc j)
      have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hmeas_prod (hf (Fin.last (k + 1)))
      have hrpow_prod : ∀ ω, (∏ j : Fin (k + 1), f (Fin.castSucc j) ω) ^ p =
          ∏ j : Fin (k + 1), (f (Fin.castSucc j) ω ^ p) := fun ω =>
        ennreal_finset_prod_rpow Finset.univ (fun j => f (Fin.castSucc j) ω) hp_pos.le
      have hih := ih hn (fun j ω => f (Fin.castSucc j) ω ^ p)
        (fun j => (hf (Fin.castSucc j)).pow_const p)
      have hpm : p * ((k + 1 : ℕ) : ℝ) = ((k + 1 + 1 : ℕ) : ℝ) := by dsimp only [p]; field_simp
      have hpow_inner : ∀ (j : Fin (k + 1)) ω,
          (f (Fin.castSucc j) ω ^ p) ^ ((k + 1 : ℕ) : ℝ) = f (Fin.castSucc j) ω ^ ((k + 1 + 1 : ℕ) : ℝ) :=
        fun j ω => by rw [← ENNReal.rpow_mul, hpm]
      simp_rw [hpow_inner] at hih
      have h2 : (∫⁻ ω, (∏ j : Fin (k + 1), f (Fin.castSucc j) ω) ^ p ∂μ) ^ (1 / p) ≤
          ∏ j : Fin (k + 1), (∫⁻ ω, f (Fin.castSucc j) ω ^ ((k + 1 + 1 : ℕ) : ℝ) ∂μ) ^ (1 / ((k + 1 + 1 : ℕ) : ℝ)) := by
        simp_rw [hrpow_prod]
        calc (∫⁻ ω, ∏ j : Fin (k + 1), f (Fin.castSucc j) ω ^ p ∂μ) ^ (1 / p)
            ≤ (∏ j : Fin (k + 1), (∫⁻ ω, f (Fin.castSucc j) ω ^ ((k + 1 + 1 : ℕ) : ℝ) ∂μ) ^ (1 / ((k + 1 : ℕ) : ℝ))) ^ (1 / p) :=
              ENNReal.rpow_le_rpow hih (by positivity)
          _ = ∏ j : Fin (k + 1), ((∫⁻ ω, f (Fin.castSucc j) ω ^ ((k + 1 + 1 : ℕ) : ℝ) ∂μ) ^ (1 / ((k + 1 : ℕ) : ℝ))) ^ (1 / p) :=
              ennreal_finset_prod_rpow Finset.univ _ (by positivity)
          _ = ∏ j : Fin (k + 1), (∫⁻ ω, f (Fin.castSucc j) ω ^ ((k + 1 + 1 : ℕ) : ℝ) ∂μ) ^ (1 / ((k + 1 + 1 : ℕ) : ℝ)) := by
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [← ENNReal.rpow_mul]
              congr 1; dsimp only [p]; field_simp
      calc ∫⁻ ω, (∏ i : Fin (k + 1 + 1), f i ω) ∂μ
          = ∫⁻ ω, ((fun ω => ∏ j : Fin (k + 1), f (Fin.castSucc j) ω) * f (Fin.last (k + 1))) ω ∂μ := by rw [hsplit]; rfl
        _ ≤ (∫⁻ ω, (∏ j : Fin (k + 1), f (Fin.castSucc j) ω) ^ p ∂μ) ^ (1 / p) *
              (∫⁻ ω, f (Fin.last (k + 1)) ω ^ q ∂μ) ^ (1 / q) := h1
        _ ≤ (∏ j : Fin (k + 1), (∫⁻ ω, f (Fin.castSucc j) ω ^ ((k + 1 + 1 : ℕ) : ℝ) ∂μ) ^ (1 / ((k + 1 + 1 : ℕ) : ℝ))) *
              (∫⁻ ω, f (Fin.last (k + 1)) ω ^ ((k + 1 + 1 : ℕ) : ℝ) ∂μ) ^ (1 / ((k + 1 + 1 : ℕ) : ℝ)) := by
              gcongr
        _ = ∏ i : Fin (k + 1 + 1), (∫⁻ ω, f i ω ^ ((k + 1 + 1 : ℕ) : ℝ) ∂μ) ^ (1 / ((k + 1 + 1 : ℕ) : ℝ)) :=
              (Fin.prod_univ_castSucc
                (fun i : Fin (k + 1 + 1) => (∫⁻ ω, f i ω ^ ((k + 1 + 1 : ℕ) : ℝ) ∂μ) ^ (1 / ((k + 1 + 1 : ℕ) : ℝ)))).symm

/-- **Real-Valued `K`-Way Hölder Decoupling (`holder_decoupling_real`)**:
For nonnegative measurable functions `f : Fin K → Ω → ℝ` (`1 ≤ K`) with `f i ^ K` integrable:
`∫ ω, (∏ i : Fin K, f i ω) ∂μ ≤ ∏ i : Fin K, (∫ ω, (f i ω) ^ K ∂μ) ^ (1 / (K : ℝ))`. -/
theorem holder_decoupling_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K : ℕ} (hK : 1 ≤ K) (f : Fin K → Ω → ℝ)
    (hmeas : ∀ i, AEStronglyMeasurable (f i) μ)
    (hnn : ∀ i, ∀ ω, 0 ≤ f i ω)
    (hint : ∀ i, Integrable (fun ω => (f i ω) ^ K) μ) :
    ∫ ω, (∏ i : Fin K, f i ω) ∂μ ≤
      ∏ i : Fin K, (∫ ω, (f i ω) ^ K ∂μ) ^ (1 / (K : ℝ)) := by
  have hprod_nn : ∀ ω, 0 ≤ ∏ i : Fin K, f i ω := fun ω => Finset.prod_nonneg fun i _ => hnn i ω
  have hprod_meas : AEStronglyMeasurable (fun ω => ∏ i : Fin K, f i ω) μ :=
    Finset.aestronglyMeasurable_fun_prod _ fun i _ => hmeas i
  have hlen := holder_decoupling_ennreal μ hK (fun i ω => ENNReal.ofReal (f i ω))
    (fun i => (hmeas i).aemeasurable.ennreal_ofReal)
  have hLHS : ∫ ω, (∏ i : Fin K, f i ω) ∂μ =
      (∫⁻ ω, ENNReal.ofReal (∏ i : Fin K, f i ω) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hprod_nn) hprod_meas
  have hofReal_prod : ∀ ω, ENNReal.ofReal (∏ i : Fin K, f i ω) =
      ∏ i : Fin K, ENNReal.ofReal (f i ω) := fun ω =>
    ENNReal.ofReal_prod_of_nonneg fun i _ => hnn i ω
  have hofReal_pow : ∀ i ω, (ENNReal.ofReal (f i ω)) ^ (K : ℝ) =
      ENNReal.ofReal ((f i ω) ^ K) := fun i ω => by
    rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (hnn i ω)]
  have hfin : ∀ i, ∫⁻ ω, ENNReal.ofReal ((f i ω) ^ K) ∂μ ≠ ⊤ := fun i => by
    have hlt := (hint i).hasFiniteIntegral
    have heq : ∀ ω, ENNReal.ofReal ((f i ω) ^ K) = ‖(f i ω) ^ K‖ₑ := fun ω => by
      rw [Real.eNorm_eq_ofReal (pow_nonneg (hnn i ω) K)]
    simp_rw [heq]
    exact hlt.ne
  have hRHS_fin : (∏ i : Fin K, (∫⁻ ω, (ENNReal.ofReal (f i ω)) ^ (K : ℝ) ∂μ) ^ (1 / (K : ℝ))) ≠ ⊤ := by
    refine ENNReal.prod_ne_top fun i _ => ?_
    simp_rw [hofReal_pow]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (hfin i)
  rw [hLHS]
  simp_rw [hofReal_prod]
  calc (∫⁻ ω, ∏ i : Fin K, ENNReal.ofReal (f i ω) ∂μ).toReal
      ≤ (∏ i : Fin K, (∫⁻ ω, ENNReal.ofReal (f i ω) ^ (K : ℝ) ∂μ) ^ (1 / (K : ℝ))).toReal :=
        ENNReal.toReal_mono hRHS_fin hlen
    _ = ∏ i : Fin K, ((∫⁻ ω, ENNReal.ofReal (f i ω) ^ (K : ℝ) ∂μ) ^ (1 / (K : ℝ))).toReal :=
        ENNReal.toReal_prod _ _
    _ = ∏ i : Fin K, (∫ ω, (f i ω) ^ K ∂μ) ^ (1 / (K : ℝ)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp_rw [hofReal_pow]
        rw [← ENNReal.toReal_rpow,
          ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => pow_nonneg (hnn i ω) K)
            ((hmeas i).pow K)]

/-- **`K = 7` Hölder Decoupling Theorem (`holder_decoupling_seven`)**:
Direct specialization of `holder_decoupling_real` to the `K = 7` sub-coloring of Section 1. -/
theorem holder_decoupling_seven {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Fin 7 → Ω → ℝ)
    (hmeas : ∀ i, AEStronglyMeasurable (f i) μ)
    (hnn : ∀ i, ∀ ω, 0 ≤ f i ω)
    (hint : ∀ i, Integrable (fun ω => (f i ω) ^ 7) μ) :
    ∫ ω, (∏ i : Fin 7, f i ω) ∂μ ≤
      ∏ i : Fin 7, (∫ ω, (f i ω) ^ 7 ∂μ) ^ ((1 : ℝ) / 7) := by
  simpa using holder_decoupling_real μ (K := 7) (by omega) f hmeas hnn hint

/-- **5-Moment Dual LP Soundness Theorem (`lp_5mom_dual_sound`)**:
For any probability measure `μ`, any nonnegative dual coefficients `c : Fin 5 → ℝ`, any scalar
`c₀ : ℝ`, `δ ≥ 0`, and random variable `X : Ω → ℝ` supported in `[0, S²]` with moments
`∫ (X ω)^(p+1) ∂μ ≤ M p`, if `g x ≤ c₀ + ∑_{p<5} c_p x^(p+1) + δ` for all `x ∈ [0, S²]`, then
`∫ g(X ω) ∂μ ≤ c₀ + ∑_{p<5} c_p M_p + δ`. -/
theorem lp_5mom_dual_sound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} {X : Ω → ℝ} {S2 c0 δ : ℝ} {c M : Fin 5 → ℝ}
    (hc : ∀ p : Fin 5, 0 ≤ c p)
    (hX_range : ∀ ω, 0 ≤ X ω ∧ X ω ≤ S2)
    (hg_int : Integrable (fun ω => g (X ω)) μ)
    (hX_int : ∀ p : Fin 5, Integrable (fun ω => (X ω) ^ (p.val + 1)) μ)
    (hmom : ∀ p : Fin 5, ∫ ω, (X ω) ^ (p.val + 1) ∂μ ≤ M p)
    (hdom : ∀ x : ℝ, 0 ≤ x → x ≤ S2 → g x ≤ c0 + (∑ p : Fin 5, c p * x ^ (p.val + 1)) + δ) :
    ∫ ω, g (X ω) ∂μ ≤ c0 + (∑ p : Fin 5, c p * M p) + δ := by
  have hsum_int_s : ∀ s : Finset (Fin 5), Integrable (fun ω => ∑ p ∈ s, c p * (X ω) ^ (p.val + 1)) μ := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((hX_int a).const_mul (c a)).add ih
  have hsum_int := hsum_int_s Finset.univ
  have hc0_sum_int : Integrable (fun ω => c0 + ∑ p : Fin 5, c p * (X ω) ^ (p.val + 1)) μ :=
    (integrable_const c0).add hsum_int
  have hrhs_int : Integrable (fun ω => c0 + (∑ p : Fin 5, c p * (X ω) ^ (p.val + 1)) + δ) μ :=
    hc0_sum_int.add (integrable_const δ)
  have hsum_int_eq : ∀ s : Finset (Fin 5),
      ∫ ω, (∑ p ∈ s, c p * (X ω) ^ (p.val + 1)) ∂μ =
        ∑ p ∈ s, c p * ∫ ω, (X ω) ^ (p.val + 1) ∂μ := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add ((hX_int a).const_mul (c a)) (hsum_int_s s), integral_const_mul, ih]
  calc ∫ ω, g (X ω) ∂μ
      ≤ ∫ ω, (c0 + (∑ p : Fin 5, c p * (X ω) ^ (p.val + 1)) + δ) ∂μ :=
        integral_mono hg_int hrhs_int fun ω => hdom (X ω) (hX_range ω).1 (hX_range ω).2
    _ = c0 + (∑ p : Fin 5, c p * ∫ ω, (X ω) ^ (p.val + 1) ∂μ) + δ := by
        rw [integral_add hc0_sum_int (integrable_const δ),
          integral_add (integrable_const c0) hsum_int,
          hsum_int_eq Finset.univ]
        simp
    _ ≤ c0 + (∑ p : Fin 5, c p * M p) + δ := by
        gcongr with p _
        · exact hc p
        · exact hmom p

/-- Monotone subinterval enclosure for Bessel-ratio powers used to certify `lp_5mom` over `[a, b]`:
for `0 < a ≤ x ≤ b` and `β > 0`, `(I_d(β√x) / I_1(β√x))^K ≤ (I_d(β√b) / I_1(β√a))^K`. -/
theorem bessel_ratio_subinterval_le (d K : ℕ) {β a b x : ℝ}
    (hβ : 0 < β) (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    (su2BesselI d (β * Real.sqrt x) / su2BesselI 1 (β * Real.sqrt x)) ^ K ≤
      (su2BesselI d (β * Real.sqrt b) / su2BesselI 1 (β * Real.sqrt a)) ^ K := by
  have h1a : 0 < su2BesselI 1 (β * Real.sqrt a) :=
    su2BesselI_pos 1 (mul_pos hβ (Real.sqrt_pos.mpr ha))
  have h1x : 0 < su2BesselI 1 (β * Real.sqrt x) :=
    su2BesselI_pos 1 (mul_pos hβ (Real.sqrt_pos.mpr (lt_of_lt_of_le ha hax)))
  have hdx_nn : 0 ≤ su2BesselI d (β * Real.sqrt x) :=
    (su2BesselI_pos d (mul_pos hβ (Real.sqrt_pos.mpr (lt_of_lt_of_le ha hax)))).le
  have hnum : su2BesselI d (β * Real.sqrt x) ≤ su2BesselI d (β * Real.sqrt b) :=
    su2BesselI_mono d (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxb) hβ.le)
  have hden : su2BesselI 1 (β * Real.sqrt a) ≤ su2BesselI 1 (β * Real.sqrt x) :=
    su2BesselI_mono 1 (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hax) hβ.le)
  exact pow_le_pow_left₀ (div_nonneg hdx_nn h1x.le)
    (div_le_div₀ (hdx_nn.trans hnum) hnum h1a hden) K

end HolderAndLP

/-! ## 3. Kernel-Verified `4 × 7` Proper Decoupling Coloring of `[0, 3]^4` Boundary Links -/

section Coloring4x7

/-- Encode a link `(x0, x1, x2, x3)` in direction `ax ∈ {0, 1, 2, 3}` as `code ∈ 0..1023`. -/
def encodeLink (x0 x1 x2 x3 ax : ℕ) : ℕ :=
  ((((x0 * 4 + x1) * 4 + x2) * 4 + x3) * 4 + ax)

def linkX0 (c : ℕ) : ℕ := c / 256
def linkX1 (c : ℕ) : ℕ := (c / 64) % 4
def linkX2 (c : ℕ) : ℕ := (c / 16) % 4
def linkX3 (c : ℕ) : ℕ := (c / 4) % 4
def linkAx (c : ℕ) : ℕ := c % 4

def vertCoord (x0 x1 x2 x3 ax : ℕ) : ℕ :=
  match ax with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3

def vertStep (x0 x1 x2 x3 ax d : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match ax with
  | 0 => (d, x1, x2, x3)
  | 1 => (x0, d, x2, x3)
  | 2 => (x0, x1, d, x3)
  | _ => (x0, x1, x2, d)

def stepLinkCode (x0 x1 x2 x3 nu : ℕ) (plus : Bool) : ℕ :=
  if plus then encodeLink x0 x1 x2 x3 nu
  else
    let v := vertStep x0 x1 x2 x3 nu (vertCoord x0 x1 x2 x3 nu - 1)
    encodeLink v.1 v.2.1 v.2.2.1 v.2.2.2 nu

def coordOnBdry (v : ℕ) : Bool := Nat.beq v 0 || Nat.beq v 3

def linkIsValid (code : ℕ) : Bool :=
  Nat.blt code 1024 &&
  Nat.blt (vertCoord (linkX0 code) (linkX1 code) (linkX2 code) (linkX3 code) (linkAx code)) 3

def linkIsBdry (code : ℕ) : Bool :=
  if !linkIsValid code then false
  else
    let x0 := linkX0 code; let x1 := linkX1 code; let x2 := linkX2 code; let x3 := linkX3 code
    let ax := linkAx code
    (!Nat.beq ax 0 && coordOnBdry x0) || (!Nat.beq ax 1 && coordOnBdry x1) ||
    (!Nat.beq ax 2 && coordOnBdry x2) || (!Nat.beq ax 3 && coordOnBdry x3)

def allLinksL4 : List ℕ := (List.range 1024).filter linkIsValid
def allBdryLinksL4 : List ℕ := (List.range 1024).filter linkIsBdry

def allPlaqsL4 : List (List ℕ) :=
  (List.range 4).flatMap fun x0 =>
  (List.range 4).flatMap fun x1 =>
  (List.range 4).flatMap fun x2 =>
  (List.range 4).flatMap fun x3 =>
  ([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (ℕ × ℕ)).filterMap fun (a, b) =>
    let ca := vertCoord x0 x1 x2 x3 a
    let cb := vertCoord x0 x1 x2 x3 b
    if Nat.blt ca 3 && Nat.blt cb 3 then
      let va := vertStep x0 x1 x2 x3 a (ca + 1)
      let vb := vertStep x0 x1 x2 x3 b (cb + 1)
      some [encodeLink x0 x1 x2 x3 a, encodeLink va.1 va.2.1 va.2.2.1 va.2.2.2 b,
            encodeLink vb.1 vb.2.1 vb.2.2.1 vb.2.2.2 a, encodeLink x0 x1 x2 x3 b]
    else none

/-- Sort the 3 transverse axes by descending `(dirCount, axis)` — exact match with `audit_certificate.py`. -/
def sortedTrans3 (x0 x1 x2 x3 ax : ℕ) : ℕ × ℕ × ℕ :=
  let dirCnt (nu : ℕ) : ℕ :=
    let c := vertCoord x0 x1 x2 x3 nu
    (if Nat.blt 0 c then 1 else 0) + (if Nat.blt c 3 then 1 else 0)
  let cmp (a b : ℕ) : Bool :=
    let ca := dirCnt a; let cb := dirCnt b
    if Nat.beq ca cb then Nat.blt b a else Nat.blt cb ca
  let (a, b, c) := match ax with
    | 0 => (1, 2, 3) | 1 => (0, 2, 3) | 2 => (0, 1, 3) | _ => (0, 1, 2)
  let (a, b) := if cmp a b then (a, b) else (b, a)
  let (b, c) := if cmp b c then (b, c) else (c, b)
  let (a, b) := if cmp a b then (a, b) else (b, a)
  (a, b, c)

def addDirBlock (x0 x1 x2 x3 v0 v1 v2 v3 ax idx nu : ℕ) (plus : Bool) (acc : List (List ℕ)) : List (List ℕ) :=
  let c := vertCoord x0 x1 x2 x3 nu
  let u2 := vertStep x0 x1 x2 x3 nu (if plus then c + 1 else c - 1)
  let lo := encodeLink u2.1 u2.2.1 u2.2.2.1 u2.2.2.2 ax
  (match idx with
    | 0 => [stepLinkCode x0 x1 x2 x3 nu plus, lo]
    | 1 => [stepLinkCode v0 v1 v2 v3 nu plus, lo]
    | _ => [lo]) :: acc

def addAxisBlocks (x0 x1 x2 x3 v0 v1 v2 v3 ax idx nu : ℕ) (acc : List (List ℕ)) : List (List ℕ) :=
  let c := vertCoord x0 x1 x2 x3 nu
  let acc1 := if Nat.blt c 3 then addDirBlock x0 x1 x2 x3 v0 v1 v2 v3 ax idx nu true acc else acc
  if Nat.blt 0 c then addDirBlock x0 x1 x2 x3 v0 v1 v2 v3 ax idx nu false acc1 else acc1

/-- The `I*(e)` decoupling blocks of a boundary link `code`. -/
def linkIstarBlocks (code : ℕ) : List (List ℕ) :=
  let x0 := linkX0 code; let x1 := linkX1 code; let x2 := linkX2 code; let x3 := linkX3 code
  let ax := linkAx code
  let v := vertStep x0 x1 x2 x3 ax (vertCoord x0 x1 x2 x3 ax + 1)
  let t := sortedTrans3 x0 x1 x2 x3 ax
  addAxisBlocks x0 x1 x2 x3 v.1 v.2.1 v.2.2.1 v.2.2.2 ax 0 t.1
    (addAxisBlocks x0 x1 x2 x3 v.1 v.2.1 v.2.2.1 v.2.2.2 ax 1 t.2.1
      (addAxisBlocks x0 x1 x2 x3 v.1 v.2.1 v.2.2.1 v.2.2.2 ax 2 t.2.2 []))

def flattenNat : List (List ℕ) → List ℕ
  | [] => []
  | b :: bs => b ++ flattenNat bs

def linkIstar (code : ℕ) : List ℕ := flattenNat (linkIstarBlocks code)

def addDirStaple (x0 x1 x2 x3 v0 v1 v2 v3 ax nu : ℕ) (plus : Bool) (acc : List ℕ) : List ℕ :=
  let c := vertCoord x0 x1 x2 x3 nu
  let u2 := vertStep x0 x1 x2 x3 nu (if plus then c + 1 else c - 1)
  stepLinkCode x0 x1 x2 x3 nu plus ::
  encodeLink u2.1 u2.2.1 u2.2.2.1 u2.2.2.2 ax ::
  stepLinkCode v0 v1 v2 v3 nu plus :: acc

def addAxisStaple (x0 x1 x2 x3 v0 v1 v2 v3 ax nu : ℕ) (acc : List ℕ) : List ℕ :=
  let c := vertCoord x0 x1 x2 x3 nu
  let acc1 := if Nat.blt c 3 then addDirStaple x0 x1 x2 x3 v0 v1 v2 v3 ax nu true acc else acc
  if Nat.blt 0 c then addDirStaple x0 x1 x2 x3 v0 v1 v2 v3 ax nu false acc1 else acc1

/-- The staple link set `st(e)` of a boundary link `code`. -/
def linkStaples (code : ℕ) : List ℕ :=
  let x0 := linkX0 code; let x1 := linkX1 code; let x2 := linkX2 code; let x3 := linkX3 code
  let ax := linkAx code
  let v := vertStep x0 x1 x2 x3 ax (vertCoord x0 x1 x2 x3 ax + 1)
  let t := sortedTrans3 x0 x1 x2 x3 ax
  addAxisStaple x0 x1 x2 x3 v.1 v.2.1 v.2.2.1 v.2.2.2 ax t.1
    (addAxisStaple x0 x1 x2 x3 v.1 v.2.1 v.2.2.1 v.2.2.2 ax t.2.1
      (addAxisStaple x0 x1 x2 x3 v.1 v.2.1 v.2.2.1 v.2.2.2 ax t.2.2 []))

def natAbsDiff (a b : ℕ) : ℕ := if Nat.ble b a then a - b else b - a

def vertEq (a b : ℕ × ℕ × ℕ × ℕ) : Bool :=
  Nat.beq a.1 b.1 && Nat.beq a.2.1 b.2.1 && Nat.beq a.2.2.1 b.2.2.1 && Nat.beq a.2.2.2 b.2.2.2

/-- Exact plaquette-adjacency predicate for two valid links of `[0, 3]^4`:
parallel edges at transverse L1 distance 1, or perpendicular edges sharing an endpoint. -/
def linksSharePlaq (e1 e2 : ℕ) : Bool :=
  let a1 := linkAx e1; let a2 := linkAx e2
  let x0 := linkX0 e1; let x1 := linkX1 e1; let x2 := linkX2 e1; let x3 := linkX3 e1
  let y0 := linkX0 e2; let y1 := linkX1 e2; let y2 := linkX2 e2; let y3 := linkX3 e2
  if Nat.beq a1 a2 then
    Nat.beq (natAbsDiff x0 y0 + natAbsDiff x1 y1 + natAbsDiff x2 y2 + natAbsDiff x3 y3) 1 &&
    Nat.beq (vertCoord x0 x1 x2 x3 a1) (vertCoord y0 y1 y2 y3 a1)
  else
    let p1 := (x0, x1, x2, x3)
    let q1 := vertStep x0 x1 x2 x3 a1 (vertCoord x0 x1 x2 x3 a1 + 1)
    let p2 := (y0, y1, y2, y3)
    let q2 := vertStep y0 y1 y2 y3 a2 (vertCoord y0 y1 y2 y3 a2 + 1)
    vertEq p1 p2 || vertEq p1 q2 || vertEq q1 p2 || vertEq q1 q2

def memNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | h :: t => Nat.beq x h || memNat x t

def blockPairOk : List ℕ → List ℕ → Bool
  | [], _ => true
  | l1 :: r1, b2 =>
    let rec go : List ℕ → Bool
      | [] => true
      | l2 :: r2 => !Nat.beq l1 l2 && !linksSharePlaq l1 l2 && go r2
    go b2 && blockPairOk r1 b2

def allBlocksDisj : List (List ℕ) → Bool
  | [] => true
  | b :: rest =>
    let rec go : List (List ℕ) → Bool
      | [] => true
      | b2 :: r2 => blockPairOk b b2 && go r2
    go rest && allBlocksDisj rest

def checkOneBdryBlocks (e : ℕ) : Bool :=
  let blks := linkIstarBlocks e
  !memNat e (flattenNat blks) && allBlocksDisj blks

def checkBdryBlocksRange : ℕ → Bool
  | 0 => true
  | n + 1 => (!linkIsBdry n || checkOneBdryBlocks n) && checkBdryBlocksRange n

inductive ColorQTree : Type
  | leaf (c0 c1 c2 c3 : ℕ)
  | node (t0 t1 t2 t3 : ColorQTree)

def ColorQTree.get4 : ColorQTree → ℕ → ℕ
  | .leaf c0 c1 c2 c3, a => match a with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3
  | _, _ => 28

def ColorQTree.child : ColorQTree → ℕ → ColorQTree
  | .node t0 t1 t2 t3, i => match i with | 0 => t0 | 1 => t1 | 2 => t2 | _ => t3
  | t, _ => t

def color28Tree : ColorQTree :=
  .node
    (.node
      (.node
        (.node (.leaf 17 24 0 9) (.leaf 22 3 20 10) (.leaf 16 21 5 7) (.leaf 23 4 19 28))
        (.node (.leaf 13 14 1 26) (.leaf 6 12 16 27) (.leaf 9 17 2 24) (.leaf 1 13 15 28))
        (.node (.leaf 15 27 3 7) (.leaf 23 5 20 8) (.leaf 18 25 1 10) (.leaf 27 6 17 28))
        (.node (.leaf 8 17 28 25) (.leaf 4 13 28 26) (.leaf 11 16 28 23) (.leaf 3 12 28 28))
      )
      (.node
        (.node (.leaf 1 23 11 15) (.leaf 13 6 25 18) (.leaf 0 24 8 14) (.leaf 9 5 27 28))
        (.node (.leaf 21 17 8 2) (.leaf 28 9 24 4) (.leaf 28 15 7 3) (.leaf 16 12 22 28))
        (.node (.leaf 4 25 12 19) (.leaf 28 1 22 14) (.leaf 28 27 9 19) (.leaf 11 2 26 28))
        (.node (.leaf 23 15 28 0) (.leaf 18 8 28 6) (.leaf 24 17 28 4) (.leaf 15 7 28 28))
      )
      (.node
        (.node (.leaf 18 27 5 12) (.leaf 21 4 16 11) (.leaf 19 25 1 10) (.leaf 26 6 18 28))
        (.node (.leaf 10 19 3 22) (.leaf 28 8 18 26) (.leaf 28 14 6 23) (.leaf 0 7 17 28))
        (.node (.leaf 20 21 6 11) (.leaf 28 2 16 13) (.leaf 28 22 3 8) (.leaf 25 4 18 28))
        (.node (.leaf 7 18 28 26) (.leaf 5 12 28 25) (.leaf 10 15 28 21) (.leaf 1 9 28 28))
      )
      (.node
        (.node (.leaf 0 28 9 14) (.leaf 10 28 23 15) (.leaf 2 28 12 17) (.leaf 13 28 24 28))
        (.node (.leaf 24 28 13 1) (.leaf 20 28 27 3) (.leaf 21 28 10 5) (.leaf 19 28 26 28))
        (.node (.leaf 5 28 10 15) (.leaf 9 28 24 19) (.leaf 1 28 11 16) (.leaf 12 28 23 28))
        (.node (.leaf 25 28 28 4) (.leaf 14 28 28 0) (.leaf 26 28 28 6) (.leaf 17 28 28 28))
      )
    )
    (.node
      (.node
        (.node (.leaf 14 7 23 4) (.leaf 21 19 8 2) (.leaf 17 12 25 6) (.leaf 24 18 10 28))
        (.node (.leaf 9 5 24 18) (.leaf 1 28 10 15) (.leaf 7 28 22 14) (.leaf 3 21 8 28))
        (.node (.leaf 17 11 26 2) (.leaf 25 28 9 3) (.leaf 16 28 21 0) (.leaf 26 20 7 28))
        (.node (.leaf 12 6 28 16) (.leaf 0 27 28 17) (.leaf 10 2 28 19) (.leaf 4 25 28 28))
      )
      (.node
        (.node (.leaf 0 9 20 27) (.leaf 10 14 28 26) (.leaf 3 7 28 22) (.leaf 8 20 2 28))
        (.node (.leaf 25 6 16 28) (.leaf 28 28 28 28) (.leaf 28 28 28 28) (.leaf 15 24 4 28))
        (.node (.leaf 3 13 14 28) (.leaf 28 28 28 28) (.leaf 28 28 28 28) (.leaf 12 14 5 28))
        (.node (.leaf 24 2 28 10) (.leaf 20 21 28 12) (.leaf 26 0 28 8) (.leaf 16 22 28 28))
      )
      (.node
        (.node (.leaf 16 13 26 3) (.leaf 23 17 28 5) (.leaf 15 8 28 4) (.leaf 25 14 11 28))
        (.node (.leaf 11 4 23 28) (.leaf 28 28 28 28) (.leaf 28 28 28 28) (.leaf 1 22 10 28))
        (.node (.leaf 15 12 27 28) (.leaf 28 28 28 28) (.leaf 28 28 28 28) (.leaf 21 15 13 28))
        (.node (.leaf 9 1 28 17) (.leaf 3 23 28 19) (.leaf 11 4 28 20) (.leaf 6 27 28 28))
      )
      (.node
        (.node (.leaf 5 28 15 22) (.leaf 9 28 6 27) (.leaf 0 28 18 23) (.leaf 7 28 3 28))
        (.node (.leaf 27 28 18 7) (.leaf 19 28 0 11) (.leaf 26 28 17 9) (.leaf 16 28 6 28))
        (.node (.leaf 2 28 19 26) (.leaf 13 28 6 25) (.leaf 3 28 18 24) (.leaf 11 28 2 28))
        (.node (.leaf 22 28 28 11) (.leaf 15 28 28 8) (.leaf 21 28 28 7) (.leaf 14 28 28 28))
      )
    )
    (.node
      (.node
        (.node (.leaf 20 26 3 11) (.leaf 27 6 16 9) (.leaf 14 23 0 13) (.leaf 25 1 20 28))
        (.node (.leaf 8 15 0 22) (.leaf 4 28 14 24) (.leaf 10 28 5 27) (.leaf 6 11 19 28))
        (.node (.leaf 16 23 5 13) (.leaf 26 28 19 12) (.leaf 20 28 6 9) (.leaf 21 2 15 28))
        (.node (.leaf 7 18 28 21) (.leaf 3 11 28 23) (.leaf 8 14 28 22) (.leaf 0 13 28 28))
      )
      (.node
        (.node (.leaf 1 24 12 17) (.leaf 13 4 28 20) (.leaf 2 27 28 19) (.leaf 10 6 26 28))
        (.node (.leaf 27 19 10 28) (.leaf 28 28 28 28) (.leaf 28 28 28 28) (.leaf 16 7 25 28))
        (.node (.leaf 6 21 8 28) (.leaf 28 28 28 28) (.leaf 28 28 28 28) (.leaf 8 3 24 28))
        (.node (.leaf 22 16 28 1) (.leaf 17 7 28 4) (.leaf 21 18 28 1) (.leaf 20 10 28 28))
      )
      (.node
        (.node (.leaf 15 25 2 7) (.leaf 26 1 28 12) (.leaf 18 22 28 9) (.leaf 23 5 17 28))
        (.node (.leaf 13 17 5 28) (.leaf 28 28 28 28) (.leaf 28 28 28 28) (.leaf 4 12 18 28))
        (.node (.leaf 18 24 4 28) (.leaf 28 28 28 28) (.leaf 28 28 28 28) (.leaf 22 0 17 28))
        (.node (.leaf 12 14 28 25) (.leaf 6 10 28 24) (.leaf 13 16 28 23) (.leaf 2 8 28 28))
      )
      (.node
        (.node (.leaf 6 28 8 18) (.leaf 11 28 24 16) (.leaf 4 28 13 20) (.leaf 8 28 21 28))
        (.node (.leaf 21 28 9 3) (.leaf 15 28 22 5) (.leaf 23 28 7 2) (.leaf 14 28 27 28))
        (.node (.leaf 1 28 7 16) (.leaf 8 28 27 20) (.leaf 6 28 9 19) (.leaf 13 28 26 28))
        (.node (.leaf 26 28 28 0) (.leaf 19 28 28 1) (.leaf 22 28 28 5) (.leaf 18 28 28 28))
      )
    )
    (.node
      (.node
        (.node (.leaf 28 9 24 0) (.leaf 28 18 7 5) (.leaf 28 8 22 3) (.leaf 28 17 12 28))
        (.node (.leaf 28 2 25 19) (.leaf 28 21 9 17) (.leaf 28 1 23 18) (.leaf 28 24 7 28))
        (.node (.leaf 28 12 27 1) (.leaf 28 15 10 2) (.leaf 28 11 24 4) (.leaf 28 14 12 28))
        (.node (.leaf 28 4 28 20) (.leaf 28 25 28 18) (.leaf 28 5 28 17) (.leaf 28 23 28 28))
      )
      (.node
        (.node (.leaf 28 8 14 25) (.leaf 28 19 3 24) (.leaf 28 11 15 21) (.leaf 28 14 5 28))
        (.node (.leaf 28 4 17 11) (.leaf 28 23 5 12) (.leaf 28 6 19 9) (.leaf 28 27 0 28))
        (.node (.leaf 28 9 19 24) (.leaf 28 14 0 22) (.leaf 28 10 16 26) (.leaf 28 15 6 28))
        (.node (.leaf 28 5 28 13) (.leaf 28 26 28 9) (.leaf 28 3 28 7) (.leaf 28 25 28 28))
      )
      (.node
        (.node (.leaf 28 9 22 5) (.leaf 28 14 10 0) (.leaf 28 7 25 1) (.leaf 28 15 13 28))
        (.node (.leaf 28 0 26 20) (.leaf 28 27 7 16) (.leaf 28 3 21 20) (.leaf 28 26 11 28))
        (.node (.leaf 28 10 23 2) (.leaf 28 17 11 1) (.leaf 28 12 27 5) (.leaf 28 16 9 28))
        (.node (.leaf 28 3 28 15) (.leaf 28 21 28 20) (.leaf 28 0 28 19) (.leaf 28 24 28 28))
      )
      (.node
        (.node (.leaf 28 28 16 23) (.leaf 28 28 2 21) (.leaf 28 28 17 27) (.leaf 28 28 0 28))
        (.node (.leaf 28 28 14 12) (.leaf 28 28 4 9) (.leaf 28 28 18 10) (.leaf 28 28 1 28))
        (.node (.leaf 28 28 20 25) (.leaf 28 28 5 26) (.leaf 28 28 14 25) (.leaf 28 28 3 28))
        (.node (.leaf 28 28 28 9) (.leaf 28 28 28 7) (.leaf 28 28 28 11) (.leaf 28 28 28 28))
      )
    )

def color28Of (code : ℕ) : ℕ :=
  let ax := code % 4
  let r0 := code / 4
  let x3 := r0 % 4
  let r1 := r0 / 4
  let x2 := r1 % 4
  let r2 := r1 / 4
  let x1 := r2 % 4
  let x0 := r2 / 4
  ((((color28Tree.child x0).child x1).child x2).child x3).get4 ax

def cls28List (k : Fin 28) : List ℕ :=
  match k.val with
  | 0 => [2, 72, 115, 156, 192, 247, 299, 308, 320, 377, 456, 470, 522, 530, 572, 685, 755, 771, 862, 870, 903, 913, 953, 974]
  | 1 => [18, 28, 42, 64, 101, 138, 188, 211, 232, 276, 412, 433, 525, 576, 627, 635, 645, 736, 759, 793, 803, 907, 935, 990]
  | 2 => [26, 83, 109, 165, 200, 263, 291, 313, 334, 369, 480, 494, 557, 584, 642, 700, 731, 785, 807, 931, 966]
  | 3 => [5, 34, 60, 91, 146, 170, 215, 284, 295, 328, 352, 387, 436, 462, 488, 514, 564, 621, 723, 779, 838, 889, 921, 945, 1006]
  | 4 => [13, 52, 87, 96, 123, 133, 173, 243, 259, 316, 350, 395, 401, 441, 532, 581, 631, 668, 674, 712, 811, 817, 849, 982]
  | 5 => [10, 37, 77, 130, 180, 219, 224, 273, 366, 391, 448, 538, 546, 653, 658, 727, 763, 775, 825, 846, 854, 881, 899, 939, 998]
  | 6 => [20, 45, 69, 119, 141, 154, 162, 251, 267, 305, 337, 444, 454, 478, 486, 517, 540, 554, 589, 608, 692, 704, 744, 857, 878]
  | 7 => [11, 35, 90, 125, 157, 176, 257, 280, 302, 329, 460, 467, 507, 560, 605, 629, 643, 730, 738, 774, 798, 891, 905, 918, 1015]
  | 8 => [39, 48, 74, 82, 117, 149, 171, 262, 286, 332, 379, 393, 503, 528, 568, 610, 620, 701, 706, 716, 740, 777, 833]
  | 9 => [3, 24, 76, 85, 106, 189, 194, 228, 272, 294, 321, 432, 452, 475, 519, 555, 651, 722, 746, 769, 790, 859, 865, 887, 897, 942, 983, 1011]
  | 10 => [7, 43, 139, 144, 184, 196, 218, 226, 270, 278, 312, 324, 371, 414, 536, 588, 594, 637, 693, 806, 873, 902, 929, 987]
  | 11 => [56, 66, 108, 135, 163, 234, 289, 398, 400, 440, 471, 492, 499, 515, 541, 565, 708, 809, 841, 851, 926, 934, 1019]
  | 12 => [21, 61, 93, 98, 131, 181, 202, 236, 265, 304, 364, 375, 417, 551, 578, 647, 669, 688, 782, 801, 814, 855, 937, 979]
  | 13 => [16, 29, 53, 68, 167, 204, 210, 353, 385, 430, 484, 523, 547, 573, 580, 656, 696, 714, 748, 883, 910]
  | 14 => [17, 75, 103, 153, 195, 244, 256, 283, 325, 354, 365, 397, 508, 520, 534, 569, 689, 732, 813, 834, 845, 869, 901, 978, 1002]
  | 15 => [30, 32, 67, 89, 113, 124, 185, 199, 227, 279, 348, 392, 416, 429, 450, 500, 529, 558, 640, 724, 805, 842, 877, 909, 947]
  | 16 => [8, 22, 57, 92, 134, 166, 235, 296, 307, 338, 380, 384, 476, 518, 544, 604, 625, 697, 711, 739, 874, 919, 941, 962]
  | 17 => [0, 25, 46, 49, 81, 121, 158, 203, 252, 264, 288, 311, 389, 435, 474, 579, 628, 654, 657, 686, 781, 791, 827, 850, 933, 970]
  | 18 => [40, 71, 116, 128, 142, 150, 174, 177, 269, 275, 458, 466, 490, 561, 633, 648, 670, 672, 707, 764, 773, 795, 823, 986]
  | 19 => [14, 99, 107, 136, 145, 220, 231, 261, 315, 439, 468, 482, 542, 550, 587, 593, 747, 756, 787, 837, 858, 866, 955]
  | 20 => [6, 38, 160, 212, 301, 322, 333, 372, 443, 512, 526, 552, 583, 636, 715, 743, 819, 915, 923, 951, 994]
  | 21 => [9, 80, 132, 161, 187, 216, 260, 285, 298, 373, 428, 504, 556, 563, 609, 632, 718, 720, 789, 843, 922, 949, 967]
  | 22 => [4, 94, 102, 147, 169, 282, 331, 381, 413, 451, 496, 531, 571, 624, 649, 684, 726, 760, 778, 871, 898]
  | 23 => [12, 36, 59, 65, 112, 155, 198, 238, 258, 388, 402, 437, 459, 521, 545, 567, 652, 699, 728, 794, 829, 853, 930, 963]
  | 24 => [1, 27, 73, 86, 120, 206, 208, 230, 268, 274, 349, 368, 491, 535, 577, 622, 673, 695, 710, 770, 797, 810, 839, 867, 957]
  | 25 => [41, 51, 70, 97, 137, 172, 183, 240, 266, 292, 317, 336, 396, 487, 524, 606, 641, 691, 786, 821, 835, 893, 906, 995, 1003]
  | 26 => [19, 55, 110, 140, 151, 179, 222, 248, 290, 300, 327, 376, 386, 472, 483, 513, 548, 590, 644, 750, 752, 875, 885, 914, 925, 999]
  | 27 => [23, 33, 44, 78, 105, 129, 214, 309, 323, 418, 445, 455, 464, 516, 539, 585, 592, 734, 742, 802, 861, 917, 938, 971]
  | _ => []

/-- 4-way quadtree of depth 5 serving as an O(N) dual owner certificate for `I*(u) ∩ st(w) = ∅`. -/
inductive OwnerQTree : Type
  | empty
  | leaf (v : ℕ)
  | node (t0 t1 t2 t3 : OwnerQTree)

def OwnerQTree.get : ℕ → OwnerQTree → ℕ → Option ℕ
  | _, .empty, _ => none
  | _, .leaf v, _ => some v
  | 0, _, _ => none
  | d + 1, .node t0 t1 t2 t3, k =>
    let q := k / 4; let r := k % 4
    match r with | 0 => t0.get d q | 1 => t1.get d q | 2 => t2.get d q | _ => t3.get d q

def OwnerQTree.put : ℕ → OwnerQTree → ℕ → ℕ → OwnerQTree
  | 0, _, _, v => .leaf v
  | d + 1, .empty, k, v =>
    let q := k / 4; let r := k % 4
    let sub := OwnerQTree.empty.put d q v
    match r with
    | 0 => .node sub .empty .empty .empty
    | 1 => .node .empty sub .empty .empty
    | 2 => .node .empty .empty sub .empty
    | _ => .node .empty .empty .empty sub
  | d + 1, .node t0 t1 t2 t3, k, v =>
    let q := k / 4; let r := k % 4
    match r with
    | 0 => .node (t0.put d q v) t1 t2 t3
    | 1 => .node t0 (t1.put d q v) t2 t3
    | 2 => .node t0 t1 (t2.put d q v) t3
    | _ => .node t0 t1 t2 (t3.put d q v)
  | _, .leaf _, _, v => .leaf v

def putList (owner : ℕ) : List ℕ → OwnerQTree → OwnerQTree
  | [], t => t
  | x :: xs, t => putList owner xs (t.put 5 x owner)

def buildClassTree : List ℕ → OwnerQTree → OwnerQTree
  | [], t => t
  | e :: es, t => buildClassTree es (putList e (linkIstar e) t)

def checkListExact (t : OwnerQTree) (owner : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs =>
    (match t.get 5 x with | some v => Nat.beq v owner | none => false) &&
    checkListExact t owner xs

def checkListOpt (t : OwnerQTree) (owner : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs =>
    (match t.get 5 x with | some v => Nat.beq v owner | none => true) &&
    checkListOpt t owner xs

def checkClassTree (t : OwnerQTree) : List ℕ → Bool
  | [] => true
  | e :: es =>
    checkListExact t e (linkIstar e) &&
    checkListOpt t e (linkStaples e) &&
    checkClassTree t es

def checkOneClass (es : List ℕ) : Bool :=
  checkClassTree (buildClassTree es .empty) es

def checkAll28Tree : ℕ → Bool
  | 0 => true
  | k + 1 => (if h : k < 28 then checkOneClass (cls28List ⟨k, h⟩) else true) && checkAll28Tree k

private lemma checkListExact_sound {t : OwnerQTree} {owner : ℕ} {xs : List ℕ}
    (h : checkListExact t owner xs = true) : ∀ x ∈ xs, t.get 5 x = some owner := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [checkListExact, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · cases hg : t.get 5 x with
      | none => simp [hg] at h
      | some v =>
        simp only [hg, Nat.beq_eq] at h
        rw [h.1]
    · exact ih h.2 x hmem

private lemma checkListOpt_sound {t : OwnerQTree} {owner : ℕ} {xs : List ℕ}
    (h : checkListOpt t owner xs = true) :
    ∀ x ∈ xs, t.get 5 x = none ∨ t.get 5 x = some owner := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [checkListOpt, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · cases hg : t.get 5 x with
      | none => left; rfl
      | some v =>
        right
        simp only [hg, Nat.beq_eq] at h
        rw [h.1]
    · exact ih h.2 x hmem

private lemma checkClassTree_sound {t : OwnerQTree} {es : List ℕ}
    (h : checkClassTree t es = true) :
    ∀ e ∈ es, checkListExact t e (linkIstar e) = true ∧ checkListOpt t e (linkStaples e) = true := by
  induction es with
  | nil => intro e he; cases he
  | cons y ys ih =>
    simp only [checkClassTree, Bool.and_eq_true] at h
    intro e he
    rcases List.mem_cons.mp he with rfl | hmem
    · exact h.1
    · exact ih h.2 e hmem

private lemma checkOneClass_sound {es : List ℕ} (h : checkOneClass es = true) :
    ∀ e1 ∈ es, ∀ e2 ∈ es, e1 ≠ e2 → ∀ x ∈ linkIstar e1, x ∉ linkStaples e2 := by
  intro e1 he1 e2 he2 hne x hx1 hx2
  have h1 := checkListExact_sound (checkClassTree_sound h e1 he1).1 x hx1
  have h2 := checkListOpt_sound (checkClassTree_sound h e2 he2).2 x hx2
  rcases h2 with hnone | hsome
  · rw [h1] at hnone; cases hnone
  · rw [h1] at hsome; exact hne (Option.some.inj hsome)

private lemma checkAll28Tree_sound :
    ∀ n : ℕ, checkAll28Tree n = true → ∀ k : Fin 28, k.val < n → checkOneClass (cls28List k) = true := by
  intro n
  induction n with
  | zero => intro _ k hk; omega
  | succ m ih =>
    intro h k hk
    simp only [checkAll28Tree, Bool.and_eq_true] at h
    by_cases hkm : k.val = m
    · have hm : m < 28 := by omega
      have h1 := h.1
      simp only [hm, ↓reduceDIte] at h1
      have hfeq : (⟨m, hm⟩ : Fin 28) = k := Fin.ext hkm.symm
      rwa [← hfeq]
    · exact ih h.2 k (by omega)

/-- Exact counts of links (`768`), boundary links (`672`), and plaquettes (`864`) in `[0, 3]^4`. -/
theorem boxL4_link_plaq_counts :
    allLinksL4.length = 768 ∧
    allBdryLinksL4.length = 672 ∧
    allPlaqsL4.length = 864 := by
  decide

/-- Every boundary link `e` of `[0, 3]^4` satisfies `e ∉ I*(e)` and its `I*(e)` blocks are
pairwise plaquette-disjoint (pure kernel `decide`, zero `native_decide`). -/
theorem bdry_link_istar_blocks_disjoint : checkBdryBlocksRange 1024 = true := by
  decide

/-- Every boundary link `e` gets a valid color `< 28` and belongs to `cls28List (color28Of e)`. -/
private lemma bdry_mem_cls28 :
    allBdryLinksL4.all (fun e =>
      if h : color28Of e < 28 then (cls28List ⟨color28Of e, h⟩).elem e else false) = true := by
  decide

/-- Every plaquette `p` of `[0, 3]^4` has pairwise distinct outer `col4 = color28Of / 7` colors
on its boundary links (proper 4-coloring of plaquette adjacency). -/
theorem col4_plaquette_proper :
    allPlaqsL4.all (fun p =>
      p.all fun e1 => p.all fun e2 =>
        e1 == e2 || !linkIsBdry e1 || !linkIsBdry e2 ||
          (color28Of e1 < 28 && color28Of e2 < 28 && color28Of e1 / 7 != color28Of e2 / 7)) = true := by
  decide

/-- Every one of the 28 `(col4, sub7)` color classes passes the O(N) `OwnerQTree` certificate
(pure kernel `decide`, zero `native_decide`). -/
private lemma cls28_istar_staple_disjoint_tree : checkAll28Tree 28 = true := by
  decide

/-- **Master `4 × 7` Proper Decoupling Coloring Theorem (`bdry_link_4x7_coloring_valid`)**:
For every two distinct boundary links `e₁, e₂` of `[0, 3]^4`:
1. `color28Of e₁ < 28` (encoding `(c, sc) ∈ Fin 4 × Fin 7` via `c = color28Of / 7`, `sc = color28Of % 7`);
2. If `color28Of e₁ = color28Of e₂`, then `∀ x ∈ linkIstar e₁, x ∉ linkStaples e₂`. -/
theorem bdry_link_4x7_coloring_valid :
    (∀ e, linkIsBdry e = true → color28Of e < 28) ∧
    (∀ e1 e2, linkIsBdry e1 = true → linkIsBdry e2 = true →
      e1 ≠ e2 → color28Of e1 = color28Of e2 →
      ∀ x, x ∈ linkIstar e1 → x ∉ linkStaples e2) := by
  have hmem := List.all_eq_true.mp bdry_mem_cls28
  have h_in_all : ∀ e, linkIsBdry e = true → e ∈ allBdryLinksL4 := fun e he => by
    have hlt : e < 1024 := by
      unfold linkIsBdry linkIsValid at he
      cases h1 : Nat.blt e 1024
      · simp [h1] at he
      · simp only [Nat.blt_eq] at h1; exact h1
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hlt, he⟩
  have hlt28 : ∀ e, linkIsBdry e = true → color28Of e < 28 := fun e he => by
    have h := hmem e (h_in_all e he)
    by_contra hge
    rw [dite_eq_right hge] at h
    exact Bool.false_ne_true h
  refine ⟨hlt28, fun e1 e2 he1 he2 hne hceq x hx1 hx2 => ?_⟩
  have h1lt := hlt28 e1 he1
  have h2lt := hlt28 e2 he2
  let k : Fin 28 := ⟨color28Of e1, h1lt⟩
  have hm1 : e1 ∈ cls28List k := by
    have h := hmem e1 (h_in_all e1 he1)
    simp only [h1lt, ↓reduceDIte, List.elem_eq_mem, decide_eq_true_eq] at h
    exact h
  have hm2 : e2 ∈ cls28List k := by
    have h := hmem e2 (h_in_all e2 he2)
    simp only [h2lt, ↓reduceDIte, List.elem_eq_mem, decide_eq_true_eq] at h
    have hk : (⟨color28Of e2, h2lt⟩ : Fin 28) = k := Fin.ext hceq.symm
    rwa [← hk]
  have hcls : checkOneClass (cls28List k) = true :=
    checkAll28Tree_sound 28 cls28_istar_staple_disjoint_tree k k.isLt
  exact checkOneClass_sound hcls e1 hm1 e2 hm2 hne x hx1 hx2

end Coloring4x7

/-! ## 4. Kernel-Verified Bollobás–Leader 3D Edge-Isoperimetric DP & `BoxVert` Graph Lemmas -/

section BollobasLeaderAndBox

def natMax (a b : ℕ) : ℕ := if Nat.ble b a then a else b

def zipMaxNat : List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs => natMax a b :: zipMaxNat as bs
  | _, _ => []

def mapAddPos (addE : ℕ) : List ℕ → List ℕ
  | [] => []
  | v :: vs => (if Nat.beq v 0 then 0 else v + addE) :: mapAddPos addE vs

def prepZeros : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | n + 1, xs => 0 :: prepZeros n xs

/-- The 70 compressed 2D shapes `(r0, r1, r2, r3, sz, ed)` in `[0, 3]^2`. -/
def blShapes6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  let rec go0 (r0 : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
    let rec go1 (r1 : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
      let rec go2 (r2 : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
        let rec go3 (r3 : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
          let sz := r0 + r1 + r2 + r3
          let ed := (r0 - 1) + (r1 - 1) + (r2 - 1) + (r3 - 1) + r1 + r2 + r3
          (r0, r1, r2, r3, sz, ed) :: (match r3 with | 0 => [] | k + 1 => go3 k)
        go3 r2 ++ (match r2 with | 0 => [] | k + 1 => go2 k)
      go2 r1 ++ (match r1 with | 0 => [] | k + 1 => go1 k)
    go1 r0 ++ (match r0 with | 0 => [] | k + 1 => go0 k)
  go0 4

def blCompat6 (sa sb : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  Nat.ble sa.1 sb.1 && Nat.ble sa.2.1 sb.2.1 &&
  Nat.ble sa.2.2.1 sb.2.2.1 && Nat.ble sa.2.2.2.1 sb.2.2.2.1

def initRowBL (sz ed : ℕ) : List ℕ := prepZeros sz ((ed + 1) :: prepZeros (16 - sz) [])

def mergeCompatBL (sa : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    List ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ) → List ℕ → List ℕ
  | [], acc => acc
  | (sb, row) :: rest, acc =>
    mergeCompatBL sa rest (if blCompat6 sa sb then zipMaxNat acc row else acc)

def blStep (inLen outLen : ℕ) (dp : List ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ)) :
    List ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  let zIn := prepZeros inLen []
  let rec go : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → List ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ)
    | [] => []
    | sa :: rest =>
      let sza := sa.2.2.2.2.1
      let addE := sa.2.2.2.2.2 + sza
      let merged := mergeCompatBL sa dp zIn
      let shifted := prepZeros sza (mapAddPos addE merged)
      let row := shifted ++ prepZeros (outLen - sza - inLen) []
      (sa, row) :: go rest
  go blShapes6

def mergeAllBL : List ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ) → List ℕ → List ℕ
  | [], acc => acc
  | (_, row) :: rest, acc => mergeAllBL rest (zipMaxNat acc row)

def toCmBL (n : ℕ) : List ℕ → List ℕ
  | [] => []
  | v :: vs => (if Nat.ble (n + 2) v then v - 1 - n else 0) :: toCmBL (n + 1) vs

/-- Exact 4-layer Bollobás–Leader edge-isoperimetric DP on `[0, 3]^3`, returning the 65-entry
list `[cm_BL(0), ..., cm_BL(64)]` where `cm_BL(N) = max(0, E_max^{[0,3]^3}(N) - N)`. -/
def computeCmBL : List ℕ :=
  let dp0 := blShapes6.map fun s => (s, initRowBL s.2.2.2.2.1 s.2.2.2.2.2)
  let dp1 := blStep 17 33 dp0
  let dp2 := blStep 33 49 dp1
  let dp3 := blStep 49 65 dp2
  toCmBL 0 (mergeAllBL dp3 (prepZeros 65 []))

/-- Exact 65-entry Bollobás–Leader `cm_BL[0..64]` table used in Section 2C (`make_ch`). -/
def expectedCmBL : List ℕ :=
  [0, 0, 0, 0, 0, 0, 1, 2, 4, 4, 5, 6, 8, 8, 9, 10, 12, 13, 15, 15, 16, 17, 19, 20, 22,
   23, 25, 27, 27, 28, 29, 31, 32, 34, 35, 37, 39, 39, 40, 41, 43, 44, 46, 47, 49, 51,
   52, 54, 56, 56, 57, 58, 60, 61, 63, 64, 66, 68, 69, 71, 73, 74, 76, 78, 80]

/-- **Kernel-Verified Bollobás–Leader 3D Edge-Isoperimetric DP Certificate
(`bollobas_leader_cmBL_cert`)**:
Certifies `|blShapes6| = 70` and the exact 4-layer DP output `computeCmBL = expectedCmBL`
(including `cmBL[4] = 0`, `cmBL[6] = 1`, `cmBL[8] = 4`, `cmBL[27] = 27`, `cmBL[64] = 80`). -/
theorem bollobas_leader_cmBL_cert :
    blShapes6.length = 70 ∧
    computeCmBL = expectedCmBL ∧
    expectedCmBL.getD 4 99 = 0 ∧
    expectedCmBL.getD 6 99 = 1 ∧
    expectedCmBL.getD 8 99 = 4 ∧
    expectedCmBL.getD 27 99 = 27 ∧
    expectedCmBL.getD 64 99 = 80 := by
  decide

/-- Coordinate-sum parity of a vertex in `[0, 3]^4`. -/
def boxParity (v : BoxVert) : ℕ := (v.1.val + v.2.1.val + v.2.2.1.val + v.2.2.2.val) % 2

/-- **`[0, 3]^4` Bipartiteness (`box_bipartite`)**: every edge flips coordinate-sum parity
(hence `[0, 3]^4` and `G_jump([0, 3]^4)` contain zero odd cycles). -/
theorem box_bipartite (u v : BoxVert) (h : boxAdj u v = true) :
    boxParity u ≠ boxParity v := by
  unfold boxAdj at h
  unfold boxParity
  simp only [beq_iff_eq] at h
  omega

private lemma boxAdj_ne_coord {u v : BoxVert} (h : boxAdj u v = true) :
    (u.1 ≠ v.1 → u.2.1 = v.2.1 ∧ u.2.2.1 = v.2.2.1 ∧ u.2.2.2 = v.2.2.2 ∧
      Int.natAbs ((u.1 : ℤ) - (v.1 : ℤ)) = 1) ∧
    (u.2.1 ≠ v.2.1 → u.1 = v.1 ∧ u.2.2.1 = v.2.2.1 ∧ u.2.2.2 = v.2.2.2 ∧
      Int.natAbs ((u.2.1 : ℤ) - (v.2.1 : ℤ)) = 1) ∧
    (u.2.2.1 ≠ v.2.2.1 → u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2.2 = v.2.2.2 ∧
      Int.natAbs ((u.2.2.1 : ℤ) - (v.2.2.1 : ℤ)) = 1) ∧
    (u.2.2.2 ≠ v.2.2.2 → u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2.1 = v.2.2.1 ∧
      Int.natAbs ((u.2.2.2 : ℤ) - (v.2.2.2 : ℤ)) = 1) := by
  unfold boxAdj at h; simp only [beq_iff_eq] at h
  refine ⟨fun hne => ?_, fun hne => ?_, fun hne => ?_, fun hne => ?_⟩
  · have h1 : 1 ≤ Int.natAbs ((u.1 : ℤ) - (v.1 : ℤ)) := by
      have : u.1.val ≠ v.1.val := fun e => hne (Fin.ext e); omega
    exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega), by omega⟩
  · have h1 : 1 ≤ Int.natAbs ((u.2.1 : ℤ) - (v.2.1 : ℤ)) := by
      have : u.2.1.val ≠ v.2.1.val := fun e => hne (Fin.ext e); omega
    exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega), by omega⟩
  · have h1 : 1 ≤ Int.natAbs ((u.2.2.1 : ℤ) - (v.2.2.1 : ℤ)) := by
      have : u.2.2.1.val ≠ v.2.2.1.val := fun e => hne (Fin.ext e); omega
    exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega), by omega⟩
  · have h1 : 1 ≤ Int.natAbs ((u.2.2.2 : ℤ) - (v.2.2.2 : ℤ)) := by
      have : u.2.2.2.val ≠ v.2.2.2.val := fun e => hne (Fin.ext e); omega
    exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega), by omega⟩

private lemma fin4_mid_unique {a b x y : Fin 4} (hab : a ≠ b)
    (hax : Int.natAbs ((a : ℤ) - (x : ℤ)) = 1) (hbx : Int.natAbs ((b : ℤ) - (x : ℤ)) = 1)
    (hay : Int.natAbs ((a : ℤ) - (y : ℤ)) = 1) (hby : Int.natAbs ((b : ℤ) - (y : ℤ)) = 1) :
    x = y := by
  have hne : a.val ≠ b.val := fun e => hab (Fin.ext e)
  exact Fin.ext (by omega)

/-- **`[0, 3]^4` `K_{2,3}`-Free Property (`box_common_neighbors_le_two`)**:
Every pair of distinct vertices `u ≠ v` in `[0, 3]^4` has at most `2` common neighbors
(hence `G_jump([0, 3]^4)` is bipartite, `K_{2,3}`-free, and `Q_3`-free). -/
theorem box_common_neighbors_le_two (u v : BoxVert) (hne : u ≠ v) :
    (Finset.univ.filter (fun w : BoxVert => boxAdj u w = true ∧ boxAdj v w = true)).card ≤ 2 := by
  -- Show any 3 common neighbors `a, b, c` cannot be pairwise distinct by picking a coord where `u ≠ v`.
  by_contra hgt
  have h3 : 3 ≤ (Finset.univ.filter (fun w : BoxVert => boxAdj u w = true ∧ boxAdj v w = true)).card := by omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h3
  rw [Finset.card_eq_three] at hScard
  rcases hScard with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have ha := (Finset.mem_filter.mp (hSsub (Finset.mem_insert_self a {b, c}))).2
  have hb := (Finset.mem_filter.mp (hSsub (Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})))).2
  have hc := (Finset.mem_filter.mp (hSsub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))))).2
  -- Key pigeonhole lemma: if a predicate `P : BoxVert → Prop` holds for at most one `w` with `P w`
  -- and at most one `w` with `¬ P w`, then `a, b, c` cannot be pairwise distinct!
  have hpig : ∀ (P : BoxVert → Prop),
      (∀ x y, boxAdj u x = true → boxAdj v x = true → boxAdj u y = true → boxAdj v y = true → P x → P y → x = y) →
      (∀ x y, boxAdj u x = true → boxAdj v x = true → boxAdj u y = true → boxAdj v y = true → ¬ P x → ¬ P y → x = y) →
      False := by
    intro P hT hF
    by_cases Pa : P a <;> by_cases Pb : P b <;> by_cases Pc : P c
    · exact hab (hT a b ha.1 ha.2 hb.1 hb.2 Pa Pb)
    · exact hab (hT a b ha.1 ha.2 hb.1 hb.2 Pa Pb)
    · exact hac (hT a c ha.1 ha.2 hc.1 hc.2 Pa Pc)
    · exact hbc (hF b c hb.1 hb.2 hc.1 hc.2 Pb Pc)
    · exact hbc (hT b c hb.1 hb.2 hc.1 hc.2 Pb Pc)
    · exact hac (hF a c ha.1 ha.2 hc.1 hc.2 Pa Pc)
    · exact hab (hF a b ha.1 ha.2 hb.1 hb.2 Pa Pb)
    · exact hab (hF a b ha.1 ha.2 hb.1 hb.2 Pa Pb)
  have hdiff : u.1 ≠ v.1 ∨ u.2.1 ≠ v.2.1 ∨ u.2.2.1 ≠ v.2.2.1 ∨ u.2.2.2 ≠ v.2.2.2 := by
    by_contra h; push Not at h
    apply hne; exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))
  rcases hdiff with hd | hd | hd | hd
  · refine hpig (fun w => w.1 = u.1) (fun x y _ hvx _ hvy hx hy => ?_) (fun x y hux hvx huy hvy hx hy => ?_)
    · have rx := (boxAdj_ne_coord hvx).1 (by rw [hx]; exact hd.symm)
      have ry := (boxAdj_ne_coord hvy).1 (by rw [hy]; exact hd.symm)
      exact Prod.ext (hx.trans hy.symm) (Prod.ext (rx.1.symm.trans ry.1) (Prod.ext (rx.2.1.symm.trans ry.2.1) (rx.2.2.1.symm.trans ry.2.2.1)))
    · have rx := (boxAdj_ne_coord hux).1 (Ne.symm hx)
      have ry := (boxAdj_ne_coord huy).1 (Ne.symm hy)
      by_cases hother : u.2.1 = v.2.1 ∧ u.2.2.1 = v.2.2.1 ∧ u.2.2.2 = v.2.2.2
      · have hvx1 : v.1 ≠ x.1 := fun e => by
          have : x = v := Prod.ext e.symm (Prod.ext (rx.1.symm.trans hother.1) (Prod.ext (rx.2.1.symm.trans hother.2.1) (rx.2.2.1.symm.trans hother.2.2)))
          subst this; unfold boxAdj at hvx; simp at hvx
        have hvy1 : v.1 ≠ y.1 := fun e => by
          have : y = v := Prod.ext e.symm (Prod.ext (ry.1.symm.trans hother.1) (Prod.ext (ry.2.1.symm.trans hother.2.1) (ry.2.2.1.symm.trans hother.2.2)))
          subst this; unfold boxAdj at hvy; simp at hvy
        have hmid := fin4_mid_unique hd rx.2.2.2 ((boxAdj_ne_coord hvx).1 hvx1).2.2.2 ry.2.2.2 ((boxAdj_ne_coord hvy).1 hvy1).2.2.2
        exact Prod.ext hmid (Prod.ext (rx.1.symm.trans ry.1) (Prod.ext (rx.2.1.symm.trans ry.2.1) (rx.2.2.1.symm.trans ry.2.2.1)))
      · have hxv : x.1 = v.1 := by
          by_cases h1 : u.2.1 ≠ v.2.1
          · exact ((boxAdj_ne_coord hvx).2.1 (by rw [← rx.1]; exact h1.symm)).1.symm
          · by_cases h2 : u.2.2.1 ≠ v.2.2.1
            · exact ((boxAdj_ne_coord hvx).2.2.1 (by rw [← rx.2.1]; exact h2.symm)).1.symm
            · push Not at h1 h2
              have h3 : u.2.2.2 ≠ v.2.2.2 := fun e => hother ⟨h1, h2, e⟩
              exact ((boxAdj_ne_coord hvx).2.2.2 (by rw [← rx.2.2.1]; exact h3.symm)).1.symm
        have hyv : y.1 = v.1 := by
          by_cases h1 : u.2.1 ≠ v.2.1
          · exact ((boxAdj_ne_coord hvy).2.1 (by rw [← ry.1]; exact h1.symm)).1.symm
          · by_cases h2 : u.2.2.1 ≠ v.2.2.1
            · exact ((boxAdj_ne_coord hvy).2.2.1 (by rw [← ry.2.1]; exact h2.symm)).1.symm
            · push Not at h1 h2
              have h3 : u.2.2.2 ≠ v.2.2.2 := fun e => hother ⟨h1, h2, e⟩
              exact ((boxAdj_ne_coord hvy).2.2.2 (by rw [← ry.2.2.1]; exact h3.symm)).1.symm
        exact Prod.ext (hxv.trans hyv.symm) (Prod.ext (rx.1.symm.trans ry.1) (Prod.ext (rx.2.1.symm.trans ry.2.1) (rx.2.2.1.symm.trans ry.2.2.1)))
  · refine hpig (fun w => w.2.1 = u.2.1) (fun x y _ hvx _ hvy hx hy => ?_) (fun x y hux hvx huy hvy hx hy => ?_)
    · have rx := (boxAdj_ne_coord hvx).2.1 (by rw [hx]; exact hd.symm)
      have ry := (boxAdj_ne_coord hvy).2.1 (by rw [hy]; exact hd.symm)
      exact Prod.ext (rx.1.symm.trans ry.1) (Prod.ext (hx.trans hy.symm) (Prod.ext (rx.2.1.symm.trans ry.2.1) (rx.2.2.1.symm.trans ry.2.2.1)))
    · have rx := (boxAdj_ne_coord hux).2.1 (Ne.symm hx)
      have ry := (boxAdj_ne_coord huy).2.1 (Ne.symm hy)
      by_cases hother : u.1 = v.1 ∧ u.2.2.1 = v.2.2.1 ∧ u.2.2.2 = v.2.2.2
      · have hvx1 : v.2.1 ≠ x.2.1 := fun e => by
          have : x = v := Prod.ext (rx.1.symm.trans hother.1) (Prod.ext e.symm (Prod.ext (rx.2.1.symm.trans hother.2.1) (rx.2.2.1.symm.trans hother.2.2)))
          subst this; unfold boxAdj at hvx; simp at hvx
        have hvy1 : v.2.1 ≠ y.2.1 := fun e => by
          have : y = v := Prod.ext (ry.1.symm.trans hother.1) (Prod.ext e.symm (Prod.ext (ry.2.1.symm.trans hother.2.1) (ry.2.2.1.symm.trans hother.2.2)))
          subst this; unfold boxAdj at hvy; simp at hvy
        have hmid := fin4_mid_unique hd rx.2.2.2 ((boxAdj_ne_coord hvx).2.1 hvx1).2.2.2 ry.2.2.2 ((boxAdj_ne_coord hvy).2.1 hvy1).2.2.2
        exact Prod.ext (rx.1.symm.trans ry.1) (Prod.ext hmid (Prod.ext (rx.2.1.symm.trans ry.2.1) (rx.2.2.1.symm.trans ry.2.2.1)))
      · have hxv : x.2.1 = v.2.1 := by
          by_cases h1 : u.1 ≠ v.1
          · exact ((boxAdj_ne_coord hvx).1 (by rw [← rx.1]; exact h1.symm)).1.symm
          · by_cases h2 : u.2.2.1 ≠ v.2.2.1
            · exact ((boxAdj_ne_coord hvx).2.2.1 (by rw [← rx.2.1]; exact h2.symm)).2.1.symm
            · push Not at h1 h2
              have h3 : u.2.2.2 ≠ v.2.2.2 := fun e => hother ⟨h1, h2, e⟩
              exact ((boxAdj_ne_coord hvx).2.2.2 (by rw [← rx.2.2.1]; exact h3.symm)).2.1.symm
        have hyv : y.2.1 = v.2.1 := by
          by_cases h1 : u.1 ≠ v.1
          · exact ((boxAdj_ne_coord hvy).1 (by rw [← ry.1]; exact h1.symm)).1.symm
          · by_cases h2 : u.2.2.1 ≠ v.2.2.1
            · exact ((boxAdj_ne_coord hvy).2.2.1 (by rw [← ry.2.1]; exact h2.symm)).2.1.symm
            · push Not at h1 h2
              have h3 : u.2.2.2 ≠ v.2.2.2 := fun e => hother ⟨h1, h2, e⟩
              exact ((boxAdj_ne_coord hvy).2.2.2 (by rw [← ry.2.2.1]; exact h3.symm)).2.1.symm
        exact Prod.ext (rx.1.symm.trans ry.1) (Prod.ext (hxv.trans hyv.symm) (Prod.ext (rx.2.1.symm.trans ry.2.1) (rx.2.2.1.symm.trans ry.2.2.1)))
  · refine hpig (fun w => w.2.2.1 = u.2.2.1) (fun x y _ hvx _ hvy hx hy => ?_) (fun x y hux hvx huy hvy hx hy => ?_)
    · have rx := (boxAdj_ne_coord hvx).2.2.1 (by rw [hx]; exact hd.symm)
      have ry := (boxAdj_ne_coord hvy).2.2.1 (by rw [hy]; exact hd.symm)
      exact Prod.ext (rx.1.symm.trans ry.1) (Prod.ext (rx.2.1.symm.trans ry.2.1) (Prod.ext (hx.trans hy.symm) (rx.2.2.1.symm.trans ry.2.2.1)))
    · have rx := (boxAdj_ne_coord hux).2.2.1 (Ne.symm hx)
      have ry := (boxAdj_ne_coord huy).2.2.1 (Ne.symm hy)
      by_cases hother : u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2.2 = v.2.2.2
      · have hvx1 : v.2.2.1 ≠ x.2.2.1 := fun e => by
          have : x = v := Prod.ext (rx.1.symm.trans hother.1) (Prod.ext (rx.2.1.symm.trans hother.2.1) (Prod.ext e.symm (rx.2.2.1.symm.trans hother.2.2)))
          subst this; unfold boxAdj at hvx; simp at hvx
        have hvy1 : v.2.2.1 ≠ y.2.2.1 := fun e => by
          have : y = v := Prod.ext (ry.1.symm.trans hother.1) (Prod.ext (ry.2.1.symm.trans hother.2.1) (Prod.ext e.symm (ry.2.2.1.symm.trans hother.2.2)))
          subst this; unfold boxAdj at hvy; simp at hvy
        have hmid := fin4_mid_unique hd rx.2.2.2 ((boxAdj_ne_coord hvx).2.2.1 hvx1).2.2.2 ry.2.2.2 ((boxAdj_ne_coord hvy).2.2.1 hvy1).2.2.2
        exact Prod.ext (rx.1.symm.trans ry.1) (Prod.ext (rx.2.1.symm.trans ry.2.1) (Prod.ext hmid (rx.2.2.1.symm.trans ry.2.2.1)))
      · have hxv : x.2.2.1 = v.2.2.1 := by
          by_cases h1 : u.1 ≠ v.1
          · exact ((boxAdj_ne_coord hvx).1 (by rw [← rx.1]; exact h1.symm)).2.1.symm
          · by_cases h2 : u.2.1 ≠ v.2.1
            · exact ((boxAdj_ne_coord hvx).2.1 (by rw [← rx.2.1]; exact h2.symm)).2.1.symm
            · push Not at h1 h2
              have h3 : u.2.2.2 ≠ v.2.2.2 := fun e => hother ⟨h1, h2, e⟩
              exact ((boxAdj_ne_coord hvx).2.2.2 (by rw [← rx.2.2.1]; exact h3.symm)).2.2.1.symm
        have hyv : y.2.2.1 = v.2.2.1 := by
          by_cases h1 : u.1 ≠ v.1
          · exact ((boxAdj_ne_coord hvy).1 (by rw [← ry.1]; exact h1.symm)).2.1.symm
          · by_cases h2 : u.2.1 ≠ v.2.1
            · exact ((boxAdj_ne_coord hvy).2.1 (by rw [← ry.2.1]; exact h2.symm)).2.1.symm
            · push Not at h1 h2
              have h3 : u.2.2.2 ≠ v.2.2.2 := fun e => hother ⟨h1, h2, e⟩
              exact ((boxAdj_ne_coord hvy).2.2.2 (by rw [← ry.2.2.1]; exact h3.symm)).2.2.1.symm
        exact Prod.ext (rx.1.symm.trans ry.1) (Prod.ext (rx.2.1.symm.trans ry.2.1) (Prod.ext (hxv.trans hyv.symm) (rx.2.2.1.symm.trans ry.2.2.1)))
  · refine hpig (fun w => w.2.2.2 = u.2.2.2) (fun x y _ hvx _ hvy hx hy => ?_) (fun x y hux hvx huy hvy hx hy => ?_)
    · have rx := (boxAdj_ne_coord hvx).2.2.2 (by rw [hx]; exact hd.symm)
      have ry := (boxAdj_ne_coord hvy).2.2.2 (by rw [hy]; exact hd.symm)
      exact Prod.ext (rx.1.symm.trans ry.1) (Prod.ext (rx.2.1.symm.trans ry.2.1) (Prod.ext (rx.2.2.1.symm.trans ry.2.2.1) (hx.trans hy.symm)))
    · have rx := (boxAdj_ne_coord hux).2.2.2 (Ne.symm hx)
      have ry := (boxAdj_ne_coord huy).2.2.2 (Ne.symm hy)
      by_cases hother : u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2.1 = v.2.2.1
      · have hvx1 : v.2.2.2 ≠ x.2.2.2 := fun e => by
          have : x = v := Prod.ext (rx.1.symm.trans hother.1) (Prod.ext (rx.2.1.symm.trans hother.2.1) (Prod.ext (rx.2.2.1.symm.trans hother.2.2) e.symm))
          subst this; unfold boxAdj at hvx; simp at hvx
        have hvy1 : v.2.2.2 ≠ y.2.2.2 := fun e => by
          have : y = v := Prod.ext (ry.1.symm.trans hother.1) (Prod.ext (ry.2.1.symm.trans hother.2.1) (Prod.ext (ry.2.2.1.symm.trans hother.2.2) e.symm))
          subst this; unfold boxAdj at hvy; simp at hvy
        have hmid := fin4_mid_unique hd rx.2.2.2 ((boxAdj_ne_coord hvx).2.2.2 hvx1).2.2.2 ry.2.2.2 ((boxAdj_ne_coord hvy).2.2.2 hvy1).2.2.2
        exact Prod.ext (rx.1.symm.trans ry.1) (Prod.ext (rx.2.1.symm.trans ry.2.1) (Prod.ext (rx.2.2.1.symm.trans ry.2.2.1) hmid))
      · have hxv : x.2.2.2 = v.2.2.2 := by
          by_cases h1 : u.1 ≠ v.1
          · exact ((boxAdj_ne_coord hvx).1 (by rw [← rx.1]; exact h1.symm)).2.2.1.symm
          · by_cases h2 : u.2.1 ≠ v.2.1
            · exact ((boxAdj_ne_coord hvx).2.1 (by rw [← rx.2.1]; exact h2.symm)).2.2.1.symm
            · push Not at h1 h2
              have h3 : u.2.2.1 ≠ v.2.2.1 := fun e => hother ⟨h1, h2, e⟩
              exact ((boxAdj_ne_coord hvx).2.2.1 (by rw [← rx.2.2.1]; exact h3.symm)).2.2.1.symm
        have hyv : y.2.2.2 = v.2.2.2 := by
          by_cases h1 : u.1 ≠ v.1
          · exact ((boxAdj_ne_coord hvy).1 (by rw [← ry.1]; exact h1.symm)).2.2.1.symm
          · by_cases h2 : u.2.1 ≠ v.2.1
            · exact ((boxAdj_ne_coord hvy).2.1 (by rw [← ry.2.1]; exact h2.symm)).2.2.1.symm
            · push Not at h1 h2
              have h3 : u.2.2.1 ≠ v.2.2.1 := fun e => hother ⟨h1, h2, e⟩
              exact ((boxAdj_ne_coord hvy).2.2.1 (by rw [← ry.2.2.1]; exact h3.symm)).2.2.1.symm
        exact Prod.ext (rx.1.symm.trans ry.1) (Prod.ext (rx.2.1.symm.trans ry.2.1) (Prod.ext (rx.2.2.1.symm.trans ry.2.2.1) (hxv.trans hyv.symm)))

end BollobasLeaderAndBox

end SU2Separation
