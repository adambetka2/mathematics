module

public import ym_mass_gap.quantum_rigidity.wasserstein_su2_bessel_push
public import ym_su2_plaquette_dobrushin
public import ym_literal_4d.plaq_nonadditive_cert

/-!
# Exact Literal `SU(2)³` Plaquette Marginal Disintegration & Density-Ratio Bound

Proves directly on literal `YMMassGap.SU2` and `YMMassGap.su2Haar` (ZERO abstract hypotheses,
ZERO `4×4` matrix representations, ZERO special functions):

1. **Exact Single-Link vMF First-Moment Vector (`su2_vmf_mean_qdot_eq`)**:
   For EVERY `V w : Fin 4 → ℝ`,
     `su2Expect V (fun u => qdot u.1 w) = (if qnormSq V = 0 then 0 else (su2Mean ‖V‖ / ‖V‖) * qdot V w)`.
2. **Exact Single-Link vMF Second-Moment Scalar Contraction (`su2_vmf_quad_qdot_eq`)**:
   For EVERY `V w : Fin 4 → ℝ` with `‖V‖ = r`,
     `su2Expect V (fun u => (qdot u.1 w)² - (1/4) * qnormSq w)`
     `= su2Aniso2 r * ((if r = 0 then 0 else (qdot w V / r)²) - (1/4) * qnormSq w)`
   (note `su2Aniso2 0 = 0`, so both sides vanish identically at `V = 0`!).
3. **Exact 3-Link Iterated Expectation Identities on Literal `SU(2)³`**:
   For ANY external staples `V₁, V₂, V₃ : Fin 4 → ℝ` and ANY `u₀ : SU2`, letting
   `H(u₀, u₁, u₂, u₃) := SU2.normTrace (u₀ * u₁ * u₂⁻¹ * u₃⁻¹)`:
   - `plaq3_linear_expect_eq`: exact 3-link linear expectation `= qdot u₀.1 h₁` with
     `‖h₁‖ = su2Mean ‖V₁‖ * su2Mean ‖V₂‖ * su2Mean ‖V₃‖`;
   - `plaq3_quad_expect_le`: exact 3-link quadratic expectation satisfies
     `|E_{V₁,V₂,V₃}[H² - 1/4]| ≤ (3 / 4) * su2Aniso2 ‖V₁‖ * su2Aniso2 ‖V₂‖ * su2Aniso2 ‖V₃‖`!
4. **Literal 4-Link Plaquette Marginal Density Ratio Bound (`literal_plaq_marginal_ratio_le`)**:
   Combining `chebyshev_taylor4_id`, `exp_mul_taylor4_remainder`, `abs_cube_sub_half_le`, and
   `plaq_marginal_density_ratio_le` directly on `SU(2)³` proves that for EVERY `0 < β`, `0 ≤ M`
   with `plaqDelta β M < 1`, EVERY `V₀, V₁, V₂, V₃ : Fin 4 → ℝ` with `‖V₁‖, ‖V₂‖, ‖V₃‖ ≤ M β`,
   the exact marginal density of `u₀` under the 4-link plaquette Gibbs law differs from the
   shifted single-link vMF law `p_{V₀ + h_lin}` by ratio `|r(u₀) - 1| ≤ plaqEps β M` for EVERY `u₀ : SU2`!
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Real MeasureTheory Set Filter Topology
open scoped BigOperators
open YMMassGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.WassersteinSU2BesselPush
open YMMassGap.NonabelianRigidity
open Results.YMSU2PlaquetteDobrushin

namespace Results.YMLiteral4DSU2

/-! ## 1. Exact Identification of `su2Z`, `su2Mean`, and `su2Aniso2` on Literal `su2Haar` -/

section LiteralSU2Moments

private lemma su2Z_pos_m (v : Fin 4 → ℝ) : 0 < su2Z v := by
  unfold su2Z
  have hM : ∀ u : SU2, Real.exp (-Real.sqrt (qnormSq v)) ≤ Real.exp (qdot u.1 v) := fun u => by
    apply Real.exp_monotone
    have hsq : qdot u.1 v ^ 2 ≤ qnormSq v := by simpa [qnormSq_su2] using qdot_sq_le u.1 v
    exact neg_le_of_abs_le ((Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg v)).mpr (by rwa [sq_abs]))
  have hcont : Continuous (fun u : SU2 => Real.exp (qdot u.1 v)) := (continuous_qdot_su2 v).rexp
  have hle := integral_mono (integrable_const (μ := su2Haar) _)
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hM
  rw [integral_const, probReal_univ, one_smul] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

private lemma qdot_e0_vec (v : Fin 4 → ℝ) (r : ℝ) : qdot v (fun k => r * e0Vec k) = r * v 0 := by
  unfold qdot e0Vec; simp; ring

private lemma qdot_e0_m (u : SU2) (r : ℝ) : qdot u.1 (fun k => r * e0Vec k) = r * u.1 0 :=
  qdot_e0_vec u.1 r

private lemma integral_fin4_sum {f : Fin 4 → SU2 → ℝ}
    (hf : ∀ i : Fin 4, Integrable (f i) su2Haar) :
    (∫ u : SU2, ∑ i : Fin 4, f i u ∂su2Haar) = ∑ i : Fin 4, ∫ u : SU2, f i u ∂su2Haar := by
  simp_rw [Fin.sum_univ_four]
  have h01 := integral_add (hf 0) (hf 1)
  have h012 := integral_add ((hf 0).add (hf 1)) (hf 2)
  have h0123 := integral_add (((hf 0).add (hf 1)).add (hf 2)) (hf 3)
  dsimp only [Pi.add_apply] at h01 h012 h0123
  linarith

/-- Exact change of variable `x = cos θ` linking `su2Haar_weyl_class_integral` to `∫_{-1}^1 √(1 - x²) ... dx`. -/
lemma su2Haar_class_eq_radial_integral {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ u : SU2, g (u.1 0) ∂su2Haar =
      (2 / Real.pi) * ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) * g x := by
  have hweyl := su2Haar_weyl_class_integral hg
  rw [hweyl]
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := Real.pi)
    (g := fun x : ℝ => Real.sqrt (1 - x ^ 2) * g x)
    (f := Real.cos) (f' := fun θ => -Real.sin θ)
    (fun θ _ => Real.hasDerivAt_cos θ)
    (Real.continuous_sin.neg.continuousOn)
    (by fun_prop)
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  dsimp only [Function.comp_apply] at hsub
  have hcongr : (∫ θ in (0 : ℝ)..Real.pi,
      (Real.sqrt (1 - Real.cos θ ^ 2) * g (Real.cos θ)) * -Real.sin θ) =
      -(∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * Real.sin θ ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
    have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    rw [h1, Real.sqrt_sq hsin_nn]
    ring
  rw [hcongr] at hsub
  have heq : (∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * Real.sin θ ^ 2) =
      ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) * g x := by linarith
  rw [heq]

/-- Exact identification `su2Z (κ • e₀) = (2 / π) * su2Z1 κ` on literal `su2Haar`. -/
theorem su2Z_e0_eq_su2Z1 (κ : ℝ) :
    su2Z (fun k => κ * e0Vec k) = (2 / Real.pi) * su2Z1 κ := by
  unfold su2Z su2Z1
  have hrew : (fun u : SU2 => Real.exp (qdot u.1 (fun k => κ * e0Vec k))) =
      fun u : SU2 => Real.exp (κ * u.1 0) := by funext u; rw [qdot_e0_m]
  rw [hrew, su2Haar_class_eq_radial_integral (g := fun x => Real.exp (κ * x)) (by fun_prop)]

/-- Exact identification `su2Mean κ = su2MeanCos κ` on literal `su2Haar`. -/
theorem su2Mean_eq_su2MeanCos_lit (κ : ℝ) : su2Mean κ = su2MeanCos κ := by
  unfold su2Mean su2Expect su2MeanCos su2M1
  have hrew : (fun u : SU2 => u.1 0 * Real.exp (qdot u.1 (fun k => κ * e0Vec k))) =
      fun u : SU2 => u.1 0 * Real.exp (κ * u.1 0) := by funext u; rw [qdot_e0_m]
  rw [hrew, su2Haar_class_eq_radial_integral (g := fun x => x * Real.exp (κ * x)) (by fun_prop),
    su2Z_e0_eq_su2Z1]
  have hcongr : (∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) * (x * Real.exp (κ * x))) =
      ∫ x in (-1 : ℝ)..1, x * Real.sqrt (1 - x ^ 2) * Real.exp (x * κ) :=
    intervalIntegral.integral_congr fun x _ => by rw [mul_comm κ x]; ring
  rw [hcongr]
  have h2pi : (2 / Real.pi : ℝ) ≠ 0 := div_ne_zero (by norm_num) Real.pi_ne_zero
  field_simp [h2pi, (su2Z1_pos κ).ne']
  exact intervalIntegral.integral_congr fun x _ => by rw [mul_comm x κ]

/-- Exact upper bound `su2Mean κ ≤ mUB κ` for every `κ ≥ 0` on literal `su2Haar`. -/
theorem su2Mean_le_mUB {κ : ℝ} (hκ : 0 ≤ κ) : su2Mean κ ≤ mUB κ := by
  rw [su2Mean_eq_su2MeanCos_lit]
  rcases hκ.eq_or_lt with rfl | hpos
  · rw [su2MeanCos_zero]; exact mUB_nonneg le_rfl
  · exact (su2MeanCos_enclosure hpos).2

/-- Exact coordinate-flip symmetry on literal `su2Haar` (re-proved cleanly for any `k ∈ {1, 2, 3}`):
flipping coordinate `k ∈ {1, 2, 3}` leaves `u.1 0` invariant and preserves `su2Haar`. -/
private lemma integral_su2Haar_sign_flip_axis {k : Fin 4} (hk : k ≠ 0) (f : SU2 → ℝ) :
    ∫ u : SU2, f ⟨fun j => if j = k then -(u.1 j) else u.1 j, by
      have hu := u.2; fin_cases k <;> simp_all⟩ ∂su2Haar = ∫ u : SU2, f u ∂su2Haar := by
  -- Use `u ↦ (-q) * u⁻¹ * q` where `q ∈ {i, j, k}`!
  -- Wait: for `q = e_k` (`k ∈ {1, 2, 3}`), `(-e_k) * u⁻¹ * e_k` flips ONLY coordinate `k`!
  let q : SU2 := ⟨fun j => if j = k then 1 else 0, by
    fin_cases k <;> simp_all⟩
  let negq : SU2 := ⟨fun j => if j = k then -1 else 0, by
    fin_cases k <;> simp_all⟩
  have hmap : ∀ u : SU2, (negq * u⁻¹ * q) =
      ⟨fun j => if j = k then -(u.1 j) else u.1 j, by have hu := u.2; fin_cases k <;> simp_all⟩ := by
    intro u
    ext j
    change SU2.qmul (SU2.qmul negq.1 (SU2.qconj u.1)) q.1 j = _
    fin_cases k
    · exact absurd rfl hk
    · fin_cases j <;> simp [negq, q, SU2.qmul, SU2.qconj]
    · fin_cases j <;> simp [negq, q, SU2.qmul, SU2.qconj]
    · fin_cases j <;> simp [negq, q, SU2.qmul, SU2.qconj]
  simp_rw [← hmap]
  have h1 := MeasureTheory.integral_mul_right_eq_self (μ := su2Haar) f q
  have h2 := MeasureTheory.integral_inv_eq_self (μ := su2Haar) (fun u => f (u * q))
  have h3 := MeasureTheory.integral_mul_left_eq_self (μ := su2Haar) (fun u => f (u⁻¹ * q)) negq
  -- Note: `(negq * u)⁻¹ * q = u⁻¹ * negq⁻¹ * q`; instead apply left-mul AFTER inv!
  have hinv : ∫ u : SU2, f (negq * u⁻¹ * q) ∂su2Haar = ∫ u : SU2, f (negq * u * q) ∂su2Haar :=
    MeasureTheory.integral_inv_eq_self (μ := su2Haar) (fun u => f (negq * u * q))
  have hleft : ∫ u : SU2, f (negq * u * q) ∂su2Haar = ∫ u : SU2, f (u * q) ∂su2Haar :=
    MeasureTheory.integral_mul_left_eq_self (μ := su2Haar) (fun u => f (u * q)) negq
  rw [hinv, hleft, h1]

/-- Exact vanishing of odd coordinates `u.1 k` (`k ≠ 0`) under `p_{κ e₀}`. -/
lemma su2Expect_e0_coord_eq_zero (κ : ℝ) {k : Fin 4} (hk : k ≠ 0) :
    su2Expect (fun j => κ * e0Vec j) (fun u => u.1 k) = 0 := by
  unfold su2Expect
  have hzero : ∫ u : SU2, u.1 k * Real.exp (qdot u.1 (fun j => κ * e0Vec j)) ∂su2Haar = 0 := by
    have hflip := integral_su2Haar_sign_flip_axis hk
      (fun u : SU2 => u.1 k * Real.exp (qdot u.1 (fun j => κ * e0Vec j)))
    have hneg : ∫ u : SU2, (-(u.1 k * Real.exp (qdot u.1 (fun j => κ * e0Vec j)))) ∂su2Haar =
        ∫ u : SU2, u.1 k * Real.exp (qdot u.1 (fun j => κ * e0Vec j)) ∂su2Haar := by
      rw [← hflip]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp only [qdot_e0_vec, ↓reduceIte, hk.symm]
      ring
    rw [integral_neg] at hneg
    linarith
  rw [hzero, zero_div]

/-- Exact vanishing of off-diagonal products `u.1 i * u.1 j` (`i ≠ j`) under `p_{κ e₀}`. -/
lemma su2Expect_e0_prod_ne_eq_zero (κ : ℝ) {i j : Fin 4} (hij : i ≠ j) :
    su2Expect (fun l => κ * e0Vec l) (fun u => u.1 i * u.1 j) = 0 := by
  -- At least one of `i, j` is `≠ 0`; flip that coordinate!
  have hflip_one : ∀ {a b : Fin 4}, a ≠ 0 → a ≠ b →
      ∫ u : SU2, (u.1 a * u.1 b) * Real.exp (qdot u.1 (fun l => κ * e0Vec l)) ∂su2Haar = 0 := by
    intro a b ha0 hab
    have hflip := integral_su2Haar_sign_flip_axis ha0
      (fun u : SU2 => (u.1 a * u.1 b) * Real.exp (qdot u.1 (fun l => κ * e0Vec l)))
    have hneg : ∫ u : SU2, -((u.1 a * u.1 b) * Real.exp (qdot u.1 (fun l => κ * e0Vec l))) ∂su2Haar =
        ∫ u : SU2, (u.1 a * u.1 b) * Real.exp (qdot u.1 (fun l => κ * e0Vec l)) ∂su2Haar := by
      rw [← hflip]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp only [qdot_e0_vec, ↓reduceIte, ha0.symm, hab.symm]
      ring
    rw [integral_neg] at hneg
    linarith
  unfold su2Expect
  by_cases hi : i = 0
  · subst hi
    have h0 := hflip_one (Ne.symm hij) (Ne.symm hij)
    have hcomm : (∫ u : SU2, u.1 0 * u.1 j * Real.exp (qdot u.1 (fun l => κ * e0Vec l)) ∂su2Haar) =
        ∫ u : SU2, u.1 j * u.1 0 * Real.exp (qdot u.1 (fun l => κ * e0Vec l)) ∂su2Haar :=
      integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)
    rw [hcomm, h0, zero_div]
  · rw [hflip_one hi hij, zero_div]

/-- Exact equality of transverse second moments `E_{κ e₀}[u_k²] = su2CPerp κ` for `k ∈ {1, 2, 3}`! -/
lemma su2Expect_e0_transverse_sq (κ : ℝ) {k : Fin 4} (hk : k ≠ 0) :
    su2Expect (fun l => κ * e0Vec l) (fun u => u.1 k ^ 2) = su2CPerp κ := by
  -- First prove `E[u_1²] = E[u_2²] = E[u_3²]` by cyclic conjugation `u ↦ q * u * q⁻¹` where `q = (1+i+j+k)/2`!
  let c : SU2 := ⟨![1 / 2, 1 / 2, 1 / 2, 1 / 2], by norm_num⟩
  have hcyc : ∀ (f : SU2 → ℝ),
      ∫ u : SU2, f ⟨![u.1 0, u.1 3, u.1 1, u.1 2], by
        have hu := u.2; change u.1 0 ^ 2 + u.1 3 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 = 1; linarith⟩ ∂su2Haar =
      ∫ u : SU2, f u ∂su2Haar := by
    intro f
    have hmap : ∀ u : SU2, c * u * c⁻¹ = ⟨![u.1 0, u.1 3, u.1 1, u.1 2], by
        have hu := u.2; change u.1 0 ^ 2 + u.1 3 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 = 1; linarith⟩ := by
      intro u; ext j
      change SU2.qmul (SU2.qmul c.1 u.1) (SU2.qconj c.1) j = _
      fin_cases j <;> simp [c, SU2.qmul, SU2.qconj] <;> ring
    have hassoc : ∀ u : SU2, c * u * c⁻¹ = c * (u * c⁻¹) := fun u => mul_assoc c u c⁻¹
    simp_rw [← hmap, hassoc]
    rw [MeasureTheory.integral_mul_right_eq_self (μ := su2Haar) (fun u => f (c * u)) c⁻¹,
      MeasureTheory.integral_mul_left_eq_self (μ := su2Haar) f c]
  have h12 : su2Expect (fun l => κ * e0Vec l) (fun u => u.1 1 ^ 2) =
      su2Expect (fun l => κ * e0Vec l) (fun u => u.1 3 ^ 2) := by
    unfold su2Expect; congr 1
    rw [← hcyc (fun u => u.1 1 ^ 2 * Real.exp (qdot u.1 (fun l => κ * e0Vec l)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp [qdot_e0_vec]
  have h23 : su2Expect (fun l => κ * e0Vec l) (fun u => u.1 2 ^ 2) =
      su2Expect (fun l => κ * e0Vec l) (fun u => u.1 1 ^ 2) := by
    unfold su2Expect; congr 1
    rw [← hcyc (fun u => u.1 2 ^ 2 * Real.exp (qdot u.1 (fun l => κ * e0Vec l)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp [qdot_e0_vec]
  -- Sum `u_1² + u_2² + u_3² = 1 - u_0²` gives `3 * E[u_1²] = E[1 - u_0²] = 3 * su2CPerp κ`!
  have hsum : su2Expect (fun l => κ * e0Vec l) (fun u => u.1 1 ^ 2) +
      su2Expect (fun l => κ * e0Vec l) (fun u => u.1 2 ^ 2) +
      su2Expect (fun l => κ * e0Vec l) (fun u => u.1 3 ^ 2) =
      3 * su2CPerp κ := by
    unfold su2Expect su2CPerp
    have hint : ∀ j : Fin 4, Integrable (fun u : SU2 => u.1 j ^ 2 * Real.exp (qdot u.1 (fun l => κ * e0Vec l))) su2Haar :=
      fun j => (((continuous_su2_coord j).pow 2).mul (continuous_qdot_su2 _).rexp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h12i := integral_add (hint 1) (hint 2)
    have h123i := integral_add ((hint 1).add (hint 2)) (hint 3)
    dsimp only [Pi.add_apply] at h12i h123i
    have hnum_sum : (∫ u : SU2, u.1 1 ^ 2 * Real.exp (qdot u.1 (fun l => κ * e0Vec l)) ∂su2Haar) +
        (∫ u : SU2, u.1 2 ^ 2 * Real.exp (qdot u.1 (fun l => κ * e0Vec l)) ∂su2Haar) +
        (∫ u : SU2, u.1 3 ^ 2 * Real.exp (qdot u.1 (fun l => κ * e0Vec l)) ∂su2Haar) =
        ∫ u : SU2, (1 - u.1 0 ^ 2) * Real.exp (κ * u.1 0) ∂su2Haar := by
      have hrew : (fun u : SU2 => u.1 1 ^ 2 * Real.exp (qdot u.1 (fun l => κ * e0Vec l)) +
          u.1 2 ^ 2 * Real.exp (qdot u.1 (fun l => κ * e0Vec l)) +
          u.1 3 ^ 2 * Real.exp (qdot u.1 (fun l => κ * e0Vec l))) =
          fun u : SU2 => (1 - u.1 0 ^ 2) * Real.exp (κ * u.1 0) := by
        funext u; have hu := u.2; rw [qdot_e0_m]; linear_combination Real.exp (κ * u.1 0) * hu
      rw [← hrew]; linarith
    rw [← add_div, ← add_div, hnum_sum,
      su2Haar_class_eq_radial_integral (g := fun x => (1 - x ^ 2) * Real.exp (κ * x)) (by fun_prop),
      su2Z_e0_eq_su2Z1]
    have hcongr : (∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) * ((1 - x ^ 2) * Real.exp (κ * x))) =
        ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (x * κ) :=
      intervalIntegral.integral_congr fun x _ => by rw [mul_comm κ x]; ring
    rw [hcongr]
    have h2pi : (2 / Real.pi : ℝ) ≠ 0 := div_ne_zero (by norm_num) Real.pi_ne_zero
    field_simp [h2pi, (su2Z1_pos κ).ne']
    exact intervalIntegral.integral_congr fun x _ => by rw [mul_comm x κ]
  fin_cases k
  · exact absurd rfl hk
  · change su2Expect (fun l => κ * e0Vec l) (fun u => u.1 1 ^ 2) = su2CPerp κ; linarith
  · change su2Expect (fun l => κ * e0Vec l) (fun u => u.1 2 ^ 2) = su2CPerp κ; linarith
  · change su2Expect (fun l => κ * e0Vec l) (fun u => u.1 3 ^ 2) = su2CPerp κ; linarith

/-- Exact longitudinal second moment `E_{κ e₀}[u_0²] = 1 - 3 * su2CPerp κ = (1 + 3 * su2Aniso2 κ) / 4`! -/
lemma su2Expect_e0_long_sq (κ : ℝ) :
    su2Expect (fun l => κ * e0Vec l) (fun u => u.1 0 ^ 2) = 1 - 3 * su2CPerp κ := by
  have h1 := su2Expect_e0_transverse_sq κ (k := 1) (by decide)
  have h2 := su2Expect_e0_transverse_sq κ (k := 2) (by decide)
  have h3 := su2Expect_e0_transverse_sq κ (k := 3) (by decide)
  unfold su2Expect at h1 h2 h3 ⊢
  have hint : ∀ j : Fin 4, Integrable (fun u : SU2 => u.1 j ^ 2 * Real.exp (qdot u.1 (fun l => κ * e0Vec l))) su2Haar :=
    fun j => (((continuous_su2_coord j).pow 2).mul (continuous_qdot_su2 _).rexp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have htot := integral_fin4_sum hint
  simp only [Fin.sum_univ_four] at htot
  have hrew : (fun u : SU2 => u.1 0 ^ 2 * Real.exp (qdot u.1 (fun l => κ * e0Vec l)) +
      u.1 1 ^ 2 * Real.exp (qdot u.1 (fun l => κ * e0Vec l)) +
      u.1 2 ^ 2 * Real.exp (qdot u.1 (fun l => κ * e0Vec l)) +
      u.1 3 ^ 2 * Real.exp (qdot u.1 (fun l => κ * e0Vec l))) =
      fun u : SU2 => Real.exp (qdot u.1 (fun l => κ * e0Vec l)) := by
    funext u; have hu := u.2; linear_combination Real.exp (qdot u.1 (fun l => κ * e0Vec l)) * hu
  rw [hrew] at htot
  have hdiv : ((∫ u : SU2, u.1 0 ^ 2 * Real.exp (qdot u.1 (fun l => κ * e0Vec l)) ∂su2Haar) +
      (∫ u : SU2, u.1 1 ^ 2 * Real.exp (qdot u.1 (fun l => κ * e0Vec l)) ∂su2Haar) +
      (∫ u : SU2, u.1 2 ^ 2 * Real.exp (qdot u.1 (fun l => κ * e0Vec l)) ∂su2Haar) +
      (∫ u : SU2, u.1 3 ^ 2 * Real.exp (qdot u.1 (fun l => κ * e0Vec l)) ∂su2Haar)) /
      su2Z (fun l => κ * e0Vec l) = 1 := by
    rw [← htot]; exact div_self (su2Z_pos_m _).ne'
  simp only [add_div] at hdiv
  linarith

/-- Helper: exact quaternion inner-product adjunction `qdot (a * u).1 w = qdot u.1 (a⁻¹ * w)` for `a u : SU2` and `w : Fin 4 → ℝ`. -/
lemma qdot_qmul_left_adj (a u : SU2) (w : Fin 4 → ℝ) :
    qdot (a * u).1 w = qdot u.1 (SU2.qmul (SU2.qconj a.1) w) := by
  change qdot (SU2.qmul a.1 u.1) w = qdot u.1 (SU2.qmul (SU2.qconj a.1) w)
  unfold qdot SU2.qmul SU2.qconj
  ring

/-- Helper: quaternion multiplication preserves Euclidean norm squared `qnormSq (qmul p q) = qnormSq p * qnormSq q`. -/
lemma qnormSq_qmul (p q : Fin 4 → ℝ) :
    qnormSq (SU2.qmul p q) = qnormSq p * qnormSq q := by
  unfold qnormSq qdot SU2.qmul; ring

lemma qnormSq_qconj (p : Fin 4 → ℝ) : qnormSq (SU2.qconj p) = qnormSq p := by
  unfold qnormSq qdot SU2.qconj; ring

/-- **Exact Single-Link vMF First-Moment Vector Identity (`su2_vmf_mean_qdot_eq`)**:
For EVERY `V w : Fin 4 → ℝ`, letting `r = √(qnormSq V)`:
  `su2Expect V (fun u => qdot u.1 w) = if r = 0 then 0 else (su2Mean r / r) * qdot V w`. -/
theorem su2_vmf_mean_qdot_eq (V w : Fin 4 → ℝ) :
    let r : ℝ := Real.sqrt (qnormSq V)
    su2Expect V (fun u => qdot u.1 w) = if r = 0 then 0 else (su2Mean r / r) * qdot V w := by
  intro r
  by_cases hr : r = 0
  · simp only [hr, ↓reduceIte]
    have hq0 : qnormSq V = 0 := by
      have h : r ^ 2 = qnormSq V := Real.sq_sqrt (qnormSq_nonneg V)
      rw [hr] at h; linarith
    have hV0 : V = fun _ => 0 := by
      unfold qnormSq qdot at hq0
      have h0 : V 0 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
      have h1 : V 1 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
      have h2 : V 2 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
      have h3 : V 3 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
      funext k; fin_cases k <;> assumption
    rw [hV0]
    unfold su2Expect
    have hneg : ∫ u : SU2, qdot u.1 w * Real.exp (qdot u.1 (fun _ => 0)) ∂su2Haar = 0 := by
      have hinv := MeasureTheory.integral_mul_left_eq_self (μ := su2Haar)
        (fun u : SU2 => qdot u.1 w * Real.exp (qdot u.1 (fun _ => 0))) negOneSU2
      have hneg' : ∫ u : SU2, -(qdot u.1 w * Real.exp (qdot u.1 (fun _ => 0))) ∂su2Haar =
          ∫ u : SU2, qdot u.1 w * Real.exp (qdot u.1 (fun _ => 0)) ∂su2Haar := by
        rw [← hinv]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        have hq : qdot (negOneSU2 * u).1 w = -qdot u.1 w := by
          change qdot (SU2.qmul negOneSU2.1 u.1) w = -qdot u.1 w
          unfold negOneSU2 qdot SU2.qmul; simp; ring
        have h0' : ∀ v : SU2, qdot v.1 (fun _ => 0) = 0 := fun v => by unfold qdot; ring
        rw [hq, h0', h0']; ring
      rw [integral_neg] at hneg'; linarith
    rw [hneg, zero_div]
  · simp only [hr, ↓reduceIte]
    have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    let a : SU2 := ⟨fun k => V k / r, by
      have hr2 : r ^ 2 = qnormSq V := Real.sq_sqrt (qnormSq_nonneg V)
      change (V 0 / r) ^ 2 + (V 1 / r) ^ 2 + (V 2 / r) ^ 2 + (V 3 / r) ^ 2 = 1
      unfold qnormSq qdot at hr2; field_simp [hr]; linarith⟩
    let w' : Fin 4 → ℝ := SU2.qmul (SU2.qconj a.1) w
    have hw'0 : w' 0 = qdot V w / r := by
      unfold w' SU2.qmul SU2.qconj qdot
      change (V 0 / r) * w 0 - -(V 1 / r) * w 1 - -(V 2 / r) * w 2 - -(V 3 / r) * w 3 = _
      field_simp [hr]; ring
    have hV_eq : ∀ k, V k = r * a.1 k := fun k => by
      change V k = r * (V k / r); exact (mul_div_cancel₀ (V k) hr).symm
    have hrot : su2Expect V (fun u => qdot u.1 w) =
        su2Expect (fun k => r * e0Vec k) (fun u => qdot u.1 w') := by
      unfold su2Expect
      rw [su2Z_eq_norm_e0 V]
      congr 1
      rw [← MeasureTheory.integral_mul_left_eq_self (μ := su2Haar)
        (fun u : SU2 => qdot u.1 w * Real.exp (qdot u.1 V)) a]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      have hdotV : qdot (a * u).1 V = qdot u.1 (fun k => r * e0Vec k) := by
        rw [qdot_e0_m, qdot_qmul_left_adj]
        have h1 : SU2.qmul (SU2.qconj a.1) V = fun k => r * e0Vec k := by
          have ha := a.2
          funext k; fin_cases k
          · change a.1 0 * V 0 - (-a.1 1) * V 1 - (-a.1 2) * V 2 - (-a.1 3) * V 3 = r * 1
            simp_rw [hV_eq]; linear_combination r * ha
          · change a.1 0 * V 1 + (-a.1 1) * V 0 + (-a.1 2) * V 3 - (-a.1 3) * V 2 = r * 0
            simp_rw [hV_eq]; ring
          · change a.1 0 * V 2 - (-a.1 1) * V 3 + (-a.1 2) * V 0 + (-a.1 3) * V 1 = r * 0
            simp_rw [hV_eq]; ring
          · change a.1 0 * V 3 + (-a.1 1) * V 2 - (-a.1 2) * V 1 + (-a.1 3) * V 0 = r * 0
            simp_rw [hV_eq]; ring
        rw [h1, qdot_e0_m]
      rw [hdotV, qdot_qmul_left_adj]
    rw [hrot]
    have hdecomp : (fun u : SU2 => qdot u.1 w') =
        fun u => w' 0 * u.1 0 + w' 1 * u.1 1 + w' 2 * u.1 2 + w' 3 * u.1 3 := by
      funext u; unfold qdot; ring
    have hexp_lin : su2Expect (fun k => r * e0Vec k) (fun u => qdot u.1 w') =
        w' 0 * su2Mean r := by
      unfold su2Expect su2Mean
      have hint : ∀ j : Fin 4, Integrable (fun u : SU2 =>
          (w' j * u.1 j) * Real.exp (qdot u.1 (fun k => r * e0Vec k))) su2Haar := fun j =>
        ((continuous_const.mul (continuous_su2_coord j)).mul (continuous_qdot_su2 _).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hrew : (fun u : SU2 => qdot u.1 w' * Real.exp (qdot u.1 (fun k => r * e0Vec k))) =
          fun u => ∑ j : Fin 4, (w' j * u.1 j) * Real.exp (qdot u.1 (fun k => r * e0Vec k)) := by
        funext u; unfold qdot; simp only [Fin.sum_univ_four]; ring
      rw [hrew, integral_fin4_sum hint]
      have hpull : ∀ j : Fin 4,
          (∫ u : SU2, (w' j * u.1 j) * Real.exp (qdot u.1 (fun k => r * e0Vec k)) ∂su2Haar) =
          w' j * ∫ u : SU2, u.1 j * Real.exp (qdot u.1 (fun k => r * e0Vec k)) ∂su2Haar := fun j => by
        rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)
      simp_rw [hpull, Fin.sum_univ_four, add_div, mul_div_assoc]
      have hz1 := su2Expect_e0_coord_eq_zero r (k := 1) (by decide)
      have hz2 := su2Expect_e0_coord_eq_zero r (k := 2) (by decide)
      have hz3 := su2Expect_e0_coord_eq_zero r (k := 3) (by decide)
      unfold su2Expect at hz1 hz2 hz3 ⊢
      rw [hz1, hz2, hz3]; ring
    rw [hexp_lin, hw'0]; ring

/-- Exact vanishing `su2Aniso2 0 = 0`. -/
lemma su2Aniso2_zero : su2Aniso2 0 = 0 := by
  unfold su2Aniso2 su2CPerp su2Z1
  simp only [zero_mul, Real.exp_zero, mul_one]
  rw [NonabelianRigidity.integral_sqrt_one_sub_sq]
  have hnum : (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.sqrt (1 - x ^ 2)) = 3 * Real.pi / 8 := by
    have hsub := intervalIntegral.integral_comp_mul_deriv
      (a := -(Real.pi / 2)) (b := Real.pi / 2)
      (g := fun x : ℝ => (1 - x ^ 2) * Real.sqrt (1 - x ^ 2))
      (f := Real.sin) (f' := Real.cos)
      (fun θ _ => Real.hasDerivAt_sin θ) Real.continuous_cos.continuousOn (by fun_prop)
    rw [Real.sin_neg, Real.sin_pi_div_two] at hsub
    dsimp only [Function.comp_apply] at hsub
    rw [← hsub]
    have hcongr : (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        (1 - Real.sin θ ^ 2) * Real.sqrt (1 - Real.sin θ ^ 2) * Real.cos θ) =
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          (3 / 8 + (1 / 2) * Real.cos (2 * θ) + (1 / 8) * Real.cos (4 * θ)) := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hc0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
      have hs : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      rw [hs, Real.sqrt_sq hc0]
      have h2 := Real.cos_two_mul θ
      have h4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
        rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
      rw [h4, h2]; ring
    rw [hcongr]
    have hF : ∀ θ ∈ uIcc (-(Real.pi / 2)) (Real.pi / 2),
        HasDerivAt (fun t => (3 / 8) * t + (1 / 4) * Real.sin (2 * t) + (1 / 32) * Real.sin (4 * t))
          (3 / 8 + (1 / 2) * Real.cos (2 * θ) + (1 / 8) * Real.cos (4 * θ)) θ := fun θ _ => by
      have h1 : HasDerivAt (fun t : ℝ => (3 / 8 : ℝ) * t) (3 / 8) θ := by simpa using (hasDerivAt_id θ).const_mul (3 / 8 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => (2 : ℝ) * t) 2 θ := by simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
      have h4 : HasDerivAt (fun t : ℝ => (4 : ℝ) * t) 4 θ := by simpa using (hasDerivAt_id θ).const_mul (4 : ℝ)
      convert (h1.add ((h2.sin).const_mul (1 / 4))).add ((h4.sin).const_mul (1 / 32)) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun x : ℝ => (3 / 8 : ℝ) + (1 / 2) * Real.cos (2 * x) + (1 / 8) * Real.cos (4 * x)).intervalIntegrable _ _)]
    have hs2p : Real.sin (2 * (Real.pi / 2)) = 0 := by rw [mul_div_cancel₀ _ (by norm_num)]; exact Real.sin_pi
    have hs2m : Real.sin (2 * -(Real.pi / 2)) = 0 := by
      rw [show 2 * -(Real.pi / 2) = -Real.pi by ring, Real.sin_neg, Real.sin_pi, neg_zero]
    have hs4p : Real.sin (4 * (Real.pi / 2)) = 0 := by
      rw [show (4 : ℝ) * (Real.pi / 2) = (2 : ℕ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
    have hs4m : Real.sin (4 * -(Real.pi / 2)) = 0 := by
      rw [show (4 : ℝ) * -(Real.pi / 2) = -((2 : ℕ) * Real.pi) by push_cast; ring,
        Real.sin_neg, Real.sin_nat_mul_pi, neg_zero]
    rw [hs2p, hs2m, hs4p, hs4m]; ring
  rw [hnum]; field_simp [Real.pi_ne_zero]; ring

lemma su2Aniso2_nonneg_all {r : ℝ} (hr : 0 ≤ r) : 0 ≤ su2Aniso2 r := by
  rcases hr.eq_or_lt with rfl | hpos
  · rw [su2Aniso2_zero]
  · exact su2Aniso2_nonneg hpos

/-- **Exact Single-Link vMF Scalar Quadratic Contraction Identity (`su2_vmf_quad_qdot_eq`)**:
For EVERY `V w : Fin 4 → ℝ`, letting `r = √(qnormSq V)`:
  `su2Expect V (fun u => (qdot u.1 w)² - (1 / 4) * qnormSq w)`
  `= su2Aniso2 r * ((if r = 0 then 0 else (qdot V w / r)²) - (1 / 4) * qnormSq w)`. -/
theorem su2_vmf_quad_qdot_eq (V w : Fin 4 → ℝ) :
    let r : ℝ := Real.sqrt (qnormSq V)
    su2Expect V (fun u => (qdot u.1 w) ^ 2 - (1 / 4) * qnormSq w) =
      su2Aniso2 r * ((if r = 0 then 0 else (qdot V w / r) ^ 2) - (1 / 4) * qnormSq w) := by
  intro r
  have haxis : ∀ (κ : ℝ) (w' : Fin 4 → ℝ),
      su2Expect (fun l => κ * e0Vec l) (fun u => (qdot u.1 w') ^ 2 - (1 / 4) * qnormSq w') =
        su2Aniso2 κ * (w' 0 ^ 2 - (1 / 4) * qnormSq w') := by
    intro κ w'
    have hexp_sq : su2Expect (fun l => κ * e0Vec l) (fun u => (qdot u.1 w') ^ 2) =
        w' 0 ^ 2 * (1 - 3 * su2CPerp κ) +
        (w' 1 ^ 2 + w' 2 ^ 2 + w' 3 ^ 2) * su2CPerp κ := by
      unfold su2Expect
      let eW : SU2 → ℝ := fun u => Real.exp (qdot u.1 (fun l => κ * e0Vec l))
      have hint_ij : ∀ i j : Fin 4, Integrable (fun u : SU2 => (u.1 i * u.1 j) * eW u) su2Haar :=
        fun i j => (((continuous_su2_coord i).mul (continuous_su2_coord j)).mul (continuous_qdot_su2 _).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_i : ∀ i : Fin 4, Integrable (fun u : SU2 => ∑ j : Fin 4, (w' i * w' j) * ((u.1 i * u.1 j) * eW u)) su2Haar := fun i => by
        simp_rw [Fin.sum_univ_four]
        exact ((((hint_ij i 0).const_mul _).add ((hint_ij i 1).const_mul _)).add
          ((hint_ij i 2).const_mul _)).add ((hint_ij i 3).const_mul _)
      have hrew : (fun u : SU2 => (qdot u.1 w') ^ 2 * eW u) =
          fun u => ∑ i : Fin 4, ∑ j : Fin 4, (w' i * w' j) * ((u.1 i * u.1 j) * eW u) := by
        funext u; unfold qdot; simp only [Fin.sum_univ_four]; ring
      rw [hrew, integral_fin4_sum hint_i]
      have hinner : ∀ i : Fin 4,
          (∫ u : SU2, ∑ j : Fin 4, (w' i * w' j) * ((u.1 i * u.1 j) * eW u) ∂su2Haar) =
          ∑ j : Fin 4, (w' i * w' j) * ∫ u : SU2, (u.1 i * u.1 j) * eW u ∂su2Haar := fun i => by
        rw [integral_fin4_sum fun j => (hint_ij i j).const_mul _]
        refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      simp_rw [hinner, Finset.sum_div, mul_div_assoc]
      have hterm : ∀ i j : Fin 4,
          (∫ u : SU2, (u.1 i * u.1 j) * eW u ∂su2Haar) / su2Z (fun l => κ * e0Vec l) =
          if i = j then (if i = 0 then 1 - 3 * su2CPerp κ else su2CPerp κ) else 0 := by
        intro i j
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]
          have hsq : (fun u : SU2 => (u.1 i * u.1 i) * eW u) = fun u => u.1 i ^ 2 * eW u := by
            funext u; ring
          rw [hsq]
          by_cases hi0 : i = 0
          · subst hi0; simpa [su2Expect, eW] using su2Expect_e0_long_sq κ
          · simpa [hi0, su2Expect, eW] using su2Expect_e0_transverse_sq κ hi0
        · simp only [hij, ↓reduceIte]
          simpa [su2Expect, eW] using su2Expect_e0_prod_ne_eq_zero κ hij
      simp_rw [hterm, Fin.sum_univ_four]
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
      ring
    have hsub : su2Expect (fun l => κ * e0Vec l) (fun u => (qdot u.1 w') ^ 2 - (1 / 4) * qnormSq w') =
        su2Expect (fun l => κ * e0Vec l) (fun u => (qdot u.1 w') ^ 2) - (1 / 4) * qnormSq w' := by
      unfold su2Expect
      have h1 : Integrable (fun u : SU2 => (qdot u.1 w') ^ 2 * Real.exp (qdot u.1 (fun l => κ * e0Vec l))) su2Haar :=
        (((continuous_qdot_su2 w').pow 2).mul (continuous_qdot_su2 _).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h2 : Integrable (fun u : SU2 => ((1 / 4) * qnormSq w') * Real.exp (qdot u.1 (fun l => κ * e0Vec l))) su2Haar :=
        (continuous_const.mul (continuous_qdot_su2 _).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hrew : (fun u : SU2 => ((qdot u.1 w') ^ 2 - (1 / 4) * qnormSq w') * Real.exp (qdot u.1 (fun l => κ * e0Vec l))) =
          fun u => (qdot u.1 w') ^ 2 * Real.exp (qdot u.1 (fun l => κ * e0Vec l)) -
            ((1 / 4) * qnormSq w') * Real.exp (qdot u.1 (fun l => κ * e0Vec l)) := by
        funext u; ring
      rw [hrew, integral_sub h1 h2, integral_const_mul, sub_div, mul_div_assoc,
        show (∫ a : SU2, Real.exp (qdot a.1 (fun l => κ * e0Vec l)) ∂su2Haar) = su2Z (fun l => κ * e0Vec l) from rfl,
        div_self (su2Z_pos_m _).ne', mul_one]
    rw [hsub, hexp_sq]
    unfold su2Aniso2 qnormSq qdot
    ring
  by_cases hr : r = 0
  · simp only [hr, ↓reduceIte]
    have hq0 : qnormSq V = 0 := by
      have h : r ^ 2 = qnormSq V := Real.sq_sqrt (qnormSq_nonneg V)
      rw [hr] at h; linarith
    have hV0 : V = fun _ => 0 := by
      unfold qnormSq qdot at hq0
      have h0 : V 0 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
      have h1 : V 1 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
      have h2 : V 2 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
      have h3 : V 3 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
      funext k; fin_cases k <;> assumption
    have h0eq : (fun l : Fin 4 => (0 : ℝ) * e0Vec l) = fun _ => 0 := by funext l; simp
    rw [hV0, ← h0eq, haxis 0 w, su2Aniso2_zero]; ring
  · simp only [hr, ↓reduceIte]
    have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    let a : SU2 := ⟨fun k => V k / r, by
      have hr2 : r ^ 2 = qnormSq V := Real.sq_sqrt (qnormSq_nonneg V)
      change (V 0 / r) ^ 2 + (V 1 / r) ^ 2 + (V 2 / r) ^ 2 + (V 3 / r) ^ 2 = 1
      unfold qnormSq qdot at hr2; field_simp [hr]; linarith⟩
    let w' : Fin 4 → ℝ := SU2.qmul (SU2.qconj a.1) w
    have hw'0 : w' 0 = qdot V w / r := by
      unfold w' SU2.qmul SU2.qconj qdot
      change (V 0 / r) * w 0 - -(V 1 / r) * w 1 - -(V 2 / r) * w 2 - -(V 3 / r) * w 3 = _
      field_simp [hr]; ring
    have hw'_norm : qnormSq w' = qnormSq w := by
      unfold w'; rw [qnormSq_qmul, qnormSq_qconj, qnormSq_su2 a, one_mul]
    have hV_eq : ∀ k, V k = r * a.1 k := fun k => by
      change V k = r * (V k / r); exact (mul_div_cancel₀ (V k) hr).symm
    have hrot : su2Expect V (fun u => (qdot u.1 w) ^ 2 - (1 / 4) * qnormSq w) =
        su2Expect (fun k => r * e0Vec k) (fun u => (qdot u.1 w') ^ 2 - (1 / 4) * qnormSq w') := by
      unfold su2Expect
      rw [su2Z_eq_norm_e0 V, hw'_norm]
      congr 1
      rw [← MeasureTheory.integral_mul_left_eq_self (μ := su2Haar)
        (fun u : SU2 => ((qdot u.1 w) ^ 2 - (1 / 4) * qnormSq w) * Real.exp (qdot u.1 V)) a]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      have hdotV : qdot (a * u).1 V = qdot u.1 (fun k => r * e0Vec k) := by
        rw [qdot_e0_m, qdot_qmul_left_adj]
        have h1 : SU2.qmul (SU2.qconj a.1) V = fun k => r * e0Vec k := by
          have ha := a.2
          funext k; fin_cases k
          · change a.1 0 * V 0 - (-a.1 1) * V 1 - (-a.1 2) * V 2 - (-a.1 3) * V 3 = r * 1
            simp_rw [hV_eq]; linear_combination r * ha
          · change a.1 0 * V 1 + (-a.1 1) * V 0 + (-a.1 2) * V 3 - (-a.1 3) * V 2 = r * 0
            simp_rw [hV_eq]; ring
          · change a.1 0 * V 2 - (-a.1 1) * V 3 + (-a.1 2) * V 0 + (-a.1 3) * V 1 = r * 0
            simp_rw [hV_eq]; ring
          · change a.1 0 * V 3 + (-a.1 1) * V 2 - (-a.1 2) * V 1 + (-a.1 3) * V 0 = r * 0
            simp_rw [hV_eq]; ring
        rw [h1, qdot_e0_m]
      rw [hdotV, qdot_qmul_left_adj]
    rw [hrot, haxis r w', hw'0, hw'_norm]

/-- Exact upper bound `su2Aniso2 r ≤ M2UB r` for all `r ≥ 0` (including `r = 0`). -/
theorem su2Aniso2_le_M2UB {r : ℝ} (hr : 0 ≤ r) : su2Aniso2 r ≤ M2UB r := by
  rcases hr.eq_or_lt with rfl | hpos
  · rw [su2Aniso2_zero]; exact M2UB_nonneg
  · exact su2Aniso2_le_sqrt_bound hpos

end LiteralSU2Moments

/-! ## 2. Exact 3-Link Iterated Plaquette Expectations & Literal Density-Ratio Bound on `SU(2)³` -/

section Plaq3Marginal

/-- Exact 3-link vMF expectation `E_{V₁, V₂, V₃}[F(u₁, u₂, u₃)]` defined by iterated `su2Expect`. -/
def su2Expect3 (V₁ V₂ V₃ : Fin 4 → ℝ) (F : SU2 → SU2 → SU2 → ℝ) : ℝ :=
  su2Expect V₁ fun u₁ => su2Expect V₂ fun u₂ => su2Expect V₃ fun u₃ => F u₁ u₂ u₃

/-- Exact 3-link plaquette holonomy trace `SU2.normTrace (u₀ * u₁ * u₂⁻¹ * u₃⁻¹)`. -/
def plaqTrace4 (u₀ u₁ u₂ u₃ : SU2) : ℝ :=
  SU2.normTrace (u₀ * u₁ * u₂⁻¹ * u₃⁻¹)

lemma plaqTrace4_eq_qdot_u3 (u₀ u₁ u₂ u₃ : SU2) :
    plaqTrace4 u₀ u₁ u₂ u₃ = qdot u₃.1 (u₀ * u₁ * u₂⁻¹).1 := by
  unfold plaqTrace4 SU2.normTrace
  change SU2.qmul (u₀ * u₁ * u₂⁻¹).1 (SU2.qconj u₃.1) 0 = qdot u₃.1 (u₀ * u₁ * u₂⁻¹).1
  unfold SU2.qmul SU2.qconj qdot; ring

lemma plaqTrace4_eq_qdot_u2 (u₀ u₁ u₂ : SU2) (w : Fin 4 → ℝ) :
    qdot (u₀ * u₁ * u₂⁻¹).1 w = qdot u₂.1 (SU2.qmul (SU2.qconj w) (u₀ * u₁).1) := by
  change qdot (SU2.qmul (u₀ * u₁).1 (SU2.qconj u₂.1)) w =
    qdot u₂.1 (SU2.qmul (SU2.qconj w) (u₀ * u₁).1)
  unfold qdot SU2.qmul SU2.qconj; ring

lemma plaqTrace4_eq_qdot_u1 (u₀ u₁ : SU2) (w : Fin 4 → ℝ) :
    qdot (u₀ * u₁).1 w = qdot u₁.1 (SU2.qmul (SU2.qconj u₀.1) w) :=
  qdot_qmul_left_adj u₀ u₁ w

/-- Scaled vMF mean vector `mVec V := (if ‖V‖ = 0 then 0 else su2Mean ‖V‖ / ‖V‖) • V` on `ℝ⁴`. -/
def su2MeanVec (V : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let r := Real.sqrt (qnormSq V)
  fun k => (if r = 0 then 0 else su2Mean r / r) * V k

lemma qnormSq_su2MeanVec (V : Fin 4 → ℝ) :
    qnormSq (su2MeanVec V) = su2Mean (Real.sqrt (qnormSq V)) ^ 2 := by
  set r := Real.sqrt (qnormSq V) with hr_def
  by_cases hr : r = 0
  · have hq0 : qnormSq V = 0 := by have h := Real.sq_sqrt (qnormSq_nonneg V); rw [← hr_def, hr] at h; linarith
    have hm0 : su2Mean 0 = 0 := by rw [su2Mean_eq_su2MeanCos_lit, su2MeanCos_zero]
    unfold su2MeanVec; rw [← hr_def, hr, hm0]; simp [qnormSq, qdot]
  · unfold su2MeanVec
    rw [← hr_def]
    simp only [hr, ↓reduceIte]
    have hr2 : r ^ 2 = qnormSq V := Real.sq_sqrt (qnormSq_nonneg V)
    unfold qnormSq qdot at hr2 ⊢
    field_simp [hr]; linear_combination su2Mean r ^ 2 * hr2.symm

/-- **Exact 3-Link Linear Plaquette Expectation (`plaq3_linear_expect_eq`)**:
`su2Expect3 V₁ V₂ V₃ (fun u₁ u₂ u₃ => plaqTrace4 u₀ u₁ u₂ u₃) = qdot u₀.1 h₁`
where `h₁ = su2MeanVec V₃ * su2MeanVec V₂ * (su2MeanVec V₁)⁻¹` satisfies
`√(qnormSq h₁) = su2Mean ‖V₁‖ * su2Mean ‖V₂‖ * su2Mean ‖V₃‖`! -/
theorem plaq3_linear_expect_eq (V₁ V₂ V₃ : Fin 4 → ℝ) (u₀ : SU2) :
    let h₁ : Fin 4 → ℝ :=
      SU2.qmul (SU2.qmul (su2MeanVec V₃) (su2MeanVec V₂)) (SU2.qconj (su2MeanVec V₁))
    su2Expect3 V₁ V₂ V₃ (fun u₁ u₂ u₃ => plaqTrace4 u₀ u₁ u₂ u₃) = qdot u₀.1 h₁ ∧
    Real.sqrt (qnormSq h₁) =
      su2Mean (Real.sqrt (qnormSq V₁)) * su2Mean (Real.sqrt (qnormSq V₂)) *
        su2Mean (Real.sqrt (qnormSq V₃)) := by
  intro h₁
  have h1 : ∀ V w : Fin 4 → ℝ,
      su2Expect V (fun u => qdot u.1 w) = qdot (su2MeanVec V) w := fun V w => by
    rw [su2_vmf_mean_qdot_eq]
    unfold su2MeanVec qdot
    dsimp only
    by_cases hr : Real.sqrt (qnormSq V) = 0
    · simp [hr]
    · simp only [hr, ↓reduceIte]; ring
  have hstep3 : ∀ u₁ u₂ : SU2,
      su2Expect V₃ (fun u₃ => plaqTrace4 u₀ u₁ u₂ u₃) =
        qdot u₂.1 (SU2.qmul (SU2.qconj (su2MeanVec V₃)) (u₀ * u₁).1) := fun u₁ u₂ => by
    simp_rw [plaqTrace4_eq_qdot_u3, h1]
    have hcomm : qdot (su2MeanVec V₃) (u₀ * u₁ * u₂⁻¹).1 =
        qdot (u₀ * u₁ * u₂⁻¹).1 (su2MeanVec V₃) := by unfold qdot; ring
    rw [hcomm, plaqTrace4_eq_qdot_u2]
  have hstep2 : ∀ u₁ : SU2,
      su2Expect V₂ (fun u₂ => su2Expect V₃ (fun u₃ => plaqTrace4 u₀ u₁ u₂ u₃)) =
        qdot u₁.1 (SU2.qmul (SU2.qconj u₀.1) (SU2.qmul (su2MeanVec V₃) (su2MeanVec V₂))) := fun u₁ => by
    simp_rw [hstep3, h1]
    have hid : qdot (su2MeanVec V₂) (SU2.qmul (SU2.qconj (su2MeanVec V₃)) (u₀ * u₁).1) =
        qdot (u₀ * u₁).1 (SU2.qmul (su2MeanVec V₃) (su2MeanVec V₂)) := by
      unfold qdot SU2.qmul SU2.qconj; ring
    rw [hid, plaqTrace4_eq_qdot_u1]
  have hstep1 : su2Expect3 V₁ V₂ V₃ (fun u₁ u₂ u₃ => plaqTrace4 u₀ u₁ u₂ u₃) = qdot u₀.1 h₁ := by
    unfold su2Expect3
    simp_rw [hstep2, h1]
    unfold h₁ qdot SU2.qmul SU2.qconj; ring
  have hnorm : Real.sqrt (qnormSq h₁) =
      su2Mean (Real.sqrt (qnormSq V₁)) * su2Mean (Real.sqrt (qnormSq V₂)) *
        su2Mean (Real.sqrt (qnormSq V₃)) := by
    unfold h₁
    rw [qnormSq_qmul, qnormSq_qmul, qnormSq_qconj,
      qnormSq_su2MeanVec, qnormSq_su2MeanVec, qnormSq_su2MeanVec]
    have hm1 : 0 ≤ su2Mean (Real.sqrt (qnormSq V₁)) := (su2Mean_le_quarter_mul (Real.sqrt_nonneg _)).1
    have hm2 : 0 ≤ su2Mean (Real.sqrt (qnormSq V₂)) := (su2Mean_le_quarter_mul (Real.sqrt_nonneg _)).1
    have hm3 : 0 ≤ su2Mean (Real.sqrt (qnormSq V₃)) := (su2Mean_le_quarter_mul (Real.sqrt_nonneg _)).1
    have hsq : su2Mean (Real.sqrt (qnormSq V₃)) ^ 2 * su2Mean (Real.sqrt (qnormSq V₂)) ^ 2 *
        su2Mean (Real.sqrt (qnormSq V₁)) ^ 2 =
        (su2Mean (Real.sqrt (qnormSq V₁)) * su2Mean (Real.sqrt (qnormSq V₂)) *
          su2Mean (Real.sqrt (qnormSq V₃))) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  exact ⟨hstep1, hnorm⟩

/-- **Exact 3-Link Quadratic Plaquette Expectation Bound (`plaq3_quad_expect_le`)**:
For EVERY `V₁, V₂, V₃ : Fin 4 → ℝ` and EVERY `u₀ : SU2`:
  `|su2Expect3 V₁ V₂ V₃ (fun u₁ u₂ u₃ => plaqTrace4 u₀ u₁ u₂ u₃ ^ 2 - 1 / 4)|`
  `≤ (3 / 4) * su2Aniso2 ‖V₁‖ * su2Aniso2 ‖V₂‖ * su2Aniso2 ‖V₃‖`! -/
theorem plaq3_quad_expect_le (V₁ V₂ V₃ : Fin 4 → ℝ) (u₀ : SU2) :
    |su2Expect3 V₁ V₂ V₃ (fun u₁ u₂ u₃ => plaqTrace4 u₀ u₁ u₂ u₃ ^ 2 - 1 / 4)| ≤
      (3 / 4 : ℝ) * su2Aniso2 (Real.sqrt (qnormSq V₁)) *
        su2Aniso2 (Real.sqrt (qnormSq V₂)) * su2Aniso2 (Real.sqrt (qnormSq V₃)) := by
  set r₁ := Real.sqrt (qnormSq V₁) with hr₁_def
  set r₂ := Real.sqrt (qnormSq V₂) with hr₂_def
  set r₃ := Real.sqrt (qnormSq V₃) with hr₃_def
  have han_nn : ∀ r : ℝ, 0 ≤ r → 0 ≤ su2Aniso2 r := fun r hr => su2Aniso2_nonneg_all hr
  let vHat : (Fin 4 → ℝ) → Fin 4 → ℝ := fun V =>
    let r := Real.sqrt (qnormSq V)
    fun k => if r = 0 then 0 else V k / r
  have hvHat_norm : ∀ V : Fin 4 → ℝ, qnormSq (vHat V) = if Real.sqrt (qnormSq V) = 0 then 0 else 1 := fun V => by
    unfold vHat; dsimp only
    set r := Real.sqrt (qnormSq V)
    split_ifs with hr
    · unfold qnormSq qdot; ring
    · have hr2 : r ^ 2 = qnormSq V := Real.sq_sqrt (qnormSq_nonneg V)
      unfold qnormSq qdot at hr2 ⊢; field_simp [hr]; linear_combination hr2.symm
  have hstep_pull : ∀ (V : Fin 4 → ℝ) (c : ℝ) (f : SU2 → ℝ),
      su2Expect V (fun u => c * f u) = c * su2Expect V f := fun V c f => by
    unfold su2Expect; simp_rw [mul_assoc, integral_const_mul, mul_div_assoc]
  have hu3 : ∀ u₁ u₂ : SU2,
      su2Expect V₃ (fun u₃ => plaqTrace4 u₀ u₁ u₂ u₃ ^ 2 - 1 / 4) =
        su2Aniso2 r₃ * ((qdot u₂.1 (SU2.qmul (SU2.qconj (vHat V₃)) (u₀ * u₁).1)) ^ 2 - (1 / 4)) := by
    intro u₁ u₂
    have hq1 : qnormSq (u₀ * u₁ * u₂⁻¹).1 = 1 := qnormSq_su2 (u₀ * u₁ * u₂⁻¹)
    have hrew : (fun u₃ : SU2 => plaqTrace4 u₀ u₁ u₂ u₃ ^ 2 - 1 / 4) =
        fun u₃ => (qdot u₃.1 (u₀ * u₁ * u₂⁻¹).1) ^ 2 - (1 / 4) * qnormSq (u₀ * u₁ * u₂⁻¹).1 := by
      funext u₃; rw [plaqTrace4_eq_qdot_u3, hq1, mul_one]
    rw [hrew, su2_vmf_quad_qdot_eq, hq1, mul_one]
    congr 1
    by_cases hr3 : r₃ = 0
    · simp only [← hr₃_def, hr3, ↓reduceIte, vHat]
      have hz : qdot u₂.1 (SU2.qmul (SU2.qconj (fun _ => 0)) (u₀ * u₁).1) = 0 := by
        unfold qdot SU2.qmul SU2.qconj; ring
      rw [hz]; ring
    · simp only [← hr₃_def, hr3, ↓reduceIte]
      have hdot : qdot V₃ (u₀ * u₁ * u₂⁻¹).1 / r₃ =
          qdot u₂.1 (SU2.qmul (SU2.qconj (vHat V₃)) (u₀ * u₁).1) := by
        rw [← plaqTrace4_eq_qdot_u2]
        unfold vHat qdot
        simp only [← hr₃_def, hr3, ↓reduceIte]; field_simp [hr3]
      rw [hdot]
  have hu2 : ∀ u₁ : SU2,
      su2Expect V₂ (fun u₂ => su2Expect V₃ (fun u₃ => plaqTrace4 u₀ u₁ u₂ u₃ ^ 2 - 1 / 4)) =
        su2Aniso2 r₃ * su2Aniso2 r₂ *
          ((if r₃ = 0 then 0 else (qdot u₁.1 (SU2.qmul (SU2.qconj u₀.1) (SU2.qmul (vHat V₃) (vHat V₂)))) ^ 2) -
            (if r₃ = 0 then 0 else 1 / 4)) := by
    intro u₁
    simp_rw [hu3, hstep_pull]
    by_cases hr3 : r₃ = 0
    · simp [hr3, su2Aniso2_zero]
    · simp only [hr3, ↓reduceIte]
      have hqn : qnormSq (SU2.qmul (SU2.qconj (vHat V₃)) (u₀ * u₁).1) = 1 := by
        rw [qnormSq_qmul, qnormSq_qconj, hvHat_norm, qnormSq_su2 (u₀ * u₁), ← hr₃_def]
        simp [hr3]
      have hrew : (fun u₂ : SU2 => qdot u₂.1 (SU2.qmul (SU2.qconj (vHat V₃)) (u₀ * u₁).1) ^ 2 - 1 / 4) =
          fun u₂ => qdot u₂.1 (SU2.qmul (SU2.qconj (vHat V₃)) (u₀ * u₁).1) ^ 2 -
            (1 / 4) * qnormSq (SU2.qmul (SU2.qconj (vHat V₃)) (u₀ * u₁).1) := by
        funext u₂; rw [hqn, mul_one]
      rw [hrew, su2_vmf_quad_qdot_eq, hqn, mul_one, mul_assoc]
      congr 1
      by_cases hr2 : r₂ = 0
      · simp only [← hr₂_def, hr2, ↓reduceIte, vHat]
        have hz : qdot u₁.1 (SU2.qmul (SU2.qconj u₀.1) (SU2.qmul (fun k => if r₃ = 0 then 0 else V₃ k / r₃) (fun _ => 0))) = 0 := by
          unfold qdot SU2.qmul SU2.qconj; ring
        rw [← hr₃_def, hz]; ring
      · simp only [← hr₂_def, hr2, ↓reduceIte]
        have hdot : qdot V₂ (SU2.qmul (SU2.qconj (vHat V₃)) (u₀ * u₁).1) / r₂ =
            qdot u₁.1 (SU2.qmul (SU2.qconj u₀.1) (SU2.qmul (vHat V₃) (vHat V₂))) := by
          rw [← plaqTrace4_eq_qdot_u1]
          have hid : qdot (vHat V₂) (SU2.qmul (SU2.qconj (vHat V₃)) (u₀ * u₁).1) =
              qdot (u₀ * u₁).1 (SU2.qmul (vHat V₃) (vHat V₂)) := by
            unfold qdot SU2.qmul SU2.qconj; ring
          rw [← hid]
          unfold vHat qdot
          simp only [← hr₂_def, hr2, ↓reduceIte]; field_simp [hr2]
        rw [hdot]
  unfold su2Expect3
  simp_rw [hu2, hstep_pull]
  by_cases hr3 : r₃ = 0
  · simp [hr3, su2Aniso2_zero]
  · by_cases hr2 : r₂ = 0
    · simp [hr2, su2Aniso2_zero]
    · by_cases hr1 : r₁ = 0
      · simp only [hr3, ↓reduceIte]
        have hqn : qnormSq (SU2.qmul (SU2.qconj u₀.1) (SU2.qmul (vHat V₃) (vHat V₂))) = 1 := by
          rw [qnormSq_qmul, qnormSq_qconj, qnormSq_su2 u₀, one_mul, qnormSq_qmul, hvHat_norm, hvHat_norm,
            ← hr₃_def, ← hr₂_def]
          simp [hr3, hr2]
        have hrew : (fun u₁ : SU2 => qdot u₁.1 (SU2.qmul (SU2.qconj u₀.1) (SU2.qmul (vHat V₃) (vHat V₂))) ^ 2 - 1 / 4) =
            fun u₁ => qdot u₁.1 (SU2.qmul (SU2.qconj u₀.1) (SU2.qmul (vHat V₃) (vHat V₂))) ^ 2 -
              (1 / 4) * qnormSq (SU2.qmul (SU2.qconj u₀.1) (SU2.qmul (vHat V₃) (vHat V₂))) := by
          funext u₁; rw [hqn, mul_one]
        rw [hrew, su2_vmf_quad_qdot_eq]
        simp [← hr₁_def, hr1, su2Aniso2_zero]
      · simp only [hr3, ↓reduceIte]
        set W₁ : Fin 4 → ℝ := SU2.qmul (SU2.qconj u₀.1) (SU2.qmul (vHat V₃) (vHat V₂))
        have hqn : qnormSq W₁ = 1 := by
          unfold W₁
          rw [qnormSq_qmul, qnormSq_qconj, qnormSq_su2 u₀, one_mul, qnormSq_qmul, hvHat_norm, hvHat_norm,
            ← hr₃_def, ← hr₂_def]
          simp [hr3, hr2]
        have hrew : (fun u₁ : SU2 => qdot u₁.1 W₁ ^ 2 - 1 / 4) =
            fun u₁ => qdot u₁.1 W₁ ^ 2 - (1 / 4) * qnormSq W₁ := by
          funext u₁; rw [hqn, mul_one]
        rw [hrew, su2_vmf_quad_qdot_eq, hqn, mul_one]
        simp only [← hr₁_def, hr1, ↓reduceIte]
        have hx_le : |qdot V₁ W₁ / r₁| ≤ 1 := by
          have hcs := qdot_sq_le V₁ W₁
          rw [hqn, mul_one] at hcs
          have hr2_1 : r₁ ^ 2 = qnormSq V₁ := Real.sq_sqrt (qnormSq_nonneg V₁)
          have hsq : (qdot V₁ W₁ / r₁) ^ 2 ≤ 1 ^ 2 := by
            rw [div_pow, hr2_1, one_pow, div_le_one (by
              have hr1_pos : 0 < r₁ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr1)
              rw [← hr2_1]; positivity)]
            exact hcs
          simpa using sq_le_sq.mp hsq
        have hq34 : |(qdot V₁ W₁ / r₁) ^ 2 - 1 / 4| ≤ 3 / 4 := abs_sq_sub_quarter_le hx_le
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (han_nn r₃ (Real.sqrt_nonneg _)),
          abs_of_nonneg (han_nn r₂ (Real.sqrt_nonneg _)),
          abs_of_nonneg (han_nn r₁ (Real.sqrt_nonneg _))]
        have hprod := mul_le_mul_of_nonneg_left hq34
          (mul_nonneg (mul_nonneg (han_nn r₃ (Real.sqrt_nonneg _)) (han_nn r₂ (Real.sqrt_nonneg _)))
            (han_nn r₁ (Real.sqrt_nonneg _)))
        linarith

private lemma continuous_su2Expect_param (V : Fin 4 → ℝ) {X : Type} [TopologicalSpace X]
    [FirstCountableTopology X] [CompactSpace X] [Nonempty X] {H : X → SU2 → ℝ}
    (hH : Continuous (fun p : X × SU2 => H p.1 p.2)) :
    Continuous (fun x => su2Expect V (H x)) := by
  unfold su2Expect
  refine Continuous.div_const ?_ _
  have hcont : Continuous (fun p : X × SU2 => |H p.1 p.2 * Real.exp (qdot p.2.1 V)|) :=
    (hH.mul ((continuous_qdot_su2 V).comp continuous_snd).rexp).abs
  obtain ⟨p₀, _, hp₀⟩ :=
    isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := X × SU2)) hcont.continuousOn
  refine continuous_of_dominated
    (bound := fun _ : SU2 => |H p₀.1 p₀.2 * Real.exp (qdot p₀.2.1 V)|)
    (fun x => ((hH.comp (continuous_const.prodMk continuous_id)).mul (continuous_qdot_su2 V).rexp).aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs]; exact hp₀ (Set.mem_univ (x, u)))
    (integrable_const (μ := su2Haar) _)
    (Filter.Eventually.of_forall fun u =>
      (hH.comp (continuous_id.prodMk continuous_const)).mul continuous_const)

/-- **Literal 4-Link Plaquette Marginal Perturbation Bound on `SU(2)³` (`literal_plaq_psi_decomp`)**:
For EVERY `β ≥ 0`, `M ≥ 0`, `V₁, V₂, V₃ : Fin 4 → ℝ` with `√(qnormSq V_k) ≤ M * β`,
defining `Ψ(u₀) := su2Expect3 V₁ V₂ V₃ (fun u₁ u₂ u₃ => Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃))`,
there exists a shift vector `h_lin : Fin 4 → ℝ` (independent of `u₀`) with `√(qnormSq h_lin) ≤ plaqS1 β M`
such that for EVERY `u₀ : SU2`:
  `|Ψ u₀ / (c0 β * Real.exp (qdot u₀.1 h_lin)) - 1| ≤ plaqDelta β M`! -/
theorem literal_plaq_psi_decomp {β M : ℝ} (hβ : 0 ≤ β) (hM : 0 ≤ M)
    {V₁ V₂ V₃ : Fin 4 → ℝ}
    (hV₁ : Real.sqrt (qnormSq V₁) ≤ M * β)
    (hV₂ : Real.sqrt (qnormSq V₂) ≤ M * β)
    (hV₃ : Real.sqrt (qnormSq V₃) ≤ M * β)
    (hs1_half : plaqS1 β M ≤ 1 / 2) :
    let h_lin : Fin 4 → ℝ :=
      fun k => (c1 β / c0 β) *
        (SU2.qmul (SU2.qmul (su2MeanVec V₃) (su2MeanVec V₂)) (SU2.qconj (su2MeanVec V₁))) k
    Real.sqrt (qnormSq h_lin) ≤ plaqS1 β M ∧
    ∀ u₀ : SU2,
      |su2Expect3 V₁ V₂ V₃ (fun u₁ u₂ u₃ => Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃)) /
          (c0 β * Real.exp (qdot u₀.1 h_lin)) - 1| ≤ plaqDelta β M := by
  intro h_lin
  set h₁ : Fin 4 → ℝ :=
    SU2.qmul (SU2.qmul (su2MeanVec V₃) (su2MeanVec V₂)) (SU2.qconj (su2MeanVec V₁))
  have hc0_pos : 0 < c0 β := by unfold c0; positivity
  have hc1_nn : 0 ≤ c1 β / c0 β := c1_div_c0_nonneg hβ
  have hnorm_h1 : Real.sqrt (qnormSq h₁) =
      su2Mean (Real.sqrt (qnormSq V₁)) * su2Mean (Real.sqrt (qnormSq V₂)) *
        su2Mean (Real.sqrt (qnormSq V₃)) := (plaq3_linear_expect_eq V₁ V₂ V₃ 1).2
  have hm_le : ∀ V : Fin 4 → ℝ, Real.sqrt (qnormSq V) ≤ M * β →
      su2Mean (Real.sqrt (qnormSq V)) ≤ mUB (M * β) := fun V hV =>
    (su2Mean_le_mUB (Real.sqrt_nonneg _)).trans (mUB_mono (Real.sqrt_nonneg _) hV)
  have hm_nn : ∀ V : Fin 4 → ℝ, 0 ≤ su2Mean (Real.sqrt (qnormSq V)) :=
    fun V => (su2Mean_le_quarter_mul (Real.sqrt_nonneg _)).1
  have hh1_le : Real.sqrt (qnormSq h₁) ≤ (mUB (M * β)) ^ 3 := by
    rw [hnorm_h1, pow_succ, pow_succ, pow_one]
    have h12 := mul_le_mul (hm_le V₁ hV₁) (hm_le V₂ hV₂) (hm_nn V₂) (mUB_nonneg (mul_nonneg hM hβ))
    exact mul_le_mul h12 (hm_le V₃ hV₃) (hm_nn V₃) (mul_nonneg (mUB_nonneg (mul_nonneg hM hβ)) (mUB_nonneg (mul_nonneg hM hβ)))
  have hnorm_lin : Real.sqrt (qnormSq h_lin) ≤ plaqS1 β M := by
    have hq : qnormSq h_lin = (c1 β / c0 β) ^ 2 * qnormSq h₁ := by
      unfold h_lin h₁ qnormSq qdot; ring
    rw [hq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc1_nn]
    unfold plaqS1
    exact mul_le_mul_of_nonneg_left hh1_le hc1_nn
  refine ⟨hnorm_lin, fun u₀ => ?_⟩
  -- Pointwise decomposition of `exp(β x) / c0 β = 1 + (c1/c0) x + (β²/(2 c0))(x² - 1/4) + (β³/(6 c0))(x³ - x/2) + R4`:
  have hE_const : ∀ c : ℝ, su2Expect3 V₁ V₂ V₃ (fun _ _ _ => c) = c := fun c => by
    unfold su2Expect3 su2Expect
    have h1 : ∀ V : Fin 4 → ℝ, (∫ u : SU2, c * Real.exp (qdot u.1 V) ∂su2Haar) / su2Z V = c := fun V => by
      rw [integral_const_mul,
        show (∫ a : SU2, Real.exp (qdot a.1 V) ∂su2Haar) = su2Z V from rfl,
        mul_div_cancel_right₀ c (su2Z_pos_m V).ne']
    simp_rw [h1]
  have hE_const_mul : ∀ (c : ℝ) (F : SU2 → SU2 → SU2 → ℝ),
      su2Expect3 V₁ V₂ V₃ (fun u₁ u₂ u₃ => c * F u₁ u₂ u₃) = c * su2Expect3 V₁ V₂ V₃ F := fun c F => by
    unfold su2Expect3 su2Expect
    have h1 : ∀ (V : Fin 4 → ℝ) (f : SU2 → ℝ),
        (∫ u : SU2, (c * f u) * Real.exp (qdot u.1 V) ∂su2Haar) / su2Z V =
          c * ((∫ u : SU2, f u * Real.exp (qdot u.1 V) ∂su2Haar) / su2Z V) := fun V f => by
      simp_rw [mul_assoc, integral_const_mul, mul_div_assoc]
    simp_rw [h1]
  have hE_add : ∀ (F G : SU2 → SU2 → SU2 → ℝ),
      Continuous (fun p : (SU2 × SU2) × SU2 => F p.1.1 p.1.2 p.2) →
      Continuous (fun p : (SU2 × SU2) × SU2 => G p.1.1 p.1.2 p.2) →
      su2Expect3 V₁ V₂ V₃ (fun u₁ u₂ u₃ => F u₁ u₂ u₃ + G u₁ u₂ u₃) =
        su2Expect3 V₁ V₂ V₃ F + su2Expect3 V₁ V₂ V₃ G := by
    intro F G hFc hGc
    have hadd1 : ∀ (V : Fin 4 → ℝ) (f g : SU2 → ℝ), Continuous f → Continuous g →
        su2Expect V (fun u => f u + g u) = su2Expect V f + su2Expect V g := fun V f g hf hg => by
      unfold su2Expect
      have h1 : Integrable (fun u : SU2 => f u * Real.exp (qdot u.1 V)) su2Haar :=
        (hf.mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h2 : Integrable (fun u : SU2 => g u * Real.exp (qdot u.1 V)) su2Haar :=
        (hg.mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hrew : (fun u : SU2 => (f u + g u) * Real.exp (qdot u.1 V)) =
          fun u => f u * Real.exp (qdot u.1 V) + g u * Real.exp (qdot u.1 V) := by funext u; ring
      rw [hrew, integral_add h1 h2, add_div]
    have hF3_c : Continuous (fun p : SU2 × SU2 => su2Expect V₃ (fun u₃ => F p.1 p.2 u₃)) :=
      continuous_su2Expect_param V₃ (X := SU2 × SU2) (H := fun p u₃ => F p.1 p.2 u₃) hFc
    have hG3_c : Continuous (fun p : SU2 × SU2 => su2Expect V₃ (fun u₃ => G p.1 p.2 u₃)) :=
      continuous_su2Expect_param V₃ (X := SU2 × SU2) (H := fun p u₃ => G p.1 p.2 u₃) hGc
    have hF2_c : Continuous (fun u₁ : SU2 => su2Expect V₂ (fun u₂ => su2Expect V₃ (fun u₃ => F u₁ u₂ u₃))) :=
      continuous_su2Expect_param V₂ (X := SU2) (H := fun u₁ u₂ => su2Expect V₃ (fun u₃ => F u₁ u₂ u₃)) hF3_c
    have hG2_c : Continuous (fun u₁ : SU2 => su2Expect V₂ (fun u₂ => su2Expect V₃ (fun u₃ => G u₁ u₂ u₃))) :=
      continuous_su2Expect_param V₂ (X := SU2) (H := fun u₁ u₂ => su2Expect V₃ (fun u₃ => G u₁ u₂ u₃)) hG3_c
    unfold su2Expect3
    have hstep3 : ∀ u₁ u₂ : SU2,
        su2Expect V₃ (fun u₃ => F u₁ u₂ u₃ + G u₁ u₂ u₃) =
          su2Expect V₃ (fun u₃ => F u₁ u₂ u₃) + su2Expect V₃ (fun u₃ => G u₁ u₂ u₃) := fun u₁ u₂ =>
      hadd1 V₃ _ _
        (hFc.comp ((continuous_const (y := (u₁, u₂))).prodMk continuous_id))
        (hGc.comp ((continuous_const (y := (u₁, u₂))).prodMk continuous_id))
    simp_rw [hstep3]
    have hstep2 : ∀ u₁ : SU2,
        su2Expect V₂ (fun u₂ => su2Expect V₃ (fun u₃ => F u₁ u₂ u₃) + su2Expect V₃ (fun u₃ => G u₁ u₂ u₃)) =
          su2Expect V₂ (fun u₂ => su2Expect V₃ (fun u₃ => F u₁ u₂ u₃)) +
            su2Expect V₂ (fun u₂ => su2Expect V₃ (fun u₃ => G u₁ u₂ u₃)) := fun u₁ =>
      hadd1 V₂ _ _
        (hF3_c.comp ((continuous_const (y := u₁)).prodMk continuous_id))
        (hG3_c.comp ((continuous_const (y := u₁)).prodMk continuous_id))
    simp_rw [hstep2]
    exact hadd1 V₁ _ _ hF2_c hG2_c
  have hE_abs_le : ∀ (F : SU2 → SU2 → SU2 → ℝ) (C : ℝ),
      Continuous (fun p : (SU2 × SU2) × SU2 => F p.1.1 p.1.2 p.2) →
      (∀ u₁ u₂ u₃, |F u₁ u₂ u₃| ≤ C) →
      |su2Expect3 V₁ V₂ V₃ F| ≤ C := by
    intro F C hFc hbd
    have habs1 : ∀ (V : Fin 4 → ℝ) (f : SU2 → ℝ), Continuous f → (∀ u, |f u| ≤ C) →
        |su2Expect V f| ≤ C := fun V f hf hfb => by
      unfold su2Expect
      rw [abs_div, abs_of_pos (su2Z_pos_m V), div_le_iff₀ (su2Z_pos_m V)]
      have hint1 : Integrable (fun u : SU2 => |f u * Real.exp (qdot u.1 V)|) su2Haar :=
        (hf.mul (continuous_qdot_su2 V).rexp).abs.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun u : SU2 => C * Real.exp (qdot u.1 V)) su2Haar :=
        (continuous_const.mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h1 : |∫ u : SU2, f u * Real.exp (qdot u.1 V) ∂su2Haar| ≤
          ∫ u : SU2, |f u * Real.exp (qdot u.1 V)| ∂su2Haar := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := su2Haar) (fun u : SU2 => f u * Real.exp (qdot u.1 V))
      have h2 : (∫ u : SU2, |f u * Real.exp (qdot u.1 V)| ∂su2Haar) ≤
          ∫ u : SU2, C * Real.exp (qdot u.1 V) ∂su2Haar :=
        integral_mono hint1 hint2 fun u => by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (hfb u) (Real.exp_pos _).le
      have h3 : (∫ u : SU2, C * Real.exp (qdot u.1 V) ∂su2Haar) = C * su2Z V :=
        integral_const_mul C (fun u : SU2 => Real.exp (qdot u.1 V))
      linarith
    have hF3_c : Continuous (fun p : SU2 × SU2 => su2Expect V₃ (fun u₃ => F p.1 p.2 u₃)) :=
      continuous_su2Expect_param V₃ (X := SU2 × SU2) (H := fun p u₃ => F p.1 p.2 u₃) hFc
    have hF2_c : Continuous (fun u₁ : SU2 => su2Expect V₂ (fun u₂ => su2Expect V₃ (fun u₃ => F u₁ u₂ u₃))) :=
      continuous_su2Expect_param V₂ (X := SU2) (H := fun u₁ u₂ => su2Expect V₃ (fun u₃ => F u₁ u₂ u₃)) hF3_c
    unfold su2Expect3
    refine habs1 V₁ _ hF2_c fun u₁ =>
      habs1 V₂ _ (hF3_c.comp ((continuous_const (y := u₁)).prodMk continuous_id)) fun u₂ =>
      habs1 V₃ _ (hFc.comp ((continuous_const (y := (u₁, u₂))).prodMk continuous_id)) fun u₃ =>
        hbd u₁ u₂ u₃
  -- Continuity of `plaqTrace4 u₀ u₁ u₂ u₃` on `(SU2 × SU2) × SU2`:
  have htr_cont : Continuous (fun p : (SU2 × SU2) × SU2 => plaqTrace4 u₀ p.1.1 p.1.2 p.2) := by
    have hmul : Continuous (fun p : (SU2 × SU2) × SU2 => u₀ * p.1.1 * p.1.2⁻¹ * p.2⁻¹) :=
      (((continuous_const.mul (continuous_fst.comp continuous_fst)).mul
        (continuous_snd.comp continuous_fst).inv).mul continuous_snd.inv)
    exact (continuous_su2_coord 0).comp hmul
  have htr_le : ∀ u₁ u₂ u₃ : SU2, |plaqTrace4 u₀ u₁ u₂ u₃| ≤ 1 := fun u₁ u₂ u₃ => by
    unfold plaqTrace4 SU2.normTrace
    have hu := (u₀ * u₁ * u₂⁻¹ * u₃⁻¹).2
    have hsq : (u₀ * u₁ * u₂⁻¹ * u₃⁻¹).1 0 ^ 2 ≤ 1 ^ 2 := by
      nlinarith [sq_nonneg ((u₀ * u₁ * u₂⁻¹ * u₃⁻¹).1 1),
        sq_nonneg ((u₀ * u₁ * u₂⁻¹ * u₃⁻¹).1 2),
        sq_nonneg ((u₀ * u₁ * u₂⁻¹ * u₃⁻¹).1 3)]
    simpa using sq_le_sq.mp hsq
  -- Component functions on `SU2³`:
  let g1 : SU2 → SU2 → SU2 → ℝ := fun u₁ u₂ u₃ => (c1 β / c0 β) * plaqTrace4 u₀ u₁ u₂ u₃
  let g2 : SU2 → SU2 → SU2 → ℝ := fun u₁ u₂ u₃ => (β ^ 2 / (2 * c0 β)) * (plaqTrace4 u₀ u₁ u₂ u₃ ^ 2 - 1 / 4)
  let g3 : SU2 → SU2 → SU2 → ℝ := fun u₁ u₂ u₃ => (β ^ 3 / (6 * c0 β)) * (plaqTrace4 u₀ u₁ u₂ u₃ ^ 3 - plaqTrace4 u₀ u₁ u₂ u₃ / 2)
  let g4 : SU2 → SU2 → SU2 → ℝ := fun u₁ u₂ u₃ =>
    (Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃) -
      (1 + β * plaqTrace4 u₀ u₁ u₂ u₃ + (β ^ 2 / 2) * plaqTrace4 u₀ u₁ u₂ u₃ ^ 2 +
        (β ^ 3 / 6) * plaqTrace4 u₀ u₁ u₂ u₃ ^ 3)) / c0 β
  have hg1_c : Continuous (fun p : (SU2 × SU2) × SU2 => g1 p.1.1 p.1.2 p.2) :=
    continuous_const.mul htr_cont
  have hg2_c : Continuous (fun p : (SU2 × SU2) × SU2 => g2 p.1.1 p.1.2 p.2) :=
    continuous_const.mul ((htr_cont.pow 2).sub continuous_const)
  have hg3_c : Continuous (fun p : (SU2 × SU2) × SU2 => g3 p.1.1 p.1.2 p.2) :=
    continuous_const.mul ((htr_cont.pow 3).sub (htr_cont.div_const 2))
  have hg4_c : Continuous (fun p : (SU2 × SU2) × SU2 => g4 p.1.1 p.1.2 p.2) :=
    (((continuous_const.mul htr_cont).rexp).sub
      (((continuous_const.add (continuous_const.mul htr_cont)).add
        (continuous_const.mul (htr_cont.pow 2))).add
        (continuous_const.mul (htr_cont.pow 3)))).div_const _
  have hpt : (fun u₁ u₂ u₃ => (c0 β)⁻¹ * Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃)) =
      fun u₁ u₂ u₃ => (((1 + g1 u₁ u₂ u₃) + g2 u₁ u₂ u₃) + g3 u₁ u₂ u₃) + g4 u₁ u₂ u₃ := by
    funext u₁ u₂ u₃
    have hch := chebyshev_taylor4_id β (plaqTrace4 u₀ u₁ u₂ u₃)
    dsimp only [g1, g2, g3, g4]
    have hc0_ne : c0 β ≠ 0 := hc0_pos.ne'
    unfold c0 at hc0_ne; unfold c0 c1
    field_simp [hc0_ne]; linarith
  set R2 : ℝ := su2Expect3 V₁ V₂ V₃ g2
  set R3 : ℝ := su2Expect3 V₁ V₂ V₃ g3
  set R4 : ℝ := su2Expect3 V₁ V₂ V₃ g4
  have hE_g1 : su2Expect3 V₁ V₂ V₃ g1 = qdot u₀.1 h_lin := by
    unfold g1; rw [hE_const_mul, (plaq3_linear_expect_eq V₁ V₂ V₃ u₀).1]
    unfold h_lin qdot; ring
  have hE_decomp : su2Expect3 V₁ V₂ V₃ (fun u₁ u₂ u₃ => Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃)) / c0 β =
      1 + qdot u₀.1 h_lin + (R2 + R3 + R4) := by
    rw [div_eq_inv_mul, ← hE_const_mul, hpt]
    rw [hE_add _ _ (((continuous_const.add hg1_c).add hg2_c).add hg3_c) hg4_c]
    rw [hE_add _ _ ((continuous_const.add hg1_c).add hg2_c) hg3_c]
    rw [hE_add _ _ (continuous_const.add hg1_c) hg2_c]
    rw [hE_add _ _ continuous_const hg1_c]
    rw [hE_const, hE_g1]; ring
  -- Bound `|qdot u₀.1 h_lin| ≤ plaqS1 β M`, `|R2| ≤ plaqS2 β M`, `|R3| ≤ plaqS3 β M`, `|R4| ≤ plaqR4 β`:
  have ht_le : |qdot u₀.1 h_lin| ≤ plaqS1 β M := by
    have hcs : qdot u₀.1 h_lin ^ 2 ≤ qnormSq h_lin := by
      simpa [qnormSq_su2] using qdot_sq_le u₀.1 h_lin
    have hsq : |qdot u₀.1 h_lin| ≤ Real.sqrt (qnormSq h_lin) :=
      (Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg h_lin)).mpr (by rwa [sq_abs])
    exact hsq.trans hnorm_lin
  have hR2_le : |R2| ≤ plaqS2 β M := by
    unfold R2 g2
    rw [hE_const_mul, abs_mul, abs_of_nonneg (by positivity)]
    have hq := plaq3_quad_expect_le V₁ V₂ V₃ u₀
    have ha_le : ∀ V : Fin 4 → ℝ, Real.sqrt (qnormSq V) ≤ M * β →
        su2Aniso2 (Real.sqrt (qnormSq V)) ≤ M2UB (M * β) := fun V hV =>
      (su2Aniso2_le_M2UB (Real.sqrt_nonneg _)).trans (M2UB_mono (Real.sqrt_nonneg _) hV)
    have ha_nn : ∀ V : Fin 4 → ℝ, 0 ≤ su2Aniso2 (Real.sqrt (qnormSq V)) :=
      fun V => su2Aniso2_nonneg_all (Real.sqrt_nonneg _)
    have hprod : su2Aniso2 (Real.sqrt (qnormSq V₁)) * su2Aniso2 (Real.sqrt (qnormSq V₂)) *
        su2Aniso2 (Real.sqrt (qnormSq V₃)) ≤ (M2UB (M * β)) ^ 3 := by
      rw [pow_succ, pow_succ, pow_one]
      have h12 := mul_le_mul (ha_le V₁ hV₁) (ha_le V₂ hV₂) (ha_nn V₂) M2UB_nonneg
      exact mul_le_mul h12 (ha_le V₃ hV₃) (ha_nn V₃) (mul_nonneg M2UB_nonneg M2UB_nonneg)
    unfold plaqS2
    calc (β ^ 2 / (2 * c0 β)) * |su2Expect3 V₁ V₂ V₃ (fun u₁ u₂ u₃ => plaqTrace4 u₀ u₁ u₂ u₃ ^ 2 - 1 / 4)|
        ≤ (β ^ 2 / (2 * c0 β)) * ((3 / 4 : ℝ) * su2Aniso2 (Real.sqrt (qnormSq V₁)) *
            su2Aniso2 (Real.sqrt (qnormSq V₂)) * su2Aniso2 (Real.sqrt (qnormSq V₃))) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ ≤ (β ^ 2 / (2 * c0 β)) * ((3 / 4 : ℝ) * (M2UB (M * β)) ^ 3) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 3 / 4 by norm_num)]
      _ = (β ^ 2 / (2 * c0 β)) * (M2UB (M * β)) ^ 3 * (3 / 4) := by ring
  have hR3_le : |R3| ≤ plaqS3 β M := by
    refine hE_abs_le g3 (plaqS3 β M) hg3_c fun u₁ u₂ u₃ => ?_
    dsimp only [g3]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hcb := abs_cube_sub_half_le (htr_le u₁ u₂ u₃)
    unfold plaqS3
    calc (β ^ 3 / (6 * c0 β)) * |plaqTrace4 u₀ u₁ u₂ u₃ ^ 3 - plaqTrace4 u₀ u₁ u₂ u₃ / 2|
        ≤ (β ^ 3 / (6 * c0 β)) * (1 / 2) := mul_le_mul_of_nonneg_left hcb (by positivity)
      _ = β ^ 3 / (12 * c0 β) := by ring
  have hR4_le : |R4| ≤ plaqR4 β := by
    refine hE_abs_le g4 (plaqR4 β) hg4_c fun u₁ u₂ u₃ => ?_
    dsimp only [g4]
    rw [abs_div, abs_of_pos hc0_pos]
    have hr4 := exp_mul_taylor4_remainder hβ (htr_le u₁ u₂ u₃)
    unfold plaqR4
    calc |Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃) -
            (1 + β * plaqTrace4 u₀ u₁ u₂ u₃ + (β ^ 2 / 2) * plaqTrace4 u₀ u₁ u₂ u₃ ^ 2 +
              (β ^ 3 / 6) * plaqTrace4 u₀ u₁ u₂ u₃ ^ 3)| / c0 β
        ≤ ((β ^ 4 / 24) * Real.exp β) / c0 β := div_le_div_of_nonneg_right hr4 hc0_pos.le
      _ = (β ^ 4 / (24 * c0 β)) * Real.exp β := by ring
  -- Combine via `vmf_absorption_perturbation_le`:
  have hrew : su2Expect3 V₁ V₂ V₃ (fun u₁ u₂ u₃ => Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃)) /
        (c0 β * Real.exp (qdot u₀.1 h_lin)) - 1 =
      (1 + qdot u₀.1 h_lin + (R2 + R3 + R4)) * Real.exp (-(qdot u₀.1 h_lin)) - 1 := by
    rw [div_mul_eq_div_div, hE_decomp, div_eq_mul_inv, Real.exp_neg]
  rw [hrew]
  refine (vmf_absorption_perturbation_le ht_le hs1_half).trans ?_
  unfold plaqDelta
  have hRsum : |R2 + R3 + R4| ≤ plaqS2 β M + plaqS3 β M + plaqR4 β := by
    calc |R2 + R3 + R4| ≤ |R2 + R3| + |R4| := abs_add_le _ _
      _ ≤ |R2| + |R3| + |R4| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ plaqS2 β M + plaqS3 β M + plaqR4 β := add_le_add (add_le_add hR2_le hR3_le) hR4_le
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hRsum (Real.exp_pos _).le)

/-- **Literal `SU(2)` vMF Probability Measure (`su2VmfMeasure V`)**:
the exact probability measure `dμ_V(u) = (exp ⟨u, V⟩ / su2Z V) dμ_Haar(u)` on `YMMassGap.SU2`. -/
def su2VmfMeasure (V : Fin 4 → ℝ) : Measure SU2 :=
  su2Haar.withDensity (fun u => ENNReal.ofReal (Real.exp (qdot u.1 V) / su2Z V))

instance su2VmfMeasure_isProb (V : Fin 4 → ℝ) : IsProbabilityMeasure (su2VmfMeasure V) := by
  constructor
  unfold su2VmfMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun u : SU2 => Real.exp (qdot u.1 V) / su2Z V) su2Haar :=
    (((continuous_qdot_su2 V).rexp).div_const _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun u => div_nonneg (Real.exp_pos _).le (su2Z_pos_m V).le)]
  rw [integral_div, show (∫ u : SU2, Real.exp (qdot u.1 V) ∂su2Haar) = su2Z V from rfl,
    div_self (su2Z_pos_m V).ne', ENNReal.ofReal_one]

/-- Exact integral identity `∫ f d(su2VmfMeasure V) = su2Expect V f` for every `f : SU2 → ℝ`. -/
theorem integral_su2VmfMeasure (V : Fin 4 → ℝ) (f : SU2 → ℝ) :
    ∫ u : SU2, f u ∂(su2VmfMeasure V) = su2Expect V f := by
  unfold su2VmfMeasure su2Expect
  rw [integral_withDensity_eq_integral_toReal_smul
    ((((continuous_qdot_su2 V).rexp).div_const _).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (su2Z_pos_m V).le), smul_eq_mul]
  rw [← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)

/-- **Literal 4-Link Plaquette Marginal Density-Ratio Theorem (`literal_plaq_marginal_ratio_le`)**:
For EVERY `β ≥ 0`, `M ≥ 0` with `plaqS1 β M ≤ 1/2` and `plaqDelta β M < 1`, and EVERY
external staples `V₀, V₁, V₂, V₃ : Fin 4 → ℝ` with `‖V₁‖, ‖V₂‖, ‖V₃‖ ≤ M β`, letting
`Ψ(u₀) := su2Expect3 V₁ V₂ V₃ (fun u₁ u₂ u₃ => exp (β * plaqTrace4 u₀ u₁ u₂ u₃))`,
`V_eff := V₀ + h_lin`, and `W(u₀) := Ψ u₀ / (c0 β * exp (qdot u₀.1 h_lin))`,
the normalized density `r(u₀) := W u₀ / ∫ W d(su2VmfMeasure V_eff)` satisfies:
1. `0 < ∫ W d(su2VmfMeasure V_eff)`, `∀ u₀, 0 < r u₀`, `∫ r d(su2VmfMeasure V_eff) = 1`;
2. `∀ u₀, |r u₀ - 1| ≤ plaqEps β M`;
3. For EVERY continuous `f : SU2 → ℝ`, the exact 4-link plaquette marginal expectation of `f(u₀)` equals
   `∫ u₀, r u₀ * f u₀ ∂(su2VmfMeasure V_eff)`! -/
theorem literal_plaq_marginal_ratio_le {β M : ℝ} (hβ : 0 ≤ β) (hM : 0 ≤ M)
    {V₀ V₁ V₂ V₃ : Fin 4 → ℝ}
    (hV₁ : Real.sqrt (qnormSq V₁) ≤ M * β)
    (hV₂ : Real.sqrt (qnormSq V₂) ≤ M * β)
    (hV₃ : Real.sqrt (qnormSq V₃) ≤ M * β)
    (hs1_half : plaqS1 β M ≤ 1 / 2)
    (hdelta_lt : plaqDelta β M < 1) :
    let h_lin : Fin 4 → ℝ :=
      fun k => (c1 β / c0 β) *
        (SU2.qmul (SU2.qmul (su2MeanVec V₃) (su2MeanVec V₂)) (SU2.qconj (su2MeanVec V₁))) k
    let Veff : Fin 4 → ℝ := fun k => V₀ k + h_lin k
    let Ψ : SU2 → ℝ := fun u₀ =>
      su2Expect3 V₁ V₂ V₃ (fun u₁ u₂ u₃ => Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃))
    let W : SU2 → ℝ := fun u₀ => Ψ u₀ / (c0 β * Real.exp (qdot u₀.1 h_lin))
    let Z_W : ℝ := ∫ u₀, W u₀ ∂(su2VmfMeasure Veff)
    let r : SU2 → ℝ := fun u₀ => W u₀ / Z_W
    Real.sqrt (qnormSq h_lin) ≤ plaqS1 β M ∧
    0 < Z_W ∧
    (∀ u₀, 0 < r u₀) ∧
    (∫ u₀, r u₀ ∂(su2VmfMeasure Veff) = 1) ∧
    (∀ u₀, |r u₀ - 1| ≤ plaqEps β M) ∧
    (Continuous r) ∧
    (∀ f : SU2 → ℝ, Continuous f →
      (∫ u₀ : SU2, f u₀ * Ψ u₀ * Real.exp (qdot u₀.1 V₀) ∂su2Haar) /
        (∫ u₀ : SU2, Ψ u₀ * Real.exp (qdot u₀.1 V₀) ∂su2Haar) =
      ∫ u₀ : SU2, r u₀ * f u₀ ∂(su2VmfMeasure Veff)) := by
  intro h_lin Veff Ψ W Z_W r
  obtain ⟨hnorm_lin, hW_bd⟩ := literal_plaq_psi_decomp hβ hM hV₁ hV₂ hV₃ hs1_half
  have hc0_pos : 0 < c0 β := by unfold c0; positivity
  have hdelta_nn : 0 ≤ plaqDelta β M := by
    unfold plaqDelta plaqS2 plaqS3 plaqR4
    have hM2 : 0 ≤ M2UB (M * β) := M2UB_nonneg
    positivity
  have hΨ_cont : Continuous Ψ := by
    have h4 : Continuous (fun p : ((SU2 × SU2) × SU2) × SU2 =>
        Real.exp (β * plaqTrace4 p.1.1.1 p.1.1.2 p.1.2 p.2)) := by
      have hmul : Continuous (fun p : ((SU2 × SU2) × SU2) × SU2 =>
          p.1.1.1 * p.1.1.2 * p.1.2⁻¹ * p.2⁻¹) :=
        ((((continuous_fst.comp (continuous_fst.comp continuous_fst)).mul
          (continuous_snd.comp (continuous_fst.comp continuous_fst))).mul
          (continuous_snd.comp continuous_fst).inv).mul continuous_snd.inv)
      exact (continuous_const.mul ((continuous_su2_coord 0).comp hmul)).rexp
    have h3 : Continuous (fun p : (SU2 × SU2) × SU2 =>
        su2Expect V₃ (fun u₃ => Real.exp (β * plaqTrace4 p.1.1 p.1.2 p.2 u₃))) :=
      continuous_su2Expect_param V₃ (X := (SU2 × SU2) × SU2) h4
    have h2 : Continuous (fun p : SU2 × SU2 =>
        su2Expect V₂ (fun u₂ => su2Expect V₃ (fun u₃ => Real.exp (β * plaqTrace4 p.1 p.2 u₂ u₃)))) :=
      continuous_su2Expect_param V₂ (X := SU2 × SU2) h3
    exact continuous_su2Expect_param V₁ (X := SU2) h2
  have hW_cont : Continuous W :=
    hΨ_cont.div (continuous_const.mul (continuous_qdot_su2 h_lin).rexp)
      (fun u₀ => (mul_pos hc0_pos (Real.exp_pos _)).ne')
  have hW_int : Integrable W (su2VmfMeasure Veff) :=
    hW_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨hZ_pos, hr_pos, hr_bd⟩ := normalized_density_ratio_le hdelta_nn hdelta_lt hW_int hW_bd
  have hr_one : ∫ u₀, r u₀ ∂(su2VmfMeasure Veff) = 1 := by
    unfold r; rw [integral_div, div_self hZ_pos.ne']
  have hr_cont : Continuous r := hW_cont.div_const Z_W
  refine ⟨hnorm_lin, hZ_pos, hr_pos, hr_one, hr_bd, hr_cont, fun f _hf => ?_⟩
  -- Exact marginal expectation identity:
  have hqadd : ∀ u₀ : SU2, qdot u₀.1 Veff = qdot u₀.1 V₀ + qdot u₀.1 h_lin := fun u₀ => by
    unfold Veff qdot; ring
  have hΨ_eq : ∀ u₀ : SU2, Ψ u₀ * Real.exp (qdot u₀.1 V₀) =
      c0 β * (W u₀ * Real.exp (qdot u₀.1 Veff)) := fun u₀ => by
    unfold W
    rw [hqadd u₀, Real.exp_add]
    have hne : c0 β * Real.exp (qdot u₀.1 h_lin) ≠ 0 := (mul_pos hc0_pos (Real.exp_pos _)).ne'
    field_simp [hne]
  have hnum : (∫ u₀ : SU2, f u₀ * Ψ u₀ * Real.exp (qdot u₀.1 V₀) ∂su2Haar) =
      c0 β * su2Z Veff * Z_W * ∫ u₀ : SU2, r u₀ * f u₀ ∂(su2VmfMeasure Veff) := by
    rw [integral_su2VmfMeasure Veff (fun u₀ => r u₀ * f u₀)]
    unfold su2Expect r
    have hpull : (∫ u₀ : SU2, W u₀ / Z_W * f u₀ * Real.exp (qdot u₀.1 Veff) ∂su2Haar) =
        (∫ u₀ : SU2, f u₀ * W u₀ * Real.exp (qdot u₀.1 Veff) ∂su2Haar) / Z_W := by
      rw [← integral_div]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u₀ => by ring)
    rw [hpull]
    have hrew : (∫ u₀ : SU2, f u₀ * Ψ u₀ * Real.exp (qdot u₀.1 V₀) ∂su2Haar) =
        c0 β * ∫ u₀ : SU2, f u₀ * W u₀ * Real.exp (qdot u₀.1 Veff) ∂su2Haar := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u₀ => by
        dsimp only; rw [mul_assoc (f u₀), hΨ_eq u₀]; ring)
    rw [hrew]
    field_simp [(su2Z_pos_m Veff).ne', hZ_pos.ne']
    rw [mul_div_cancel_right₀ _ hZ_pos.ne']
  have hden : (∫ u₀ : SU2, Ψ u₀ * Real.exp (qdot u₀.1 V₀) ∂su2Haar) =
      c0 β * su2Z Veff * Z_W := by
    have hZeq : Z_W = (∫ u₀ : SU2, W u₀ * Real.exp (qdot u₀.1 Veff) ∂su2Haar) / su2Z Veff :=
      integral_su2VmfMeasure Veff W
    have hrew : (∫ u₀ : SU2, Ψ u₀ * Real.exp (qdot u₀.1 V₀) ∂su2Haar) =
        c0 β * ∫ u₀ : SU2, W u₀ * Real.exp (qdot u₀.1 Veff) ∂su2Haar := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u₀ => by dsimp only; exact hΨ_eq u₀)
    rw [hrew, hZeq]
    field_simp [(su2Z_pos_m Veff).ne']
  rw [hnum, hden]
  have hden_ne : c0 β * su2Z Veff * Z_W ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc0_pos.ne' (su2Z_pos_m Veff).ne') hZ_pos.ne'
  rw [mul_div_cancel_left₀ _ hden_ne]

end Plaq3Marginal

end Results.YMLiteral4DSU2
