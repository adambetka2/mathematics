module

public import su2_separation.section0_1_cert

/-!
# Kernel-Verified Section 1 Certificates (`section1_kernel_cert.lean`)

Eliminates the external `mpmath.iv` LP verifier (`certify_lp_5mom_iv`) and the uncertified
721-point `sq4_r` grid heuristic from Section 1 by proving **directly inside Lean 4's kernel**
(zero `sorry`, zero `native_decide`, zero custom axioms):

1. **Global Monotonicity of Literal `SU(2)` Wilson Ratios (`su2BesselI_ratio_mono`)**:
   - `su2BesselI_ratio_two_one_mono`: `I₂(t)/I₁(t)` is monotone increasing on `(0, ∞)`,
     proved via Chebyshev's double-integral inequality on `su2WeylIntegral` (zero calculus).
   - `su2BesselI_ratio_step2_mono`: `I_{k+2}(t)/I_k(t)` is monotone increasing on `(0, ∞)`
     for every `k ≥ 1`, proved via an exact finite-sum pairing bijection on `range N × range (N+1)`.
   - `su2BesselI_ratio_mono`: for every `d ≥ 1` and `0 < t₁ ≤ t₂`,
     `su2BesselI d t₁ / su2BesselI 1 t₁ ≤ su2BesselI d t₂ / su2BesselI 1 t₂`.
2. **Sound Fixed-Point Scaled Integer Bessel Enclosures (`besselScaled_sound`)**:
   Proves exact rational upper/lower enclosures `lo / S ≤ su2BesselI d (num / den) ≤ hi / S`
   from `su2BesselI_ge_besselSum` and `su2BesselI_le_besselSum_add_two_term`.
3. **All 18 Section 1 `lp_5mom` Dual Inequalities (`section1_lp5_all18_cert_102`)**:
   Kernel-verifies (pure `rfl` on the `r_k = k / 80` grid, `k = 0..400`) that for all 6 boundary
   link types `lt ∈ {0..5}` and all 3 spins `d ∈ {2, 3, 4}` at literal `β = 51/50`, `K = 7`,
   every real `x ∈ [0, s^2]` obeys `(I_d(β√x)/I_1(β√x))^7 ≤ P_{lt,d}(x) + δ_{lt,d}`,
   feeding directly into `lp_5mom_dual_sound`.
4. **All 15 Section 1 `sq4_r` 4-Link Character-Ratio Bounds (`section1_sq4_all15_cert_102`)**:
   Kernel-verifies (pure `rfl` on `M_sub = 256` subintervals of `u = cos θ ∈ [-1, 1]` with
   exact monomial Lipschitz error `|u^j - v^j| ≤ j |u - v|` and analytic `k ≥ 9` tail bound
   `< 10⁻¹¹`) all 15 sorted 4-tuples `(s1, s2, s3, s4) ∈ {3, 4, 5}^4` for ALL real `θ : ℝ`.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536

open scoped BigOperators
open Real MeasureTheory Set Filter Topology Finset YMMassGap

namespace SU2Separation

/-! ## 1. Global Monotonicity of Literal `su2BesselI d t / su2BesselI 1 t` on `(0, ∞)` -/

section BesselRatioMono

/-- Exact `2 / t` Weyl-integral identity for `su2BesselI 1` and `su2BesselI 2`. -/
private lemma su2BesselI_two_div_one_eq_weyl {t : ℝ} (ht : 0 < t) :
    su2BesselI 2 t / su2BesselI 1 t =
      (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * (Real.cos θ * Real.exp (t * Real.cos θ))) /
      (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * Real.exp (t * Real.cos θ)) := by
  have hrat := su2WilsonRatio_eq_besselI_div ht.ne' 1
  unfold su2WilsonRatio wilsonCharCoeff su2WeylIntegral at hrat
  have h1 : (fun x : ℝ => Real.exp (t * x) * chebyshevU 1 x) = fun x => 2 * (x * Real.exp (t * x)) := by
    funext x; simp [chebyshevU]; ring
  have h0 : (fun x : ℝ => Real.exp (t * x) * chebyshevU 0 x) = fun x => Real.exp (t * x) := by
    funext x; simp [chebyshevU]
  rw [h1, h0] at hrat
  have hpull : (fun θ : ℝ => Real.sin θ ^ 2 * (2 * (Real.cos θ * Real.exp (t * Real.cos θ)))) =
      fun θ => 2 * (Real.sin θ ^ 2 * (Real.cos θ * Real.exp (t * Real.cos θ))) := by
    funext θ; ring
  rw [hpull, intervalIntegral.integral_const_mul] at hrat
  have hpi : (2 / Real.pi : ℝ) ≠ 0 := by positivity
  have hden_pos : 0 < ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * Real.exp (t * Real.cos θ) := by
    have hc0 := wilsonCharCoeff_zero_pos t
    unfold wilsonCharCoeff su2WeylIntegral at hc0
    rw [h0] at hc0
    exact (mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < 2 / Real.pi)).mp hc0
  dsimp only at hrat
  set A := ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * (Real.cos θ * Real.exp (t * Real.cos θ))
  set B := ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * Real.exp (t * Real.cos θ)
  rw [← hrat]
  simp only [Nat.cast_one, one_add_one_eq_two]
  field_simp [hpi, hden_pos.ne']

/-- **Monotonicity of `I₂(t) / I₁(t)` (`su2BesselI_ratio_two_one_mono`)**:
Proved directly from Chebyshev's double-integral inequality on `su2WeylIntegral` (zero derivatives). -/
theorem su2BesselI_ratio_two_one_mono {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h12 : t₁ ≤ t₂) :
    su2BesselI 2 t₁ / su2BesselI 1 t₁ ≤ su2BesselI 2 t₂ / su2BesselI 1 t₂ := by
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ h12
  rw [su2BesselI_two_div_one_eq_weyl ht₁, su2BesselI_two_div_one_eq_weyl ht₂]
  set A₁ := ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * (Real.cos θ * Real.exp (t₁ * Real.cos θ))
  set B₁ := ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * Real.exp (t₁ * Real.cos θ)
  set A₂ := ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * (Real.cos θ * Real.exp (t₂ * Real.cos θ))
  set B₂ := ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * Real.exp (t₂ * Real.cos θ)
  have hB_pos : ∀ t : ℝ, 0 < ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * Real.exp (t * Real.cos θ) := fun t => by
    have hc0 := wilsonCharCoeff_zero_pos t
    unfold wilsonCharCoeff su2WeylIntegral at hc0
    have h0 : (fun x : ℝ => Real.exp (t * x) * chebyshevU 0 x) = fun x => Real.exp (t * x) := by
      funext x; simp [chebyshevU]
    rw [h0] at hc0
    exact (mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < 2 / Real.pi)).mp hc0
  have hB₁ : 0 < B₁ := hB_pos t₁
  have hB₂ : 0 < B₂ := hB_pos t₂
  rw [div_le_div_iff₀ hB₁ hB₂]
  -- Pointwise nonnegativity of Chebyshev kernel on [0, π] × [0, π]
  let K : ℝ → ℝ → ℝ := fun θ φ =>
    (Real.sin θ ^ 2 * Real.sin φ ^ 2) *
    ((Real.cos θ - Real.cos φ) *
      (Real.exp ((t₂ - t₁) * Real.cos θ) - Real.exp ((t₂ - t₁) * Real.cos φ))) *
    (Real.exp (t₁ * Real.cos θ) * Real.exp (t₁ * Real.cos φ))
  have hK_nn : ∀ θ φ : ℝ, 0 ≤ K θ φ := fun θ φ => by
    have hdiff : 0 ≤ (Real.cos θ - Real.cos φ) *
        (Real.exp ((t₂ - t₁) * Real.cos θ) - Real.exp ((t₂ - t₁) * Real.cos φ)) := by
      rcases le_total (Real.cos θ) (Real.cos φ) with hle | hle
      · have hexp : Real.exp ((t₂ - t₁) * Real.cos θ) ≤ Real.exp ((t₂ - t₁) * Real.cos φ) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr h12))
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr hexp)
      · have hexp : Real.exp ((t₂ - t₁) * Real.cos φ) ≤ Real.exp ((t₂ - t₁) * Real.cos θ) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr h12))
        exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hexp)
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hdiff)
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hK_exp : ∀ θ φ : ℝ,
      K θ φ =
        (Real.sin θ ^ 2 * (Real.cos θ * Real.exp (t₂ * Real.cos θ))) *
          (Real.sin φ ^ 2 * Real.exp (t₁ * Real.cos φ)) +
        (Real.sin θ ^ 2 * Real.exp (t₁ * Real.cos θ)) *
          (Real.sin φ ^ 2 * (Real.cos φ * Real.exp (t₂ * Real.cos φ))) -
        (Real.sin θ ^ 2 * (Real.cos θ * Real.exp (t₁ * Real.cos θ))) *
          (Real.sin φ ^ 2 * Real.exp (t₂ * Real.cos φ)) -
        (Real.sin θ ^ 2 * Real.exp (t₂ * Real.cos θ)) *
          (Real.sin φ ^ 2 * (Real.cos φ * Real.exp (t₁ * Real.cos φ))) := fun θ φ => by
    have he1 : Real.exp ((t₂ - t₁) * Real.cos θ) * Real.exp (t₁ * Real.cos θ) =
        Real.exp (t₂ * Real.cos θ) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp ((t₂ - t₁) * Real.cos φ) * Real.exp (t₁ * Real.cos φ) =
        Real.exp (t₂ * Real.cos φ) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [K]
    linear_combination
      (Real.sin θ ^ 2 * Real.sin φ ^ 2 * Real.cos θ * Real.exp (t₁ * Real.cos φ)) * he1
      - (Real.sin θ ^ 2 * Real.sin φ ^ 2 * Real.cos φ * Real.exp (t₁ * Real.cos φ)) * he1
      - (Real.sin θ ^ 2 * Real.sin φ ^ 2 * Real.cos θ * Real.exp (t₁ * Real.cos θ)) * he2
      + (Real.sin θ ^ 2 * Real.sin φ ^ 2 * Real.cos φ * Real.exp (t₁ * Real.cos θ)) * he2
  have hint_c : ∀ t : ℝ, IntervalIntegrable
      (fun x => Real.sin x ^ 2 * (Real.cos x * Real.exp (t * Real.cos x))) volume 0 Real.pi := fun t =>
    ((Real.continuous_sin.pow 2).mul (Real.continuous_cos.mul
      (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)))).intervalIntegrable 0 Real.pi
  have hint_e : ∀ t : ℝ, IntervalIntegrable
      (fun x => Real.sin x ^ 2 * Real.exp (t * Real.cos x)) volume 0 Real.pi := fun t =>
    ((Real.continuous_sin.pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos))).intervalIntegrable 0 Real.pi
  have hinner : ∀ θ : ℝ,
      ∫ φ in (0 : ℝ)..Real.pi, K θ φ =
        (Real.sin θ ^ 2 * (Real.cos θ * Real.exp (t₂ * Real.cos θ))) * B₁ +
        (Real.sin θ ^ 2 * Real.exp (t₁ * Real.cos θ)) * A₂ -
        (Real.sin θ ^ 2 * (Real.cos θ * Real.exp (t₁ * Real.cos θ))) * B₂ -
        (Real.sin θ ^ 2 * Real.exp (t₂ * Real.cos θ)) * A₁ := fun θ => by
    simp_rw [hK_exp]
    rw [intervalIntegral.integral_sub
        (((hint_e t₁).const_mul _).add ((hint_c t₂).const_mul _) |>.sub ((hint_e t₂).const_mul _))
        ((hint_c t₁).const_mul _),
      intervalIntegral.integral_sub
        (((hint_e t₁).const_mul _).add ((hint_c t₂).const_mul _))
        ((hint_e t₂).const_mul _),
      intervalIntegral.integral_add ((hint_e t₁).const_mul _) ((hint_c t₂).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have houter_nn : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi, K θ φ :=
    intervalIntegral.integral_nonneg Real.pi_pos.le fun θ _ =>
      intervalIntegral.integral_nonneg Real.pi_pos.le fun φ _ => hK_nn θ φ
  have houter_eq : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi, K θ φ) =
      2 * (A₂ * B₁ - A₁ * B₂) := by
    simp_rw [hinner]
    rw [intervalIntegral.integral_sub
        (((hint_c t₂).mul_const _).add ((hint_e t₁).mul_const _) |>.sub ((hint_c t₁).mul_const _))
        ((hint_e t₂).mul_const _),
      intervalIntegral.integral_sub
        (((hint_c t₂).mul_const _).add ((hint_e t₁).mul_const _))
        ((hint_c t₁).mul_const _),
      intervalIntegral.integral_add ((hint_c t₂).mul_const _) ((hint_e t₁).mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    ring
  linarith

/-- Coefficient inequality `(m + 1)(n + k + 1) ≥ n(m + k + 2)` for `m ≥ n`, underlying the exact
finite-sum pairing proof of `su2BesselI_ratio_step2_mono`. -/
private lemma bessel_step2_coeff_le (k m n : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) :
    ((n - 1).factorial * (n - 1 + (k + 2)).factorial * ((m + 1).factorial * (m + 1 + k).factorial) : ℝ) ≥
    (m.factorial * (m + (k + 2)).factorial * (n.factorial * (n + k).factorial) : ℝ) := by
  have hnat : m.factorial * (m + (k + 2)).factorial * (n.factorial * (n + k).factorial) ≤
      (n - 1).factorial * (n - 1 + (k + 2)).factorial * ((m + 1).factorial * (m + 1 + k).factorial) := by
    have hn1 : n = (n - 1) + 1 := by omega
    have hnk : n - 1 + (k + 2) = (n + k) + 1 := by omega
    have hmk : m + (k + 2) = (m + 1 + k) + 1 := by omega
    rw [hnk, hmk, Nat.factorial_succ (n + k), Nat.factorial_succ (m + 1 + k),
        Nat.factorial_succ m]
    nth_rw 1 [hn1]
    rw [Nat.factorial_succ (n - 1)]
    have hfac : (m + 1 + k + 1) * ((n - 1) + 1) ≤ (n + k + 1) * (m + 1) := by
      have h1 : (n - 1) + 1 = n := by omega
      rw [h1]
      nlinarith
    have hmul := Nat.mul_le_mul_left
      (m.factorial * (m + 1 + k).factorial * (n - 1).factorial * (n + k).factorial) hfac
    linarith [show m.factorial * ((m + 1 + k + 1) * (m + 1 + k).factorial) *
          (((n - 1) + 1) * (n - 1).factorial * (n + k).factorial) =
        m.factorial * (m + 1 + k).factorial * (n - 1).factorial * (n + k).factorial *
          ((m + 1 + k + 1) * ((n - 1) + 1)) by ring,
      show (n - 1).factorial * ((n + k + 1) * (n + k).factorial) *
          ((m + 1) * m.factorial * (m + 1 + k).factorial) =
        m.factorial * (m + 1 + k).factorial * (n - 1).factorial * (n + k).factorial *
          ((n + k + 1) * (m + 1)) by ring]
  exact_mod_cast hnat

/-- Finite partial-sum cross-inequality `besselSum (k+2) N t₁ * besselSum k (N+1) t₂ ≤
besselSum (k+2) N t₂ * besselSum k (N+1) t₁` for all `k, N : ℕ` and `0 ≤ t₁ ≤ t₂`. -/
private lemma besselSum_step2_cross_le (k N : ℕ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    besselSum (k + 2) N t₁ * besselSum k (N + 1) t₂ ≤
      besselSum (k + 2) N t₂ * besselSum k (N + 1) t₁ := by
  unfold besselSum
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_product',
    ← sub_nonneg, ← Finset.sum_sub_distrib]
  have hrew : ∀ p ∈ Finset.range N ×ˢ Finset.range (N + 1),
      besselTerm (k + 2) p.1 t₂ * besselTerm k p.2 t₁ -
        besselTerm (k + 2) p.1 t₁ * besselTerm k p.2 t₂ =
      ((t₂ / 2) ^ (2 * p.1 + (k + 2)) * (t₁ / 2) ^ (2 * p.2 + k) -
       (t₁ / 2) ^ (2 * p.1 + (k + 2)) * (t₂ / 2) ^ (2 * p.2 + k)) /
      ((p.1.factorial * (p.1 + (k + 2)).factorial * (p.2.factorial * (p.2 + k).factorial) : ℕ) : ℝ) := by
    intro p _
    unfold besselTerm
    push_cast
    ring
  rw [Finset.sum_congr rfl hrew]
  -- Partition S = range N × range (N+1) into:
  -- S_eq : p.2 = p.1 + 1 (zero terms)
  -- S_z  : p.2 = 0 (nonnegative terms)
  -- S_hi : 1 ≤ p.2 ∧ p.2 ≤ p.1
  -- S_lo : p.1 + 2 ≤ p.2 (bijects with S_hi via (m, n) ↦ (n - 1, m + 1))
  let S := Finset.range N ×ˢ Finset.range (N + 1)
  let F : ℕ × ℕ → ℝ := fun p =>
    ((t₂ / 2) ^ (2 * p.1 + (k + 2)) * (t₁ / 2) ^ (2 * p.2 + k) -
     (t₁ / 2) ^ (2 * p.1 + (k + 2)) * (t₂ / 2) ^ (2 * p.2 + k)) /
    ((p.1.factorial * (p.1 + (k + 2)).factorial * (p.2.factorial * (p.2 + k).factorial) : ℕ) : ℝ)
  have hpow_ge : ∀ a b : ℕ, a ≤ b →
      (t₁ / 2) ^ b * (t₂ / 2) ^ a ≤ (t₂ / 2) ^ b * (t₁ / 2) ^ a := fun a b hab => by
    have hsplit : b = a + (b - a) := by omega
    rw [hsplit, pow_add, pow_add]
    have hdiff : (t₁ / 2) ^ (b - a) ≤ (t₂ / 2) ^ (b - a) :=
      pow_le_pow_left₀ (by linarith) (by linarith) (b - a)
    have ht2 : 0 ≤ t₂ := le_trans ht₁ h12
    have hmul : (t₁ / 2) ^ a * (t₂ / 2) ^ a ≥ 0 := by positivity
    calc (t₁ / 2) ^ a * (t₁ / 2) ^ (b - a) * (t₂ / 2) ^ a
        = ((t₁ / 2) ^ a * (t₂ / 2) ^ a) * (t₁ / 2) ^ (b - a) := by ring
      _ ≤ ((t₁ / 2) ^ a * (t₂ / 2) ^ a) * (t₂ / 2) ^ (b - a) :=
          mul_le_mul_of_nonneg_left hdiff hmul
      _ = (t₂ / 2) ^ a * (t₂ / 2) ^ (b - a) * (t₁ / 2) ^ a := by ring
  let S_hi := S.filter (fun p => 1 ≤ p.2 ∧ p.2 ≤ p.1)
  let S_lo := S.filter (fun p => p.1 + 2 ≤ p.2)
  let S_z := S.filter (fun p => p.2 = 0)
  let S_eq := S.filter (fun p => p.2 = p.1 + 1)
  have hpart : ∑ p ∈ S, F p =
      (∑ p ∈ S_eq, F p) + (∑ p ∈ S_z, F p) + ((∑ p ∈ S_hi, F p) + (∑ p ∈ S_lo, F p)) := by
    have hdisj1 : Disjoint S_eq S_z := Finset.disjoint_filter.mpr fun p _ h1 h2 => by omega
    have hdisj2 : Disjoint S_hi S_lo := Finset.disjoint_filter.mpr fun p _ h1 h2 => by omega
    have hdisj3 : Disjoint (S_eq ∪ S_z) (S_hi ∪ S_lo) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      refine ⟨⟨Finset.disjoint_filter.mpr fun p _ h1 h2 => by omega,
               Finset.disjoint_filter.mpr fun p _ h1 h2 => by omega⟩,
              ⟨Finset.disjoint_filter.mpr fun p _ h1 h2 => by omega,
               Finset.disjoint_filter.mpr fun p _ h1 h2 => by omega⟩⟩
    have hunion : (S_eq ∪ S_z) ∪ (S_hi ∪ S_lo) = S := by
      ext p
      simp only [S_eq, S_z, S_hi, S_lo, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)) <;> exact h
      · intro h
        by_cases h0 : p.2 = 0
        · exact Or.inl (Or.inr ⟨h, h0⟩)
        · by_cases h1 : p.2 = p.1 + 1
          · exact Or.inl (Or.inl ⟨h, h1⟩)
          · by_cases h2 : p.2 ≤ p.1
            · exact Or.inr (Or.inl ⟨h, by omega, h2⟩)
            · exact Or.inr (Or.inr ⟨h, by omega⟩)
    rw [← hunion, Finset.sum_union hdisj3, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  rw [hpart]
  have hFeq : ∑ p ∈ S_eq, F p = 0 := Finset.sum_eq_zero fun p hp => by
    have h := (Finset.mem_filter.mp hp).2
    dsimp only [F]
    rw [show 2 * p.2 + k = 2 * p.1 + (k + 2) by omega]
    ring
  have hFz : 0 ≤ ∑ p ∈ S_z, F p := Finset.sum_nonneg fun p hp => by
    have h := (Finset.mem_filter.mp hp).2
    dsimp only [F]
    refine div_nonneg (sub_nonneg.mpr ?_) (Nat.cast_nonneg _)
    exact hpow_ge (2 * p.2 + k) (2 * p.1 + (k + 2)) (by omega)
  have hbij : ∑ p ∈ S_lo, F p = ∑ p ∈ S_hi, F (p.2 - 1, p.1 + 1) := by
    refine (Finset.sum_nbij (fun p : ℕ × ℕ => (p.2 - 1, p.1 + 1)) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, h1, h2⟩
      rcases Finset.mem_product.mp hpS with ⟨h1r, h2r⟩
      rw [Finset.mem_range] at h1r h2r
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2.1
      have h2 := (Finset.mem_filter.mp hp₂).2.1
      have ha := congrArg Prod.fst heq
      have hb := congrArg Prod.snd heq
      dsimp only at ha hb
      exact Prod.ext (by omega) (by omega)
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqS, hq2⟩
      rcases Finset.mem_product.mp hqS with ⟨h1r, h2r⟩
      rw [Finset.mem_range] at h1r h2r
      refine ⟨(q.2 - 1, q.1 + 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega, by omega⟩, ?_⟩
      dsimp only
      exact Prod.ext (by omega) (by omega)
    · intro _ _; rfl
  have hpair : 0 ≤ (∑ p ∈ S_hi, F p) + (∑ p ∈ S_lo, F p) := by
    rw [hbij, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨_, h1, h2⟩
    dsimp only [F]
    have h21 : 2 * (p.2 - 1) + (k + 2) = 2 * p.2 + k := by omega
    have h22 : 2 * (p.1 + 1) + k = 2 * p.1 + (k + 2) := by omega
    rw [h21, h22]
    set X := (t₂ / 2) ^ (2 * p.1 + (k + 2)) * (t₁ / 2) ^ (2 * p.2 + k) -
      (t₁ / 2) ^ (2 * p.1 + (k + 2)) * (t₂ / 2) ^ (2 * p.2 + k)
    have hX : 0 ≤ X := sub_nonneg.mpr (hpow_ge (2 * p.2 + k) (2 * p.1 + (k + 2)) (by omega))
    set D₁ : ℝ := ((p.1.factorial * (p.1 + (k + 2)).factorial *
      (p.2.factorial * (p.2 + k).factorial) : ℕ) : ℝ)
    set D₂ : ℝ := (((p.2 - 1).factorial * (p.2 - 1 + (k + 2)).factorial *
      ((p.1 + 1).factorial * (p.1 + 1 + k).factorial) : ℕ) : ℝ)
    have hD₁ : 0 < D₁ := by
      dsimp only [D₁]; exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
        (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    have hD₂ : 0 < D₂ := by
      dsimp only [D₂]; exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
        (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    have hDle : D₁ ≤ D₂ := by
      have hc := bessel_step2_coeff_le k p.1 p.2 h1 h2
      dsimp only [D₁, D₂]; exact_mod_cast hc
    have hsum_eq : X / D₁ + (-X) / D₂ = X * (1 / D₁ - 1 / D₂) := by ring
    have hrew2 : (t₂ / 2) ^ (2 * p.2 + k) * (t₁ / 2) ^ (2 * p.1 + (k + 2)) -
        (t₁ / 2) ^ (2 * p.2 + k) * (t₂ / 2) ^ (2 * p.1 + (k + 2)) = -X := by
      dsimp only [X]; ring
    rw [hrew2, hsum_eq]
    exact mul_nonneg hX (sub_nonneg.mpr (one_div_le_one_div_of_le hD₁ hDle))
  linarith

/-- **Step-2 Monotonicity (`su2BesselI_ratio_step2_mono`)**:
For every `k : ℕ` and `0 < t₁ ≤ t₂`, `su2BesselI (k + 2) t₁ * su2BesselI k t₂ ≤
su2BesselI (k + 2) t₂ * su2BesselI k t₁`. -/
theorem su2BesselI_ratio_step2_mono (k : ℕ) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h12 : t₁ ≤ t₂) :
    su2BesselI (k + 2) t₁ * su2BesselI k t₂ ≤
      su2BesselI (k + 2) t₂ * su2BesselI k t₁ := by
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ h12
  have hlim : ∀ (d : ℕ) (t : ℝ), Tendsto (fun N => besselSum d N t) atTop (nhds (su2BesselI d t)) :=
    fun d t => by
      rw [su2BesselI_eq_tsum_besselTerm d t]
      exact (besselTerm_summable d t).hasSum.tendsto_sum_nat
  have hlim_shift : ∀ (d : ℕ) (t : ℝ),
      Tendsto (fun N => besselSum d (N + 1) t) atTop (nhds (su2BesselI d t)) := fun d t =>
    (hlim d t).comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto_of_tendsto
    ((hlim (k + 2) t₁).mul (hlim_shift k t₂))
    ((hlim (k + 2) t₂).mul (hlim_shift k t₁))
    (Eventually.of_forall fun N => besselSum_step2_cross_le k N ht₁.le h12)

/-- **Global Monotonicity of Literal `SU(2)` Wilson Ratios (`su2BesselI_ratio_mono`)**:
For every `d ≥ 1` and `0 < t₁ ≤ t₂`, `su2BesselI d t₁ / su2BesselI 1 t₁ ≤
su2BesselI d t₂ / su2BesselI 1 t₂`. -/
theorem su2BesselI_ratio_mono : ∀ (d : ℕ), 1 ≤ d → ∀ {t₁ t₂ : ℝ}, 0 < t₁ → t₁ ≤ t₂ →
    su2BesselI d t₁ / su2BesselI 1 t₁ ≤ su2BesselI d t₂ / su2BesselI 1 t₂ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd t₁ t₂ ht₁ h12
    have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ h12
    match d with
    | 0 => omega
    | 1 =>
      rw [div_self (su2BesselI_pos 1 ht₁).ne', div_self (su2BesselI_pos 1 ht₂).ne']
    | 2 => exact su2BesselI_ratio_two_one_mono ht₁ h12
    | k + 3 =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hprev := ih (k + 1) (by omega) hk1 ht₁ h12
      have hstep := su2BesselI_ratio_step2_mono (k + 1) ht₁ h12
      have hstep_div : su2BesselI (k + 3) t₁ / su2BesselI (k + 1) t₁ ≤
          su2BesselI (k + 3) t₂ / su2BesselI (k + 1) t₂ := by
        rw [div_le_div_iff₀ (su2BesselI_pos (k + 1) ht₁) (su2BesselI_pos (k + 1) ht₂)]
        exact hstep
      have h1 : su2BesselI (k + 3) t₁ / su2BesselI 1 t₁ =
          (su2BesselI (k + 3) t₁ / su2BesselI (k + 1) t₁) *
          (su2BesselI (k + 1) t₁ / su2BesselI 1 t₁) := by
        field_simp [(su2BesselI_pos (k + 1) ht₁).ne', (su2BesselI_pos 1 ht₁).ne']
      have h2 : su2BesselI (k + 3) t₂ / su2BesselI 1 t₂ =
          (su2BesselI (k + 3) t₂ / su2BesselI (k + 1) t₂) *
          (su2BesselI (k + 1) t₂ / su2BesselI 1 t₂) := by
        field_simp [(su2BesselI_pos (k + 1) ht₂).ne', (su2BesselI_pos 1 ht₂).ne']
      rw [h1, h2]
      exact mul_le_mul hstep_div hprev
        (div_nonneg (su2BesselI_pos _ ht₁).le (su2BesselI_pos _ ht₁).le)
        (div_nonneg (su2BesselI_pos _ ht₂).le (su2BesselI_pos _ ht₂).le)

end BesselRatioMono

/-! ## 2. Sound Fixed-Point Scaled Integer Bessel Evaluator (Pure Kernel Arithmetic) -/

section ScaledBessel

/-- Iterative exact integer recurrence accumulating floor (`lo`) and ceil (`hi`) of
`besselSum d (idx + rem + 1) (num / den) * S` plus the analytic tail `2 * besselTerm d M * S`. -/
def besselScaledLoop (d num den S : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, idx, p, q, lo, hi =>
    let idx' := idx + 1
    let pM := p * (num * num)
    let qM := q * (4 * den * den * idx' * (idx' + d))
    let tailHi := (2 * pM * S + qM - 1) / qM
    (lo, hi + tailHi)
  | rem + 1, idx, p, q, lo, hi =>
    let idx' := idx + 1
    let p' := p * (num * num)
    let q' := q * (4 * den * den * idx' * (idx' + d))
    let lo' := lo + (p' * S) / q'
    let hi' := hi + (p' * S + q' - 1) / q'
    besselScaledLoop d num den S rem idx' p' q' lo' hi'

/-- Compute `(lo, hi)` scaled by `S` such that `lo / S ≤ su2BesselI d (num / den) ≤ hi / S`
(using `M = 16` series terms + analytic `2 * besselTerm` remainder). -/
def besselScaled16 (d num den S : ℕ) : ℕ × ℕ :=
  let p0 := num ^ d
  let q0 := (2 * den) ^ d * Nat.factorial d
  let lo0 := (p0 * S) / q0
  let hi0 := (p0 * S + q0 - 1) / q0
  besselScaledLoop d num den S 15 0 p0 q0 lo0 hi0

private lemma nat_div_scale_le (p q S : ℕ) (hq : 0 < q) (hS : 0 < S) :
    (((p * S) / q : ℕ) : ℝ) / (S : ℝ) ≤ (p : ℝ) / (q : ℝ) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  rw [div_le_div_iff₀ hSR hqR]
  have hnat : ((p * S) / q) * q ≤ p * S := Nat.div_mul_le_self (p * S) q
  exact_mod_cast hnat

private lemma le_nat_ceil_div_scale (p q S : ℕ) (hq : 0 < q) (hS : 0 < S) :
    (p : ℝ) / (q : ℝ) ≤ (((p * S + q - 1) / q : ℕ) : ℝ) / (S : ℝ) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  rw [div_le_div_iff₀ hqR hSR]
  have hnat : p * S ≤ ((p * S + q - 1) / q) * q := by
    have hdm := Nat.div_add_mod (p * S + q - 1) q
    rw [mul_comm] at hdm
    have hlt := Nat.mod_lt (p * S + q - 1) hq
    omega
  exact_mod_cast hnat

private lemma besselTerm_succ_ratio (d m : ℕ) (t : ℝ) :
    besselTerm d (m + 1) t =
      besselTerm d m t * (t ^ 2 / (4 * ((m + 1 : ℕ) : ℝ) * ((m + 1 + d : ℕ) : ℝ))) := by
  unfold besselTerm
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmd1 : ((m + 1 + d : ℕ) : ℝ) ≠ 0 := by positivity
  have hmf : ((m.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
  have hmdf : (((m + d).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos (m + d)).ne'
  rw [show 2 * (m + 1) + d = (2 * m + d) + 2 by omega, pow_add,
      show m + 1 + d = (m + d) + 1 by omega, Nat.factorial_succ m, Nat.factorial_succ (m + d)]
  push_cast
  field_simp [hm1, hmd1, hmf, hmdf]
  ring

private lemma besselScaledLoop_sound (d num den S : ℕ) (hden : 0 < den) (hS : 0 < S) :
    ∀ (rem idx p q lo hi : ℕ),
      0 < q →
      (p : ℝ) / (q : ℝ) = besselTerm d idx ((num : ℝ) / (den : ℝ)) →
      (lo : ℝ) / (S : ℝ) ≤ besselSum d (idx + 1) ((num : ℝ) / (den : ℝ)) →
      besselSum d (idx + 1) ((num : ℝ) / (den : ℝ)) ≤ (hi : ℝ) / (S : ℝ) →
      let res := besselScaledLoop d num den S rem idx p q lo hi
      (res.1 : ℝ) / (S : ℝ) ≤ besselSum d (idx + rem + 1) ((num : ℝ) / (den : ℝ)) ∧
      besselSum d (idx + rem + 1) ((num : ℝ) / (den : ℝ)) +
        2 * besselTerm d (idx + rem + 1) ((num : ℝ) / (den : ℝ)) ≤ (res.2 : ℝ) / (S : ℝ) := by
  intro rem
  induction rem with
  | zero =>
    intro idx p q lo hi hq hpq hlo hhi
    simp only [besselScaledLoop, Nat.add_zero]
    have hqM : 0 < q * (4 * den * den * (idx + 1) * (idx + 1 + d)) := by
      have : 0 < 4 * den * den * (idx + 1) * (idx + 1 + d) := by positivity
      exact Nat.mul_pos hq this
    have hpM_eq : ((p * (num * num) : ℕ) : ℝ) /
        ((q * (4 * den * den * (idx + 1) * (idx + 1 + d)) : ℕ) : ℝ) =
        besselTerm d (idx + 1) ((num : ℝ) / (den : ℝ)) := by
      rw [besselTerm_succ_ratio, ← hpq]
      have hdenR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      push_cast
      field_simp [hdenR, hqR]
    have htail := le_nat_ceil_div_scale (2 * (p * (num * num)))
      (q * (4 * den * den * (idx + 1) * (idx + 1 + d))) S hqM hS
    have h2eq : (((2 * (p * (num * num)) : ℕ) : ℝ) /
        ((q * (4 * den * den * (idx + 1) * (idx + 1 + d)) : ℕ) : ℝ)) =
        2 * besselTerm d (idx + 1) ((num : ℝ) / (den : ℝ)) := by
      rw [← hpM_eq]; push_cast; ring
    rw [h2eq] at htail
    refine ⟨hlo, ?_⟩
    have hadd : ((hi + (2 * (p * (num * num)) * S +
        q * (4 * den * den * (idx + 1) * (idx + 1 + d)) - 1) /
        (q * (4 * den * den * (idx + 1) * (idx + 1 + d))) : ℕ) : ℝ) / (S : ℝ) =
        (hi : ℝ) / (S : ℝ) +
        (((2 * (p * (num * num)) * S +
          q * (4 * den * den * (idx + 1) * (idx + 1 + d)) - 1) /
          (q * (4 * den * den * (idx + 1) * (idx + 1 + d))) : ℕ) : ℝ) / (S : ℝ) := by
      push_cast; rw [add_div]
    rw [hadd]
    have hmul_assoc : 2 * (p * (num * num)) * S = 2 * (p * (num * num)) * S := rfl
    linarith
  | succ r ih =>
    intro idx p q lo hi hq hpq hlo hhi
    simp only [besselScaledLoop]
    set idx' := idx + 1
    set p' := p * (num * num)
    set q' := q * (4 * den * den * idx' * (idx' + d))
    have hq' : 0 < q' := by
      have : 0 < 4 * den * den * idx' * (idx' + d) := by positivity
      exact Nat.mul_pos hq this
    have hpq' : (p' : ℝ) / (q' : ℝ) = besselTerm d idx' ((num : ℝ) / (den : ℝ)) := by
      rw [besselTerm_succ_ratio, ← hpq]
      have hdenR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      dsimp only [p', q', idx']
      push_cast
      field_simp [hdenR, hqR]
    have hsum_succ : besselSum d (idx' + 1) ((num : ℝ) / (den : ℝ)) =
        besselSum d (idx + 1) ((num : ℝ) / (den : ℝ)) + besselTerm d idx' ((num : ℝ) / (den : ℝ)) := by
      unfold besselSum; exact Finset.sum_range_succ _ _
    have hlo' : ((lo + (p' * S) / q' : ℕ) : ℝ) / (S : ℝ) ≤
        besselSum d (idx' + 1) ((num : ℝ) / (den : ℝ)) := by
      rw [hsum_succ, Nat.cast_add, add_div, ← hpq']
      exact add_le_add hlo (nat_div_scale_le p' q' S hq' hS)
    have hhi' : besselSum d (idx' + 1) ((num : ℝ) / (den : ℝ)) ≤
        ((hi + (p' * S + q' - 1) / q' : ℕ) : ℝ) / (S : ℝ) := by
      rw [hsum_succ, Nat.cast_add, add_div, ← hpq']
      exact add_le_add hhi (le_nat_ceil_div_scale p' q' S hq' hS)
    have hrec := ih idx' p' q' (lo + (p' * S) / q') (hi + (p' * S + q' - 1) / q') hq' hpq' hlo' hhi'
    rw [show idx' + r + 1 = idx + (r + 1) + 1 by omega] at hrec
    exact hrec

/-- **Soundness of Scaled Integer Bessel Enclosures (`besselScaled16_sound`)**:
For any rational `t = num / den ≥ 0` with `t² ≤ 2 * 17 * (17 + d)` (valid for all `t ≤ 18`),
`besselScaled16 d num den S = (lo, hi)` rigorously encloses literal `su2BesselI d (num / den)`. -/
theorem besselScaled16_sound (d num den S : ℕ) (hden : 0 < den) (hS : 0 < S)
    (ht : ((num : ℝ) / (den : ℝ)) ^ 2 ≤ 2 * (17 : ℝ) * ((17 + d : ℕ) : ℝ)) :
    let res := besselScaled16 d num den S
    (res.1 : ℝ) / (S : ℝ) ≤ su2BesselI d ((num : ℝ) / (den : ℝ)) ∧
    su2BesselI d ((num : ℝ) / (den : ℝ)) ≤ (res.2 : ℝ) / (S : ℝ) := by
  unfold besselScaled16
  set p0 := num ^ d
  set q0 := (2 * den) ^ d * Nat.factorial d
  have hq0 : 0 < q0 := Nat.mul_pos (pow_pos (by omega) d) (Nat.factorial_pos d)
  have hpq0 : (p0 : ℝ) / (q0 : ℝ) = besselTerm d 0 ((num : ℝ) / (den : ℝ)) := by
    unfold besselTerm
    dsimp only [p0, q0]
    have hdenR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
    simp only [mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul, div_pow, mul_pow]
    push_cast
    field_simp [hdenR]
  have hsum1 : besselSum d 1 ((num : ℝ) / (den : ℝ)) = besselTerm d 0 ((num : ℝ) / (den : ℝ)) := by
    unfold besselSum; simp
  have hlo0 : (((p0 * S) / q0 : ℕ) : ℝ) / (S : ℝ) ≤ besselSum d 1 ((num : ℝ) / (den : ℝ)) := by
    rw [hsum1, ← hpq0]; exact nat_div_scale_le p0 q0 S hq0 hS
  have hhi0 : besselSum d 1 ((num : ℝ) / (den : ℝ)) ≤ (((p0 * S + q0 - 1) / q0 : ℕ) : ℝ) / (S : ℝ) := by
    rw [hsum1, ← hpq0]; exact le_nat_ceil_div_scale p0 q0 S hq0 hS
  have hloop := besselScaledLoop_sound d num den S hden hS 15 0 p0 q0
    ((p0 * S) / q0) ((p0 * S + q0 - 1) / q0) hq0 hpq0 hlo0 hhi0
  have hnn : (0 : ℝ) ≤ (num : ℝ) / (den : ℝ) := by positivity
  refine ⟨hloop.1.trans (su2BesselI_ge_besselSum d 16 hnn), ?_⟩
  have hup := su2BesselI_le_besselSum_add_two_term d 16 hnn (by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ((16 + 1 : ℕ) : ℝ) * ((16 + d + 1 : ℕ) : ℝ))]
    have h17 : (16 + d + 1 : ℕ) = 17 + d := by omega
    rw [h17]
    linarith)
  exact hup.trans hloop.2

end ScaledBessel

/-! ## 3. Kernel-Verified All-18 Section 1 `lp_5mom` Dual Inequalities at `β = 51/50` -/

section LP5KernelCert

/-- Scale `10^14` for LP dual polynomial coefficients and deficits. -/
def lpScale : ℕ := 100000000000000

/-- Scale `10^18` for Bessel fixed-point enclosures. -/
def besScale : ℕ := 1000000000000000000

/-- Uniform `r`-grid resolution `G = 80` (`r_k = k / 80`, covering `s = 3, 4, 5` for `k ≤ 240, 320, 400`). -/
def lpGridG : ℕ := 80

/-- One LP dual specification `(s, d, c0, c1, c2, c3, c4, c5, defInt)` scaled by `lpScale = 10^14`. -/
structure LP5CertSpec where
  s : ℕ
  d : ℕ
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  defInt : ℕ

/-- All 18 certified Section 1 LP dual polynomials across `lt = 0..5` and `d = 2, 3, 4` at `β = 51/50`. -/
def section1LP5Specs : List LP5CertSpec := [
  -- lt = 0 (s = 5)
  ⟨5, 2, 0, 131657683382, 14070486495, 0, 0, 0, 51600730901⟩,
  ⟨5, 3, 0, 0, 0, 3639110, 740986, 0, 1320141309⟩,
  ⟨5, 4, 0, 0, 0, 0, 0, 227, 49580633⟩,
  -- lt = 1 (s = 5)
  ⟨5, 2, 0, 125724503696, 14483063901, 0, 0, 0, 51063758154⟩,
  ⟨5, 3, 0, 0, 0, 3229051, 768324, 0, 1263326189⟩,
  ⟨5, 4, 0, 0, 0, 0, 0, 227, 49580633⟩,
  -- lt = 2 (s = 4)
  ⟨4, 2, 0, 13296132424, 24034960311, 0, 0, 0, 36945021432⟩,
  ⟨4, 3, 0, 0, 0, 0, 707377, 24984, 483787964⟩,
  ⟨4, 4, 0, 0, 0, 0, 0, 166, 4788311⟩,
  -- lt = 3 (s = 4)
  ⟨4, 2, 0, 11363119766, 24238435515, 0, 0, 0, 36611564237⟩,
  ⟨4, 3, 0, 0, 0, 0, 707377, 24984, 483787964⟩,
  ⟨4, 4, 0, 0, 0, 0, 0, 166, 4788311⟩,
  -- lt = 4 (s = 3)
  ⟨3, 2, 0, 0, 16444775026, 1245273521, 0, 0, 21083193245⟩,
  ⟨3, 3, 0, 0, 0, 0, 0, 108438, 83358789⟩,
  ⟨3, 4, 0, 0, 0, 0, 0, 0, 3458924⟩,
  -- lt = 5 (s = 3)
  ⟨3, 2, 0, 0, 16444775026, 1245273521, 0, 0, 21083193245⟩,
  ⟨3, 3, 0, 0, 0, 0, 0, 108438, 83358789⟩,
  ⟨3, 4, 0, 0, 0, 0, 0, 0, 3458924⟩
]

/-- Integer floor lower bound of `lpScale * (c0 + defInt + ∑_{p=1}^5 c_p * (k^2/G^2)^p) / lpScale`
at `x = (k / G)^2`. -/
def lp5PolyLoAt (sp : LP5CertSpec) (k : ℕ) : ℕ :=
  let k2 := k * k
  let g2 := lpGridG * lpGridG
  let n1 := k2; let d1 := g2
  let n2 := n1 * k2; let d2 := d1 * g2
  let n3 := n2 * k2; let d3 := d2 * g2
  let n4 := n3 * k2; let d4 := d3 * g2
  let n5 := n4 * k2; let d5 := d4 * g2
  sp.c0 + sp.defInt +
    (sp.c1 * n1) / d1 + (sp.c2 * n2) / d2 + (sp.c3 * n3) / d3 +
    (sp.c4 * n4) / d4 + (sp.c5 * n5) / d5

/-- Exact real value of the LP dual upper bound polynomial `P(x) + δ`. -/
noncomputable def lp5PolyEvalR (sp : LP5CertSpec) (x : ℝ) : ℝ :=
  ((sp.c0 + sp.defInt : ℕ) : ℝ) / (lpScale : ℝ) +
    ((sp.c1 : ℝ) / (lpScale : ℝ)) * x +
    ((sp.c2 : ℝ) / (lpScale : ℝ)) * x ^ 2 +
    ((sp.c3 : ℝ) / (lpScale : ℝ)) * x ^ 3 +
    ((sp.c4 : ℝ) / (lpScale : ℝ)) * x ^ 4 +
    ((sp.c5 : ℝ) / (lpScale : ℝ)) * x ^ 5

/-- Single-pass kernel checker verifying all 18 LP duals at grid step `k` (`r ∈ [k/80, (k+1)/80]`). -/
def checkLP5AtK (k : ℕ) : Bool :=
  let num := 51 * (k + 1)
  let den := 50 * lpGridG
  let lo1 := (besselScaled16 1 num den besScale).1
  let hi2 := (besselScaled16 2 num den besScale).2
  let hi3 := (besselScaled16 3 num den besScale).2
  let hi4 := (besselScaled16 4 num den besScale).2
  let lo1p7 := lo1 ^ 7
  Nat.blt 0 lo1p7 &&
  section1LP5Specs.all fun sp =>
    if k < sp.s * lpGridG then
      let hid := match sp.d with | 2 => hi2 | 3 => hi3 | _ => hi4
      let rhs := lp5PolyLoAt sp k
      Nat.ble (hid ^ 7 * lpScale) (rhs * lo1p7)
    else true

def checkLP5Range : ℕ → Bool
  | 0 => true
  | k + 1 => checkLP5AtK k && checkLP5Range k

private lemma checkLP5Range_400 : checkLP5Range 400 = true := by rfl

private lemma checkLP5Range_sound : ∀ n k, k < n → checkLP5Range n = true → checkLP5AtK k = true := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk h
    simp only [checkLP5Range, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih k hlt h.2
    · exact h.1

private lemma lp5PolyLoAt_le_eval (sp : LP5CertSpec) (k : ℕ) :
    (lp5PolyLoAt sp k : ℝ) / (lpScale : ℝ) ≤
      lp5PolyEvalR sp (((k : ℝ) / (lpGridG : ℝ)) ^ 2) := by
  unfold lp5PolyLoAt lp5PolyEvalR
  set x : ℝ := ((k : ℝ) / (lpGridG : ℝ)) ^ 2
  have hg2 : (0 : ℝ) < ((lpGridG * lpGridG : ℕ) : ℝ) := by unfold lpGridG; norm_num
  have hS : (0 : ℝ) < (lpScale : ℝ) := by unfold lpScale; norm_num
  have hterm : ∀ (c p : ℕ),
      (((c * (k * k) ^ p) / ((lpGridG * lpGridG) ^ p) : ℕ) : ℝ) / (lpScale : ℝ) ≤
        ((c : ℝ) / (lpScale : ℝ)) * x ^ p := fun c p => by
    have hd_pos : 0 < (lpGridG * lpGridG) ^ p := pow_pos (by unfold lpGridG; norm_num) p
    have hd_posR : (0 : ℝ) < ((lpGridG * lpGridG) ^ p : ℕ) := Nat.cast_pos.mpr hd_pos
    have hdiv : (((c * (k * k) ^ p) / ((lpGridG * lpGridG) ^ p) : ℕ) : ℝ) ≤
        ((c * (k * k) ^ p : ℕ) : ℝ) / (((lpGridG * lpGridG) ^ p : ℕ) : ℝ) := by
      rw [le_div_iff₀ hd_posR]
      exact_mod_cast Nat.div_mul_le_self (c * (k * k) ^ p) ((lpGridG * lpGridG) ^ p)
    have hxeq : ((c * (k * k) ^ p : ℕ) : ℝ) / (((lpGridG * lpGridG) ^ p : ℕ) : ℝ) =
        (c : ℝ) * x ^ p := by
      dsimp only [x]
      push_cast
      rw [div_pow, div_pow, mul_pow, mul_pow, ← sq, ← sq]
      ring
    rw [hxeq] at hdiv
    calc (((c * (k * k) ^ p) / ((lpGridG * lpGridG) ^ p) : ℕ) : ℝ) / (lpScale : ℝ)
        ≤ ((c : ℝ) * x ^ p) / (lpScale : ℝ) := div_le_div_of_nonneg_right hdiv hS.le
      _ = ((c : ℝ) / (lpScale : ℝ)) * x ^ p := by ring
  have h1 := hterm sp.c1 1
  have h2 := hterm sp.c2 2
  have h3 := hterm sp.c3 3
  have h4 := hterm sp.c4 4
  have h5 := hterm sp.c5 5
  simp only [pow_succ, pow_zero, one_mul, Nat.cast_add, add_div] at h1 h2 h3 h4 h5 ⊢
  linarith

private lemma lp5PolyEvalR_mono (sp : LP5CertSpec) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    lp5PolyEvalR sp x ≤ lp5PolyEvalR sp y := by
  unfold lp5PolyEvalR
  have hS : (0 : ℝ) ≤ (lpScale : ℝ) := Nat.cast_nonneg _
  have h1 : x ≤ y := hxy
  have h2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
  have h3 : x ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hx hxy 3
  have h4 : x ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ hx hxy 4
  have h5 : x ^ 5 ≤ y ^ 5 := pow_le_pow_left₀ hx hxy 5
  gcongr

/-- **Kernel-Verified All-18 Section 1 `lp_5mom` Dual Certificate (`section1_lp5_all18_cert_102`)**:
Unconditionally proves in Lean's kernel (zero `mpmath.iv`, zero `native_decide`) that for EVERY
one of the 18 Section 1 LP dual specs `sp ∈ section1LP5Specs` (all 6 link types `lt ∈ {0..5}`,
all 3 spins `d ∈ {2, 3, 4}` at literal `β = 51/50`, `K = 7`) and EVERY real `x ∈ [0, s^2]`,
`(I_d((51/50)√x) / I_1((51/50)√x))^7 ≤ lp5PolyEvalR sp x`. -/
theorem section1_lp5_all18_cert_102 :
    ∀ sp ∈ section1LP5Specs, ∀ x : ℝ, 0 ≤ x → x ≤ (sp.s : ℝ) ^ 2 →
      (if x = 0 then 0 else
        (su2BesselI sp.d ((51 / 50 : ℝ) * Real.sqrt x) /
          su2BesselI 1 ((51 / 50 : ℝ) * Real.sqrt x)) ^ 7) ≤ lp5PolyEvalR sp x := by
  intro sp hsp x hx0 hxs
  by_cases hx_zero : x = 0
  · subst hx_zero
    simp only [↓reduceIte]
    unfold lp5PolyEvalR
    positivity
  · simp only [hx_zero, ↓reduceIte]
    have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_zero)
    have hsp_bounds : sp.s ≤ 5 ∧ (sp.d = 2 ∨ sp.d = 3 ∨ sp.d = 4) := by
      simp only [section1LP5Specs, List.mem_cons, List.not_mem_nil, or_false] at hsp
      rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hsqrt_le : Real.sqrt x ≤ (sp.s : ℝ) := by
      rw [Real.sqrt_le_left (Nat.cast_nonneg _)]; exact hxs
    -- Choose grid index k < sp.s * 80 with k / 80 ≤ √x ≤ (k + 1) / 80
    let r := Real.sqrt x
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hx_pos
    let k0 := Nat.floor (r * (lpGridG : ℝ))
    let k := min k0 (sp.s * lpGridG - 1)
    have hs_pos : 0 < sp.s := by
      simp only [section1LP5Specs, List.mem_cons, List.not_mem_nil, or_false] at hsp
      rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hk_lt_sG : k < sp.s * lpGridG := by
      have : 1 ≤ sp.s * lpGridG := Nat.mul_pos hs_pos (by unfold lpGridG; norm_num)
      omega
    have hk_lt_400 : k < 400 := by
      have : sp.s * lpGridG ≤ 5 * 80 := Nat.mul_le_mul_right _ hsp_bounds.1
      omega
    have hG_pos : (0 : ℝ) < (lpGridG : ℝ) := by unfold lpGridG; norm_num
    have hkr_le : ((k : ℝ) / (lpGridG : ℝ)) ≤ r := by
      rw [div_le_iff₀ hG_pos]
      have hk0 : (k0 : ℝ) ≤ r * (lpGridG : ℝ) := Nat.floor_le (by positivity)
      have hmin : (k : ℝ) ≤ (k0 : ℝ) := Nat.cast_le.mpr (min_le_left _ _)
      linarith
    have hr_le_k1 : r ≤ (((k + 1 : ℕ) : ℝ) / (lpGridG : ℝ)) := by
      rw [le_div_iff₀ hG_pos]
      by_cases hlt : k0 ≤ sp.s * lpGridG - 1
      · have hkeq : k = k0 := min_eq_left hlt
        rw [hkeq]
        push_cast
        exact (Nat.lt_floor_add_one (r * (lpGridG : ℝ))).le
      · have hkeq : k = sp.s * lpGridG - 1 := min_eq_right (by omega)
        have h1 : 1 ≤ sp.s * lpGridG := Nat.mul_pos hs_pos (by unfold lpGridG; norm_num)
        have hk1 : k + 1 = sp.s * lpGridG := by omega
        rw [hk1, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right hsqrt_le hG_pos.le
    have hchk := checkLP5Range_sound 400 k hk_lt_400 checkLP5Range_400
    unfold checkLP5AtK at hchk
    simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at hchk
    have hlo1p7_pos : 0 < (besselScaled16 1 (51 * (k + 1)) (50 * lpGridG) besScale).1 ^ 7 := hchk.1
    have hsp_chk := hchk.2 sp hsp
    simp only [hk_lt_sG, ↓reduceIte, Nat.ble_eq] at hsp_chk
    -- Link scaled Bessel bounds to literal su2BesselI at t_b = (51 * (k + 1)) / (50 * lpGridG)
    set num := 51 * (k + 1)
    set den := 50 * lpGridG
    have hden_pos : 0 < den := by dsimp only [den, lpGridG]; norm_num
    have hbesS_pos : 0 < besScale := by unfold besScale; norm_num
    have htb_eq : ((num : ℝ) / (den : ℝ)) = (51 / 50 : ℝ) * (((k + 1 : ℕ) : ℝ) / (lpGridG : ℝ)) := by
      dsimp only [num, den]; push_cast; ring
    have htb_le51 : ((num : ℝ) / (den : ℝ)) ≤ 51 / 10 := by
      rw [htb_eq]
      have hk1_le : ((k + 1 : ℕ) : ℝ) / (lpGridG : ℝ) ≤ 5 := by
        rw [div_le_iff₀ hG_pos]
        have : k + 1 ≤ 5 * lpGridG := by unfold lpGridG at hk_lt_400 ⊢; omega
        exact_mod_cast this
      linarith
    have htb_sq : ∀ d : ℕ, ((num : ℝ) / (den : ℝ)) ^ 2 ≤ 2 * (17 : ℝ) * ((17 + d : ℕ) : ℝ) := fun d => by
      have h1 : ((num : ℝ) / (den : ℝ)) ^ 2 ≤ (51 / 10 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) htb_le51 2
      have h2 : (51 / 10 : ℝ) ^ 2 ≤ 2 * (17 : ℝ) * ((17 + d : ℕ) : ℝ) := by
        have hd0 : (17 : ℝ) ≤ ((17 + d : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right 17 d
        nlinarith
      exact h1.trans h2
    have hb1 := (besselScaled16_sound 1 num den besScale hden_pos hbesS_pos (htb_sq 1)).1
    have hbd := (besselScaled16_sound sp.d num den besScale hden_pos hbesS_pos (htb_sq sp.d)).2
    have hhid_eq : (match sp.d with
        | 2 => (besselScaled16 2 num den besScale).2
        | 3 => (besselScaled16 3 num den besScale).2
        | _ => (besselScaled16 4 num den besScale).2) = (besselScaled16 sp.d num den besScale).2 := by
      rcases hsp_bounds.2 with hd | hd | hd <;> simp [hd]
    rw [hhid_eq] at hsp_chk
    -- Step 1: monotonicity of Bessel ratio from (51/50)*r to (51/50)*((k+1)/G) = num/den
    have hd_ge1 : 1 ≤ sp.d := by rcases hsp_bounds.2 with hd | hd | hd <;> omega
    have hmono := su2BesselI_ratio_mono sp.d hd_ge1
      (mul_pos (by norm_num : (0 : ℝ) < 51 / 50) hr_pos)
      (mul_le_mul_of_nonneg_left hr_le_k1 (by norm_num : (0 : ℝ) ≤ 51 / 50))
    rw [← htb_eq] at hmono
    -- Step 2: ratio at num/den bounded by (hi_d / lo_1)^7
    set lo1 := (besselScaled16 1 num den besScale).1
    set hid := (besselScaled16 sp.d num den besScale).2
    have hlo1_pos : (0 : ℝ) < (lo1 : ℝ) := by
      have : 0 < lo1 := by
        by_contra h0; push Not at h0
        have hzero : lo1 = 0 := by omega
        rw [hzero, zero_pow (by omega)] at hlo1p7_pos; omega
      exact Nat.cast_pos.mpr this
    have hbesSR : (0 : ℝ) < (besScale : ℝ) := Nat.cast_pos.mpr hbesS_pos
    have hrat_le : su2BesselI sp.d ((num : ℝ) / (den : ℝ)) /
        su2BesselI 1 ((num : ℝ) / (den : ℝ)) ≤ (hid : ℝ) / (lo1 : ℝ) := by
      have hdiv_eq : ((hid : ℝ) / (besScale : ℝ)) / ((lo1 : ℝ) / (besScale : ℝ)) =
          (hid : ℝ) / (lo1 : ℝ) := by field_simp [hbesSR.ne']
      rw [← hdiv_eq]
      exact div_le_div₀ (by positivity) hbd (div_pos hlo1_pos hbesSR) hb1
    have hpow_le : (su2BesselI sp.d ((51 / 50 : ℝ) * r) /
        su2BesselI 1 ((51 / 50 : ℝ) * r)) ^ 7 ≤ ((hid : ℝ) / (lo1 : ℝ)) ^ 7 :=
      pow_le_pow_left₀
        (div_nonneg (su2BesselI_pos _ (by positivity)).le (su2BesselI_pos _ (by positivity)).le)
        (hmono.trans hrat_le) 7
    -- Step 3: (hid / lo1)^7 ≤ lp5PolyLoAt sp k / lpScale ≤ lp5PolyEvalR sp ((k/G)^2) ≤ lp5PolyEvalR sp x
    have hint_le : ((hid : ℝ) / (lo1 : ℝ)) ^ 7 ≤ (lp5PolyLoAt sp k : ℝ) / (lpScale : ℝ) := by
      rw [div_pow, div_le_div_iff₀ (pow_pos hlo1_pos 7) (by unfold lpScale; norm_num)]
      exact_mod_cast hsp_chk
    have hx_ge_k2 : ((k : ℝ) / (lpGridG : ℝ)) ^ 2 ≤ x := by
      calc ((k : ℝ) / (lpGridG : ℝ)) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) hkr_le 2
        _ = x := Real.sq_sqrt hx0
    exact hpow_le.trans (hint_le.trans ((lp5PolyLoAt_le_eval sp k).trans
      (lp5PolyEvalR_mono sp (by positivity) hx_ge_k2)))

end LP5KernelCert

/-! ## 4. Kernel-Verified All-15 Section 1 `sq4_r` 4-Link Character-Ratio Bounds -/

section SQ4KernelCert

/-- Exact Fourier sum identity for Chebyshev `U_m(cos θ)`:
`chebyshevU m (Real.cos θ) = ∑ j ∈ Finset.range (m + 1), Real.cos (((m : ℝ) - 2 * (j : ℝ)) * θ)`. -/
private lemma chebyshevU_cos_eq_sum_cos : ∀ (m : ℕ) (θ : ℝ),
    chebyshevU m (Real.cos θ) =
      ∑ j ∈ Finset.range (m + 1), Real.cos (((m : ℝ) - 2 * (j : ℝ)) * θ)
  | 0, θ => by simp [chebyshevU]
  | 1, θ => by
    simp only [chebyshevU, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    have h1 : ((1 : ℕ) : ℝ) - 2 * ((0 : ℕ) : ℝ) = 1 := by norm_num
    have h2 : ((1 : ℕ) : ℝ) - 2 * ((1 : ℕ) : ℝ) = -1 := by norm_num
    rw [h1, h2, one_mul, neg_one_mul, Real.cos_neg]; ring
  | m + 2, θ => by
    have ih1 := chebyshevU_cos_eq_sum_cos (m + 1) θ
    have ih0 := chebyshevU_cos_eq_sum_cos m θ
    have hrec : chebyshevU (m + 2) (Real.cos θ) =
        2 * Real.cos θ * chebyshevU (m + 1) (Real.cos θ) - chebyshevU m (Real.cos θ) := by
      simp [chebyshevU]
    rw [hrec, ih1, ih0, Finset.mul_sum]
    have hterm : ∀ j : ℕ,
        2 * Real.cos θ * Real.cos ((((m + 1 : ℕ) : ℝ) - 2 * (j : ℝ)) * θ) =
          Real.cos ((((m + 2 : ℕ) : ℝ) - 2 * (j : ℝ)) * θ) +
          Real.cos (((m : ℝ) - 2 * (j : ℝ)) * θ) := fun j => by
      have ha : (((m + 2 : ℕ) : ℝ) - 2 * (j : ℝ)) * θ =
          ((((m + 1 : ℕ) : ℝ) - 2 * (j : ℝ)) * θ) + θ := by push_cast; ring
      have hb : ((m : ℝ) - 2 * (j : ℝ)) * θ =
          ((((m + 1 : ℕ) : ℝ) - 2 * (j : ℝ)) * θ) - θ := by push_cast; ring
      rw [ha, hb, Real.cos_add, Real.cos_sub]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun j => Real.cos (((m : ℝ) - 2 * (j : ℝ)) * θ)) (m + 1),
      Finset.sum_range_succ (fun j => Real.cos ((((m + 2 : ℕ) : ℝ) - 2 * (j : ℝ)) * θ)) (m + 2)]
    have hlast : Real.cos (((m : ℝ) - 2 * ((m + 1 : ℕ) : ℝ)) * θ) =
        Real.cos ((((m + 2 : ℕ) : ℝ) - 2 * ((m + 2 : ℕ) : ℝ)) * θ) := by
      congr 1; push_cast; ring
    rw [hlast]; ring

/-- Elementary uniform bound `|chebyshevU m (Real.cos θ)| ≤ m + 1` for all `m : ℕ` and `θ : ℝ`. -/
theorem abs_chebyshevU_cos_le (m : ℕ) (θ : ℝ) :
    |chebyshevU m (Real.cos θ)| ≤ ((m + 1 : ℕ) : ℝ) := by
  rw [chebyshevU_cos_eq_sum_cos]
  calc |∑ j ∈ Finset.range (m + 1), Real.cos (((m : ℝ) - 2 * (j : ℝ)) * θ)|
      ≤ ∑ j ∈ Finset.range (m + 1), |Real.cos (((m : ℝ) - 2 * (j : ℝ)) * θ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range (m + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ => Real.abs_cos_le_one _
    _ = ((m + 1 : ℕ) : ℝ) := by simp

/-- Algebraic Lipschitz lemma on `[-1, 1]`: `|u^j - v^j| ≤ j * |u - v|` (zero calculus). -/
theorem pow_sub_pow_abs_le : ∀ (j : ℕ) {u v : ℝ}, |u| ≤ 1 → |v| ≤ 1 →
    |u ^ j - v ^ j| ≤ (j : ℝ) * |u - v| := by
  intro j
  induction j with
  | zero => intro u v _ _; simp
  | succ n ih =>
    intro u v hu hv
    have hsplit : u ^ (n + 1) - v ^ (n + 1) = u * (u ^ n - v ^ n) + (u - v) * v ^ n := by ring
    rw [hsplit]
    have hvn : |v ^ n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg v) hv
    calc |u * (u ^ n - v ^ n) + (u - v) * v ^ n|
        ≤ |u * (u ^ n - v ^ n)| + |(u - v) * v ^ n| := abs_add_le _ _
      _ = |u| * |u ^ n - v ^ n| + |u - v| * |v ^ n| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ((n : ℝ) * |u - v|) + |u - v| * 1 :=
          add_le_add (mul_le_mul hu (ih hu hv) (abs_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hvn (abs_nonneg _))
      _ = ((n + 1 : ℕ) : ℝ) * |u - v| := by push_cast; ring

/-- Exact monomial expansions of Chebyshev `U_0..U_7`. -/
private lemma chebyshevU_monomial_0_to_7 (u : ℝ) :
    chebyshevU 0 u = 1 ∧
    chebyshevU 1 u = 2 * u ∧
    chebyshevU 2 u = -1 + 4 * u ^ 2 ∧
    chebyshevU 3 u = -4 * u + 8 * u ^ 3 ∧
    chebyshevU 4 u = 1 - 12 * u ^ 2 + 16 * u ^ 4 ∧
    chebyshevU 5 u = 6 * u - 32 * u ^ 3 + 32 * u ^ 5 ∧
    chebyshevU 6 u = -1 + 24 * u ^ 2 - 80 * u ^ 4 + 64 * u ^ 6 ∧
    chebyshevU 7 u = -8 * u + 80 * u ^ 3 - 192 * u ^ 5 + 128 * u ^ 7 := by
  refine ⟨by simp [chebyshevU], by simp [chebyshevU], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [chebyshevU]; ring)

/-- Literal 4-link `sq4` Bessel coefficient `aProd4 r1 r2 r3 r4 k = ∏_j I_k(51/50 * r_j)/I_1(51/50 * r_j)`. -/
noncomputable def sq4AProd (r1 r2 r3 r4 k : ℕ) : ℝ :=
  (su2BesselI k ((51 / 50 : ℝ) * (r1 : ℝ)) / su2BesselI 1 ((51 / 50 : ℝ) * (r1 : ℝ))) *
  (su2BesselI k ((51 / 50 : ℝ) * (r2 : ℝ)) / su2BesselI 1 ((51 / 50 : ℝ) * (r2 : ℝ))) *
  (su2BesselI k ((51 / 50 : ℝ) * (r3 : ℝ)) / su2BesselI 1 ((51 / 50 : ℝ) * (r3 : ℝ))) *
  (su2BesselI k ((51 / 50 : ℝ) * (r4 : ℝ)) / su2BesselI 1 ((51 / 50 : ℝ) * (r4 : ℝ)))

/-- Literal 4-link `sq4` denominator character coefficient `z_k = k * I_k(51/50) * aProd4`. -/
noncomputable def sq4ZCoeff (r1 r2 r3 r4 k : ℕ) : ℝ :=
  (k : ℝ) * su2BesselI k (51 / 50) * sq4AProd r1 r2 r3 r4 k

/-- Literal 4-link `sq4` numerator character coefficient
`n_k = (1/2) * ((k-1) I_{k-1}(51/50) + (k+1) I_{k+1}(51/50)) * aProd4`. -/
noncomputable def sq4NCoeff (r1 r2 r3 r4 k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (((k - 1 : ℕ) : ℝ) * su2BesselI (k - 1) (51 / 50) +
    ((k + 1 : ℕ) : ℝ) * su2BesselI (k + 1) (51 / 50)) * sq4AProd r1 r2 r3 r4 k

/-- Truncated degree-7 numerator and denominator sums `∑_{k=1}^8 c_k U_{k-1}(cos θ)`. -/
noncomputable def sq4ZSum8 (r1 r2 r3 r4 : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 8, sq4ZCoeff r1 r2 r3 r4 k * chebyshevU (k - 1) u

noncomputable def sq4NSum8 (r1 r2 r3 r4 : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 8, sq4NCoeff r1 r2 r3 r4 k * chebyshevU (k - 1) u

def sq4S : ℕ := 1000000000000000
def sq4SC : ℕ := 1000000000000
def sq4MSub : ℕ := 256

/-- Precomputed exact integer Bessel bounds `(lo, hi)` (scaled by `10^15`) for `(r, d)` at `51*r/50`. -/
def sq4BesselTable (r d : ℕ) : ℕ × ℕ :=
  besselScaled16 d (51 * r) 50 sq4S

/-- Exact integer interval `[z_lo, z_hi]` and `[n_lo, n_hi]` (scaled by `10^12`) at spin index `k ∈ 1..8`. -/
def sq4CoeffBounds (r1 r2 r3 r4 k : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let stepA (acc : ℕ × ℕ) (r : ℕ) : ℕ × ℕ :=
    let bk := sq4BesselTable r k
    let b1 := sq4BesselTable r 1
    ((acc.1 * bk.1) / b1.2, (acc.2 * bk.2 + b1.1 - 1) / b1.1)
  let a := stepA (stepA (stepA (stepA (sq4SC, sq4SC) r1) r2) r3) r4
  let bk := sq4BesselTable 1 k
  let zlo := (k * bk.1 * a.1) / sq4S
  let zhi := (k * bk.2 * a.2 + sq4S - 1) / sq4S
  let bm := if k > 1 then sq4BesselTable 1 (k - 1) else (0, 0)
  let bp := sq4BesselTable 1 (k + 1)
  let nlo := (((k - 1) * bm.1 + (k + 1) * bp.1) * a.1) / (2 * sq4S)
  let nhi := (((k - 1) * bm.2 + (k + 1) * bp.2) * a.2 + 2 * sq4S - 1) / (2 * sq4S)
  ((zlo, zhi), (nlo, nhi))

/-- Monomial basis coefficients `(a0, a1, ..., a7)` of `∑_{k=1}^8 c_k U_{k-1}(u)` as exact `Int`s. -/
def cheb8ToMonom (c1 c2 c3 c4 c5 c6 c7 c8 : ℤ) :
    ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  (c1 - c3 + c5 - c7,
   2 * c2 - 4 * c4 + 6 * c6 - 8 * c8,
   4 * c3 - 12 * c5 + 24 * c7,
   8 * c4 - 32 * c6 + 80 * c8,
   16 * c5 - 80 * c7,
   32 * c6 - 192 * c8,
   64 * c7,
   128 * c8)

def evalMonom8Scaled (a : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (p : ℤ) : ℤ :=
  let M : ℤ := (sq4MSub : ℤ)
  let p2 := p * p; let p3 := p2 * p; let p4 := p3 * p
  let p5 := p4 * p; let p6 := p5 * p; let p7 := p6 * p
  let m2 := M * M; let m3 := m2 * M; let m4 := m3 * M
  let m5 := m4 * M; let m6 := m5 * M; let m7 := m6 * M
  a.1 * m7 + a.2.1 * p * m6 + a.2.2.1 * p2 * m5 + a.2.2.2.1 * p3 * m4 +
  a.2.2.2.2.1 * p4 * m3 + a.2.2.2.2.2.1 * p5 * m2 + a.2.2.2.2.2.2.1 * p6 * M +
  a.2.2.2.2.2.2.2 * p7

def lipMonom8 (a : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) : ℕ :=
  a.2.1.natAbs + 2 * a.2.2.1.natAbs + 3 * a.2.2.2.1.natAbs + 4 * a.2.2.2.2.1.natAbs +
  5 * a.2.2.2.2.2.1.natAbs + 6 * a.2.2.2.2.2.2.1.natAbs + 7 * a.2.2.2.2.2.2.2.natAbs

/-- Kernel checker verifying `(|NSum8(u)| + tail)^2 / (ZSum8(u) - tail)^2 ≤ targetNum / 10^6`
for EVERY `u ∈ [-1, 1]` using `M_sub = 256` subintervals and tail margin `10 / 10^12 = 10⁻¹¹`. -/
def checkSQ4Tuple (r1 r2 r3 r4 targetNum : ℕ) : Bool :=
  let c1 := sq4CoeffBounds r1 r2 r3 r4 1
  let c2 := sq4CoeffBounds r1 r2 r3 r4 2
  let c3 := sq4CoeffBounds r1 r2 r3 r4 3
  let c4 := sq4CoeffBounds r1 r2 r3 r4 4
  let c5 := sq4CoeffBounds r1 r2 r3 r4 5
  let c6 := sq4CoeffBounds r1 r2 r3 r4 6
  let c7 := sq4CoeffBounds r1 r2 r3 r4 7
  let c8 := sq4CoeffBounds r1 r2 r3 r4 8
  let zm1 := (c1.1.1 + c1.1.2) / 2; let zm2 := (c2.1.1 + c2.1.2) / 2
  let zm3 := (c3.1.1 + c3.1.2) / 2; let zm4 := (c4.1.1 + c4.1.2) / 2
  let zm5 := (c5.1.1 + c5.1.2) / 2; let zm6 := (c6.1.1 + c6.1.2) / 2
  let zm7 := (c7.1.1 + c7.1.2) / 2; let zm8 := (c8.1.1 + c8.1.2) / 2
  let nm1 := (c1.2.1 + c1.2.2) / 2; let nm2 := (c2.2.1 + c2.2.2) / 2
  let nm3 := (c3.2.1 + c3.2.2) / 2; let nm4 := (c4.2.1 + c4.2.2) / 2
  let nm5 := (c5.2.1 + c5.2.2) / 2; let nm6 := (c6.2.1 + c6.2.2) / 2
  let nm7 := (c7.2.1 + c7.2.2) / 2; let nm8 := (c8.2.1 + c8.2.2) / 2
  let zce := 1 * ((c1.1.2 - c1.1.1 + 1) / 2) + 2 * ((c2.1.2 - c2.1.1 + 1) / 2) +
    3 * ((c3.1.2 - c3.1.1 + 1) / 2) + 4 * ((c4.1.2 - c4.1.1 + 1) / 2) +
    5 * ((c5.1.2 - c5.1.1 + 1) / 2) + 6 * ((c6.1.2 - c6.1.1 + 1) / 2) +
    7 * ((c7.1.2 - c7.1.1 + 1) / 2) + 8 * ((c8.1.2 - c8.1.1 + 1) / 2) + 10
  let nce := 1 * ((c1.2.2 - c1.2.1 + 1) / 2) + 2 * ((c2.2.2 - c2.2.1 + 1) / 2) +
    3 * ((c3.2.2 - c3.2.1 + 1) / 2) + 4 * ((c4.2.2 - c4.2.1 + 1) / 2) +
    5 * ((c5.2.2 - c5.2.1 + 1) / 2) + 6 * ((c6.2.2 - c6.2.1 + 1) / 2) +
    7 * ((c7.2.2 - c7.2.1 + 1) / 2) + 8 * ((c8.2.2 - c8.2.1 + 1) / 2) + 10
  let az := cheb8ToMonom zm1 zm2 zm3 zm4 zm5 zm6 zm7 zm8
  let an := cheb8ToMonom nm1 nm2 nm3 nm4 nm5 nm6 nm7 nm8
  let ez := zce + (lipMonom8 az + sq4MSub - 1) / sq4MSub
  let en := nce + (lipMonom8 an + sq4MSub - 1) / sq4MSub
  let M7 : ℤ := ((sq4MSub ^ 7 : ℕ) : ℤ)
  let rec loop : ℕ → Bool
    | 0 => true
    | i + 1 =>
      let p : ℤ := -(sq4MSub : ℤ) + 2 * (i : ℤ) + 1
      let zv := evalMonom8Scaled az p
      let nv := evalMonom8Scaled an p
      let zlo := zv - (ez : ℤ) * M7
      let nhi := (nv.natAbs : ℤ) + (en : ℤ) * M7
      decide (0 < zlo ∧ nhi * nhi * 1000000 ≤ (targetNum : ℤ) * zlo * zlo) && loop i
  loop sq4MSub

/-- All 15 certified Section 1 `sq4` 4-link tuples `(s1, s2, s3, s4, targetNum)` (`r_i = s_i - 1`,
upper bound = `targetNum / 10^6`). -/
def section1SQ4Specs : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (3, 3, 3, 3,  76580),
  (3, 3, 3, 4,  81938),
  (3, 3, 3, 5,  85551),
  (3, 3, 4, 4,  89085),
  (3, 3, 4, 5,  93923),
  (3, 3, 5, 5,  99605),
  (3, 4, 4, 4,  98659),
  (3, 4, 4, 5, 105169),
  (3, 4, 5, 5, 112836),
  (3, 5, 5, 5, 121884),
  (4, 4, 4, 4, 111544),
  (4, 4, 4, 5, 120345),
  (4, 4, 5, 5, 130741),
  (4, 5, 5, 5, 143046),
  (5, 5, 5, 5, 157640)
]

private lemma checkSQ4All15 :
    section1SQ4Specs.all (fun (s1, s2, s3, s4, tgt) =>
      checkSQ4Tuple (s1 - 1) (s2 - 1) (s3 - 1) (s4 - 1) tgt) = true := by
  rfl

private lemma sq4BesselTable_pos :
    ∀ r ∈ [1, 2, 3, 4], 0 < (sq4BesselTable r 1).1 := by decide

private lemma sq4BesselTable_sound (r d : ℕ) (hr : 1 ≤ r) (hr4 : r ≤ 4) :
    ((sq4BesselTable r d).1 : ℝ) / (sq4S : ℝ) ≤ su2BesselI d ((51 / 50 : ℝ) * (r : ℝ)) ∧
    su2BesselI d ((51 / 50 : ℝ) * (r : ℝ)) ≤ ((sq4BesselTable r d).2 : ℝ) / (sq4S : ℝ) := by
  have ht_eq : ((51 * r : ℕ) : ℝ) / (50 : ℝ) = (51 / 50 : ℝ) * (r : ℝ) := by push_cast; ring
  have hsq : (((51 * r : ℕ) : ℝ) / (50 : ℝ)) ^ 2 ≤ 2 * (17 : ℝ) * ((17 + d : ℕ) : ℝ) := by
    rw [ht_eq]
    have hrR : (r : ℝ) ≤ 4 := by exact_mod_cast hr4
    have h1 : ((51 / 50 : ℝ) * (r : ℝ)) ^ 2 ≤ ((51 / 50 : ℝ) * 4) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hd0 : (17 : ℝ) ≤ ((17 + d : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right 17 d
    nlinarith
  have hs := besselScaled16_sound d (51 * r) 50 sq4S (by norm_num) (by unfold sq4S; norm_num) hsq
  simp only [Nat.cast_ofNat] at hs
  rw [ht_eq] at hs
  exact hs

private lemma sq4CoeffBounds_sound (r1 r2 r3 r4 k : ℕ)
    (h1 : 1 ≤ r1 ∧ r1 ≤ 4) (h2 : 1 ≤ r2 ∧ r2 ≤ 4)
    (h3 : 1 ≤ r3 ∧ r3 ≤ 4) (h4 : 1 ≤ r4 ∧ r4 ≤ 4) (hk : 1 ≤ k) :
    let cb := sq4CoeffBounds r1 r2 r3 r4 k
    (cb.1.1 : ℝ) / (sq4SC : ℝ) ≤ sq4ZCoeff r1 r2 r3 r4 k ∧
    sq4ZCoeff r1 r2 r3 r4 k ≤ (cb.1.2 : ℝ) / (sq4SC : ℝ) ∧
    (cb.2.1 : ℝ) / (sq4SC : ℝ) ≤ sq4NCoeff r1 r2 r3 r4 k ∧
    sq4NCoeff r1 r2 r3 r4 k ≤ (cb.2.2 : ℝ) / (sq4SC : ℝ) := by
  have hb1_pos : ∀ r, 1 ≤ r → r ≤ 4 → 0 < (sq4BesselTable r 1).1 := fun r hlo hhi => by
    have hmem : r ∈ [1, 2, 3, 4] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    exact sq4BesselTable_pos r hmem
  have hb1_hi_pos : ∀ r, 1 ≤ r → r ≤ 4 → 0 < (sq4BesselTable r 1).2 := fun r hlo hhi => by
    have hs := sq4BesselTable_sound r 1 hlo hhi
    have h1p := hb1_pos r hlo hhi
    have hS : (0 : ℝ) < (sq4S : ℝ) := by unfold sq4S; norm_num
    have hle : ((sq4BesselTable r 1).1 : ℝ) ≤ ((sq4BesselTable r 1).2 : ℝ) := by
      have := hs.1.trans hs.2
      exact (div_le_div_iff_of_pos_right hS).mp this
    exact_mod_cast lt_of_lt_of_le (Nat.cast_pos.mpr h1p) hle
  have hS_pos : (0 : ℝ) < (sq4S : ℝ) := by unfold sq4S; norm_num
  have hSC_pos : (0 : ℝ) < (sq4SC : ℝ) := by unfold sq4SC; norm_num
  -- Soundness of 1 step of aProd interval multiplication
  have hstep : ∀ (alo ahi : ℕ) (x : ℝ) (r : ℕ), 1 ≤ r → r ≤ 4 →
      (alo : ℝ) / (sq4SC : ℝ) ≤ x → x ≤ (ahi : ℝ) / (sq4SC : ℝ) →
      let bk := sq4BesselTable r k
      let b1 := sq4BesselTable r 1
      (((alo * bk.1) / b1.2 : ℕ) : ℝ) / (sq4SC : ℝ) ≤
        x * (su2BesselI k ((51 / 50 : ℝ) * (r : ℝ)) / su2BesselI 1 ((51 / 50 : ℝ) * (r : ℝ))) ∧
      x * (su2BesselI k ((51 / 50 : ℝ) * (r : ℝ)) / su2BesselI 1 ((51 / 50 : ℝ) * (r : ℝ))) ≤
        (((ahi * bk.2 + b1.1 - 1) / b1.1 : ℕ) : ℝ) / (sq4SC : ℝ) := by
    intro alo ahi x r hr1 hr4 hxlo hxhi
    have hbk := sq4BesselTable_sound r k hr1 hr4
    have hb1 := sq4BesselTable_sound r 1 hr1 hr4
    have hb1l : 0 < (sq4BesselTable r 1).1 := hb1_pos r hr1 hr4
    have hb1h : 0 < (sq4BesselTable r 1).2 := hb1_hi_pos r hr1 hr4
    have hb1lR : (0 : ℝ) < ((sq4BesselTable r 1).1 : ℝ) := Nat.cast_pos.mpr hb1l
    have hb1hR : (0 : ℝ) < ((sq4BesselTable r 1).2 : ℝ) := Nat.cast_pos.mpr hb1h
    have hI1_pos : 0 < su2BesselI 1 ((51 / 50 : ℝ) * (r : ℝ)) :=
      su2BesselI_pos 1 (by positivity)
    have hIk_nn : 0 ≤ su2BesselI k ((51 / 50 : ℝ) * (r : ℝ)) :=
      (su2BesselI_pos k (by positivity)).le
    have hrat_lo : ((sq4BesselTable r k).1 : ℝ) / ((sq4BesselTable r 1).2 : ℝ) ≤
        su2BesselI k ((51 / 50 : ℝ) * (r : ℝ)) / su2BesselI 1 ((51 / 50 : ℝ) * (r : ℝ)) := by
      have heq : (((sq4BesselTable r k).1 : ℝ) / (sq4S : ℝ)) /
          (((sq4BesselTable r 1).2 : ℝ) / (sq4S : ℝ)) =
          ((sq4BesselTable r k).1 : ℝ) / ((sq4BesselTable r 1).2 : ℝ) := by field_simp [hS_pos.ne']
      rw [← heq]
      exact div_le_div₀ hIk_nn hbk.1 hI1_pos hb1.2
    have hrat_hi : su2BesselI k ((51 / 50 : ℝ) * (r : ℝ)) /
        su2BesselI 1 ((51 / 50 : ℝ) * (r : ℝ)) ≤
        ((sq4BesselTable r k).2 : ℝ) / ((sq4BesselTable r 1).1 : ℝ) := by
      have heq : (((sq4BesselTable r k).2 : ℝ) / (sq4S : ℝ)) /
          (((sq4BesselTable r 1).1 : ℝ) / (sq4S : ℝ)) =
          ((sq4BesselTable r k).2 : ℝ) / ((sq4BesselTable r 1).1 : ℝ) := by field_simp [hS_pos.ne']
      rw [← heq]
      exact div_le_div₀ (by positivity) hbk.2 (div_pos hb1lR hS_pos) hb1.1
    constructor
    · have hd1 : (((alo * (sq4BesselTable r k).1) / (sq4BesselTable r 1).2 : ℕ) : ℝ) ≤
          ((alo : ℝ) * ((sq4BesselTable r k).1 : ℝ)) / ((sq4BesselTable r 1).2 : ℝ) := by
        rw [le_div_iff₀ hb1hR]
        exact_mod_cast Nat.div_mul_le_self (alo * (sq4BesselTable r k).1) (sq4BesselTable r 1).2
      calc (((alo * (sq4BesselTable r k).1) / (sq4BesselTable r 1).2 : ℕ) : ℝ) / (sq4SC : ℝ)
          ≤ (((alo : ℝ) * ((sq4BesselTable r k).1 : ℝ)) / ((sq4BesselTable r 1).2 : ℝ)) / (sq4SC : ℝ) :=
            div_le_div_of_nonneg_right hd1 hSC_pos.le
        _ = ((alo : ℝ) / (sq4SC : ℝ)) * (((sq4BesselTable r k).1 : ℝ) / ((sq4BesselTable r 1).2 : ℝ)) := by ring
        _ ≤ x * (su2BesselI k ((51 / 50 : ℝ) * (r : ℝ)) / su2BesselI 1 ((51 / 50 : ℝ) * (r : ℝ))) :=
            mul_le_mul hxlo hrat_lo (by positivity) (by linarith [show (0 : ℝ) ≤ (alo : ℝ) / (sq4SC : ℝ) by positivity])
    · have hd2 : ((ahi : ℝ) * ((sq4BesselTable r k).2 : ℝ)) / ((sq4BesselTable r 1).1 : ℝ) ≤
          (((ahi * (sq4BesselTable r k).2 + (sq4BesselTable r 1).1 - 1) / (sq4BesselTable r 1).1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hb1lR]
        have hnat : ahi * (sq4BesselTable r k).2 ≤
            ((ahi * (sq4BesselTable r k).2 + (sq4BesselTable r 1).1 - 1) / (sq4BesselTable r 1).1) *
              (sq4BesselTable r 1).1 := by
          have hdm := Nat.div_add_mod (ahi * (sq4BesselTable r k).2 + (sq4BesselTable r 1).1 - 1)
            (sq4BesselTable r 1).1
          rw [mul_comm] at hdm
          have hlt := Nat.mod_lt (ahi * (sq4BesselTable r k).2 + (sq4BesselTable r 1).1 - 1) hb1l
          omega
        exact_mod_cast hnat
      have hx_nn : 0 ≤ x := le_trans (by positivity) hxlo
      calc x * (su2BesselI k ((51 / 50 : ℝ) * (r : ℝ)) / su2BesselI 1 ((51 / 50 : ℝ) * (r : ℝ)))
          ≤ ((ahi : ℝ) / (sq4SC : ℝ)) * (((sq4BesselTable r k).2 : ℝ) / ((sq4BesselTable r 1).1 : ℝ)) :=
            mul_le_mul hxhi hrat_hi (div_nonneg hIk_nn hI1_pos.le) (by positivity)
        _ = (((ahi : ℝ) * ((sq4BesselTable r k).2 : ℝ)) / ((sq4BesselTable r 1).1 : ℝ)) / (sq4SC : ℝ) := by ring
        _ ≤ (((ahi * (sq4BesselTable r k).2 + (sq4BesselTable r 1).1 - 1) / (sq4BesselTable r 1).1 : ℕ) : ℝ) / (sq4SC : ℝ) :=
            div_le_div_of_nonneg_right hd2 hSC_pos.le
  -- Chain 4 steps for sq4AProd
  have ha0 : ((sq4SC : ℝ) / (sq4SC : ℝ) ≤ (1 : ℝ)) ∧ ((1 : ℝ) ≤ (sq4SC : ℝ) / (sq4SC : ℝ)) := by
    rw [div_self hSC_pos.ne']; exact ⟨le_rfl, le_rfl⟩
  have ha1 := hstep sq4SC sq4SC 1 r1 h1.1 h1.2 ha0.1 ha0.2
  have ha2 := hstep _ _ _ r2 h2.1 h2.2 ha1.1 ha1.2
  have ha3 := hstep _ _ _ r3 h3.1 h3.2 ha2.1 ha2.2
  have ha4 := hstep _ _ _ r4 h4.1 h4.2 ha3.1 ha3.2
  simp only [one_mul] at ha4
  change _ ≤ sq4AProd r1 r2 r3 r4 k ∧ sq4AProd r1 r2 r3 r4 k ≤ _ at ha4
  -- Combine with Bessel bounds at r = 1
  have hbk1 := sq4BesselTable_sound 1 k le_rfl (by norm_num)
  simp only [Nat.cast_one, mul_one] at hbk1
  have hbp1 := sq4BesselTable_sound 1 (k + 1) le_rfl (by norm_num)
  simp only [Nat.cast_one, mul_one] at hbp1
  have hbm1 : (((if k > 1 then sq4BesselTable 1 (k - 1) else (0, 0)).1 : ℝ) / (sq4S : ℝ)) * ((k - 1 : ℕ) : ℝ) ≤
      ((k - 1 : ℕ) : ℝ) * su2BesselI (k - 1) (51 / 50) ∧
      ((k - 1 : ℕ) : ℝ) * su2BesselI (k - 1) (51 / 50) ≤
      (((if k > 1 then sq4BesselTable 1 (k - 1) else (0, 0)).2 : ℝ) / (sq4S : ℝ)) * ((k - 1 : ℕ) : ℝ) := by
    by_cases hgt : k > 1
    · simp only [hgt, ↓reduceIte]
      have h := sq4BesselTable_sound 1 (k - 1) le_rfl (by norm_num)
      simp only [Nat.cast_one, mul_one] at h
      exact ⟨by rw [mul_comm _ ((k - 1 : ℕ) : ℝ)]; exact mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg _),
             by rw [mul_comm ((k - 1 : ℕ) : ℝ) _]; exact mul_le_mul_of_nonneg_right h.2 (Nat.cast_nonneg _)⟩
    · have hk1 : k - 1 = 0 := by omega
      simp [hgt, hk1]
  have hA_nn : 0 ≤ sq4AProd r1 r2 r3 r4 k := le_trans (by positivity) ha4.1
  have hZ_lo : ((sq4CoeffBounds r1 r2 r3 r4 k).1.1 : ℝ) / (sq4SC : ℝ) ≤ sq4ZCoeff r1 r2 r3 r4 k := by
    unfold sq4CoeffBounds sq4ZCoeff; dsimp only
    have hd := nat_div_scale_le (k * (sq4BesselTable 1 k).1 *
      ((((((sq4SC * (sq4BesselTable r1 k).1) / (sq4BesselTable r1 1).2 *
        (sq4BesselTable r2 k).1) / (sq4BesselTable r2 1).2 *
        (sq4BesselTable r3 k).1) / (sq4BesselTable r3 1).2 *
        (sq4BesselTable r4 k).1) / (sq4BesselTable r4 1).2))) sq4S sq4SC
      (by unfold sq4S; norm_num) (by unfold sq4SC; norm_num)
    have hnat : ((k * (sq4BesselTable 1 k).1 *
        ((((((sq4SC * (sq4BesselTable r1 k).1) / (sq4BesselTable r1 1).2 *
          (sq4BesselTable r2 k).1) / (sq4BesselTable r2 1).2 *
          (sq4BesselTable r3 k).1) / (sq4BesselTable r3 1).2 *
          (sq4BesselTable r4 k).1) / (sq4BesselTable r4 1).2)) / sq4S : ℕ) : ℝ) ≤
        ((k : ℝ) * ((sq4BesselTable 1 k).1 : ℝ) *
          ((((((sq4SC * (sq4BesselTable r1 k).1) / (sq4BesselTable r1 1).2 *
            (sq4BesselTable r2 k).1) / (sq4BesselTable r2 1).2 *
            (sq4BesselTable r3 k).1) / (sq4BesselTable r3 1).2 *
            (sq4BesselTable r4 k).1) / (sq4BesselTable r4 1).2 : ℕ) : ℝ)) / (sq4S : ℝ) := by
      rw [le_div_iff₀ hS_pos]
      exact_mod_cast Nat.div_mul_le_self _ sq4S
    calc (((k * (sq4BesselTable 1 k).1 * _) / sq4S : ℕ) : ℝ) / (sq4SC : ℝ)
        ≤ (((k : ℝ) * ((sq4BesselTable 1 k).1 : ℝ) * _) / (sq4S : ℝ)) / (sq4SC : ℝ) :=
          div_le_div_of_nonneg_right hnat hSC_pos.le
      _ = ((k : ℝ) * (((sq4BesselTable 1 k).1 : ℝ) / (sq4S : ℝ))) * (_ / (sq4SC : ℝ)) := by ring
      _ ≤ ((k : ℝ) * su2BesselI k (51 / 50)) * sq4AProd r1 r2 r3 r4 k :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbk1.1 (Nat.cast_nonneg _)) ha4.1
            (div_nonneg (Nat.cast_nonneg (((((sq4SC * (sq4BesselTable r1 k).1) / (sq4BesselTable r1 1).2 *
              (sq4BesselTable r2 k).1) / (sq4BesselTable r2 1).2 *
              (sq4BesselTable r3 k).1) / (sq4BesselTable r3 1).2 *
              (sq4BesselTable r4 k).1) / (sq4BesselTable r4 1).2)) hSC_pos.le)
            (mul_nonneg (Nat.cast_nonneg _) (su2BesselI_pos k (by norm_num)).le)
  have hZ_hi : sq4ZCoeff r1 r2 r3 r4 k ≤ ((sq4CoeffBounds r1 r2 r3 r4 k).1.2 : ℝ) / (sq4SC : ℝ) := by
    unfold sq4CoeffBounds sq4ZCoeff; dsimp only
    set ahi4 := (((((sq4SC * (sq4BesselTable r1 k).2 + (sq4BesselTable r1 1).1 - 1) / (sq4BesselTable r1 1).1 *
      (sq4BesselTable r2 k).2 + (sq4BesselTable r2 1).1 - 1) / (sq4BesselTable r2 1).1 *
      (sq4BesselTable r3 k).2 + (sq4BesselTable r3 1).1 - 1) / (sq4BesselTable r3 1).1 *
      (sq4BesselTable r4 k).2 + (sq4BesselTable r4 1).1 - 1) / (sq4BesselTable r4 1).1)
    have hnat : ((k : ℝ) * ((sq4BesselTable 1 k).2 : ℝ) * (ahi4 : ℝ)) / (sq4S : ℝ) ≤
        (((k * (sq4BesselTable 1 k).2 * ahi4 + sq4S - 1) / sq4S : ℕ) : ℝ) := by
      rw [div_le_iff₀ hS_pos]
      have hdm := Nat.div_add_mod (k * (sq4BesselTable 1 k).2 * ahi4 + sq4S - 1) sq4S
      rw [mul_comm] at hdm
      have hlt := Nat.mod_lt (k * (sq4BesselTable 1 k).2 * ahi4 + sq4S - 1) (show 0 < sq4S by unfold sq4S; norm_num)
      have hle_n : k * (sq4BesselTable 1 k).2 * ahi4 ≤
          ((k * (sq4BesselTable 1 k).2 * ahi4 + sq4S - 1) / sq4S) * sq4S := by omega
      exact_mod_cast hle_n
    calc ((k : ℝ) * su2BesselI k (51 / 50)) * sq4AProd r1 r2 r3 r4 k
        ≤ ((k : ℝ) * (((sq4BesselTable 1 k).2 : ℝ) / (sq4S : ℝ))) * ((ahi4 : ℝ) / (sq4SC : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbk1.2 (Nat.cast_nonneg _)) ha4.2 hA_nn (by positivity)
      _ = (((k : ℝ) * ((sq4BesselTable 1 k).2 : ℝ) * (ahi4 : ℝ)) / (sq4S : ℝ)) / (sq4SC : ℝ) := by ring
      _ ≤ (((k * (sq4BesselTable 1 k).2 * ahi4 + sq4S - 1) / sq4S : ℕ) : ℝ) / (sq4SC : ℝ) :=
          div_le_div_of_nonneg_right hnat hSC_pos.le
  have hN_lo : ((sq4CoeffBounds r1 r2 r3 r4 k).2.1 : ℝ) / (sq4SC : ℝ) ≤ sq4NCoeff r1 r2 r3 r4 k := by
    unfold sq4CoeffBounds sq4NCoeff; dsimp only
    set bm := if k > 1 then sq4BesselTable 1 (k - 1) else (0, 0)
    set bp := sq4BesselTable 1 (k + 1)
    set alo4 := (((((sq4SC * (sq4BesselTable r1 k).1) / (sq4BesselTable r1 1).2 *
      (sq4BesselTable r2 k).1) / (sq4BesselTable r2 1).2 *
      (sq4BesselTable r3 k).1) / (sq4BesselTable r3 1).2 *
      (sq4BesselTable r4 k).1) / (sq4BesselTable r4 1).2)
    have h2S : (0 : ℝ) < ((2 * sq4S : ℕ) : ℝ) := by unfold sq4S; norm_num
    have hnat : (((((k - 1) * bm.1 + (k + 1) * bp.1) * alo4) / (2 * sq4S) : ℕ) : ℝ) ≤
        ((((k - 1 : ℕ) : ℝ) * (bm.1 : ℝ) + ((k + 1 : ℕ) : ℝ) * (bp.1 : ℝ)) * (alo4 : ℝ)) / ((2 * sq4S : ℕ) : ℝ) := by
      rw [le_div_iff₀ h2S]
      exact_mod_cast Nat.div_mul_le_self (((k - 1) * bm.1 + (k + 1) * bp.1) * alo4) (2 * sq4S)
    have hsum_lo : (1 / 2 : ℝ) * (((k - 1 : ℕ) : ℝ) * ((bm.1 : ℝ) / (sq4S : ℝ)) +
        ((k + 1 : ℕ) : ℝ) * ((bp.1 : ℝ) / (sq4S : ℝ))) ≤
        (1 / 2 : ℝ) * (((k - 1 : ℕ) : ℝ) * su2BesselI (k - 1) (51 / 50) +
        ((k + 1 : ℕ) : ℝ) * su2BesselI (k + 1) (51 / 50)) := by
      have h1_ := hbm1.1; rw [mul_comm] at h1_
      have h2_ := mul_le_mul_of_nonneg_left hbp1.1 (Nat.cast_nonneg (k + 1))
      linarith
    calc (((((k - 1) * bm.1 + (k + 1) * bp.1) * alo4) / (2 * sq4S) : ℕ) : ℝ) / (sq4SC : ℝ)
        ≤ (((((k - 1 : ℕ) : ℝ) * (bm.1 : ℝ) + ((k + 1 : ℕ) : ℝ) * (bp.1 : ℝ)) * (alo4 : ℝ)) / ((2 * sq4S : ℕ) : ℝ)) / (sq4SC : ℝ) :=
          div_le_div_of_nonneg_right hnat hSC_pos.le
      _ = ((1 / 2 : ℝ) * (((k - 1 : ℕ) : ℝ) * ((bm.1 : ℝ) / (sq4S : ℝ)) +
            ((k + 1 : ℕ) : ℝ) * ((bp.1 : ℝ) / (sq4S : ℝ)))) * ((alo4 : ℝ) / (sq4SC : ℝ)) := by
          push_cast; ring
      _ ≤ ((1 / 2 : ℝ) * (((k - 1 : ℕ) : ℝ) * su2BesselI (k - 1) (51 / 50) +
            ((k + 1 : ℕ) : ℝ) * su2BesselI (k + 1) (51 / 50))) * sq4AProd r1 r2 r3 r4 k :=
          mul_le_mul hsum_lo ha4.1 (div_nonneg (Nat.cast_nonneg alo4) hSC_pos.le) (by
            have h0 : 0 ≤ (1 / 2 : ℝ) * (((k - 1 : ℕ) : ℝ) * ((bm.1 : ℝ) / (sq4S : ℝ)) +
              ((k + 1 : ℕ) : ℝ) * ((bp.1 : ℝ) / (sq4S : ℝ))) := by positivity
            exact h0.trans hsum_lo)
  have hN_hi : sq4NCoeff r1 r2 r3 r4 k ≤ ((sq4CoeffBounds r1 r2 r3 r4 k).2.2 : ℝ) / (sq4SC : ℝ) := by
    unfold sq4CoeffBounds sq4NCoeff; dsimp only
    set bm := if k > 1 then sq4BesselTable 1 (k - 1) else (0, 0)
    set bp := sq4BesselTable 1 (k + 1)
    set ahi4 := (((((sq4SC * (sq4BesselTable r1 k).2 + (sq4BesselTable r1 1).1 - 1) / (sq4BesselTable r1 1).1 *
      (sq4BesselTable r2 k).2 + (sq4BesselTable r2 1).1 - 1) / (sq4BesselTable r2 1).1 *
      (sq4BesselTable r3 k).2 + (sq4BesselTable r3 1).1 - 1) / (sq4BesselTable r3 1).1 *
      (sq4BesselTable r4 k).2 + (sq4BesselTable r4 1).1 - 1) / (sq4BesselTable r4 1).1)
    have h2S : (0 : ℝ) < ((2 * sq4S : ℕ) : ℝ) := by unfold sq4S; norm_num
    have h2S_nat : 0 < 2 * sq4S := by unfold sq4S; norm_num
    have hnat : ((((k - 1 : ℕ) : ℝ) * (bm.2 : ℝ) + ((k + 1 : ℕ) : ℝ) * (bp.2 : ℝ)) * (ahi4 : ℝ)) / ((2 * sq4S : ℕ) : ℝ) ≤
        (((((k - 1) * bm.2 + (k + 1) * bp.2) * ahi4 + 2 * sq4S - 1) / (2 * sq4S) : ℕ) : ℝ) := by
      rw [div_le_iff₀ h2S]
      have hdm := Nat.div_add_mod (((k - 1) * bm.2 + (k + 1) * bp.2) * ahi4 + 2 * sq4S - 1) (2 * sq4S)
      rw [mul_comm] at hdm
      have hlt := Nat.mod_lt (((k - 1) * bm.2 + (k + 1) * bp.2) * ahi4 + 2 * sq4S - 1) h2S_nat
      have hle_n : ((k - 1) * bm.2 + (k + 1) * bp.2) * ahi4 ≤
          ((((k - 1) * bm.2 + (k + 1) * bp.2) * ahi4 + 2 * sq4S - 1) / (2 * sq4S)) * (2 * sq4S) := by omega
      exact_mod_cast hle_n
    have hsum_hi : (1 / 2 : ℝ) * (((k - 1 : ℕ) : ℝ) * su2BesselI (k - 1) (51 / 50) +
        ((k + 1 : ℕ) : ℝ) * su2BesselI (k + 1) (51 / 50)) ≤
        (1 / 2 : ℝ) * (((k - 1 : ℕ) : ℝ) * ((bm.2 : ℝ) / (sq4S : ℝ)) +
        ((k + 1 : ℕ) : ℝ) * ((bp.2 : ℝ) / (sq4S : ℝ))) := by
      have h1_ := hbm1.2; rw [mul_comm] at h1_
      have h2_ := mul_le_mul_of_nonneg_left hbp1.2 (Nat.cast_nonneg (k + 1))
      linarith
    calc ((1 / 2 : ℝ) * (((k - 1 : ℕ) : ℝ) * su2BesselI (k - 1) (51 / 50) +
            ((k + 1 : ℕ) : ℝ) * su2BesselI (k + 1) (51 / 50))) * sq4AProd r1 r2 r3 r4 k
        ≤ ((1 / 2 : ℝ) * (((k - 1 : ℕ) : ℝ) * ((bm.2 : ℝ) / (sq4S : ℝ)) +
            ((k + 1 : ℕ) : ℝ) * ((bp.2 : ℝ) / (sq4S : ℝ)))) * ((ahi4 : ℝ) / (sq4SC : ℝ)) :=
          mul_le_mul hsum_hi ha4.2 hA_nn (by positivity)
      _ = (((((k - 1 : ℕ) : ℝ) * (bm.2 : ℝ) + ((k + 1 : ℕ) : ℝ) * (bp.2 : ℝ)) * (ahi4 : ℝ)) / ((2 * sq4S : ℕ) : ℝ)) / (sq4SC : ℝ) := by
          push_cast; ring
      _ ≤ (((((k - 1) * bm.2 + (k + 1) * bp.2) * ahi4 + 2 * sq4S - 1) / (2 * sq4S) : ℕ) : ℝ) / (sq4SC : ℝ) :=
          div_le_div_of_nonneg_right hnat hSC_pos.le
  exact ⟨hZ_lo, hZ_hi, hN_lo, hN_hi⟩

/-- Soundness of `checkSQ4Tuple` for any `u ∈ [-1, 1]` and any tail perturbation `|ε_z|, |ε_n| ≤ 10⁻¹¹`. -/
private lemma checkSQ4Tuple_sound (r1 r2 r3 r4 targetNum : ℕ)
    (h1 : 1 ≤ r1 ∧ r1 ≤ 4) (h2 : 1 ≤ r2 ∧ r2 ≤ 4)
    (h3 : 1 ≤ r3 ∧ r3 ≤ 4) (h4 : 1 ≤ r4 ∧ r4 ≤ 4)
    (hchk : checkSQ4Tuple r1 r2 r3 r4 targetNum = true)
    {u εz εn : ℝ} (hu : |u| ≤ 1)
    (hεz : |εz| ≤ (10 : ℝ) / (sq4SC : ℝ))
    (hεn : |εn| ≤ (10 : ℝ) / (sq4SC : ℝ)) :
    0 < sq4ZSum8 r1 r2 r3 r4 u + εz ∧
    ((sq4NSum8 r1 r2 r3 r4 u + εn) / (sq4ZSum8 r1 r2 r3 r4 u + εz)) ^ 2 ≤
      (targetNum : ℝ) / 1000000 := by
  unfold checkSQ4Tuple at hchk
  dsimp only at hchk
  -- Extract loop soundness
  have hloop_all : ∀ (az an : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (ez en : ℕ) (n i : ℕ),
      i < n →
      (checkSQ4Tuple.loop targetNum az an ez en ((sq4MSub ^ 7 : ℕ) : ℤ) n = true) →
      let p : ℤ := -(sq4MSub : ℤ) + 2 * (i : ℤ) + 1
      let zv := evalMonom8Scaled az p
      let nv := evalMonom8Scaled an p
      let zlo := zv - (ez : ℤ) * ((sq4MSub ^ 7 : ℕ) : ℤ)
      let nhi := (nv.natAbs : ℤ) + (en : ℤ) * ((sq4MSub ^ 7 : ℕ) : ℤ)
      0 < zlo ∧ nhi * nhi * 1000000 ≤ (targetNum : ℤ) * zlo * zlo := by
    intro az an ez en n
    induction n with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi h
      simp only [checkSQ4Tuple.loop, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact ih i hlt h.2
      · exact h.1
  -- Pick subinterval index i ∈ {0, ..., 255} such that |u - u_m| ≤ 1 / 256
  have hu_lo : -1 ≤ u := (abs_le.mp hu).1
  have hu_hi : u ≤ 1 := (abs_le.mp hu).2
  let i0 := Nat.floor ((u + 1) * (sq4MSub : ℝ) / 2)
  let i := min i0 (sq4MSub - 1)
  have hi_lt : i < sq4MSub := by dsimp only [i]; unfold sq4MSub; omega
  let um : ℝ := ((-(sq4MSub : ℤ) + 2 * (i : ℤ) + 1 : ℤ) : ℝ) / (sq4MSub : ℝ)
  have hum_abs : |um| ≤ 1 := by
    dsimp only [um]
    rw [abs_le]
    have hM : (0 : ℝ) < (sq4MSub : ℝ) := by unfold sq4MSub; norm_num
    have hiR : (i : ℝ) ≤ (sq4MSub : ℝ) - 1 := by
      have : i + 1 ≤ sq4MSub := hi_lt
      have : (i : ℝ) + 1 ≤ (sq4MSub : ℝ) := by exact_mod_cast this
      linarith
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    rw [le_div_iff₀ hM, div_le_iff₀ hM]
    push_cast; constructor <;> linarith
  have hdist : |u - um| ≤ 1 / (sq4MSub : ℝ) := by
    dsimp only [um]
    have hM : (0 : ℝ) < (sq4MSub : ℝ) := by unfold sq4MSub; norm_num
    have hi_le : (i : ℝ) ≤ (u + 1) * (sq4MSub : ℝ) / 2 := by
      have h1_ : (i : ℝ) ≤ (i0 : ℝ) := Nat.cast_le.mpr (min_le_left _ _)
      have h2_ : (i0 : ℝ) ≤ (u + 1) * (sq4MSub : ℝ) / 2 := Nat.floor_le (by nlinarith)
      linarith
    have hle_i1 : (u + 1) * (sq4MSub : ℝ) / 2 ≤ (i : ℝ) + 1 := by
      by_cases hlt : i0 ≤ sq4MSub - 1
      · rw [show i = i0 from min_eq_left hlt]
        exact (Nat.lt_floor_add_one _).le
      · rw [show i = sq4MSub - 1 from min_eq_right (by omega)]
        have h1_ : ((sq4MSub - 1 : ℕ) : ℝ) + 1 = (sq4MSub : ℝ) := by unfold sq4MSub; norm_num
        rw [h1_]; nlinarith
    rw [abs_le]
    push_cast
    constructor
    · rw [le_sub_iff_add_le]
      have h1_ : -(1 / (sq4MSub : ℝ)) + (-(sq4MSub : ℝ) + 2 * (i : ℝ) + 1) / (sq4MSub : ℝ) =
          (-(sq4MSub : ℝ) + 2 * (i : ℝ)) / (sq4MSub : ℝ) := by ring
      rw [h1_, div_le_iff₀ hM]
      linarith
    · rw [sub_le_iff_le_add]
      have h2_ : 1 / (sq4MSub : ℝ) + (-(sq4MSub : ℝ) + 2 * (i : ℝ) + 1) / (sq4MSub : ℝ) =
          (-(sq4MSub : ℝ) + 2 * (i : ℝ) + 2) / (sq4MSub : ℝ) := by ring
      rw [h2_, le_div_iff₀ hM]
      linarith
  -- Apply hloop_all at index i
  have hcell := hloop_all _ _ _ _ sq4MSub i hi_lt hchk
  -- Helper: relate real polynomial evaluation of cheb8ToMonom to ∑_{k=1}^8 c_k U_{k-1}(x)
  have hcheb_eq : ∀ (c1 c2 c3 c4 c5 c6 c7 c8 : ℤ) (x : ℝ),
      let a := cheb8ToMonom c1 c2 c3 c4 c5 c6 c7 c8
      (a.1 : ℝ) + (a.2.1 : ℝ) * x + (a.2.2.1 : ℝ) * x ^ 2 + (a.2.2.2.1 : ℝ) * x ^ 3 +
      (a.2.2.2.2.1 : ℝ) * x ^ 4 + (a.2.2.2.2.2.1 : ℝ) * x ^ 5 +
      (a.2.2.2.2.2.2.1 : ℝ) * x ^ 6 + (a.2.2.2.2.2.2.2 : ℝ) * x ^ 7 =
      (c1 : ℝ) * chebyshevU 0 x + (c2 : ℝ) * chebyshevU 1 x + (c3 : ℝ) * chebyshevU 2 x +
      (c4 : ℝ) * chebyshevU 3 x + (c5 : ℝ) * chebyshevU 4 x + (c6 : ℝ) * chebyshevU 5 x +
      (c7 : ℝ) * chebyshevU 6 x + (c8 : ℝ) * chebyshevU 7 x := fun c1 c2 c3 c4 c5 c6 c7 c8 x => by
    obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩ := chebyshevU_monomial_0_to_7 x
    rw [u0, u1, u2, u3, u4, u5, u6, u7]
    dsimp only [cheb8ToMonom]; push_cast; ring
  have hmonom_lip : ∀ (a : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ),
      |((a.1 : ℝ) + (a.2.1 : ℝ) * u + (a.2.2.1 : ℝ) * u ^ 2 + (a.2.2.2.1 : ℝ) * u ^ 3 +
        (a.2.2.2.2.1 : ℝ) * u ^ 4 + (a.2.2.2.2.2.1 : ℝ) * u ^ 5 +
        (a.2.2.2.2.2.2.1 : ℝ) * u ^ 6 + (a.2.2.2.2.2.2.2 : ℝ) * u ^ 7) -
       ((a.1 : ℝ) + (a.2.1 : ℝ) * um + (a.2.2.1 : ℝ) * um ^ 2 + (a.2.2.2.1 : ℝ) * um ^ 3 +
        (a.2.2.2.2.1 : ℝ) * um ^ 4 + (a.2.2.2.2.2.1 : ℝ) * um ^ 5 +
        (a.2.2.2.2.2.2.1 : ℝ) * um ^ 6 + (a.2.2.2.2.2.2.2 : ℝ) * um ^ 7)| ≤
      (((lipMonom8 a + sq4MSub - 1) / sq4MSub : ℕ) : ℝ) := fun a => by
    have hdiff_eq :
        ((a.1 : ℝ) + (a.2.1 : ℝ) * u + (a.2.2.1 : ℝ) * u ^ 2 + (a.2.2.2.1 : ℝ) * u ^ 3 +
         (a.2.2.2.2.1 : ℝ) * u ^ 4 + (a.2.2.2.2.2.1 : ℝ) * u ^ 5 +
         (a.2.2.2.2.2.2.1 : ℝ) * u ^ 6 + (a.2.2.2.2.2.2.2 : ℝ) * u ^ 7) -
        ((a.1 : ℝ) + (a.2.1 : ℝ) * um + (a.2.2.1 : ℝ) * um ^ 2 + (a.2.2.2.1 : ℝ) * um ^ 3 +
         (a.2.2.2.2.1 : ℝ) * um ^ 4 + (a.2.2.2.2.2.1 : ℝ) * um ^ 5 +
         (a.2.2.2.2.2.2.1 : ℝ) * um ^ 6 + (a.2.2.2.2.2.2.2 : ℝ) * um ^ 7) =
        (a.2.1 : ℝ) * (u ^ 1 - um ^ 1) + (a.2.2.1 : ℝ) * (u ^ 2 - um ^ 2) +
        (a.2.2.2.1 : ℝ) * (u ^ 3 - um ^ 3) + (a.2.2.2.2.1 : ℝ) * (u ^ 4 - um ^ 4) +
        (a.2.2.2.2.2.1 : ℝ) * (u ^ 5 - um ^ 5) + (a.2.2.2.2.2.2.1 : ℝ) * (u ^ 6 - um ^ 6) +
        (a.2.2.2.2.2.2.2 : ℝ) * (u ^ 7 - um ^ 7) := by ring
    rw [hdiff_eq]
    have hterm : ∀ (c : ℤ) (j : ℕ), |(c : ℝ) * (u ^ j - um ^ j)| ≤
        (j : ℝ) * (c.natAbs : ℝ) * |u - um| := fun c j => by
      rw [abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs]
      calc (c.natAbs : ℝ) * |u ^ j - um ^ j|
          ≤ (c.natAbs : ℝ) * ((j : ℝ) * |u - um|) :=
            mul_le_mul_of_nonneg_left (pow_sub_pow_abs_le j hu hum_abs) (Nat.cast_nonneg _)
        _ = (j : ℝ) * (c.natAbs : ℝ) * |u - um| := by ring
    have htri :
        |(a.2.1 : ℝ) * (u ^ 1 - um ^ 1) + (a.2.2.1 : ℝ) * (u ^ 2 - um ^ 2) +
         (a.2.2.2.1 : ℝ) * (u ^ 3 - um ^ 3) + (a.2.2.2.2.1 : ℝ) * (u ^ 4 - um ^ 4) +
         (a.2.2.2.2.2.1 : ℝ) * (u ^ 5 - um ^ 5) + (a.2.2.2.2.2.2.1 : ℝ) * (u ^ 6 - um ^ 6) +
         (a.2.2.2.2.2.2.2 : ℝ) * (u ^ 7 - um ^ 7)| ≤
        (lipMonom8 a : ℝ) * |u - um| := by
      have h1 := hterm a.2.1 1; have h2 := hterm a.2.2.1 2; have h3 := hterm a.2.2.2.1 3
      have h4 := hterm a.2.2.2.2.1 4; have h5 := hterm a.2.2.2.2.2.1 5
      have h6 := hterm a.2.2.2.2.2.2.1 6; have h7 := hterm a.2.2.2.2.2.2.2 7
      have ha1 := abs_add_le
        ((a.2.1 : ℝ) * (u ^ 1 - um ^ 1) + (a.2.2.1 : ℝ) * (u ^ 2 - um ^ 2) +
         (a.2.2.2.1 : ℝ) * (u ^ 3 - um ^ 3) + (a.2.2.2.2.1 : ℝ) * (u ^ 4 - um ^ 4) +
         (a.2.2.2.2.2.1 : ℝ) * (u ^ 5 - um ^ 5) + (a.2.2.2.2.2.2.1 : ℝ) * (u ^ 6 - um ^ 6))
        ((a.2.2.2.2.2.2.2 : ℝ) * (u ^ 7 - um ^ 7))
      have ha2 := abs_add_le
        ((a.2.1 : ℝ) * (u ^ 1 - um ^ 1) + (a.2.2.1 : ℝ) * (u ^ 2 - um ^ 2) +
         (a.2.2.2.1 : ℝ) * (u ^ 3 - um ^ 3) + (a.2.2.2.2.1 : ℝ) * (u ^ 4 - um ^ 4) +
         (a.2.2.2.2.2.1 : ℝ) * (u ^ 5 - um ^ 5))
        ((a.2.2.2.2.2.2.1 : ℝ) * (u ^ 6 - um ^ 6))
      have ha3 := abs_add_le
        ((a.2.1 : ℝ) * (u ^ 1 - um ^ 1) + (a.2.2.1 : ℝ) * (u ^ 2 - um ^ 2) +
         (a.2.2.2.1 : ℝ) * (u ^ 3 - um ^ 3) + (a.2.2.2.2.1 : ℝ) * (u ^ 4 - um ^ 4))
        ((a.2.2.2.2.2.1 : ℝ) * (u ^ 5 - um ^ 5))
      have ha4 := abs_add_le
        ((a.2.1 : ℝ) * (u ^ 1 - um ^ 1) + (a.2.2.1 : ℝ) * (u ^ 2 - um ^ 2) +
         (a.2.2.2.1 : ℝ) * (u ^ 3 - um ^ 3))
        ((a.2.2.2.2.1 : ℝ) * (u ^ 4 - um ^ 4))
      have ha5 := abs_add_le
        ((a.2.1 : ℝ) * (u ^ 1 - um ^ 1) + (a.2.2.1 : ℝ) * (u ^ 2 - um ^ 2))
        ((a.2.2.2.1 : ℝ) * (u ^ 3 - um ^ 3))
      have ha6 := abs_add_le ((a.2.1 : ℝ) * (u ^ 1 - um ^ 1)) ((a.2.2.1 : ℝ) * (u ^ 2 - um ^ 2))
      unfold lipMonom8; push_cast at h1 h2 h3 h4 h5 h6 h7 ⊢; linarith
    have hceil : (lipMonom8 a : ℝ) * (1 / (sq4MSub : ℝ)) ≤
        (((lipMonom8 a + sq4MSub - 1) / sq4MSub : ℕ) : ℝ) := by
      have hM : (0 : ℝ) < (sq4MSub : ℝ) := by unfold sq4MSub; norm_num
      rw [mul_one_div, div_le_iff₀ hM]
      have hdm := Nat.div_add_mod (lipMonom8 a + sq4MSub - 1) sq4MSub
      rw [mul_comm] at hdm
      have hlt := Nat.mod_lt (lipMonom8 a + sq4MSub - 1) (show 0 < sq4MSub by unfold sq4MSub; norm_num)
      have hnat : lipMonom8 a ≤ ((lipMonom8 a + sq4MSub - 1) / sq4MSub) * sq4MSub := by omega
      exact_mod_cast hnat
    exact htri.trans ((mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg _)).trans hceil)
  have hscaled_eval : ∀ (a : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ),
      ((evalMonom8Scaled a (-(sq4MSub : ℤ) + 2 * (i : ℤ) + 1) : ℤ) : ℝ) / ((sq4MSub : ℝ) ^ 7) =
      (a.1 : ℝ) + (a.2.1 : ℝ) * um + (a.2.2.1 : ℝ) * um ^ 2 + (a.2.2.2.1 : ℝ) * um ^ 3 +
      (a.2.2.2.2.1 : ℝ) * um ^ 4 + (a.2.2.2.2.2.1 : ℝ) * um ^ 5 +
      (a.2.2.2.2.2.2.1 : ℝ) * um ^ 6 + (a.2.2.2.2.2.2.2 : ℝ) * um ^ 7 := fun a => by
    unfold evalMonom8Scaled
    dsimp only [um]
    have hM : (sq4MSub : ℝ) ≠ 0 := by unfold sq4MSub; norm_num
    push_cast
    field_simp [hM]
  -- Bound |chebyshevU (k - 1) u| ≤ k for |u| ≤ 1 via u = cos (arccos u)
  have hU_le : ∀ k : ℕ, 1 ≤ k → |chebyshevU (k - 1) u| ≤ (k : ℝ) := fun k hk => by
    have hu_cos : u = Real.cos (Real.arccos u) := (Real.cos_arccos hu_lo hu_hi).symm
    rw [hu_cos]
    have h := abs_chebyshevU_cos_le (k - 1) (Real.arccos u)
    rwa [show k - 1 + 1 = k by omega] at h
  -- Helper: interval midpoint error |x * SC - mid| ≤ (hi - lo + 1) / 2
  have hmid_err : ∀ (lo hi : ℕ) (x : ℝ),
      (lo : ℝ) / (sq4SC : ℝ) ≤ x → x ≤ (hi : ℝ) / (sq4SC : ℝ) →
      |x * (sq4SC : ℝ) - (((lo + hi) / 2 : ℕ) : ℝ)| ≤ (((hi - lo + 1) / 2 : ℕ) : ℝ) := by
    intro lo hi x hlo hhi
    have hSC : (0 : ℝ) < (sq4SC : ℝ) := by unfold sq4SC; norm_num
    have hx1 : (lo : ℝ) ≤ x * (sq4SC : ℝ) := (div_le_iff₀ hSC).mp hlo
    have hx2 : x * (sq4SC : ℝ) ≤ (hi : ℝ) := (le_div_iff₀ hSC).mp hhi
    have hlh : lo ≤ hi := by exact_mod_cast hx1.trans hx2
    have hm1 : (lo + hi) / 2 - lo ≤ (hi - lo + 1) / 2 := by omega
    have hm2 : hi - (lo + hi) / 2 ≤ (hi - lo + 1) / 2 := by omega
    have hlo_m : lo ≤ (lo + hi) / 2 := by omega
    have hm_hi : (lo + hi) / 2 ≤ hi := by omega
    rw [abs_le]
    have h1_ : (((lo + hi) / 2 : ℕ) : ℝ) - (lo : ℝ) ≤ (((hi - lo + 1) / 2 : ℕ) : ℝ) := by
      have : ((lo + hi) / 2 : ℕ) ≤ lo + (hi - lo + 1) / 2 := by omega
      have : (((lo + hi) / 2 : ℕ) : ℝ) ≤ (lo : ℝ) + (((hi - lo + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have h2_ : (hi : ℝ) - (((lo + hi) / 2 : ℕ) : ℝ) ≤ (((hi - lo + 1) / 2 : ℕ) : ℝ) := by
      have : hi ≤ (lo + hi) / 2 + (hi - lo + 1) / 2 := by omega
      have : (hi : ℝ) ≤ (((lo + hi) / 2 : ℕ) : ℝ) + (((hi - lo + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    constructor <;> linarith
  -- Apply sq4CoeffBounds_sound for k = 1..8
  have hcb : ∀ k ∈ Finset.Icc 1 8,
      let cb := sq4CoeffBounds r1 r2 r3 r4 k
      (cb.1.1 : ℝ) / (sq4SC : ℝ) ≤ sq4ZCoeff r1 r2 r3 r4 k ∧
      sq4ZCoeff r1 r2 r3 r4 k ≤ (cb.1.2 : ℝ) / (sq4SC : ℝ) ∧
      (cb.2.1 : ℝ) / (sq4SC : ℝ) ≤ sq4NCoeff r1 r2 r3 r4 k ∧
      sq4NCoeff r1 r2 r3 r4 k ≤ (cb.2.2 : ℝ) / (sq4SC : ℝ) := fun k hk =>
    sq4CoeffBounds_sound r1 r2 r3 r4 k h1 h2 h3 h4 (Finset.mem_Icc.mp hk).1
  have hSC : (0 : ℝ) < (sq4SC : ℝ) := by unfold sq4SC; norm_num
  have hM7 : (0 : ℝ) < ((sq4MSub : ℝ) ^ 7) := by unfold sq4MSub; positivity
  -- Expand sq4ZSum8 and sq4NSum8 over Icc 1 8
  have hIcc8 : (Finset.Icc 1 8 : Finset ℕ) = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
  have hsum8_err :
      ∀ (f : ℕ → ℝ) (b : ℕ → ℕ × ℕ) (ε : ℝ),
        (∀ k ∈ Finset.Icc 1 8,
          ((b k).1 : ℝ) / (sq4SC : ℝ) ≤ f k ∧ f k ≤ ((b k).2 : ℝ) / (sq4SC : ℝ)) →
        |ε| ≤ (10 : ℝ) / (sq4SC : ℝ) →
        let m : ℕ → ℕ := fun k => ((b k).1 + (b k).2) / 2
        let ce : ℕ :=
          1 * (((b 1).2 - (b 1).1 + 1) / 2) + 2 * (((b 2).2 - (b 2).1 + 1) / 2) +
          3 * (((b 3).2 - (b 3).1 + 1) / 2) + 4 * (((b 4).2 - (b 4).1 + 1) / 2) +
          5 * (((b 5).2 - (b 5).1 + 1) / 2) + 6 * (((b 6).2 - (b 6).1 + 1) / 2) +
          7 * (((b 7).2 - (b 7).1 + 1) / 2) + 8 * (((b 8).2 - (b 8).1 + 1) / 2) + 10
        let a := cheb8ToMonom (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) (m 8)
        let e : ℕ := ce + (lipMonom8 a + sq4MSub - 1) / sq4MSub
        |(∑ k ∈ Finset.Icc 1 8, f k * chebyshevU (k - 1) u + ε) * (sq4SC : ℝ) -
          ((evalMonom8Scaled a (-(sq4MSub : ℤ) + 2 * (i : ℤ) + 1) : ℤ) : ℝ) / ((sq4MSub : ℝ) ^ 7)| ≤
          (e : ℝ) := by
    intro f b ε hb hε
    dsimp only
    set m : ℕ → ℕ := fun k => ((b k).1 + (b k).2) / 2
    set a := cheb8ToMonom (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) (m 8)
    have hterm : ∀ k ∈ Finset.Icc 1 8,
        |(f k * (sq4SC : ℝ) - (m k : ℝ)) * chebyshevU (k - 1) u| ≤
          (k : ℝ) * ((((b k).2 - (b k).1 + 1) / 2 : ℕ) : ℝ) := fun k hk => by
      have hbk := hb k hk
      have h1k : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [abs_mul]
      calc |f k * (sq4SC : ℝ) - (m k : ℝ)| * |chebyshevU (k - 1) u|
          ≤ ((((b k).2 - (b k).1 + 1) / 2 : ℕ) : ℝ) * (k : ℝ) :=
            mul_le_mul (hmid_err (b k).1 (b k).2 (f k) hbk.1 hbk.2) (hU_le k h1k)
              (abs_nonneg _) (Nat.cast_nonneg _)
        _ = (k : ℝ) * ((((b k).2 - (b k).1 + 1) / 2 : ℕ) : ℝ) := by ring
    have hεS : |ε * (sq4SC : ℝ)| ≤ 10 := by
      rw [abs_mul, abs_of_pos hSC]
      exact (le_div_iff₀ hSC).mp hε
    have hexp_sum :
        (∑ k ∈ Finset.Icc 1 8, f k * chebyshevU (k - 1) u + ε) * (sq4SC : ℝ) -
          ((m 1 : ℝ) * chebyshevU 0 u + (m 2 : ℝ) * chebyshevU 1 u +
           (m 3 : ℝ) * chebyshevU 2 u + (m 4 : ℝ) * chebyshevU 3 u +
           (m 5 : ℝ) * chebyshevU 4 u + (m 6 : ℝ) * chebyshevU 5 u +
           (m 7 : ℝ) * chebyshevU 6 u + (m 8 : ℝ) * chebyshevU 7 u) =
        (f 1 * (sq4SC : ℝ) - (m 1 : ℝ)) * chebyshevU 0 u +
        (f 2 * (sq4SC : ℝ) - (m 2 : ℝ)) * chebyshevU 1 u +
        (f 3 * (sq4SC : ℝ) - (m 3 : ℝ)) * chebyshevU 2 u +
        (f 4 * (sq4SC : ℝ) - (m 4 : ℝ)) * chebyshevU 3 u +
        (f 5 * (sq4SC : ℝ) - (m 5 : ℝ)) * chebyshevU 4 u +
        (f 6 * (sq4SC : ℝ) - (m 6 : ℝ)) * chebyshevU 5 u +
        (f 7 * (sq4SC : ℝ) - (m 7 : ℝ)) * chebyshevU 6 u +
        (f 8 * (sq4SC : ℝ) - (m 8 : ℝ)) * chebyshevU 7 u +
        ε * (sq4SC : ℝ) := by
      rw [hIcc8]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.reduceSub]
      ring
    have hce_bound :
        |(∑ k ∈ Finset.Icc 1 8, f k * chebyshevU (k - 1) u + ε) * (sq4SC : ℝ) -
          ((a.1 : ℝ) + (a.2.1 : ℝ) * u + (a.2.2.1 : ℝ) * u ^ 2 + (a.2.2.2.1 : ℝ) * u ^ 3 +
           (a.2.2.2.2.1 : ℝ) * u ^ 4 + (a.2.2.2.2.2.1 : ℝ) * u ^ 5 +
           (a.2.2.2.2.2.2.1 : ℝ) * u ^ 6 + (a.2.2.2.2.2.2.2 : ℝ) * u ^ 7)| ≤
        ((1 * (((b 1).2 - (b 1).1 + 1) / 2) + 2 * (((b 2).2 - (b 2).1 + 1) / 2) +
          3 * (((b 3).2 - (b 3).1 + 1) / 2) + 4 * (((b 4).2 - (b 4).1 + 1) / 2) +
          5 * (((b 5).2 - (b 5).1 + 1) / 2) + 6 * (((b 6).2 - (b 6).1 + 1) / 2) +
          7 * (((b 7).2 - (b 7).1 + 1) / 2) + 8 * (((b 8).2 - (b 8).1 + 1) / 2) + 10 : ℕ) : ℝ) := by
      have hch := hcheb_eq (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) (m 8) u
      dsimp only at hch
      rw [hch]
      simp only [Int.cast_natCast]
      rw [hexp_sum]
      have ht1 := hterm 1 (by decide); have ht2 := hterm 2 (by decide)
      have ht3 := hterm 3 (by decide); have ht4 := hterm 4 (by decide)
      have ht5 := hterm 5 (by decide); have ht6 := hterm 6 (by decide)
      have ht7 := hterm 7 (by decide); have ht8 := hterm 8 (by decide)
      simp only [Nat.reduceSub] at ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8
      have htri1 := abs_add_le
        ((f 1 * (sq4SC : ℝ) - (m 1 : ℝ)) * chebyshevU 0 u +
         (f 2 * (sq4SC : ℝ) - (m 2 : ℝ)) * chebyshevU 1 u +
         (f 3 * (sq4SC : ℝ) - (m 3 : ℝ)) * chebyshevU 2 u +
         (f 4 * (sq4SC : ℝ) - (m 4 : ℝ)) * chebyshevU 3 u +
         (f 5 * (sq4SC : ℝ) - (m 5 : ℝ)) * chebyshevU 4 u +
         (f 6 * (sq4SC : ℝ) - (m 6 : ℝ)) * chebyshevU 5 u +
         (f 7 * (sq4SC : ℝ) - (m 7 : ℝ)) * chebyshevU 6 u +
         (f 8 * (sq4SC : ℝ) - (m 8 : ℝ)) * chebyshevU 7 u) (ε * (sq4SC : ℝ))
      have htri2 := abs_add_le
        ((f 1 * (sq4SC : ℝ) - (m 1 : ℝ)) * chebyshevU 0 u +
         (f 2 * (sq4SC : ℝ) - (m 2 : ℝ)) * chebyshevU 1 u +
         (f 3 * (sq4SC : ℝ) - (m 3 : ℝ)) * chebyshevU 2 u +
         (f 4 * (sq4SC : ℝ) - (m 4 : ℝ)) * chebyshevU 3 u +
         (f 5 * (sq4SC : ℝ) - (m 5 : ℝ)) * chebyshevU 4 u +
         (f 6 * (sq4SC : ℝ) - (m 6 : ℝ)) * chebyshevU 5 u +
         (f 7 * (sq4SC : ℝ) - (m 7 : ℝ)) * chebyshevU 6 u)
        ((f 8 * (sq4SC : ℝ) - (m 8 : ℝ)) * chebyshevU 7 u)
      have htri3 := abs_add_le
        ((f 1 * (sq4SC : ℝ) - (m 1 : ℝ)) * chebyshevU 0 u +
         (f 2 * (sq4SC : ℝ) - (m 2 : ℝ)) * chebyshevU 1 u +
         (f 3 * (sq4SC : ℝ) - (m 3 : ℝ)) * chebyshevU 2 u +
         (f 4 * (sq4SC : ℝ) - (m 4 : ℝ)) * chebyshevU 3 u +
         (f 5 * (sq4SC : ℝ) - (m 5 : ℝ)) * chebyshevU 4 u +
         (f 6 * (sq4SC : ℝ) - (m 6 : ℝ)) * chebyshevU 5 u)
        ((f 7 * (sq4SC : ℝ) - (m 7 : ℝ)) * chebyshevU 6 u)
      have htri4 := abs_add_le
        ((f 1 * (sq4SC : ℝ) - (m 1 : ℝ)) * chebyshevU 0 u +
         (f 2 * (sq4SC : ℝ) - (m 2 : ℝ)) * chebyshevU 1 u +
         (f 3 * (sq4SC : ℝ) - (m 3 : ℝ)) * chebyshevU 2 u +
         (f 4 * (sq4SC : ℝ) - (m 4 : ℝ)) * chebyshevU 3 u +
         (f 5 * (sq4SC : ℝ) - (m 5 : ℝ)) * chebyshevU 4 u)
        ((f 6 * (sq4SC : ℝ) - (m 6 : ℝ)) * chebyshevU 5 u)
      have htri5 := abs_add_le
        ((f 1 * (sq4SC : ℝ) - (m 1 : ℝ)) * chebyshevU 0 u +
         (f 2 * (sq4SC : ℝ) - (m 2 : ℝ)) * chebyshevU 1 u +
         (f 3 * (sq4SC : ℝ) - (m 3 : ℝ)) * chebyshevU 2 u +
         (f 4 * (sq4SC : ℝ) - (m 4 : ℝ)) * chebyshevU 3 u)
        ((f 5 * (sq4SC : ℝ) - (m 5 : ℝ)) * chebyshevU 4 u)
      have htri6 := abs_add_le
        ((f 1 * (sq4SC : ℝ) - (m 1 : ℝ)) * chebyshevU 0 u +
         (f 2 * (sq4SC : ℝ) - (m 2 : ℝ)) * chebyshevU 1 u +
         (f 3 * (sq4SC : ℝ) - (m 3 : ℝ)) * chebyshevU 2 u)
        ((f 4 * (sq4SC : ℝ) - (m 4 : ℝ)) * chebyshevU 3 u)
      have htri7 := abs_add_le
        ((f 1 * (sq4SC : ℝ) - (m 1 : ℝ)) * chebyshevU 0 u +
         (f 2 * (sq4SC : ℝ) - (m 2 : ℝ)) * chebyshevU 1 u)
        ((f 3 * (sq4SC : ℝ) - (m 3 : ℝ)) * chebyshevU 2 u)
      have htri8 := abs_add_le
        ((f 1 * (sq4SC : ℝ) - (m 1 : ℝ)) * chebyshevU 0 u)
        ((f 2 * (sq4SC : ℝ) - (m 2 : ℝ)) * chebyshevU 1 u)
      push_cast at ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ⊢
      linarith
    rw [hscaled_eval a]
    have htri := abs_sub_le
      ((∑ k ∈ Finset.Icc 1 8, f k * chebyshevU (k - 1) u + ε) * (sq4SC : ℝ))
      ((a.1 : ℝ) + (a.2.1 : ℝ) * u + (a.2.2.1 : ℝ) * u ^ 2 + (a.2.2.2.1 : ℝ) * u ^ 3 +
       (a.2.2.2.2.1 : ℝ) * u ^ 4 + (a.2.2.2.2.2.1 : ℝ) * u ^ 5 +
       (a.2.2.2.2.2.2.1 : ℝ) * u ^ 6 + (a.2.2.2.2.2.2.2 : ℝ) * u ^ 7)
      ((a.1 : ℝ) + (a.2.1 : ℝ) * um + (a.2.2.1 : ℝ) * um ^ 2 + (a.2.2.2.1 : ℝ) * um ^ 3 +
       (a.2.2.2.2.1 : ℝ) * um ^ 4 + (a.2.2.2.2.2.1 : ℝ) * um ^ 5 +
       (a.2.2.2.2.2.2.1 : ℝ) * um ^ 6 + (a.2.2.2.2.2.2.2 : ℝ) * um ^ 7)
    have hlip := hmonom_lip a
    calc |(∑ k ∈ Finset.Icc 1 8, f k * chebyshevU (k - 1) u + ε) * (sq4SC : ℝ) -
            ((a.1 : ℝ) + (a.2.1 : ℝ) * um + (a.2.2.1 : ℝ) * um ^ 2 + (a.2.2.2.1 : ℝ) * um ^ 3 +
             (a.2.2.2.2.1 : ℝ) * um ^ 4 + (a.2.2.2.2.2.1 : ℝ) * um ^ 5 +
             (a.2.2.2.2.2.2.1 : ℝ) * um ^ 6 + (a.2.2.2.2.2.2.2 : ℝ) * um ^ 7)|
        ≤ |(∑ k ∈ Finset.Icc 1 8, f k * chebyshevU (k - 1) u + ε) * (sq4SC : ℝ) -
            ((a.1 : ℝ) + (a.2.1 : ℝ) * u + (a.2.2.1 : ℝ) * u ^ 2 + (a.2.2.2.1 : ℝ) * u ^ 3 +
             (a.2.2.2.2.1 : ℝ) * u ^ 4 + (a.2.2.2.2.2.1 : ℝ) * u ^ 5 +
             (a.2.2.2.2.2.2.1 : ℝ) * u ^ 6 + (a.2.2.2.2.2.2.2 : ℝ) * u ^ 7)| +
          |((a.1 : ℝ) + (a.2.1 : ℝ) * u + (a.2.2.1 : ℝ) * u ^ 2 + (a.2.2.2.1 : ℝ) * u ^ 3 +
             (a.2.2.2.2.1 : ℝ) * u ^ 4 + (a.2.2.2.2.2.1 : ℝ) * u ^ 5 +
             (a.2.2.2.2.2.2.1 : ℝ) * u ^ 6 + (a.2.2.2.2.2.2.2 : ℝ) * u ^ 7) -
           ((a.1 : ℝ) + (a.2.1 : ℝ) * um + (a.2.2.1 : ℝ) * um ^ 2 + (a.2.2.2.1 : ℝ) * um ^ 3 +
             (a.2.2.2.2.1 : ℝ) * um ^ 4 + (a.2.2.2.2.2.1 : ℝ) * um ^ 5 +
             (a.2.2.2.2.2.2.1 : ℝ) * um ^ 6 + (a.2.2.2.2.2.2.2 : ℝ) * um ^ 7)| := htri
      _ ≤ ((1 * (((b 1).2 - (b 1).1 + 1) / 2) + 2 * (((b 2).2 - (b 2).1 + 1) / 2) +
            3 * (((b 3).2 - (b 3).1 + 1) / 2) + 4 * (((b 4).2 - (b 4).1 + 1) / 2) +
            5 * (((b 5).2 - (b 5).1 + 1) / 2) + 6 * (((b 6).2 - (b 6).1 + 1) / 2) +
            7 * (((b 7).2 - (b 7).1 + 1) / 2) + 8 * (((b 8).2 - (b 8).1 + 1) / 2) + 10 : ℕ) : ℝ) +
          (((lipMonom8 a + sq4MSub - 1) / sq4MSub : ℕ) : ℝ) := add_le_add hce_bound hlip
      _ = ((1 * (((b 1).2 - (b 1).1 + 1) / 2) + 2 * (((b 2).2 - (b 2).1 + 1) / 2) +
            3 * (((b 3).2 - (b 3).1 + 1) / 2) + 4 * (((b 4).2 - (b 4).1 + 1) / 2) +
            5 * (((b 5).2 - (b 5).1 + 1) / 2) + 6 * (((b 6).2 - (b 6).1 + 1) / 2) +
            7 * (((b 7).2 - (b 7).1 + 1) / 2) + 8 * (((b 8).2 - (b 8).1 + 1) / 2) + 10 +
            (lipMonom8 a + sq4MSub - 1) / sq4MSub : ℕ) : ℝ) := by push_cast; ring
  have hZ_err := hsum8_err (sq4ZCoeff r1 r2 r3 r4) (fun k => (sq4CoeffBounds r1 r2 r3 r4 k).1) εz
    (fun k hk => ⟨(hcb k hk).1, (hcb k hk).2.1⟩) hεz
  have hN_err := hsum8_err (sq4NCoeff r1 r2 r3 r4) (fun k => (sq4CoeffBounds r1 r2 r3 r4 k).2) εn
    (fun k hk => ⟨(hcb k hk).2.2.1, (hcb k hk).2.2.2⟩) hεn
  dsimp only at hZ_err hN_err hcell
  change |(sq4ZSum8 r1 r2 r3 r4 u + εz) * (sq4SC : ℝ) - _| ≤ _ at hZ_err
  change |(sq4NSum8 r1 r2 r3 r4 u + εn) * (sq4SC : ℝ) - _| ≤ _ at hN_err
  -- Extract real inequalities from hcell by dividing by M7 = (sq4MSub : ℝ)^7 > 0
  set p : ℤ := -(sq4MSub : ℤ) + 2 * (i : ℤ) + 1
  set az := cheb8ToMonom
    (((sq4CoeffBounds r1 r2 r3 r4 1).1.1 + (sq4CoeffBounds r1 r2 r3 r4 1).1.2) / 2)
    (((sq4CoeffBounds r1 r2 r3 r4 2).1.1 + (sq4CoeffBounds r1 r2 r3 r4 2).1.2) / 2)
    (((sq4CoeffBounds r1 r2 r3 r4 3).1.1 + (sq4CoeffBounds r1 r2 r3 r4 3).1.2) / 2)
    (((sq4CoeffBounds r1 r2 r3 r4 4).1.1 + (sq4CoeffBounds r1 r2 r3 r4 4).1.2) / 2)
    (((sq4CoeffBounds r1 r2 r3 r4 5).1.1 + (sq4CoeffBounds r1 r2 r3 r4 5).1.2) / 2)
    (((sq4CoeffBounds r1 r2 r3 r4 6).1.1 + (sq4CoeffBounds r1 r2 r3 r4 6).1.2) / 2)
    (((sq4CoeffBounds r1 r2 r3 r4 7).1.1 + (sq4CoeffBounds r1 r2 r3 r4 7).1.2) / 2)
    (((sq4CoeffBounds r1 r2 r3 r4 8).1.1 + (sq4CoeffBounds r1 r2 r3 r4 8).1.2) / 2)
  set an := cheb8ToMonom
    (((sq4CoeffBounds r1 r2 r3 r4 1).2.1 + (sq4CoeffBounds r1 r2 r3 r4 1).2.2) / 2)
    (((sq4CoeffBounds r1 r2 r3 r4 2).2.1 + (sq4CoeffBounds r1 r2 r3 r4 2).2.2) / 2)
    (((sq4CoeffBounds r1 r2 r3 r4 3).2.1 + (sq4CoeffBounds r1 r2 r3 r4 3).2.2) / 2)
    (((sq4CoeffBounds r1 r2 r3 r4 4).2.1 + (sq4CoeffBounds r1 r2 r3 r4 4).2.2) / 2)
    (((sq4CoeffBounds r1 r2 r3 r4 5).2.1 + (sq4CoeffBounds r1 r2 r3 r4 5).2.2) / 2)
    (((sq4CoeffBounds r1 r2 r3 r4 6).2.1 + (sq4CoeffBounds r1 r2 r3 r4 6).2.2) / 2)
    (((sq4CoeffBounds r1 r2 r3 r4 7).2.1 + (sq4CoeffBounds r1 r2 r3 r4 7).2.2) / 2)
    (((sq4CoeffBounds r1 r2 r3 r4 8).2.1 + (sq4CoeffBounds r1 r2 r3 r4 8).2.2) / 2)
  set ez : ℕ :=
    1 * (((sq4CoeffBounds r1 r2 r3 r4 1).1.2 - (sq4CoeffBounds r1 r2 r3 r4 1).1.1 + 1) / 2) +
    2 * (((sq4CoeffBounds r1 r2 r3 r4 2).1.2 - (sq4CoeffBounds r1 r2 r3 r4 2).1.1 + 1) / 2) +
    3 * (((sq4CoeffBounds r1 r2 r3 r4 3).1.2 - (sq4CoeffBounds r1 r2 r3 r4 3).1.1 + 1) / 2) +
    4 * (((sq4CoeffBounds r1 r2 r3 r4 4).1.2 - (sq4CoeffBounds r1 r2 r3 r4 4).1.1 + 1) / 2) +
    5 * (((sq4CoeffBounds r1 r2 r3 r4 5).1.2 - (sq4CoeffBounds r1 r2 r3 r4 5).1.1 + 1) / 2) +
    6 * (((sq4CoeffBounds r1 r2 r3 r4 6).1.2 - (sq4CoeffBounds r1 r2 r3 r4 6).1.1 + 1) / 2) +
    7 * (((sq4CoeffBounds r1 r2 r3 r4 7).1.2 - (sq4CoeffBounds r1 r2 r3 r4 7).1.1 + 1) / 2) +
    8 * (((sq4CoeffBounds r1 r2 r3 r4 8).1.2 - (sq4CoeffBounds r1 r2 r3 r4 8).1.1 + 1) / 2) + 10 +
    (lipMonom8 az + sq4MSub - 1) / sq4MSub
  set en : ℕ :=
    1 * (((sq4CoeffBounds r1 r2 r3 r4 1).2.2 - (sq4CoeffBounds r1 r2 r3 r4 1).2.1 + 1) / 2) +
    2 * (((sq4CoeffBounds r1 r2 r3 r4 2).2.2 - (sq4CoeffBounds r1 r2 r3 r4 2).2.1 + 1) / 2) +
    3 * (((sq4CoeffBounds r1 r2 r3 r4 3).2.2 - (sq4CoeffBounds r1 r2 r3 r4 3).2.1 + 1) / 2) +
    4 * (((sq4CoeffBounds r1 r2 r3 r4 4).2.2 - (sq4CoeffBounds r1 r2 r3 r4 4).2.1 + 1) / 2) +
    5 * (((sq4CoeffBounds r1 r2 r3 r4 5).2.2 - (sq4CoeffBounds r1 r2 r3 r4 5).2.1 + 1) / 2) +
    6 * (((sq4CoeffBounds r1 r2 r3 r4 6).2.2 - (sq4CoeffBounds r1 r2 r3 r4 6).2.1 + 1) / 2) +
    7 * (((sq4CoeffBounds r1 r2 r3 r4 7).2.2 - (sq4CoeffBounds r1 r2 r3 r4 7).2.1 + 1) / 2) +
    8 * (((sq4CoeffBounds r1 r2 r3 r4 8).2.2 - (sq4CoeffBounds r1 r2 r3 r4 8).2.1 + 1) / 2) + 10 +
    (lipMonom8 an + sq4MSub - 1) / sq4MSub
  set Z : ℝ := (sq4ZSum8 r1 r2 r3 r4 u + εz) * (sq4SC : ℝ)
  set N : ℝ := (sq4NSum8 r1 r2 r3 r4 u + εn) * (sq4SC : ℝ)
  set zvR : ℝ := ((evalMonom8Scaled az p : ℤ) : ℝ) / ((sq4MSub : ℝ) ^ 7)
  set nvR : ℝ := ((evalMonom8Scaled an p : ℤ) : ℝ) / ((sq4MSub : ℝ) ^ 7)
  have hM0 : (sq4MSub : ℝ) ≠ 0 := by unfold sq4MSub; norm_num
  have hcell1 : (0 : ℝ) < zvR - (ez : ℝ) := by
    have hc1 : (0 : ℝ) < ((evalMonom8Scaled az p - (ez : ℤ) * ((sq4MSub ^ 7 : ℕ) : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hcell.1
    have hdiv : ((evalMonom8Scaled az p - (ez : ℤ) * ((sq4MSub ^ 7 : ℕ) : ℤ) : ℤ) : ℝ) / ((sq4MSub : ℝ) ^ 7) =
        zvR - (ez : ℝ) := by
      dsimp only [zvR]; push_cast; field_simp [hM0]
    rw [← hdiv]
    exact div_pos hc1 hM7
  have hcell2 : (|nvR| + (en : ℝ)) ^ 2 * 1000000 ≤ (targetNum : ℝ) * (zvR - (ez : ℝ)) ^ 2 := by
    have hc2 : ((((evalMonom8Scaled an p).natAbs : ℤ) + (en : ℤ) * ((sq4MSub ^ 7 : ℕ) : ℤ) : ℤ) : ℝ) *
        ((((evalMonom8Scaled an p).natAbs : ℤ) + (en : ℤ) * ((sq4MSub ^ 7 : ℕ) : ℤ) : ℤ) : ℝ) * 1000000 ≤
        (targetNum : ℝ) *
          ((evalMonom8Scaled az p - (ez : ℤ) * ((sq4MSub ^ 7 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((evalMonom8Scaled az p - (ez : ℤ) * ((sq4MSub ^ 7 : ℕ) : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hcell.2
    have hnv_abs : |nvR| = (((evalMonom8Scaled an p).natAbs : ℕ) : ℝ) / ((sq4MSub : ℝ) ^ 7) := by
      dsimp only [nvR]
      rw [abs_div, abs_of_pos hM7, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hM7sq : (0 : ℝ) < (((sq4MSub : ℝ) ^ 7) ^ 2) := sq_pos_of_pos hM7
    have hdiv_le := div_le_div_of_nonneg_right hc2 hM7sq.le
    rw [hnv_abs]
    have hL : ((((evalMonom8Scaled an p).natAbs : ℕ) : ℝ) / ((sq4MSub : ℝ) ^ 7) + (en : ℝ)) ^ 2 * 1000000 =
        ((((evalMonom8Scaled an p).natAbs : ℤ) + (en : ℤ) * ((sq4MSub ^ 7 : ℕ) : ℤ) : ℤ) : ℝ) *
        ((((evalMonom8Scaled an p).natAbs : ℤ) + (en : ℤ) * ((sq4MSub ^ 7 : ℕ) : ℤ) : ℤ) : ℝ) * 1000000 /
        (((sq4MSub : ℝ) ^ 7) ^ 2) := by
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Int.cast_pow]
      field_simp [hM0]
    have hR : (targetNum : ℝ) * (zvR - (ez : ℝ)) ^ 2 =
        (targetNum : ℝ) *
          ((evalMonom8Scaled az p - (ez : ℤ) * ((sq4MSub ^ 7 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((evalMonom8Scaled az p - (ez : ℤ) * ((sq4MSub ^ 7 : ℕ) : ℤ) : ℤ) : ℝ) /
        (((sq4MSub : ℝ) ^ 7) ^ 2) := by
      dsimp only [zvR]; push_cast; field_simp [hM0]
    rw [hL, hR]
    exact hdiv_le
  have hZ_err' : |Z - zvR| ≤ (ez : ℝ) := hZ_err
  have hN_err' : |N - nvR| ≤ (en : ℝ) := hN_err
  have hZ_ge : zvR - (ez : ℝ) ≤ Z := by
    have := (abs_le.mp hZ_err').1
    linarith
  have hZ_pos : 0 < Z := lt_of_lt_of_le hcell1 hZ_ge
  have hN_le : |N| ≤ |nvR| + (en : ℝ) := by
    have h1_ : |N| - |nvR| ≤ |N - nvR| := abs_sub_abs_le_abs_sub N nvR
    linarith
  have hZ_orig_pos : 0 < sq4ZSum8 r1 r2 r3 r4 u + εz := by
    have : 0 < (sq4ZSum8 r1 r2 r3 r4 u + εz) * (sq4SC : ℝ) := hZ_pos
    exact (mul_pos_iff_of_pos_right hSC).mp this
  refine ⟨hZ_orig_pos, ?_⟩
  have hratio_eq : (sq4NSum8 r1 r2 r3 r4 u + εn) / (sq4ZSum8 r1 r2 r3 r4 u + εz) = N / Z := by
    dsimp only [N, Z]; field_simp [hSC.ne']
  rw [hratio_eq, div_pow, div_le_div_iff₀ (sq_pos_of_pos hZ_pos) (by norm_num : (0 : ℝ) < 1000000)]
  have hN2 : N ^ 2 ≤ (|nvR| + (en : ℝ)) ^ 2 := by
    rw [← sq_abs N]
    exact pow_le_pow_left₀ (abs_nonneg N) hN_le 2
  have hZ2 : (zvR - (ez : ℝ)) ^ 2 ≤ Z ^ 2 :=
    pow_le_pow_left₀ hcell1.le hZ_ge 2
  calc N ^ 2 * 1000000
      ≤ (|nvR| + (en : ℝ)) ^ 2 * 1000000 := by linarith
    _ ≤ (targetNum : ℝ) * (zvR - (ez : ℝ)) ^ 2 := hcell2
    _ ≤ (targetNum : ℝ) * Z ^ 2 := mul_le_mul_of_nonneg_left hZ2 (Nat.cast_nonneg _)

/-- Analytic `k ≥ 9` tail bound for `sq4ZCoeff` and `sq4NCoeff`:
for all `1 ≤ r1, r2, r3, r4 ≤ 4`, the infinite tails starting at `k = 9` are summable and
satisfy `|∑' m, sq4ZCoeff ... (m + 9) * chebyshevU (m + 8) (cos θ)| ≤ 10⁻¹¹` and likewise for `sq4NCoeff`. -/
theorem sq4_tail_le_1e11 (r1 r2 r3 r4 : ℕ)
    (h1 : 1 ≤ r1 ∧ r1 ≤ 4) (h2 : 1 ≤ r2 ∧ r2 ≤ 4)
    (h3 : 1 ≤ r3 ∧ r3 ≤ 4) (h4 : 1 ≤ r4 ∧ r4 ≤ 4) (θ : ℝ) :
    Summable (fun m : ℕ => sq4ZCoeff r1 r2 r3 r4 (m + 9) * chebyshevU (m + 8) (Real.cos θ)) ∧
    Summable (fun m : ℕ => sq4NCoeff r1 r2 r3 r4 (m + 9) * chebyshevU (m + 8) (Real.cos θ)) ∧
    |∑' m : ℕ, sq4ZCoeff r1 r2 r3 r4 (m + 9) * chebyshevU (m + 8) (Real.cos θ)| ≤ (10 : ℝ) / (sq4SC : ℝ) ∧
    |∑' m : ℕ, sq4NCoeff r1 r2 r3 r4 (m + 9) * chebyshevU (m + 8) (Real.cos θ)| ≤ (10 : ℝ) / (sq4SC : ℝ) := by
  -- Helper 0: (21/10)^(m+9) / (m+9)! * 4 ≤ (1/100) * (1/2)^m
  have hfac_bound : ∀ m : ℕ, ((21 / 10 : ℝ) ^ (m + 9) / ((m + 9).factorial : ℝ)) * 4 ≤
      (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => norm_num [Nat.factorial]
    | succ k ih =>
      have hstep : ((21 / 10 : ℝ) ^ (k + 1 + 9) / ((k + 1 + 9).factorial : ℝ)) * 4 =
          (((21 / 10 : ℝ) ^ (k + 9) / ((k + 9).factorial : ℝ)) * 4) *
            ((21 / 10 : ℝ) / ((k + 10 : ℕ) : ℝ)) := by
        rw [show k + 1 + 9 = (k + 9) + 1 by omega, pow_succ, Nat.factorial_succ, Nat.cast_mul]
        have hne1 : ((k + 9).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne2 : ((k + 10 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [show k + 9 + 1 = k + 10 by omega]
        field_simp [hne1, hne2]
      rw [hstep, pow_succ]
      have hratio : (21 / 10 : ℝ) / ((k + 10 : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((k + 10 : ℕ) : ℝ))]
        have : (10 : ℝ) ≤ ((k + 10 : ℕ) : ℝ) := by exact_mod_cast (show 10 ≤ k + 10 by omega)
        linarith
      calc (((21 / 10 : ℝ) ^ (k + 9) / ((k + 9).factorial : ℝ)) * 4) *
              ((21 / 10 : ℝ) / ((k + 10 : ℕ) : ℝ))
          ≤ ((1 / 100 : ℝ) * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) :=
            mul_le_mul ih hratio (by positivity) (by positivity)
        _ = (1 / 100 : ℝ) * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ)) := by ring
  -- Helper 1: for k ≥ 9 and 1 ≤ r ≤ 4, I_k(51/50 * r) / I_1(51/50 * r) ≤ (1/100) * (1/2)^(k - 9)
  have hrat_r : ∀ (r m : ℕ), 1 ≤ r → r ≤ 4 →
      su2BesselI (m + 9) ((51 / 50 : ℝ) * (r : ℝ)) /
        su2BesselI 1 ((51 / 50 : ℝ) * (r : ℝ)) ≤ (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ m := by
    intro r m hr1 hr4
    set t : ℝ := (51 / 50 : ℝ) * (r : ℝ)
    have ht_nn : 0 ≤ t := by positivity
    have ht_ge : (51 / 50 : ℝ) ≤ t := by
      dsimp only [t]
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      linarith
    have ht_le : t ≤ 21 / 5 := by
      dsimp only [t]
      have : (r : ℝ) ≤ 4 := by exact_mod_cast hr4
      linarith
    -- Lower bound I_1(t) ≥ besselTerm 1 0 t = t / 2 ≥ 1 / 2
    have hI1_ge : (1 / 2 : ℝ) ≤ su2BesselI 1 t := by
      have hge := su2BesselI_ge_besselSum 1 1 ht_nn
      have hs1 : besselSum 1 1 t = t / 2 := by
        unfold besselSum besselTerm; simp
      rw [hs1] at hge
      linarith
    -- Upper bound I_{m+9}(t) ≤ ((21/10)^(m+9) / (m+9)!) * 2
    have hIk_le : su2BesselI (m + 9) t ≤ ((21 / 10 : ℝ) ^ (m + 9) / ((m + 9).factorial : ℝ)) * 2 := by
      have hup := su2BesselI_le_exp_upper (m + 9) ht_nn
      have hpow : (t / 2) ^ (m + 9) ≤ (21 / 10 : ℝ) ^ (m + 9) :=
        pow_le_pow_left₀ (by positivity) (by linarith) (m + 9)
      have hexp : Real.exp (t ^ 2 / (4 * (((m + 9) + 1 : ℕ) : ℝ))) ≤ 2 := by
        have harg : t ^ 2 / (4 * (((m + 9) + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
          have ht2 : t ^ 2 ≤ (21 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ ht_nn ht_le 2
          have hden : (40 : ℝ) ≤ 4 * (((m + 9) + 1 : ℕ) : ℝ) := by
            have : (10 : ℝ) ≤ (((m + 9) + 1 : ℕ) : ℝ) := by exact_mod_cast (show 10 ≤ m + 9 + 1 by omega)
            linarith
          rw [div_le_iff₀ (by linarith : (0 : ℝ) < 4 * (((m + 9) + 1 : ℕ) : ℝ))]
          nlinarith
        have h1 := Real.exp_le_exp.mpr harg
        have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hneg := Real.add_one_le_exp (-(1 / 2 : ℝ))
          rw [Real.exp_neg] at hneg
          have hpos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
          have : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
            have hmul := mul_le_mul_of_nonneg_right hneg hpos.le
            rw [inv_mul_cancel₀ hpos.ne'] at hmul
            linarith
          linarith
        exact h1.trans h2
      calc su2BesselI (m + 9) t
          ≤ ((t / 2) ^ (m + 9) / ((m + 9).factorial : ℝ)) *
              Real.exp (t ^ 2 / (4 * (((m + 9) + 1 : ℕ) : ℝ))) := hup
        _ ≤ ((21 / 10 : ℝ) ^ (m + 9) / ((m + 9).factorial : ℝ)) * 2 :=
            mul_le_mul (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)) hexp
              (Real.exp_pos _).le (by positivity)
    calc su2BesselI (m + 9) t / su2BesselI 1 t
        ≤ (((21 / 10 : ℝ) ^ (m + 9) / ((m + 9).factorial : ℝ)) * 2) / (1 / 2 : ℝ) :=
          div_le_div₀ (by positivity) hIk_le (by norm_num) hI1_ge
      _ = ((21 / 10 : ℝ) ^ (m + 9) / ((m + 9).factorial : ℝ)) * 4 := by ring
      _ ≤ (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ m := hfac_bound m
  -- Helper 2: sq4AProd r1 r2 r3 r4 (m + 9) ≤ (1 / 10^8) * (1 / 2)^m
  have hr1p : (0 : ℝ) < (51 / 50 : ℝ) * (r1 : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))
  have hr2p : (0 : ℝ) < (51 / 50 : ℝ) * (r2 : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))
  have hr3p : (0 : ℝ) < (51 / 50 : ℝ) * (r3 : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))
  have hr4p : (0 : ℝ) < (51 / 50 : ℝ) * (r4 : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))
  have hA_le : ∀ m : ℕ, 0 ≤ sq4AProd r1 r2 r3 r4 (m + 9) ∧
      sq4AProd r1 r2 r3 r4 (m + 9) ≤ (1 / 100000000 : ℝ) * (1 / 2 : ℝ) ^ m := fun m => by
    unfold sq4AProd
    have hn1 : 0 ≤ su2BesselI (m + 9) ((51 / 50 : ℝ) * (r1 : ℝ)) /
        su2BesselI 1 ((51 / 50 : ℝ) * (r1 : ℝ)) :=
      div_nonneg (su2BesselI_pos _ hr1p).le (su2BesselI_pos _ hr1p).le
    have hn2 : 0 ≤ su2BesselI (m + 9) ((51 / 50 : ℝ) * (r2 : ℝ)) /
        su2BesselI 1 ((51 / 50 : ℝ) * (r2 : ℝ)) :=
      div_nonneg (su2BesselI_pos _ hr2p).le (su2BesselI_pos _ hr2p).le
    have hn3 : 0 ≤ su2BesselI (m + 9) ((51 / 50 : ℝ) * (r3 : ℝ)) /
        su2BesselI 1 ((51 / 50 : ℝ) * (r3 : ℝ)) :=
      div_nonneg (su2BesselI_pos _ hr3p).le (su2BesselI_pos _ hr3p).le
    have hn4 : 0 ≤ su2BesselI (m + 9) ((51 / 50 : ℝ) * (r4 : ℝ)) /
        su2BesselI 1 ((51 / 50 : ℝ) * (r4 : ℝ)) :=
      div_nonneg (su2BesselI_pos _ hr4p).le (su2BesselI_pos _ hr4p).le
    have hb1 := hrat_r r1 m h1.1 h1.2
    have hb2 := hrat_r r2 m h2.1 h2.2
    have hb3 := hrat_r r3 m h3.1 h3.2
    have hb4 := hrat_r r4 m h4.1 h4.2
    refine ⟨by positivity, ?_⟩
    have hmul :
        (su2BesselI (m + 9) ((51 / 50 : ℝ) * (r1 : ℝ)) / su2BesselI 1 ((51 / 50 : ℝ) * (r1 : ℝ))) *
        (su2BesselI (m + 9) ((51 / 50 : ℝ) * (r2 : ℝ)) / su2BesselI 1 ((51 / 50 : ℝ) * (r2 : ℝ))) *
        (su2BesselI (m + 9) ((51 / 50 : ℝ) * (r3 : ℝ)) / su2BesselI 1 ((51 / 50 : ℝ) * (r3 : ℝ))) *
        (su2BesselI (m + 9) ((51 / 50 : ℝ) * (r4 : ℝ)) / su2BesselI 1 ((51 / 50 : ℝ) * (r4 : ℝ))) ≤
        ((1 / 100 : ℝ) * (1 / 2 : ℝ) ^ m) * ((1 / 100 : ℝ) * (1 / 2 : ℝ) ^ m) *
        ((1 / 100 : ℝ) * (1 / 2 : ℝ) ^ m) * ((1 / 100 : ℝ) * (1 / 2 : ℝ) ^ m) := by
      gcongr
    have hpow4 : ((1 / 2 : ℝ) ^ m) ^ 4 ≤ (1 / 2 : ℝ) ^ m := by
      have hle1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
      calc ((1 / 2 : ℝ) ^ m) ^ 4 = ((1 / 2 : ℝ) ^ m) * ((1 / 2 : ℝ) ^ m) ^ 3 := by ring
        _ ≤ ((1 / 2 : ℝ) ^ m) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hnn hle1) hnn
        _ = (1 / 2 : ℝ) ^ m := mul_one _
    calc _ ≤ ((1 / 100 : ℝ) * (1 / 2 : ℝ) ^ m) * ((1 / 100 : ℝ) * (1 / 2 : ℝ) ^ m) *
              ((1 / 100 : ℝ) * (1 / 2 : ℝ) ^ m) * ((1 / 100 : ℝ) * (1 / 2 : ℝ) ^ m) := hmul
      _ = (1 / 100000000 : ℝ) * ((1 / 2 : ℝ) ^ m) ^ 4 := by ring
      _ ≤ (1 / 100000000 : ℝ) * (1 / 2 : ℝ) ^ m := by linarith
  -- Helper 3: for n ≥ 8, (n + 1)^2 * I_n(51/50) ≤ 1 / 10000
  have hI_at_1 : ∀ n : ℕ, 8 ≤ n →
      (((n + 1 : ℕ) : ℝ) ^ 2) * su2BesselI n (51 / 50) ≤ 1 / 10000 := by
    intro n hn
    have hup := su2BesselI_le_exp_upper n (by norm_num : (0 : ℝ) ≤ 51 / 50)
    have hexp : Real.exp ((51 / 50 : ℝ) ^ 2 / (4 * ((n + 1 : ℕ) : ℝ))) ≤ 2 := by
      have harg : (51 / 50 : ℝ) ^ 2 / (4 * ((n + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ((n + 1 : ℕ) : ℝ))]
        have : (9 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 9 ≤ n + 1 by omega)
        nlinarith
      have h1 := Real.exp_le_exp.mpr harg
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hneg := Real.add_one_le_exp (-(1 / 2 : ℝ))
        rw [Real.exp_neg] at hneg
        have hpos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
        have hmul := mul_le_mul_of_nonneg_right hneg hpos.le
        rw [inv_mul_cancel₀ hpos.ne'] at hmul
        linarith
      exact h1.trans h2
    have hbase : ∀ k : ℕ, (((k + 9 : ℕ) : ℝ) ^ 2) * ((51 / 100 : ℝ) ^ (k + 8) / ((k + 8).factorial : ℝ)) * 2 ≤
        1 / 10000 := by
      intro k
      induction k with
      | zero => norm_num [Nat.factorial]
      | succ j ih =>
        have hstep :
            (((j + 1 + 9 : ℕ) : ℝ) ^ 2) * ((51 / 100 : ℝ) ^ (j + 1 + 8) / ((j + 1 + 8).factorial : ℝ)) * 2 ≤
            (((j + 9 : ℕ) : ℝ) ^ 2) * ((51 / 100 : ℝ) ^ (j + 8) / ((j + 8).factorial : ℝ)) * 2 := by
          rw [show j + 1 + 8 = (j + 8) + 1 by omega,
            show (51 / 100 : ℝ) ^ (j + 8 + 1) = (51 / 100 : ℝ) ^ (j + 8) * (51 / 100) from pow_succ _ _,
            Nat.factorial_succ, Nat.cast_mul]
          have hpos : (0 : ℝ) < ((j + 8).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
          have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          have hratio : (((j + 1 + 9 : ℕ) : ℝ) ^ 2) * (51 / 100 : ℝ) ≤
              (((j + 9 : ℕ) : ℝ) ^ 2) * (((j + 8 + 1 : ℕ) : ℝ)) := by
            push_cast; nlinarith
          have hdiv : (((j + 1 + 9 : ℕ) : ℝ) ^ 2) * (51 / 100 : ℝ) / (((j + 8 + 1 : ℕ) : ℝ)) ≤
              (((j + 9 : ℕ) : ℝ) ^ 2) := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < (((j + 8 + 1 : ℕ) : ℝ)))]
            exact hratio
          have hrew :
              (((j + 1 + 9 : ℕ) : ℝ) ^ 2) * ((51 / 100 : ℝ) ^ (j + 8) * (51 / 100 : ℝ) /
                ((((j + 8 + 1 : ℕ) : ℝ) * ((j + 8).factorial : ℝ)))) * 2 =
              ((((j + 1 + 9 : ℕ) : ℝ) ^ 2) * (51 / 100 : ℝ) / (((j + 8 + 1 : ℕ) : ℝ))) *
                ((51 / 100 : ℝ) ^ (j + 8) / ((j + 8).factorial : ℝ)) * 2 := by
            have hne : (((j + 8 + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
            field_simp [hpos.ne', hne]
          rw [hrew]
          have hc_nn : 0 ≤ ((51 / 100 : ℝ) ^ (j + 8) / ((j + 8).factorial : ℝ)) * 2 := by positivity
          calc ((((j + 1 + 9 : ℕ) : ℝ) ^ 2) * (51 / 100 : ℝ) / (((j + 8 + 1 : ℕ) : ℝ))) *
                  ((51 / 100 : ℝ) ^ (j + 8) / ((j + 8).factorial : ℝ)) * 2
              = ((((j + 1 + 9 : ℕ) : ℝ) ^ 2) * (51 / 100 : ℝ) / (((j + 8 + 1 : ℕ) : ℝ))) *
                  (((51 / 100 : ℝ) ^ (j + 8) / ((j + 8).factorial : ℝ)) * 2) := by ring
            _ ≤ (((j + 9 : ℕ) : ℝ) ^ 2) * (((51 / 100 : ℝ) ^ (j + 8) / ((j + 8).factorial : ℝ)) * 2) :=
                mul_le_mul_of_nonneg_right hdiv hc_nn
            _ = (((j + 9 : ℕ) : ℝ) ^ 2) * ((51 / 100 : ℝ) ^ (j + 8) / ((j + 8).factorial : ℝ)) * 2 := by ring
        exact hstep.trans ih
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
    have hdiv51 : (51 / 50 : ℝ) / 2 = 51 / 100 := by norm_num
    rw [hdiv51] at hup
    calc (((k + 8 + 1 : ℕ) : ℝ) ^ 2) * su2BesselI (k + 8) (51 / 50)
        ≤ (((k + 8 + 1 : ℕ) : ℝ) ^ 2) * (((51 / 100 : ℝ) ^ (k + 8) / ((k + 8).factorial : ℝ)) * 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hup.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
      _ = (((k + 9 : ℕ) : ℝ) ^ 2) * ((51 / 100 : ℝ) ^ (k + 8) / ((k + 8).factorial : ℝ)) * 2 := by
          rw [show k + 8 + 1 = k + 9 by omega]; ring
      _ ≤ 1 / 10000 := hbase k
  -- Geometric series upper bound: ∑' m, (10⁻¹²) * (1/2)^m = 2 * 10⁻¹² ≤ 10 / 10^12
  have hgeom_sum : HasSum (fun m : ℕ => (1 / 1000000000000 : ℝ) * (1 / 2 : ℝ) ^ m)
      ((1 / 1000000000000 : ℝ) * 2) := by
    have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hval : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rw [hval] at hg
    exact hg.mul_left (1 / 1000000000000 : ℝ)
  have hZ_dom : ∀ m : ℕ, ‖sq4ZCoeff r1 r2 r3 r4 (m + 9) * chebyshevU (m + 8) (Real.cos θ)‖ ≤
      (1 / 1000000000000 : ℝ) * (1 / 2 : ℝ) ^ m := fun m => by
    rw [Real.norm_eq_abs, abs_mul]
    have hZnn : 0 ≤ sq4ZCoeff r1 r2 r3 r4 (m + 9) := by
      unfold sq4ZCoeff
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (su2BesselI_pos _ (by norm_num)).le) (hA_le m).1
    rw [abs_of_nonneg hZnn]
    have hchi : |chebyshevU (m + 8) (Real.cos θ)| ≤ ((m + 9 : ℕ) : ℝ) := by
      simpa only [show m + 8 + 1 = m + 9 by omega] using abs_chebyshevU_cos_le (m + 8) θ
    have hI := hI_at_1 (m + 9) (by omega)
    have hsq_le : ((m + 9 : ℕ) : ℝ) * ((m + 9 : ℕ) : ℝ) ≤ (((m + 9 + 1 : ℕ) : ℝ) ^ 2) := by
      have : ((m + 9 : ℕ) : ℝ) ≤ ((m + 9 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      nlinarith [Nat.cast_nonneg (α := ℝ) (m + 9)]
    have hcoef : ((m + 9 : ℕ) : ℝ) * su2BesselI (m + 9) (51 / 50) * ((m + 9 : ℕ) : ℝ) ≤ 1 / 10000 := by
      calc ((m + 9 : ℕ) : ℝ) * su2BesselI (m + 9) (51 / 50) * ((m + 9 : ℕ) : ℝ)
          = (((m + 9 : ℕ) : ℝ) * ((m + 9 : ℕ) : ℝ)) * su2BesselI (m + 9) (51 / 50) := by ring
        _ ≤ (((m + 9 + 1 : ℕ) : ℝ) ^ 2) * su2BesselI (m + 9) (51 / 50) :=
            mul_le_mul_of_nonneg_right hsq_le (su2BesselI_pos _ (by norm_num)).le
        _ ≤ 1 / 10000 := hI
    calc sq4ZCoeff r1 r2 r3 r4 (m + 9) * |chebyshevU (m + 8) (Real.cos θ)|
        ≤ sq4ZCoeff r1 r2 r3 r4 (m + 9) * ((m + 9 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hchi hZnn
      _ = (((m + 9 : ℕ) : ℝ) * su2BesselI (m + 9) (51 / 50) * ((m + 9 : ℕ) : ℝ)) *
            sq4AProd r1 r2 r3 r4 (m + 9) := by unfold sq4ZCoeff; ring
      _ ≤ (1 / 10000 : ℝ) * ((1 / 100000000 : ℝ) * (1 / 2 : ℝ) ^ m) :=
          mul_le_mul hcoef (hA_le m).2 (hA_le m).1 (by norm_num)
      _ = (1 / 1000000000000 : ℝ) * (1 / 2 : ℝ) ^ m := by ring
  have hN_dom : ∀ m : ℕ, ‖sq4NCoeff r1 r2 r3 r4 (m + 9) * chebyshevU (m + 8) (Real.cos θ)‖ ≤
      (1 / 1000000000000 : ℝ) * (1 / 2 : ℝ) ^ m := fun m => by
    rw [Real.norm_eq_abs, abs_mul]
    have hNnn : 0 ≤ sq4NCoeff r1 r2 r3 r4 (m + 9) := by
      unfold sq4NCoeff
      have h1_ : 0 ≤ su2BesselI (m + 9 - 1) (51 / 50) := (su2BesselI_pos _ (by norm_num)).le
      have h2_ : 0 ≤ su2BesselI (m + 9 + 1) (51 / 50) := (su2BesselI_pos _ (by norm_num)).le
      exact mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) h1_)
        (mul_nonneg (Nat.cast_nonneg _) h2_))) (hA_le m).1
    rw [abs_of_nonneg hNnn]
    have hchi : |chebyshevU (m + 8) (Real.cos θ)| ≤ ((m + 9 : ℕ) : ℝ) := by
      simpa only [show m + 8 + 1 = m + 9 by omega] using abs_chebyshevU_cos_le (m + 8) θ
    have hIm := hI_at_1 (m + 8) (by omega)
    have hIp := hI_at_1 (m + 10) (by omega)
    have hsub : m + 9 - 1 = m + 8 := by omega
    have hadd : m + 9 + 1 = m + 10 := by omega
    have h1_le : ((m + 8 : ℕ) : ℝ) * ((m + 9 : ℕ) : ℝ) ≤ (((m + 8 + 1 : ℕ) : ℝ) ^ 2) := by
      rw [show m + 8 + 1 = m + 9 by omega]
      have : ((m + 8 : ℕ) : ℝ) ≤ ((m + 9 : ℕ) : ℝ) := by exact_mod_cast (show m + 8 ≤ m + 9 by omega)
      nlinarith [Nat.cast_nonneg (α := ℝ) (m + 9)]
    have h2_le : ((m + 10 : ℕ) : ℝ) * ((m + 9 : ℕ) : ℝ) ≤ (((m + 10 + 1 : ℕ) : ℝ) ^ 2) := by
      have h_a : ((m + 10 : ℕ) : ℝ) ≤ ((m + 10 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      have h_b : ((m + 9 : ℕ) : ℝ) ≤ ((m + 10 + 1 : ℕ) : ℝ) := by exact_mod_cast (show m + 9 ≤ m + 10 + 1 by omega)
      nlinarith [Nat.cast_nonneg (α := ℝ) (m + 10), Nat.cast_nonneg (α := ℝ) (m + 9)]
    have hcoef :
        (1 / 2 : ℝ) * (((m + 9 - 1 : ℕ) : ℝ) * su2BesselI (m + 9 - 1) (51 / 50) +
          ((m + 9 + 1 : ℕ) : ℝ) * su2BesselI (m + 9 + 1) (51 / 50)) * ((m + 9 : ℕ) : ℝ) ≤
        1 / 10000 := by
      rw [hsub, hadd]
      have hA_ : ((m + 8 : ℕ) : ℝ) * su2BesselI (m + 8) (51 / 50) * ((m + 9 : ℕ) : ℝ) ≤ 1 / 10000 := by
        calc ((m + 8 : ℕ) : ℝ) * su2BesselI (m + 8) (51 / 50) * ((m + 9 : ℕ) : ℝ)
            = (((m + 8 : ℕ) : ℝ) * ((m + 9 : ℕ) : ℝ)) * su2BesselI (m + 8) (51 / 50) := by ring
          _ ≤ (((m + 8 + 1 : ℕ) : ℝ) ^ 2) * su2BesselI (m + 8) (51 / 50) :=
              mul_le_mul_of_nonneg_right h1_le (su2BesselI_pos _ (by norm_num)).le
          _ ≤ 1 / 10000 := hIm
      have hB_ : ((m + 10 : ℕ) : ℝ) * su2BesselI (m + 10) (51 / 50) * ((m + 9 : ℕ) : ℝ) ≤ 1 / 10000 := by
        calc ((m + 10 : ℕ) : ℝ) * su2BesselI (m + 10) (51 / 50) * ((m + 9 : ℕ) : ℝ)
            = (((m + 10 : ℕ) : ℝ) * ((m + 9 : ℕ) : ℝ)) * su2BesselI (m + 10) (51 / 50) := by ring
          _ ≤ (((m + 10 + 1 : ℕ) : ℝ) ^ 2) * su2BesselI (m + 10) (51 / 50) :=
              mul_le_mul_of_nonneg_right h2_le (su2BesselI_pos _ (by norm_num)).le
          _ ≤ 1 / 10000 := hIp
      linarith
    calc sq4NCoeff r1 r2 r3 r4 (m + 9) * |chebyshevU (m + 8) (Real.cos θ)|
        ≤ sq4NCoeff r1 r2 r3 r4 (m + 9) * ((m + 9 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hchi hNnn
      _ = ((1 / 2 : ℝ) * (((m + 9 - 1 : ℕ) : ℝ) * su2BesselI (m + 9 - 1) (51 / 50) +
            ((m + 9 + 1 : ℕ) : ℝ) * su2BesselI (m + 9 + 1) (51 / 50)) * ((m + 9 : ℕ) : ℝ)) *
            sq4AProd r1 r2 r3 r4 (m + 9) := by unfold sq4NCoeff; ring
      _ ≤ (1 / 10000 : ℝ) * ((1 / 100000000 : ℝ) * (1 / 2 : ℝ) ^ m) :=
          mul_le_mul hcoef (hA_le m).2 (hA_le m).1 (by norm_num)
      _ = (1 / 1000000000000 : ℝ) * (1 / 2 : ℝ) ^ m := by ring
  have hZ_sum := Summable.of_norm_bounded hgeom_sum.summable hZ_dom
  have hN_sum := Summable.of_norm_bounded hgeom_sum.summable hN_dom
  have h2_le_10 : (1 / 1000000000000 : ℝ) * 2 ≤ (10 : ℝ) / (sq4SC : ℝ) := by
    unfold sq4SC; norm_num
  refine ⟨hZ_sum, hN_sum, ?_, ?_⟩
  · calc |∑' m : ℕ, sq4ZCoeff r1 r2 r3 r4 (m + 9) * chebyshevU (m + 8) (Real.cos θ)|
        = ‖∑' m : ℕ, sq4ZCoeff r1 r2 r3 r4 (m + 9) * chebyshevU (m + 8) (Real.cos θ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' m : ℕ, ‖sq4ZCoeff r1 r2 r3 r4 (m + 9) * chebyshevU (m + 8) (Real.cos θ)‖ :=
          norm_tsum_le_tsum_norm hZ_sum.norm
      _ ≤ ∑' m : ℕ, (1 / 1000000000000 : ℝ) * (1 / 2 : ℝ) ^ m :=
          hZ_sum.norm.tsum_le_tsum hZ_dom hgeom_sum.summable
      _ = (1 / 1000000000000 : ℝ) * 2 := hgeom_sum.tsum_eq
      _ ≤ (10 : ℝ) / (sq4SC : ℝ) := h2_le_10
  · calc |∑' m : ℕ, sq4NCoeff r1 r2 r3 r4 (m + 9) * chebyshevU (m + 8) (Real.cos θ)|
        = ‖∑' m : ℕ, sq4NCoeff r1 r2 r3 r4 (m + 9) * chebyshevU (m + 8) (Real.cos θ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' m : ℕ, ‖sq4NCoeff r1 r2 r3 r4 (m + 9) * chebyshevU (m + 8) (Real.cos θ)‖ :=
          norm_tsum_le_tsum_norm hN_sum.norm
      _ ≤ ∑' m : ℕ, (1 / 1000000000000 : ℝ) * (1 / 2 : ℝ) ^ m :=
          hN_sum.norm.tsum_le_tsum hN_dom hgeom_sum.summable
      _ = (1 / 1000000000000 : ℝ) * 2 := hgeom_sum.tsum_eq
      _ ≤ (10 : ℝ) / (sq4SC : ℝ) := h2_le_10

/-- **Kernel-Verified All-15 Section 1 `sq4` 4-Link Character-Ratio Bounds (`section1_sq4_all15_cert_102`)**:
Unconditionally proves in Lean's kernel (zero 721-point grid heuristic, zero `native_decide`)
that for EVERY one of the 15 sorted 4-tuples `(s1, s2, s3, s4, targetNum) ∈ section1SQ4Specs`
(with `r_i = s_i - 1 ∈ {2, 3, 4}`) and EVERY real angle `θ : ℝ`, the full infinite-series
4-link character-ratio squared satisfies
`((∑'_{k≥1} n_k U_{k-1}(cos θ)) / (∑'_{k≥1} z_k U_{k-1}(cos θ)))^2 ≤ targetNum / 10^6`,
with denominator strictly positive. -/
theorem section1_sq4_all15_cert_102 :
    ∀ spec ∈ section1SQ4Specs,
      let (s1, s2, s3, s4, targetNum) := spec
      let r1 := s1 - 1; let r2 := s2 - 1; let r3 := s3 - 1; let r4 := s4 - 1
      ∀ θ : ℝ,
        let Z := ∑' m : ℕ, sq4ZCoeff r1 r2 r3 r4 (m + 1) * chebyshevU m (Real.cos θ)
        let N := ∑' m : ℕ, sq4NCoeff r1 r2 r3 r4 (m + 1) * chebyshevU m (Real.cos θ)
        0 < Z ∧ (N / Z) ^ 2 ≤ (targetNum : ℝ) / 1000000 := by
  intro ⟨s1, s2, s3, s4, targetNum⟩ hmem θ
  dsimp only
  have hchk : checkSQ4Tuple (s1 - 1) (s2 - 1) (s3 - 1) (s4 - 1) targetNum = true :=
    List.all_eq_true.mp checkSQ4All15 (s1, s2, s3, s4, targetNum) hmem
  have hr_bds :
      (1 ≤ s1 - 1 ∧ s1 - 1 ≤ 4) ∧ (1 ≤ s2 - 1 ∧ s2 - 1 ≤ 4) ∧
      (1 ≤ s3 - 1 ∧ s3 - 1 ≤ 4) ∧ (1 ≤ s4 - 1 ∧ s4 - 1 ≤ 4) := by
    simp only [section1SQ4Specs, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      cases h <;> decide
  set r1 := s1 - 1; set r2 := s2 - 1; set r3 := s3 - 1; set r4 := s4 - 1
  obtain ⟨hZ_sum, hN_sum, hZ_tail, hN_tail⟩ :=
    sq4_tail_le_1e11 r1 r2 r3 r4 hr_bds.1 hr_bds.2.1 hr_bds.2.2.1 hr_bds.2.2.2 θ
  -- Split ∑'_{m≥0} f(m+1) U_m(cos θ) = ∑_{k=1}^8 f(k) U_{k-1}(cos θ) + ∑'_{m≥0} f(m+9) U_{m+8}(cos θ)
  have hsplit : ∀ (f : ℕ → ℝ),
      Summable (fun m : ℕ => f (m + 9) * chebyshevU (m + 8) (Real.cos θ)) →
      (∑' m : ℕ, f (m + 1) * chebyshevU m (Real.cos θ)) =
        (∑ k ∈ Finset.Icc 1 8, f k * chebyshevU (k - 1) (Real.cos θ)) +
        (∑' m : ℕ, f (m + 9) * chebyshevU (m + 8) (Real.cos θ)) := by
    intro f hsum
    have hsum1 : Summable (fun m : ℕ => f (m + 1) * chebyshevU m (Real.cos θ)) := by
      rw [← summable_nat_add_iff 8]
      simpa only [show ∀ m : ℕ, m + 8 + 1 = m + 9 by intro m; omega] using hsum
    rw [← hsum1.sum_add_tsum_nat_add 8]
    refine congrArg₂ (· + ·) ?_ ?_
    · have h8 : (Finset.range 8 : Finset ℕ) = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
      have hIcc : (Finset.Icc 1 8 : Finset ℕ) = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
      rw [h8, hIcc]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.reduceSub, Nat.reduceAdd, zero_add]
    · exact tsum_congr fun m => by rw [show m + 8 + 1 = m + 9 by omega]
  rw [hsplit (sq4ZCoeff r1 r2 r3 r4) hZ_sum, hsplit (sq4NCoeff r1 r2 r3 r4) hN_sum]
  exact checkSQ4Tuple_sound r1 r2 r3 r4 targetNum
    hr_bds.1 hr_bds.2.1 hr_bds.2.2.1 hr_bds.2.2.2 hchk
    (Real.abs_cos_le_one θ) hZ_tail hN_tail

end SQ4KernelCert

end SU2Separation
