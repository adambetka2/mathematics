module

public import su2_separation.section0_1_cert
public import su2_separation.wilson_bridge

/-!
# Sections 2, 3, and 4 Formal Certificates at `β = 51/50 = 1.020`

This module formalizes the Sections 2, 3, and 4 algebraic, spectral, fixed-point, and
non-Abelian separation certificates at `β = 51/50 = 1.020` with **zero `sorry`**,
**zero custom axioms**, and **zero `native_decide`**:

1. **General Section 2 Engines (`collatz_wielandt_pow_bound`, `minkowski_two_case_shift_sound`)**:
   - Matrix power bound `(M^m v)_i ≤ α ρ^m u_i` from any nonnegative Collatz–Wielandt witness.
   - Universal 2-case Minkowski-in-`ℓ^{2(1-θ)}` shift-ratio soundness for ALL `t ≥ 1`,
     connecting `p4State_closed_forms`, `p4State_le_asymp`, `p4State_step_ratio_t2`, and
     `minkowski_box_max_bound`.
2. **Exact Section 2C / 2D / 2E Certificates at `β = 51/50`**:
   - `open_ear_9orbit_post_fixed_point_102`: exact 9-orbit `B₄`-quotiented open-ear
     Knaster–Tarski post-fixed-point `openEarOp102 certT1_102 ≤ certT1_102`.
   - `section2_2ch_perron_cert_102`: algebraic certification of the 2-channel Perron
     eigenvalue `lam_2ch ≤ 10071/10000` and odd-root trace factor `≤ 102/100` for all `m ≥ 4`.
   - `collatz_wielandt_9orbit_k1_cert_102`: exact 9-orbit `k = 1` non-backtracking walk matrix
     Collatz–Wielandt inequality `M9 @ u9 ≤ (890/1000) u9` with `(890/1000) * (11191/10000) < 1`.
3. **Exact `DMAX = 3` Racah–Wigner `6j²` `K₄` Contraction at `β = 51/50`**:
   - `wigner6jSq_fin3_eq_nat36`: verifies `36 * wigner6jSq a b c f e d ∈ ℕ` on all `3^6 = 729`
     spin tuples (`pure decide`).
   - `k4_fin3_poly_cert`: verifies all 28 exact `DMAX = 3` `K₄` bivariate polynomials
     (`sp4`, `d1`, `d3` for both exact `SU(2)` `6j²` and Abelianized `6j² = 1`) directly from
     the `47` triangle-allowed `Fin 3^6` tuples and `wigner6jSq` (`pure decide`).
   - `su2_exact_6j_bare_contraction_102`: directly from literal `YMMassGap.su2WilsonRatio (51/50)`,
     proves the Knaster–Tarski post-fixed-point `(a4*, a34*, a33*) = (17/1000, 6/1000, 7/1000)`
     and strict contraction `k4_d1 < 32/100`, `k4_d3 < 73/100`, `k3_d3 < 81/100` (all `< 1`).
4. **Unconditional Section 4 Separation Controls at `β = 51/50`**:
   - `u1_kirchhoff_poly_cert`: verifies the exact `U(1)` `K₃` and `K₄` polynomials directly from
     Kirchhoff-neutral charge counts over `{-1, 0, +1}^3` and `{-1, 0, +1}^6` (`pure decide`).
   - `u1_l4_divergence_at_102`: directly from literal `su2BesselI 1 (51/50) / su2BesselI 0 (51/50)`,
     proves unconditional divergence to `+∞` of the 4D `U(1)` `L = 4` recursion (`≥ 4 * (6/5)^k`),
     and continuous global failure for ALL `(c4, c3, c2) ∈ (0, ∞)^3`.
   - `abelianized_su2_global_failure_at_102`: directly from literal `su2WilsonRatio (51/50)`,
     proves unconditional global failure `1 < max(k4_d1, k4_d3, k3_d3)` for ALL continuous
     `(c4, c3) ∈ (0, ∞)^2` when `6j² ↦ 1` and `1/d ↦ 1`.
5. **Honest End-to-End Assembly (`Beta102ExternalNumericalCert` &
   `su2_102_complete_separation_bridge`)**:
   - Explicitly isolates ONLY the genuinely external heavy computations (Section 1 `S³`
     quadrature / `mpmath.iv` moments, Section 2 `1,557,292`-orbit `k = 7` `no-8-ALL`
     directed-rounding propagation, and the full `DMAX = 11` 37-channel `Stride3PolymerRep`
     construction) and assembles them with all unconditional Lean 4 certificates and
     `wilson_102_transferGap_of_stride3_rep`.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators
open Real Finset YMMassGap YMMassGap.ClayTrack YMMassGap.MultiscalePolymer YMMassGap.VolumeGap

namespace SU2Separation

/-! ## 1. General Spectral (`Collatz–Wielandt`) and 2-Case Minkowski Engines -/

noncomputable section SpectralAndMinkowski

/-- Matrix-vector multiplication on `Fin N → ℝ`. -/
def matVecMul {N : ℕ} (M : Fin N → Fin N → ℝ) (v : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, M i j * v j

/-- **General Collatz–Wielandt Power Bound (`collatz_wielandt_pow_bound`)**:
If `M ≥ 0`, `u ≥ 0`, `ρ ≥ 0`, `M u ≤ ρ u`, and `v ≤ α u` with `α ≥ 0`, then for every
step `m : ℕ` and index `i : Fin N`, `(M^m v)_i ≤ α * ρ^m * u_i`. -/
theorem collatz_wielandt_pow_bound {N : ℕ} (M : Fin N → Fin N → ℝ) (u v : Fin N → ℝ)
    {ρ α : ℝ} (hM : ∀ i j, 0 ≤ M i j) (hρ : 0 ≤ ρ) (hα : 0 ≤ α)
    (hMu : ∀ i, matVecMul M u i ≤ ρ * u i)
    (hv : ∀ i, v i ≤ α * u i) :
    ∀ (m : ℕ) (i : Fin N), (matVecMul M)^[m] v i ≤ α * ρ ^ m * u i := by
  intro m
  induction m with
  | zero =>
    intro i
    simpa using hv i
  | succ k ih =>
    intro i
    rw [Function.iterate_succ_apply']
    unfold matVecMul
    calc ∑ j : Fin N, M i j * (matVecMul M)^[k] v j
        ≤ ∑ j : Fin N, M i j * (α * ρ ^ k * u j) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hM i j)
      _ = (α * ρ ^ k) * matVecMul M u i := by
          unfold matVecMul; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (α * ρ ^ k) * (ρ * u i) :=
          mul_le_mul_of_nonneg_left (hMu i) (mul_nonneg hα (pow_nonneg hρ k))
      _ = α * ρ ^ (k + 1) * u i := by rw [pow_succ]; ring

private lemma p4State_zero_eq_one {t : ℕ} (ht : 1 ≤ t) : p4State t 0 = 1 :=
  (p4State_closed_forms ht).1

private lemma p4State_pos {t q : ℕ} (ht : 1 ≤ t) (hq : q ≤ 4) : (0 : ℚ) < p4State t q := by
  have hcf := p4State_closed_forms ht
  have htq : (0 : ℚ) < (t : ℚ) := by exact_mod_cast ht
  interval_cases q
  · rw [hcf.1]; norm_num
  · rw [hcf.2.1]; positivity
  · rw [hcf.2.2.1]; positivity
  · rw [hcf.2.2.2.1]; positivity
  · rw [hcf.2.2.2.2]; positivity

/-- **Universal 2-Case Minkowski-in-`ℓ^{2(1-θ)}` Shift-Ratio Soundness
(`minkowski_two_case_shift_sound`)**:
Combines exact `t = 1` evaluation with the linear box-maximum certificate for `t ≥ 2`
(powered by `p4State_le_asymp`, `p4State_step_ratio_t2`, and `minkowski_box_max_bound`)
to certify the inside-Hölder shift multiplier `R_s1` for **all** `t ≥ 1`. -/
theorem minkowski_two_case_shift_sound
    (W om : Fin 5 → ℝ) (hW : ∀ q, 0 ≤ W q) (hom : ∀ q, 0 ≤ om q)
    {θ R_s1 : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (h_t1 :
      ∑ q : Fin 5, W q * om q ^ θ * (p4State 2 q.val : ℝ) ^ (1 - θ) ≤
        R_s1 * ∑ q : Fin 5, W q * om q ^ θ * (p4State 1 q.val : ℝ) ^ (1 - θ))
    (h_t2 :
      ∑ q ∈ Finset.univ.erase (0 : Fin 5),
        (W q * om q ^ θ * (((85 / 4 : ℝ) ^ q.val) ^ (1 - θ))) *
          max 0 ((((p4State 3 q.val : ℝ) / (p4State 2 q.val : ℝ)) ^ (1 - θ)) - R_s1) ≤
        (R_s1 - 1) * (W 0 * om 0 ^ θ)) :
    ∀ t : ℕ, 1 ≤ t →
      ∑ q : Fin 5, W q * om q ^ θ * (p4State (t + 1) q.val : ℝ) ^ (1 - θ) ≤
        R_s1 * ∑ q : Fin 5, W q * om q ^ θ * (p4State t q.val : ℝ) ^ (1 - θ) := by
  intro t ht
  have hthb : 0 ≤ 1 - θ := by linarith
  by_cases ht1 : t = 1
  · subst ht1; exact h_t1
  · have ht2 : 2 ≤ t := by omega
    set s : Finset (Fin 5) := Finset.univ.erase 0
    let a : Fin 5 → ℝ := fun q => W q * om q ^ θ * (p4State t q.val : ℝ) ^ (1 - θ)
    let A : Fin 5 → ℝ := fun q => W q * om q ^ θ * (((85 / 4 : ℝ) ^ q.val) ^ (1 - θ))
    let c : Fin 5 → ℝ := fun q => ((p4State 3 q.val : ℝ) / (p4State 2 q.val : ℝ)) ^ (1 - θ)
    let W0 : ℝ := W 0 * om 0 ^ θ
    have h0_t : (p4State t 0 : ℝ) ^ (1 - θ) = 1 := by
      rw [p4State_zero_eq_one ht]; simp
    have h0_t1 : (p4State (t + 1) 0 : ℝ) ^ (1 - θ) = 1 := by
      rw [p4State_zero_eq_one (by omega)]; simp
    have hsplit_lhs :
        ∑ q : Fin 5, W q * om q ^ θ * (p4State (t + 1) q.val : ℝ) ^ (1 - θ) =
          W0 + ∑ q ∈ s, W q * om q ^ θ * (p4State (t + 1) q.val : ℝ) ^ (1 - θ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 5))]
      simp only [Fin.val_zero, h0_t1, mul_one, W0, s]
    have hsplit_rhs :
        ∑ q : Fin 5, W q * om q ^ θ * (p4State t q.val : ℝ) ^ (1 - θ) =
          W0 + ∑ q ∈ s, a q := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 5))]
      simp only [Fin.val_zero, h0_t, mul_one, W0, a, s]
    have hstep_le : ∀ q ∈ s,
        W q * om q ^ θ * (p4State (t + 1) q.val : ℝ) ^ (1 - θ) ≤ a q * c q := fun q _ => by
      have hq4 : q.val ≤ 4 := by omega
      have hp2 : (0 : ℝ) < (p4State 2 q.val : ℝ) := by
        exact_mod_cast p4State_pos (t := 2) (by omega) hq4
      have hpt : (0 : ℝ) < (p4State t q.val : ℝ) := by
        exact_mod_cast p4State_pos ht hq4
      have hp3 : (0 : ℝ) < (p4State 3 q.val : ℝ) := by
        exact_mod_cast p4State_pos (t := 3) (by omega) hq4
      have hratQ := p4State_step_ratio_t2 ht2 hq4
      have hratR : (p4State (t + 1) q.val : ℝ) * (p4State 2 q.val : ℝ) ≤
          (p4State 3 q.val : ℝ) * (p4State t q.val : ℝ) := by exact_mod_cast hratQ
      have hdiv : (p4State (t + 1) q.val : ℝ) ≤
          ((p4State 3 q.val : ℝ) / (p4State 2 q.val : ℝ)) * (p4State t q.val : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hp2]; exact hratR
      have hrpow : (p4State (t + 1) q.val : ℝ) ^ (1 - θ) ≤
          c q * (p4State t q.val : ℝ) ^ (1 - θ) := by
        dsimp only [c]
        rw [← Real.mul_rpow (div_nonneg hp3.le hp2.le) hpt.le]
        exact Real.rpow_le_rpow (by exact_mod_cast (p4State_pos (by omega) hq4).le) hdiv hthb
      have hWom : 0 ≤ W q * om q ^ θ := mul_nonneg (hW q) (Real.rpow_nonneg (hom q) θ)
      calc W q * om q ^ θ * (p4State (t + 1) q.val : ℝ) ^ (1 - θ)
          ≤ W q * om q ^ θ * (c q * (p4State t q.val : ℝ) ^ (1 - θ)) :=
            mul_le_mul_of_nonneg_left hrpow hWom
        _ = a q * c q := by dsimp only [a]; ring
    have ha_nn : ∀ q ∈ s, 0 ≤ a q := fun q _ => by
      have hpt : (0 : ℝ) ≤ (p4State t q.val : ℝ) := by
        exact_mod_cast (p4State_pos ht (by omega)).le
      exact mul_nonneg (mul_nonneg (hW q) (Real.rpow_nonneg (hom q) θ)) (Real.rpow_nonneg hpt _)
    have ha_le : ∀ q ∈ s, a q ≤ A q := fun q _ => by
      have hq4 : q.val ≤ 4 := by omega
      have hpt : (0 : ℝ) ≤ (p4State t q.val : ℝ) := by exact_mod_cast (p4State_pos ht hq4).le
      have hasymQ : p4State t q.val ≤ (85 / 4 : ℚ) ^ q.val := p4State_le_asymp ht hq4
      have hasym : (p4State t q.val : ℝ) ≤ (85 / 4 : ℝ) ^ q.val := by
        simpa using (show ((p4State t q.val : ℚ) : ℝ) ≤ (((85 / 4 : ℚ) ^ q.val : ℚ) : ℝ) by
          exact_mod_cast hasymQ)
      have hWom : 0 ≤ W q * om q ^ θ := mul_nonneg (hW q) (Real.rpow_nonneg (hom q) θ)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpt hasym hthb) hWom
    rw [hsplit_lhs, hsplit_rhs]
    calc W0 + ∑ q ∈ s, W q * om q ^ θ * (p4State (t + 1) q.val : ℝ) ^ (1 - θ)
        ≤ W0 + ∑ q ∈ s, a q * c q := add_le_add le_rfl (Finset.sum_le_sum hstep_le)
      _ ≤ R_s1 * (W0 + ∑ q ∈ s, a q) := minkowski_box_max_bound s a A c W0 R_s1 ha_nn ha_le h_t2

end SpectralAndMinkowski

/-! ## 2. Exact Section 2C, 2D, and 2E Certificates at `β = 51/50 = 1.020` -/

noncomputable section Section2Cert102

/-- Exact 9-orbit `B₄`-quotiented endpoint boundary-codimension `kv` of `[0, 3]^4` directed edges. -/
def orbKv9 : Fin 9 → ℕ
  | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 3 | ⟨6, _⟩ => 2 | ⟨7, _⟩ => 2 | ⟨8, _⟩ => 1

/-- Exact 9-orbit link-type index `lt ∈ Fin 6` (`(1,1),(1,2),(2,2),(2,3),(3,3),(3,4)`). -/
def orbLt9 : Fin 9 → Fin 6
  | ⟨0, _⟩ => ⟨5, by omega⟩ | ⟨1, _⟩ => ⟨3, by omega⟩ | ⟨2, _⟩ => ⟨5, by omega⟩
  | ⟨3, _⟩ => ⟨4, by omega⟩ | ⟨4, _⟩ => ⟨1, by omega⟩ | ⟨5, _⟩ => ⟨3, by omega⟩
  | ⟨6, _⟩ => ⟨2, by omega⟩ | ⟨7, _⟩ => ⟨1, by omega⟩ | ⟨8, _⟩ => ⟨0, by omega⟩

/-- Exact 9×9 non-switching transition count matrix `N_nosw` on `B₄` edge orbits. -/
def openEarNnosw (i j : Fin 9) : ℕ :=
  match i.val, j.val with
  | 0, 1 => 2 | 0, 3 => 1
  | 1, 4 => 1 | 1, 5 => 1 | 1, 6 => 2
  | 2, 0 => 2
  | 3, 1 => 2 | 3, 2 => 1
  | 4, 7 => 2 | 4, 8 => 3
  | 5, 1 => 1 | 5, 2 => 1 | 5, 3 => 1
  | 6, 4 => 1 | 6, 5 => 2 | 6, 6 => 1
  | 7, 5 => 2 | 7, 6 => 2
  | 8, 7 => 3 | 8, 8 => 2
  | _, _ => 0

/-- Exact 9×9 face-switching transition count matrix `N_sw` on `B₄` edge orbits. -/
def openEarNsw (i j : Fin 9) : ℕ :=
  match i.val, j.val with
  | 0, 1 => 4 | 0, 3 => 2
  | 1, 4 => 1 | 1, 5 => 1 | 1, 6 => 2
  | 2, 0 => 7
  | 3, 1 => 4 | 3, 2 => 2
  | 5, 1 => 3 | 5, 2 => 2 | 5, 3 => 2
  | 6, 4 => 1 | 6, 5 => 2 | 6, 6 => 1
  | 7, 4 => 1 | 7, 5 => 2 | 7, 6 => 2
  | _, _ => 0

/-- Certified rational upper bounds on `w_ear_step` by link type `lt ∈ Fin 6` at `β = 51/50`. -/
def wEar102 : Fin 6 → ℝ
  | ⟨0, _⟩ => 679 / 25000
  | ⟨1, _⟩ => 541 / 20000
  | ⟨2, _⟩ => 2399 / 100000
  | ⟨3, _⟩ => 77 / 3125
  | ⟨4, _⟩ => 247 / 12500
  | ⟨5, _⟩ => 123 / 6250

/-- Certified rational upper bounds on `sw1` by vertex codimension `kv ∈ {1,2,3,4}` at `β = 51/50`. -/
def sw1ByK102 : ℕ → ℝ
  | 2 => 279 / 25000
  | 3 => 759 / 25000
  | 4 => 637 / 20000
  | _ => 0

/-- Certified 9-orbit open-ear post-fixed-point witness `T₁*` at `β = 51/50`. -/
def certT1_102 : Fin 9 → ℝ
  | ⟨0, _⟩ => 937 / 10000
  | ⟨1, _⟩ => 667 / 5000
  | ⟨2, _⟩ => 527 / 10000
  | ⟨3, _⟩ => 917 / 10000
  | ⟨4, _⟩ => 473 / 2500
  | ⟨5, _⟩ => 167 / 2000
  | ⟨6, _⟩ => 1311 / 10000
  | ⟨7, _⟩ => 49 / 400
  | ⟨8, _⟩ => 1839 / 10000

/-- Exact 9-orbit open-ear monotone operator at `β = 51/50` (using `17321/10000 > √3`). -/
def openEarOp102 (T : Fin 9 → ℝ) (i : Fin 9) : ℝ :=
  ∑ j : Fin 9,
    ((openEarNnosw i j : ℝ) + (openEarNsw i j : ℝ) * sw1ByK102 (orbKv9 i)) *
      wEar102 (orbLt9 j) * (1 + (17321 / 10000 : ℝ) * T j + (9 / 2 : ℝ) * T j ^ 2)

/-- **Section 2C Exact 9-Orbit Open-Ear Knaster–Tarski Certificate
(`open_ear_9orbit_post_fixed_point_102`)**:
Proves `√3 < 17321/10000`, `openEarOp102 certT1_102 ≤ certT1_102` on all 9 `B₄` edge orbits,
and unconditionally bounds every iterate `openEarOp102^[n] 0 ≤ certT1_102` for all `n : ℕ`. -/
theorem open_ear_9orbit_post_fixed_point_102 :
    Real.sqrt 3 < 17321 / 10000 ∧
    (∀ i : Fin 9, openEarOp102 certT1_102 i ≤ certT1_102 i) ∧
    (∀ (n : ℕ) (i : Fin 9), openEarOp102^[n] (fun _ => 0) i ≤ certT1_102 i) := by
  have hsqrt3 : Real.sqrt 3 < 17321 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hT1_nn : ∀ i : Fin 9, 0 ≤ certT1_102 i := fun i => by
    fin_cases i <;> norm_num [certT1_102]
  have hw_nn : ∀ j : Fin 6, 0 ≤ wEar102 j := fun j => by
    fin_cases j <;> norm_num [wEar102]
  have hsw_nn : ∀ k : ℕ, 0 ≤ sw1ByK102 k := fun k => by
    match k with
    | 2 => norm_num [sw1ByK102]
    | 3 => norm_num [sw1ByK102]
    | 4 => norm_num [sw1ByK102]
    | 0 => norm_num [sw1ByK102]
    | 1 => norm_num [sw1ByK102]
    | k + 5 => norm_num [sw1ByK102]
  have hpost : ∀ i : Fin 9, openEarOp102 certT1_102 i ≤ certT1_102 i := fun i => by
    fin_cases i <;>
      norm_num [openEarOp102, Fin.sum_univ_succ, openEarNnosw, openEarNsw,
        orbKv9, orbLt9, wEar102, sw1ByK102, certT1_102]
  have hmono_nn : ∀ x y : Fin 9 → ℝ, (∀ j, 0 ≤ x j) → (∀ j, x j ≤ y j) →
      ∀ i, 0 ≤ openEarOp102 x i ∧ openEarOp102 x i ≤ openEarOp102 y i := fun x y hx hxy i => by
    constructor
    · refine Finset.sum_nonneg fun j _ => ?_
      have hc1 : 0 ≤ (openEarNnosw i j : ℝ) + (openEarNsw i j : ℝ) * sw1ByK102 (orbKv9 i) :=
        add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hsw_nn _))
      have hc2 : 0 ≤ 1 + (17321 / 10000 : ℝ) * x j + (9 / 2 : ℝ) * x j ^ 2 := by
        nlinarith [hx j]
      exact mul_nonneg (mul_nonneg hc1 (hw_nn _)) hc2
    · refine Finset.sum_le_sum fun j _ => ?_
      have hc1 : 0 ≤ ((openEarNnosw i j : ℝ) + (openEarNsw i j : ℝ) * sw1ByK102 (orbKv9 i)) *
          wEar102 (orbLt9 j) :=
        mul_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hsw_nn _)))
          (hw_nn _)
      refine mul_le_mul_of_nonneg_left ?_ hc1
      nlinarith [hx j, hxy j]
  have hiter : ∀ n : ℕ, (∀ i : Fin 9, 0 ≤ openEarOp102^[n] (fun _ => 0) i) ∧
      (∀ i : Fin 9, openEarOp102^[n] (fun _ => 0) i ≤ certT1_102 i) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => le_rfl, hT1_nn⟩
    | succ k ih =>
      refine ⟨fun i => ?_, fun i => ?_⟩
      · rw [Function.iterate_succ_apply']
        exact (hmono_nn _ _ ih.1 ih.2 i).1
      · rw [Function.iterate_succ_apply']
        exact ((hmono_nn _ _ ih.1 ih.2 i).2).trans (hpost i)
  exact ⟨hsqrt3, hpost, fun n i => (hiter n).2 i⟩

/-- **Section 2D Exact Algebraic 2-Channel Perron Certification
(`section2_2ch_perron_cert_102`)**:
For any parameters obeying the certified `β = 51/50` bounds `0 < r ≤ 862/10000`,
`0 < p ≤ 275/1000`, and `1 ≤ kap ≤ 2031/1000`, proves algebraically (zero floating point)
that the 2-channel Perron top eigenvalue satisfies `1 < λ₂ ≤ 10071/10000`, the spectral ratio
satisfies `0 < η ≤ 862/10000 < 1`, and for **all** `m ≥ 4`, the odd-root trace factor obeys
`D_pp² + D_pm² (η^{m-1} + η) + D_mm² η^m ≤ 102/100`. -/
theorem section2_2ch_perron_cert_102 {r p kap : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 862 / 10000)
    (hp0 : 0 < p) (hp1 : p ≤ 275 / 1000)
    (hk0 : 1 ≤ kap) (hk1 : kap ≤ 2031 / 1000) :
    let disc := Real.sqrt ((1 - r) ^ 2 + 4 * p ^ 2 * r)
    let lam := (1 + r + disc) / 2
    let lam_lo := (1 + r - disc) / 2
    let η := lam_lo / lam
    let nrm := Real.sqrt (p ^ 2 * r + (lam - 1) ^ 2)
    let c_phi := p * Real.sqrt r / nrm
    let s_phi := (lam - 1) / nrm
    let D_pp := c_phi ^ 2 + kap * s_phi ^ 2
    let D_mm := s_phi ^ 2 + kap * c_phi ^ 2
    let D_pm := (kap - 1) * s_phi * c_phi
    1 < lam ∧ lam ≤ 10071 / 10000 ∧
    0 < η ∧ η ≤ 862 / 10000 ∧
    (∀ m : ℕ, 4 ≤ m →
      D_pp ^ 2 + D_pm ^ 2 * (η ^ (m - 1) + η) + D_mm ^ 2 * η ^ m ≤ 102 / 100) := by
  intro disc lam lam_lo η nrm c_phi s_phi D_pp D_mm D_pm
  have hdisc_arg : 0 ≤ (1 - r) ^ 2 + 4 * p ^ 2 * r := by positivity
  have hdisc_sq : disc ^ 2 = (1 - r) ^ 2 + 4 * p ^ 2 * r := Real.sq_sqrt hdisc_arg
  have h1r_pos : 0 < 1 - r := by linarith
  have hdisc_gt : 1 - r < disc := by
    have hlt : (1 - r) ^ 2 < (1 - r) ^ 2 + 4 * p ^ 2 * r := by nlinarith [sq_pos_of_pos hp0]
    have hsq : Real.sqrt ((1 - r) ^ 2) < disc := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    rwa [Real.sqrt_sq h1r_pos.le] at hsq
  have hlam_gt1 : 1 < lam := by dsimp only [lam]; linarith
  have hchar : (lam - 1) * (lam - r) = p ^ 2 * r := by
    dsimp only [lam]; nlinarith [hdisc_sq]
  have hp2r_le : p ^ 2 * r ≤ (275 / 1000 : ℝ) ^ 2 * (862 / 10000) := by
    have hp2 : p ^ 2 ≤ (275 / 1000 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hlam_le : lam ≤ 10071 / 10000 := by
    by_contra hgt
    push Not at hgt
    have h1 : (71 / 10000 : ℝ) * (10071 / 10000 - 862 / 10000) < (lam - 1) * (lam - r) := by
      nlinarith
    linarith
  have hlam_lo_pos : 0 < lam_lo := by
    have hprod : lam * lam_lo = r * (1 - p ^ 2) := by
      dsimp only [lam, lam_lo]; nlinarith [hdisc_sq]
    have h1p2 : 0 < 1 - p ^ 2 := by nlinarith
    have hpos : 0 < lam * lam_lo := by rw [hprod]; exact mul_pos hr0 h1p2
    nlinarith
  have hlam_lo_le : lam_lo < r := by dsimp only [lam, lam_lo] at hlam_gt1 ⊢; linarith
  have hη_pos : 0 < η := div_pos hlam_lo_pos (by linarith)
  have hη_le_r : η ≤ r := by
    dsimp only [η]; rw [div_le_iff₀ (by linarith)]; nlinarith
  have hη_le : η ≤ 862 / 10000 := hη_le_r.trans hr1
  have hnrm_arg : 0 < p ^ 2 * r + (lam - 1) ^ 2 := by positivity
  have hnrm_sq : nrm ^ 2 = p ^ 2 * r + (lam - 1) ^ 2 := Real.sq_sqrt hnrm_arg.le
  have hc2_eq : c_phi ^ 2 = p ^ 2 * r / (p ^ 2 * r + (lam - 1) ^ 2) := by
    dsimp only [c_phi]; rw [div_pow, mul_pow, Real.sq_sqrt hr0.le, hnrm_sq]
  have hs2_eq : s_phi ^ 2 = (lam - 1) ^ 2 / (p ^ 2 * r + (lam - 1) ^ 2) := by
    dsimp only [s_phi]; rw [div_pow, hnrm_sq]
  have hcs_sum : c_phi ^ 2 + s_phi ^ 2 = 1 := by
    rw [hc2_eq, hs2_eq, ← add_div, div_self hnrm_arg.ne']
  have hs2_le : s_phi ^ 2 ≤ 78 / 10000 := by
    rw [hs2_eq, div_le_iff₀ hnrm_arg]
    have hlam_m1 : lam - 1 ≤ p ^ 2 * r / (1 - r) := by
      rw [le_div_iff₀ h1r_pos]; nlinarith [hchar]
    have hlam_m1_sq : (lam - 1) ^ 2 ≤ (p ^ 2 * r) ^ 2 / (1 - r) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by linarith) hlam_m1 2
      rwa [div_pow] at h1
    have hrat_le : p ^ 2 * r / (1 - r) ^ 2 ≤ (78 / 10000 : ℝ) / (1 - 78 / 10000) := by
      have hden_ge : (1 - 862 / 10000 : ℝ) ^ 2 ≤ (1 - r) ^ 2 := by nlinarith
      calc p ^ 2 * r / (1 - r) ^ 2
          ≤ ((275 / 1000 : ℝ) ^ 2 * (862 / 10000)) / (1 - 862 / 10000) ^ 2 :=
            div_le_div₀ (by positivity) hp2r_le (by positivity) hden_ge
        _ ≤ (78 / 10000 : ℝ) / (1 - 78 / 10000) := by norm_num
    have hsq_le_c : (lam - 1) ^ 2 ≤ ((78 / 10000 : ℝ) / (1 - 78 / 10000)) * (p ^ 2 * r) := by
      calc (lam - 1) ^ 2
          ≤ (p ^ 2 * r) ^ 2 / (1 - r) ^ 2 := hlam_m1_sq
        _ = (p ^ 2 * r / (1 - r) ^ 2) * (p ^ 2 * r) := by ring
        _ ≤ ((78 / 10000 : ℝ) / (1 - 78 / 10000)) * (p ^ 2 * r) :=
            mul_le_mul_of_nonneg_right hrat_le (by positivity)
    linarith
  have hDpp_le : D_pp ≤ 1 + (2031 / 1000 - 1) * (78 / 10000) := by
    have hrew : D_pp = 1 + (kap - 1) * s_phi ^ 2 := by dsimp only [D_pp]; nlinarith [hcs_sum]
    rw [hrew]; nlinarith [sq_nonneg s_phi]
  have hDpp_nn : 0 ≤ D_pp := by dsimp only [D_pp]; positivity
  have hDmm_le : D_mm ≤ 2031 / 1000 := by
    have hrew : D_mm = kap - (kap - 1) * s_phi ^ 2 := by dsimp only [D_mm]; nlinarith [hcs_sum]
    rw [hrew]; nlinarith [sq_nonneg s_phi]
  have hDmm_nn : 0 ≤ D_mm := by dsimp only [D_mm]; positivity
  have hDpm2_le : D_pm ^ 2 ≤ (2031 / 1000 - 1) ^ 2 * (78 / 10000) := by
    have hc2_le1 : c_phi ^ 2 ≤ 1 := by nlinarith [sq_nonneg s_phi, hcs_sum]
    have hrew : D_pm ^ 2 = (kap - 1) ^ 2 * s_phi ^ 2 * c_phi ^ 2 := by dsimp only [D_pm]; ring
    rw [hrew]
    have h1 : (kap - 1) ^ 2 * s_phi ^ 2 * c_phi ^ 2 ≤ (kap - 1) ^ 2 * s_phi ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hc2_le1 (by positivity)
    have h2 : (kap - 1) ^ 2 ≤ (2031 / 1000 - 1) ^ 2 := by nlinarith
    nlinarith [sq_nonneg s_phi]
  refine ⟨hlam_gt1, hlam_le, hη_pos, hη_le, fun m hm => ?_⟩
  have hstep := two_channel_root_odd_bound D_pp D_pm D_mm η hη_pos.le (by linarith) hm
  have hη4_le : η ^ 4 ≤ (862 / 10000 : ℝ) ^ 4 := pow_le_pow_left₀ hη_pos.le hη_le 4
  have hDpp2_le : D_pp ^ 2 ≤ (1 + (2031 / 1000 - 1) * (78 / 10000)) ^ 2 := by nlinarith
  have hDmm2_le : D_mm ^ 2 ≤ (2031 / 1000 : ℝ) ^ 2 := by nlinarith
  calc D_pp ^ 2 + D_pm ^ 2 * (η ^ (m - 1) + η) + D_mm ^ 2 * η ^ m
      ≤ D_pp ^ 2 + 2 * D_pm ^ 2 * η + D_mm ^ 2 * η ^ 4 := hstep
    _ ≤ (1 + (2031 / 1000 - 1) * (78 / 10000)) ^ 2 +
        2 * ((2031 / 1000 - 1) ^ 2 * (78 / 10000)) * (862 / 10000) +
        (2031 / 1000 : ℝ) ^ 2 * (862 / 10000) ^ 4 := by
          have hterm2 : 2 * D_pm ^ 2 * η ≤
              2 * ((2031 / 1000 - 1) ^ 2 * (78 / 10000)) * (862 / 10000) := by
            have := mul_le_mul hDpm2_le hη_le hη_pos.le (by norm_num)
            linarith
          have hterm3 : D_mm ^ 2 * η ^ 4 ≤ (2031 / 1000 : ℝ) ^ 2 * (862 / 10000) ^ 4 :=
            mul_le_mul hDmm2_le hη4_le (pow_nonneg hη_pos.le 4) (by norm_num)
          linarith
    _ ≤ 102 / 100 := by norm_num

/-- Certified 9×9 `k = 1` non-backtracking walk matrix `M9_102` at `β = 51/50`. -/
def matM9_102 (i j : Fin 9) : ℝ :=
  match i.val, j.val with
  | 0, 1 => 53313 / 100000 | 0, 3 => 13403 / 50000
  | 1, 4 => 10941 / 50000  | 1, 5 => 2217 / 10000  | 1, 6 => 44231 / 100000
  | 2, 0 => 16199 / 25000
  | 3, 1 => 10671 / 20000  | 3, 2 => 26887 / 100000
  | 4, 7 => 4181 / 10000   | 4, 8 => 7773 / 12500
  | 5, 1 => 8597 / 25000   | 5, 2 => 1487 / 5000   | 5, 3 => 29673 / 100000
  | 6, 4 => 4251 / 20000   | 6, 5 => 2689 / 6250   | 6, 6 => 2683 / 12500
  | 7, 4 => 249 / 12500    | 7, 5 => 276 / 625     | 7, 6 => 44099 / 100000
  | 8, 7 => 15591 / 25000  | 8, 8 => 10321 / 25000
  | _, _ => 0

/-- Certified positive 9-orbit Collatz–Wielandt eigenvector `u9_102` at `β = 51/50`. -/
def vecU9_102 : Fin 9 → ℝ
  | ⟨0, _⟩ => 6533 / 10000
  | ⟨1, _⟩ => 7809 / 10000
  | ⟨2, _⟩ => 4763 / 10000
  | ⟨3, _⟩ => 6129 / 10000
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 3331 / 5000
  | ⟨6, _⟩ => 1481 / 2000
  | ⟨7, _⟩ => 901 / 1250
  | ⟨8, _⟩ => 4723 / 5000

/-- **Section 2E Exact 9-Orbit `k = 1` Collatz–Wielandt Spectral Certificate
(`collatz_wielandt_9orbit_k1_cert_102`)**:
Verifies `M9_102 u9 ≤ (890/1000) u9` on all 9 orbits, `(890/1000) * (11191/10000) < 1`
(strict spectral contraction `ρ_tail < 1` already at `k = 1` memory!), and supplies the
exact matrix-power bound `(M9_102^m v)_i ≤ α * (890/1000)^m * u9_i`. -/
theorem collatz_wielandt_9orbit_k1_cert_102 :
    (∀ i : Fin 9, 0 < vecU9_102 i) ∧
    (∀ i : Fin 9, matVecMul matM9_102 vecU9_102 i ≤ (890 / 1000 : ℝ) * vecU9_102 i) ∧
    ((890 / 1000 : ℝ) * (11191 / 10000) < 1) ∧
    (∀ (v : Fin 9 → ℝ) (α : ℝ), 0 ≤ α → (∀ i, v i ≤ α * vecU9_102 i) →
      ∀ (m : ℕ) (i : Fin 9), (matVecMul matM9_102)^[m] v i ≤ α * (890 / 1000 : ℝ) ^ m * vecU9_102 i) := by
  have hu_pos : ∀ i : Fin 9, 0 < vecU9_102 i := fun i => by
    fin_cases i <;> norm_num [vecU9_102]
  have hM_nn : ∀ i j : Fin 9, 0 ≤ matM9_102 i j := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [matM9_102]
  have hcw : ∀ i : Fin 9, matVecMul matM9_102 vecU9_102 i ≤ (890 / 1000 : ℝ) * vecU9_102 i :=
    fun i => by
      fin_cases i <;>
        norm_num [matVecMul, Fin.sum_univ_succ, matM9_102, vecU9_102]
  refine ⟨hu_pos, hcw, by norm_num, fun v α hα hv =>
    collatz_wielandt_pow_bound matM9_102 vecU9_102 v hM_nn (by norm_num) hα hcw hv⟩

end Section2Cert102

/-! ## 3. Exact `DMAX = 3` Racah–Wigner `6j²` `K₄` Polynomials & `SU(2)` Bare Contraction -/

section ExactK4PolyCert

/-- Integer weight `36 * wigner6jSq a b c f e d` for doubled spins `(a,b,c,d,e,f) ∈ Fin 3^6`. -/
def w6j36 (a b c d e f : Fin 3) : ℕ :=
  let p := wigner6jSqPair a.val b.val c.val f.val e.val d.val
  (36 * p.1) / p.2

/-- Four-vertex triangle condition for `K₄` doubled-spin tuples `(a,b,c,d,e,f) ∈ Fin 3^6`. -/
def triOk4 (a b c d e f : ℕ) : Bool :=
  triOk a b c && triOk a e d && triOk f b d && triOk f e c

/-- Kernel-checked integrality of `36 * wigner6jSq` across all `3^6 = 729` `DMAX = 3` tuples. -/
private lemma w6j36_exact_nat :
    ∀ a b c d e f : Fin 3,
      (wigner6jSqPair a.val b.val c.val f.val e.val d.val).1 * 36 =
        w6j36 a b c d e f * (wigner6jSqPair a.val b.val c.val f.val e.val d.val).2 := by
  decide

/-- **Exact `DMAX = 3` Rational `6j²` Table Theorem (`wigner6jSq_fin3_eq_nat36`)**:
For every doubled-spin tuple `(a,b,c,d,e,f) ∈ {0,1,2}^6`, `wigner6jSq a b c f e d = w6j36 / 36`. -/
theorem wigner6jSq_fin3_eq_nat36 (a b c d e f : Fin 3) :
    wigner6jSq a.val b.val c.val f.val e.val d.val = (w6j36 a b c d e f : ℚ) / 36 :=
  wigner6jSq_eq_of_pair (p := w6j36 a b c d e f) (q := 36) (w6j36_exact_nat a b c d e f)
    (wigner6jSqPair_den_pos ..) (by omega)

/-- The exact 47 triangle-allowed `K₄` tuples in `Fin 3^6`, computed directly by filtering `729`. -/
def nzTuples3 : List (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
  let f3 : List (Fin 3) := [0, 1, 2]
  f3.flatMap fun a => f3.flatMap fun b => f3.flatMap fun c =>
    f3.flatMap fun d => f3.flatMap fun e => f3.flatMap fun f =>
      if triOk4 a.val b.val c.val d.val e.val f.val then [(a, b, c, d, e, f)] else []

/-- Exact `DMAX = 3` edge recursion over `ℕ` (`e1` Clebsch–Gordan multiplication `k` times). -/
def edgeGoNat : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, a0, a1, a2 => (a0, a1, a2)
  | k + 1, a0, a1, a2 => edgeGoNat k a1 (a0 + a2) a1

/-- Exact `DMAX = 3` edge recursion over `ℝ` (`e1` Clebsch–Gordan multiplication `k` times). -/
def edgeGoR : ℕ → ℝ → ℝ → ℝ → ℝ × ℝ × ℝ
  | 0, a0, a1, a2 => (a0, a1, a2)
  | k + 1, a0, a1, a2 => edgeGoR k a1 (a0 + a2) a1

/-- `DMAX = 3` edge vector over `ℕ`: `kind = 0` (`W = [1, w1, w2]`), `kind = 1` (`e0 = [1, 0, 0]`),
`kind = 2` (`e1 = [0, 1, 0]`). -/
def edgeVal3Nat (kind m w1 w2 : ℕ) : ℕ × ℕ × ℕ :=
  match kind with
  | 0 => edgeGoNat m 1 w1 w2
  | 1 => edgeGoNat m 1 0 0
  | _ => edgeGoNat m 0 1 0

/-- `DMAX = 3` edge vector over `ℝ`: `kind = 0` (`W = [1, w1, w2]`), `kind = 1` (`e0 = [1, 0, 0]`),
`kind = 2` (`e1 = [0, 1, 0]`). -/
def edgeVal3R (kind m : ℕ) (w1 w2 : ℝ) : ℝ × ℝ × ℝ :=
  match kind with
  | 0 => edgeGoR m 1 w1 w2
  | 1 => edgeGoR m 1 0 0
  | _ => edgeGoR m 0 1 0

def pickN (t : ℕ × ℕ × ℕ) (j : ℕ) : ℕ :=
  match j with | 0 => t.1 | 1 => t.2.1 | _ => t.2.2

def pickR (t : ℝ × ℝ × ℝ) (j : ℕ) : ℝ :=
  match j with | 0 => t.1 | 1 => t.2.1 | _ => t.2.2

def k4SlotEdges (slot : ℕ) : List ℕ :=
  match slot with
  | 0 => [3, 4, 5]
  | 1 => [1, 2, 5]
  | 2 => [0, 2, 4]
  | _ => [0, 1, 3]

def bumpEdge6 (m : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (e : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match e with
  | 0 => (m.1 + 1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2.1, m.2.2.2.2.2)
  | 1 => (m.1, m.2.1 + 1, m.2.2.1, m.2.2.2.1, m.2.2.2.2.1, m.2.2.2.2.2)
  | 2 => (m.1, m.2.1, m.2.2.1 + 1, m.2.2.2.1, m.2.2.2.2.1, m.2.2.2.2.2)
  | 3 => (m.1, m.2.1, m.2.2.1, m.2.2.2.1 + 1, m.2.2.2.2.1, m.2.2.2.2.2)
  | 4 => (m.1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2.1 + 1, m.2.2.2.2.2)
  | _ => (m.1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2.1, m.2.2.2.2.2 + 1)

def eqHit6 (a b : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  Nat.beq a.1 b.1 && Nat.beq a.2.1 b.2.1 && Nat.beq a.2.2.1 b.2.2.1 &&
  Nat.beq a.2.2.2.1 b.2.2.2.1 && Nat.beq a.2.2.2.2.1 b.2.2.2.2.1 &&
  Nat.beq a.2.2.2.2.2 b.2.2.2.2.2

def addHitMult (acc : List ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ))
    (m : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : List ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) :=
  match acc with
  | [] => [(m, 1)]
  | (k, c) :: rest => if eqHit6 k m then (k, c + 1) :: rest else (k, c) :: addHitMult rest m

def genHitMults (slots : List ℕ) (r : ℕ) (probe3 : Bool) :
    List ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) :=
  let rec go (sl : List ℕ) (rem : ℕ) (cur : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
      List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
    match sl, rem with
    | _, 0 => [cur]
    | [], _ + 1 => []
    | s :: rest, k + 1 =>
      go rest (k + 1) cur ++
        (k4SlotEdges s).flatMap fun e => go rest k (bumpEdge6 cur e)
  let init := if probe3 then (0, 0, 0, 1, 0, 0) else (0, 0, 0, 0, 0, 0)
  (go slots r init).foldl addHitMult []

/-- Explicit 47-tuple table `(a,b,c,d,e,f, 36*wigner6jSq)` certified equal to `nzTuples3.map ...`
below by pure kernel `rfl`. -/
def nzTups3ExLit : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (0,0,0,0,0,0,36), (0,0,0,1,1,1,18), (0,0,0,2,2,2,12), (0,1,1,0,0,1,18), (0,1,1,1,1,0,9), (0,1,1,1,1,2,9),
  (0,1,1,2,2,1,6), (0,2,2,0,0,2,12), (0,2,2,1,1,1,6), (0,2,2,2,2,0,4), (0,2,2,2,2,2,4), (1,0,1,0,1,0,18),
  (1,0,1,1,0,1,9), (1,0,1,1,2,1,9), (1,0,1,2,1,2,6), (1,1,0,0,1,1,9), (1,1,0,1,0,0,18), (1,1,0,1,2,2,6),
  (1,1,0,2,1,1,9), (1,1,2,0,1,1,9), (1,1,2,1,0,2,6), (1,1,2,1,2,0,6), (1,1,2,1,2,2,4), (1,1,2,2,1,1,1),
  (1,2,1,0,1,2,6), (1,2,1,1,0,1,9), (1,2,1,1,2,1,1), (1,2,1,2,1,0,6), (1,2,1,2,1,2,4), (2,0,2,0,2,0,12),
  (2,0,2,1,1,1,6), (2,0,2,2,0,2,4), (2,0,2,2,2,2,4), (2,1,1,0,2,1,6), (2,1,1,1,1,0,9), (2,1,1,1,1,2,1),
  (2,1,1,2,0,1,6), (2,1,1,2,2,1,4), (2,2,0,0,2,2,4), (2,2,0,1,1,1,6), (2,2,0,2,0,0,12), (2,2,0,2,2,2,4),
  (2,2,2,0,2,2,4), (2,2,2,1,1,1,4), (2,2,2,2,0,2,4), (2,2,2,2,2,0,4), (2,2,2,2,2,2,1)
]

private lemma nzTups3ExLit_eq :
    nzTuples3.map (fun (a, b, c, d, e, f) =>
      (a.val, b.val, c.val, d.val, e.val, f.val, w6j36 a b c d e f)) = nzTups3ExLit := by
  rfl

/-- Direct `DMAX = 3` `K₄` contraction evaluated over `ℕ` (fast GMP arithmetic for kernel Kronecker
certificate). -/
def k4EvalNat (useW6j : Bool) (k0 k1 k2 k3 k4 k5 : ℕ) (slots : List ℕ)
    (probe3 : Bool) (r w1 w2 : ℕ) : ℕ :=
  (genHitMults slots r probe3).foldl (fun acc ((m0, m1, m2, m3, m4, m5), mult) =>
    let e0 := edgeVal3Nat k0 m0 w1 w2
    let e1 := edgeVal3Nat k1 m1 w1 w2
    let e2 := edgeVal3Nat k2 m2 w1 w2
    let e3 := edgeVal3Nat k3 m3 w1 w2
    let e4 := edgeVal3Nat k4 m4 w1 w2
    let e5 := edgeVal3Nat k5 m5 w1 w2
    acc + mult * nzTups3ExLit.foldl (fun s (j0, j1, j2, j3, j4, j5, w0) =>
      let w := if useW6j then w0 else 1
      s + w * pickN e0 j0 * pickN e1 j1 * pickN e2 j2 * pickN e3 j3 * pickN e4 j4 * pickN e5 j5
    ) 0
  ) 0

/-- Direct `DMAX = 3` `K₄` contraction evaluated over `ℝ` (exact `36 * wigner6jSq` when `useW6j = true`,
Abelianized `1` when `useW6j = false`). -/
def k4EvalR (useW6j : Bool) (k0 k1 k2 k3 k4 k5 : ℕ) (slots : List ℕ)
    (probe3 : Bool) (r : ℕ) (w1 w2 : ℝ) : ℝ :=
  (genHitMults slots r probe3).foldl (fun acc ((m0, m1, m2, m3, m4, m5), mult) =>
    let e0 := edgeVal3R k0 m0 w1 w2
    let e1 := edgeVal3R k1 m1 w1 w2
    let e2 := edgeVal3R k2 m2 w1 w2
    let e3 := edgeVal3R k3 m3 w1 w2
    let e4 := edgeVal3R k4 m4 w1 w2
    let e5 := edgeVal3R k5 m5 w1 w2
    acc + (mult : ℝ) * nzTups3ExLit.foldl (fun s (j0, j1, j2, j3, j4, j5, w0) =>
      let w : ℕ := if useW6j then w0 else 1
      s + (w : ℝ) * pickR e0 j0 * pickR e1 j1 * pickR e2 j2 * pickR e3 j3 * pickR e4 j4 * pickR e5 j5
    ) 0
  ) 0

/-- Exact `ℕ` evaluation of a nonnegative-coefficient bivariate polynomial list `∑ c * w1^p1 * w2^p2`. -/
def evalPoly2Nat : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | (p1, p2, c) :: ts, w1, w2 => c * w1 ^ p1 * w2 ^ p2 + evalPoly2Nat ts w1 w2

/-- Real evaluation of a nonnegative-coefficient bivariate polynomial list `∑ c * w1^p1 * w2^p2`. -/
noncomputable def evalPoly2R : List (ℕ × ℕ × ℕ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | (p1, p2, c) :: ts, w1, w2 => (c : ℝ) * w1 ^ p1 * w2 ^ p2 + evalPoly2R ts w1 w2

/-- Exact `36 * sp4` polynomial tables for `SU(2)` `DMAX = 3` (`wigner6jSq`). -/
def sp4Ex36 : Fin 4 → List (ℕ × ℕ × ℕ)
  | ⟨0, _⟩ => [(2, 0, 36), (2, 2, 36), (2, 3, 8), (3, 0, 18), (3, 1, 36), (3, 2, 2)]
  | ⟨1, _⟩ => [(0, 0, 36), (0, 2, 24), (0, 3, 32), (0, 4, 24), (0, 5, 5), (1, 0, 108), (1, 1, 108), (1, 2, 108), (1, 3, 132), (1, 4, 24), (2, 0, 90), (2, 1, 270), (2, 2, 190), (2, 3, 10), (3, 0, 216), (3, 1, 144), (3, 2, 120), (4, 0, 126), (4, 1, 70)]
  | ⟨2, _⟩ => [(0, 0, 72), (0, 1, 144), (0, 2, 144), (0, 3, 160), (0, 4, 104), (0, 5, 16), (1, 0, 324), (1, 1, 480), (1, 2, 776), (1, 3, 416), (1, 4, 74), (2, 0, 648), (2, 1, 960), (2, 2, 776), (2, 3, 336), (3, 0, 540), (3, 1, 872), (3, 2, 268), (4, 0, 384), (4, 1, 256), (5, 0, 168)]
  | ⟨3, _⟩ => [(0, 0, 54), (0, 1, 126), (0, 2, 220), (0, 3, 204), (0, 4, 71), (0, 5, 15), (1, 0, 324), (1, 1, 744), (1, 2, 800), (1, 3, 536), (1, 4, 156), (2, 0, 780), (2, 1, 1412), (2, 2, 1348), (2, 3, 340), (3, 0, 936), (3, 1, 1344), (3, 2, 600), (4, 0, 508), (4, 1, 444), (5, 0, 80)]

/-- Exact `36 * d1` polynomial tables for `SU(2)` `DMAX = 3` (`wigner6jSq`). -/
def d1Ex36 : Fin 5 → List (ℕ × ℕ × ℕ)
  | ⟨0, _⟩ => [(2, 0, 36), (2, 2, 36), (2, 3, 8), (3, 0, 18), (3, 1, 36), (3, 2, 2)]
  | ⟨1, _⟩ => [(0, 0, 72), (0, 2, 48), (0, 3, 64), (0, 4, 48), (0, 5, 10), (1, 0, 144), (1, 1, 144), (1, 2, 144), (1, 3, 176), (1, 4, 32), (2, 0, 108), (2, 1, 324), (2, 2, 228), (2, 3, 12), (3, 0, 288), (3, 1, 192), (3, 2, 160), (4, 0, 180), (4, 1, 100)]
  | ⟨2, _⟩ => [(0, 0, 108), (0, 1, 216), (0, 2, 216), (0, 3, 240), (0, 4, 156), (0, 5, 24), (1, 0, 756), (1, 1, 864), (1, 2, 1480), (1, 3, 896), (1, 4, 180), (2, 0, 1404), (2, 1, 1980), (2, 2, 1668), (2, 3, 708), (3, 0, 1080), (3, 1, 1744), (3, 2, 536), (4, 0, 720), (4, 1, 480), (5, 0, 336)]
  | ⟨3, _⟩ => [(0, 0, 288), (0, 1, 624), (0, 2, 928), (0, 3, 928), (0, 4, 406), (0, 5, 70), (1, 0, 1296), (1, 1, 2976), (1, 2, 3200), (1, 3, 2144), (1, 4, 624), (2, 0, 3120), (2, 1, 5424), (2, 2, 5184), (2, 3, 1380), (3, 0, 3840), (3, 1, 5248), (3, 2, 2432), (4, 0, 2120), (4, 1, 1800), (5, 0, 320)]
  | ⟨4, _⟩ => [(0, 0, 216), (0, 1, 672), (0, 2, 944), (0, 3, 832), (0, 4, 440), (0, 5, 96), (1, 0, 1272), (1, 1, 3360), (1, 2, 4176), (1, 3, 2608), (1, 4, 520), (2, 0, 2808), (2, 1, 6408), (2, 2, 5352), (2, 3, 1752), (3, 0, 3400), (3, 1, 5296), (3, 2, 2460), (4, 0, 2240), (4, 1, 1760), (5, 0, 672)]

/-- Exact `36 * d3` polynomial tables for `SU(2)` `DMAX = 3` (`wigner6jSq`). -/
def d3Ex36 : Fin 5 → List (ℕ × ℕ × ℕ)
  | ⟨0, _⟩ => [(0, 0, 18), (0, 2, 18), (0, 3, 4)]
  | ⟨1, _⟩ => [(1, 0, 108), (1, 1, 72), (1, 2, 60), (2, 0, 108), (2, 1, 60)]
  | ⟨2, _⟩ => [(0, 0, 162), (0, 1, 90), (0, 2, 174), (0, 3, 54), (1, 0, 324), (1, 1, 504), (1, 2, 180), (2, 0, 432), (2, 1, 288), (3, 0, 336)]
  | ⟨3, _⟩ => [(0, 0, 408), (0, 1, 552), (0, 2, 696), (0, 3, 172), (1, 0, 1152), (1, 1, 1488), (1, 2, 720), (2, 0, 1272), (2, 1, 1080), (3, 0, 320)]
  | ⟨4, _⟩ => [(0, 0, 252), (0, 1, 564), (0, 2, 468), (0, 3, 156), (1, 0, 1056), (1, 1, 1584), (1, 2, 774), (2, 0, 1344), (2, 1, 1056), (3, 0, 672)]

/-- Exact `sp4` polynomial tables for Haar-matched Abelianized `SU(2)` (`6j² = 1`, `DMAX = 3`). -/
def sp4Ab1 : Fin 4 → List (ℕ × ℕ × ℕ)
  | ⟨0, _⟩ => [(2, 0, 2), (2, 2, 6), (2, 3, 2), (3, 0, 2), (3, 1, 4), (3, 2, 2)]
  | ⟨1, _⟩ => [(0, 0, 1), (0, 2, 2), (0, 3, 4), (0, 4, 6), (0, 5, 2), (1, 0, 6), (1, 1, 6), (1, 2, 18), (1, 3, 24), (1, 4, 6), (2, 0, 10), (2, 1, 30), (2, 2, 30), (2, 3, 10), (3, 0, 12), (3, 1, 24), (3, 2, 24), (4, 0, 14), (4, 1, 14)]
  | ⟨2, _⟩ => [(0, 0, 4), (0, 1, 8), (0, 2, 16), (0, 3, 28), (0, 4, 20), (0, 5, 4), (1, 0, 18), (1, 1, 52), (1, 2, 96), (1, 3, 84), (1, 4, 32), (2, 0, 36), (2, 1, 96), (2, 2, 140), (2, 3, 68), (3, 0, 60), (3, 1, 120), (3, 2, 60), (4, 0, 32), (4, 1, 48), (5, 0, 24)]
  | ⟨3, _⟩ => [(0, 0, 3), (0, 1, 11), (0, 2, 26), (0, 3, 30), (0, 4, 18), (0, 5, 6), (1, 0, 18), (1, 1, 60), (1, 2, 110), (1, 3, 100), (1, 4, 32), (2, 0, 62), (2, 1, 174), (2, 2, 210), (2, 3, 90), (3, 0, 72), (3, 1, 174), (3, 2, 114), (4, 0, 68), (4, 1, 68), (5, 0, 10)]

/-- Exact `d1` polynomial tables for Haar-matched Abelianized `SU(2)` (`6j² = 1`, `DMAX = 3`). -/
def d1Ab1 : Fin 5 → List (ℕ × ℕ × ℕ)
  | ⟨0, _⟩ => [(2, 0, 2), (2, 2, 6), (2, 3, 2), (3, 0, 2), (3, 1, 4), (3, 2, 2)]
  | ⟨1, _⟩ => [(0, 0, 2), (0, 2, 4), (0, 3, 8), (0, 4, 12), (0, 5, 4), (1, 0, 8), (1, 1, 8), (1, 2, 24), (1, 3, 32), (1, 4, 8), (2, 0, 12), (2, 1, 36), (2, 2, 36), (2, 3, 12), (3, 0, 16), (3, 1, 32), (3, 2, 32), (4, 0, 20), (4, 1, 20)]
  | ⟨2, _⟩ => [(0, 0, 6), (0, 1, 12), (0, 2, 24), (0, 3, 42), (0, 4, 30), (0, 5, 6), (1, 0, 36), (1, 1, 92), (1, 2, 180), (1, 3, 180), (1, 4, 72), (2, 0, 78), (2, 1, 198), (2, 2, 300), (2, 3, 144), (3, 0, 120), (3, 1, 240), (3, 2, 120), (4, 0, 60), (4, 1, 90), (5, 0, 48)]
  | ⟨3, _⟩ => [(0, 0, 14), (0, 1, 50), (0, 2, 108), (0, 3, 140), (0, 4, 96), (0, 5, 28), (1, 0, 72), (1, 1, 240), (1, 2, 440), (1, 3, 400), (1, 4, 128), (2, 0, 236), (2, 1, 660), (2, 2, 816), (2, 3, 364), (3, 0, 288), (3, 1, 688), (3, 2, 464), (4, 0, 280), (4, 1, 280), (5, 0, 40)]
  | ⟨4, _⟩ => [(0, 0, 12), (0, 1, 48), (0, 2, 104), (0, 3, 132), (0, 4, 84), (0, 5, 20), (1, 0, 92), (1, 1, 344), (1, 2, 576), (1, 3, 472), (1, 4, 148), (2, 0, 204), (2, 1, 684), (2, 2, 816), (2, 3, 336), (3, 0, 352), (3, 1, 744), (3, 2, 452), (4, 0, 220), (4, 1, 280), (5, 0, 96)]

/-- Exact `d3` polynomial tables for Haar-matched Abelianized `SU(2)` (`6j² = 1`, `DMAX = 3`). -/
def d3Ab1 : Fin 5 → List (ℕ × ℕ × ℕ)
  | ⟨0, _⟩ => [(0, 0, 1), (0, 2, 3), (0, 3, 1)]
  | ⟨1, _⟩ => [(1, 0, 6), (1, 1, 12), (1, 2, 12), (2, 0, 12), (2, 1, 12)]
  | ⟨2, _⟩ => [(0, 0, 9), (0, 1, 9), (0, 2, 30), (0, 3, 12), (1, 0, 36), (1, 1, 72), (1, 2, 36), (2, 0, 36), (2, 1, 54), (3, 0, 48)]
  | ⟨3, _⟩ => [(0, 0, 32), (0, 1, 72), (0, 2, 108), (0, 3, 40), (1, 0, 84), (1, 1, 198), (1, 2, 138), (2, 0, 168), (2, 1, 168), (3, 0, 40)]
  | ⟨4, _⟩ => [(0, 0, 18), (0, 1, 60), (0, 2, 72), (0, 3, 30), (1, 0, 108), (1, 1, 228), (1, 2, 138), (2, 0, 132), (2, 1, 168), (3, 0, 96)]

/-! ### Formal Kronecker Base-`2^20` Bivariate Polynomial Identity Engine -/

private lemma base_repr_inj (B : ℕ) (hB : 0 < B) :
    ∀ (n : ℕ) (f g : Fin n → ℕ),
      (∀ k, f k < B) → (∀ k, g k < B) →
      (∑ k : Fin n, f k * B ^ k.val) = (∑ k : Fin n, g k * B ^ k.val) →
      f = g := by
  intro n
  induction n with
  | zero => intro f g _ _ _; funext k; exact Fin.elim0 k
  | succ m ih =>
    intro f g hf hg hsum
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hsum
    have htail : ∀ (h : Fin (m + 1) → ℕ),
        (∑ k : Fin m, h k.succ * (B * B ^ k.val)) =
        B * (∑ k : Fin m, h k.succ * B ^ k.val) := fun h => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [htail f, htail g] at hsum
    have h0 : f 0 = g 0 := by
      have hmod := congrArg (· % B) hsum
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] at hmod
      exact hmod
    have hdiv : (∑ k : Fin m, f k.succ * B ^ k.val) = (∑ k : Fin m, g k.succ * B ^ k.val) := by
      have h1 : B * (∑ k : Fin m, f k.succ * B ^ k.val) =
          B * (∑ k : Fin m, g k.succ * B ^ k.val) := by omega
      exact Nat.eq_of_mul_eq_mul_left hB h1
    have hsucc := ih (fun k => f k.succ) (fun k => g k.succ)
      (fun k => hf k.succ) (fun k => hg k.succ) hdiv
    funext k
    exact Fin.cases h0 (fun j => congrFun hsucc j) k

private lemma kronecker_bivariate_inj (B : ℕ) (hB : 0 < B)
    (A C : Fin 7 → Fin 7 → ℕ)
    (hA : ∀ i j, A i j < B) (hC : ∀ i j, C i j < B)
    (heq : (∑ i : Fin 7, ∑ j : Fin 7, A i j * (B ^ 7) ^ i.val * B ^ j.val) =
           (∑ i : Fin 7, ∑ j : Fin 7, C i j * (B ^ 7) ^ i.val * B ^ j.val)) :
    A = C := by
  let flat (M : Fin 7 → Fin 7 → ℕ) (k : Fin 49) : ℕ :=
    M ⟨k.val / 7, by omega⟩ ⟨k.val % 7, by omega⟩
  have hflat : ∀ M : Fin 7 → Fin 7 → ℕ,
      (∑ i : Fin 7, ∑ j : Fin 7, M i j * (B ^ 7) ^ i.val * B ^ j.val) =
      (∑ k : Fin 49, flat M k * B ^ k.val) := fun M => by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (finProdFinEquiv : Fin 7 × Fin 7 ≃ Fin 49) _ _ fun ⟨i, j⟩ => ?_
    have hidx : (finProdFinEquiv (i, j)).val = 7 * i.val + j.val := by
      simp [finProdFinEquiv]; omega
    have hq : (7 * i.val + j.val) / 7 = i.val := by omega
    have hr : (7 * i.val + j.val) % 7 = j.val := by omega
    simp only [flat, hidx, hq, hr, Fin.eta, mul_assoc, ← pow_mul, ← pow_add]
  rw [hflat A, hflat C] at heq
  have hfeq := base_repr_inj B hB 49 (flat A) (flat C)
    (fun k => hA _ _) (fun k => hC _ _) heq
  funext i j
  have hk := congrFun hfeq ⟨7 * i.val + j.val, by omega⟩
  have hq : (7 * i.val + j.val) / 7 = i.val := by omega
  have hr : (7 * i.val + j.val) % 7 = j.val := by omega
  simpa [flat, hq, hr] using hk

/-- Pair of (`ℕ`, `ℝ`) bivariate polynomial evaluators sharing identical `Fin d × Fin d` `ℕ`-coefficients. -/
private def HasPoly (d : ℕ) (fN : ℕ → ℕ → ℕ) (fR : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : Fin d → Fin d → ℕ,
    (∀ w1 w2 : ℕ, fN w1 w2 = ∑ i : Fin d, ∑ j : Fin d, C i j * w1 ^ i.val * w2 ^ j.val) ∧
    (∀ w1 w2 : ℝ, fR w1 w2 = ∑ i : Fin d, ∑ j : Fin d, (C i j : ℝ) * w1 ^ i.val * w2 ^ j.val)

private lemma HasPoly.zero (d : ℕ) : HasPoly d (fun _ _ => 0) (fun _ _ => 0) :=
  ⟨fun _ _ => 0, fun _ _ => by simp, fun _ _ => by simp⟩

private lemma HasPoly.const (c : ℕ) : HasPoly 1 (fun _ _ => c) (fun _ _ => (c : ℝ)) :=
  ⟨fun _ _ => c, fun _ _ => by simp, fun _ _ => by simp⟩

private lemma HasPoly.monom {d : ℕ} (p1 p2 c : ℕ) (h1 : p1 < d) (h2 : p2 < d) :
    HasPoly d (fun w1 w2 => c * w1 ^ p1 * w2 ^ p2)
              (fun w1 w2 => (c : ℝ) * w1 ^ p1 * w2 ^ p2) := by
  let C : Fin d → Fin d → ℕ := fun i j => if i = ⟨p1, h1⟩ ∧ j = ⟨p2, h2⟩ then c else 0
  refine ⟨C, fun w1 w2 => ?_, fun w1 w2 => ?_⟩
  · rw [Finset.sum_eq_single ⟨p1, h1⟩]
    · rw [Finset.sum_eq_single ⟨p2, h2⟩]
      · simp [C]
      · intro j _ hj; simp [C, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => by simp [C, hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single ⟨p1, h1⟩]
    · rw [Finset.sum_eq_single ⟨p2, h2⟩]
      · simp [C]
      · intro j _ hj; simp [C, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => by simp [C, hi]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma HasPoly.add {d : ℕ} {fN gN : ℕ → ℕ → ℕ} {fR gR : ℝ → ℝ → ℝ}
    (hf : HasPoly d fN fR) (hg : HasPoly d gN gR) :
    HasPoly d (fun w1 w2 => fN w1 w2 + gN w1 w2) (fun w1 w2 => fR w1 w2 + gR w1 w2) := by
  rcases hf with ⟨A, hAN, hAR⟩
  rcases hg with ⟨B, hBN, hBR⟩
  refine ⟨fun i j => A i j + B i j, fun w1 w2 => ?_, fun w1 w2 => ?_⟩
  · dsimp only; rw [hAN, hBN, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  · dsimp only; rw [hAR, hBR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by push_cast; ring

private lemma HasPoly.natMul {d : ℕ} (c : ℕ) {fN : ℕ → ℕ → ℕ} {fR : ℝ → ℝ → ℝ}
    (hf : HasPoly d fN fR) :
    HasPoly d (fun w1 w2 => c * fN w1 w2) (fun w1 w2 => (c : ℝ) * fR w1 w2) := by
  rcases hf with ⟨A, hAN, hAR⟩
  refine ⟨fun i j => c * A i j, fun w1 w2 => ?_, fun w1 w2 => ?_⟩
  · dsimp only; rw [hAN, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  · dsimp only; rw [hAR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by push_cast; ring

private lemma HasPoly.embed_succ {d : ℕ} {fN : ℕ → ℕ → ℕ} {fR : ℝ → ℝ → ℝ}
    (hf : HasPoly d fN fR) : HasPoly (d + 1) fN fR := by
  rcases hf with ⟨C, hN, hR⟩
  let C' : Fin (d + 1) → Fin (d + 1) → ℕ := fun i j =>
    if hi : i.val < d then if hj : j.val < d then C ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0
  refine ⟨C', fun w1 w2 => ?_, fun w1 w2 => ?_⟩
  · rw [hN, Fin.sum_univ_castSucc]
    have hlast : (∑ j : Fin (d + 1), C' (Fin.last d) j * w1 ^ (Fin.last d).val * w2 ^ j.val) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [C']
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_castSucc]
    have hlj : C' i.castSucc (Fin.last d) * w1 ^ i.castSucc.val * w2 ^ (Fin.last d).val = 0 := by
      simp [C']
    rw [hlj, add_zero]
    refine Finset.sum_congr rfl fun j _ => by simp [C', i.isLt, j.isLt]
  · rw [hR, Fin.sum_univ_castSucc]
    have hlast :
        (∑ j : Fin (d + 1), (C' (Fin.last d) j : ℝ) * w1 ^ (Fin.last d).val * w2 ^ j.val) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [C']
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_castSucc]
    have hlj :
        (C' i.castSucc (Fin.last d) : ℝ) * w1 ^ i.castSucc.val * w2 ^ (Fin.last d).val = 0 := by
      simp [C']
    rw [hlj, add_zero]
    refine Finset.sum_congr rfl fun j _ => by simp [C', i.isLt, j.isLt]

private lemma HasPoly.mul_w1 {d : ℕ} {fN : ℕ → ℕ → ℕ} {fR : ℝ → ℝ → ℝ}
    (hf : HasPoly d fN fR) :
    HasPoly (d + 1) (fun w1 w2 => fN w1 w2 * w1) (fun w1 w2 => fR w1 w2 * w1) := by
  rcases hf with ⟨C, hN, hR⟩
  let C' : Fin (d + 1) → Fin (d + 1) → ℕ := fun i j =>
    if hi : 0 < i.val then
      if hj : j.val < d then C ⟨i.val - 1, by omega⟩ ⟨j.val, hj⟩ else 0
    else 0
  refine ⟨C', fun w1 w2 => ?_, fun w1 w2 => ?_⟩
  · dsimp only; rw [hN, Finset.sum_mul, Fin.sum_univ_succ]
    have h0 : (∑ j : Fin (d + 1), C' 0 j * w1 ^ (0 : Fin (d + 1)).val * w2 ^ j.val) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [C']
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Fin.sum_univ_castSucc]
    have hlast : C' i.succ (Fin.last d) * w1 ^ i.succ.val * w2 ^ (Fin.last d).val = 0 := by
      simp [C']
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [C', Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel,
      Fin.val_castSucc, j.isLt, Fin.eta]
    rw [pow_succ]; ring
  · dsimp only; rw [hR, Finset.sum_mul, Fin.sum_univ_succ]
    have h0 : (∑ j : Fin (d + 1), (C' 0 j : ℝ) * w1 ^ (0 : Fin (d + 1)).val * w2 ^ j.val) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [C']
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Fin.sum_univ_castSucc]
    have hlast : (C' i.succ (Fin.last d) : ℝ) * w1 ^ i.succ.val * w2 ^ (Fin.last d).val = 0 := by
      simp [C']
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [C', Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel,
      Fin.val_castSucc, j.isLt, Fin.eta]
    rw [pow_succ]; ring

private lemma HasPoly.mul_w2 {d : ℕ} {fN : ℕ → ℕ → ℕ} {fR : ℝ → ℝ → ℝ}
    (hf : HasPoly d fN fR) :
    HasPoly (d + 1) (fun w1 w2 => fN w1 w2 * w2) (fun w1 w2 => fR w1 w2 * w2) := by
  rcases hf with ⟨C, hN, hR⟩
  let C' : Fin (d + 1) → Fin (d + 1) → ℕ := fun i j =>
    if hi : i.val < d then
      if hj : 0 < j.val then C ⟨i.val, hi⟩ ⟨j.val - 1, by omega⟩ else 0
    else 0
  refine ⟨C', fun w1 w2 => ?_, fun w1 w2 => ?_⟩
  · dsimp only; rw [hN, Finset.sum_mul, Fin.sum_univ_castSucc]
    have hlast : (∑ j : Fin (d + 1), C' (Fin.last d) j * w1 ^ (Fin.last d).val * w2 ^ j.val) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [C']
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Fin.sum_univ_succ]
    have h0 : C' i.castSucc 0 * w1 ^ i.castSucc.val * w2 ^ (0 : Fin (d + 1)).val = 0 := by
      simp [C']
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [C', Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.val_succ, Nat.succ_pos,
      Nat.add_sub_cancel, Fin.eta]
    rw [pow_succ]; ring
  · dsimp only; rw [hR, Finset.sum_mul, Fin.sum_univ_castSucc]
    have hlast :
        (∑ j : Fin (d + 1), (C' (Fin.last d) j : ℝ) * w1 ^ (Fin.last d).val * w2 ^ j.val) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [C']
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Fin.sum_univ_succ]
    have h0 : (C' i.castSucc 0 : ℝ) * w1 ^ i.castSucc.val * w2 ^ (0 : Fin (d + 1)).val = 0 := by
      simp [C']
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [C', Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.val_succ, Nat.succ_pos,
      Nat.add_sub_cancel, Fin.eta]
    rw [pow_succ]; ring

private lemma HasPoly.mul_lin {d : ℕ} {fN : ℕ → ℕ → ℕ} {fR : ℝ → ℝ → ℝ}
    (hf : HasPoly d fN fR) {gN : ℕ → ℕ → ℕ} {gR : ℝ → ℝ → ℝ}
    (hg : ∃ c0 c1 c2 : ℕ,
      (∀ w1 w2 : ℕ, gN w1 w2 = c0 + c1 * w1 + c2 * w2) ∧
      (∀ w1 w2 : ℝ, gR w1 w2 = (c0 : ℝ) + (c1 : ℝ) * w1 + (c2 : ℝ) * w2)) :
    HasPoly (d + 1) (fun w1 w2 => fN w1 w2 * gN w1 w2) (fun w1 w2 => fR w1 w2 * gR w1 w2) := by
  rcases hg with ⟨c0, c1, c2, hN, hR⟩
  have hcomb := (hf.embed_succ.natMul c0).add
    ((hf.mul_w1.natMul c1).add (hf.mul_w2.natMul c2))
  rcases hcomb with ⟨C, hCN, hCR⟩
  refine ⟨C, fun w1 w2 => ?_, fun w1 w2 => ?_⟩
  · dsimp only; rw [← hCN w1 w2]; dsimp only; rw [hN w1 w2]; ring
  · dsimp only; rw [← hCR w1 w2]; dsimp only; rw [hR w1 w2]; ring

private lemma hasPoly_foldl {α : Type*} (d : ℕ) (l : List α)
    (stepN : α → ℕ → ℕ → ℕ) (stepR : α → ℝ → ℝ → ℝ)
    (hstep : ∀ a ∈ l, HasPoly d (stepN a) (stepR a))
    (initN : ℕ → ℕ → ℕ) (initR : ℝ → ℝ → ℝ) (hinit : HasPoly d initN initR) :
    HasPoly d
      (fun w1 w2 => l.foldl (fun acc a => acc + stepN a w1 w2) (initN w1 w2))
      (fun w1 w2 => l.foldl (fun acc a => acc + stepR a w1 w2) (initR w1 w2)) := by
  induction l generalizing initN initR with
  | nil => exact hinit
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    exact ih (fun a ha => hstep a (List.mem_cons_of_mem hd ha))
      (fun w1 w2 => initN w1 w2 + stepN hd w1 w2)
      (fun w1 w2 => initR w1 w2 + stepR hd w1 w2)
      (hinit.add (hstep hd List.mem_cons_self))

private lemma edgeGo_isLin : ∀ (m : ℕ) (a0 b0 c0 a1 b1 c1 a2 b2 c2 : ℕ),
    ∃ x0 y0 z0 x1 y1 z1 x2 y2 z2 : ℕ,
      (∀ w1 w2 : ℕ,
        edgeGoNat m (a0 + b0 * w1 + c0 * w2) (a1 + b1 * w1 + c1 * w2) (a2 + b2 * w1 + c2 * w2) =
          (x0 + y0 * w1 + z0 * w2, x1 + y1 * w1 + z1 * w2, x2 + y2 * w1 + z2 * w2)) ∧
      (∀ w1 w2 : ℝ,
        edgeGoR m ((a0 : ℝ) + b0 * w1 + c0 * w2) ((a1 : ℝ) + b1 * w1 + c1 * w2)
          ((a2 : ℝ) + b2 * w1 + c2 * w2) =
          ((x0 : ℝ) + y0 * w1 + z0 * w2, (x1 : ℝ) + y1 * w1 + z1 * w2,
           (x2 : ℝ) + y2 * w1 + z2 * w2)) := by
  intro m
  induction m with
  | zero =>
    intro a0 b0 c0 a1 b1 c1 a2 b2 c2
    exact ⟨a0, b0, c0, a1, b1, c1, a2, b2, c2, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ k ih =>
    intro a0 b0 c0 a1 b1 c1 a2 b2 c2
    obtain ⟨x0, y0, z0, x1, y1, z1, x2, y2, z2, hN, hR⟩ :=
      ih a1 b1 c1 (a0 + a2) (b0 + b2) (c0 + c2) a1 b1 c1
    refine ⟨x0, y0, z0, x1, y1, z1, x2, y2, z2, fun w1 w2 => ?_, fun w1 w2 => ?_⟩
    · simp only [edgeGoNat]
      rw [show (a0 + b0 * w1 + c0 * w2) + (a2 + b2 * w1 + c2 * w2) =
          (a0 + a2) + (b0 + b2) * w1 + (c0 + c2) * w2 by ring]
      exact hN w1 w2
    · simp only [edgeGoR]
      rw [show ((a0 : ℝ) + b0 * w1 + c0 * w2) + ((a2 : ℝ) + b2 * w1 + c2 * w2) =
          ((a0 + a2 : ℕ) : ℝ) + ((b0 + b2 : ℕ) : ℝ) * w1 + ((c0 + c2 : ℕ) : ℝ) * w2 by
            push_cast; ring]
      exact hR w1 w2

private lemma edgeVal3_isLin (kind m j : ℕ) :
    ∃ c0 c1 c2 : ℕ,
      (∀ w1 w2 : ℕ, pickN (edgeVal3Nat kind m w1 w2) j = c0 + c1 * w1 + c2 * w2) ∧
      (∀ w1 w2 : ℝ, pickR (edgeVal3R kind m w1 w2) j = (c0 : ℝ) + (c1 : ℝ) * w1 + (c2 : ℝ) * w2) := by
  have hpick : ∀ (a0 b0 c0 a1 b1 c1 a2 b2 c2 : ℕ),
      ∃ x y z : ℕ,
        (∀ w1 w2 : ℕ,
          pickN (edgeGoNat m (a0 + b0 * w1 + c0 * w2) (a1 + b1 * w1 + c1 * w2)
            (a2 + b2 * w1 + c2 * w2)) j = x + y * w1 + z * w2) ∧
        (∀ w1 w2 : ℝ,
          pickR (edgeGoR m ((a0 : ℝ) + b0 * w1 + c0 * w2) ((a1 : ℝ) + b1 * w1 + c1 * w2)
            ((a2 : ℝ) + b2 * w1 + c2 * w2)) j = (x : ℝ) + y * w1 + z * w2) := by
    intro a0 b0 c0 a1 b1 c1 a2 b2 c2
    obtain ⟨x0, y0, z0, x1, y1, z1, x2, y2, z2, hN, hR⟩ :=
      edgeGo_isLin m a0 b0 c0 a1 b1 c1 a2 b2 c2
    match j with
    | 0 => exact ⟨x0, y0, z0, fun w1 w2 => by rw [hN]; rfl, fun w1 w2 => by rw [hR]; rfl⟩
    | 1 => exact ⟨x1, y1, z1, fun w1 w2 => by rw [hN]; rfl, fun w1 w2 => by rw [hR]; rfl⟩
    | _ + 2 => exact ⟨x2, y2, z2, fun w1 w2 => by rw [hN]; rfl, fun w1 w2 => by rw [hR]; rfl⟩
  match kind with
  | 0 =>
    obtain ⟨x, y, z, hN, hR⟩ := hpick 1 0 0 0 1 0 0 0 1
    exact ⟨x, y, z,
      fun w1 w2 => by simpa [edgeVal3Nat] using hN w1 w2,
      fun w1 w2 => by simpa [edgeVal3R] using hR w1 w2⟩
  | 1 =>
    obtain ⟨x, y, z, hN, hR⟩ := hpick 1 0 0 0 0 0 0 0 0
    exact ⟨x, y, z,
      fun w1 w2 => by simpa [edgeVal3Nat] using hN w1 w2,
      fun w1 w2 => by simpa [edgeVal3R] using hR w1 w2⟩
  | _ + 2 =>
    obtain ⟨x, y, z, hN, hR⟩ := hpick 0 0 0 1 0 0 0 0 0
    exact ⟨x, y, z,
      fun w1 w2 => by simpa [edgeVal3Nat] using hN w1 w2,
      fun w1 w2 => by simpa [edgeVal3R] using hR w1 w2⟩

private lemma k4Eval_hasPoly7 (useW6j : Bool) (k0 k1 k2 k3 k4 k5 : ℕ) (slots : List ℕ)
    (probe3 : Bool) (r : ℕ) :
    HasPoly 7 (k4EvalNat useW6j k0 k1 k2 k3 k4 k5 slots probe3 r)
              (k4EvalR useW6j k0 k1 k2 k3 k4 k5 slots probe3 r) := by
  unfold k4EvalNat k4EvalR
  refine hasPoly_foldl 7 (genHitMults slots r probe3) _ _ (fun h _ => ?_) _ _ (HasPoly.zero 7)
  rcases h with ⟨⟨m0, m1, m2, m3, m4, m5⟩, mult⟩
  refine HasPoly.natMul mult ?_
  refine hasPoly_foldl 7 nzTups3ExLit _ _ (fun tup _ => ?_) _ _ (HasPoly.zero 7)
  rcases tup with ⟨j0, j1, j2, j3, j4, j5, w0⟩
  let w : ℕ := if useW6j then w0 else 1
  exact ((((((HasPoly.const w).mul_lin (edgeVal3_isLin k0 m0 j0)).mul_lin
    (edgeVal3_isLin k1 m1 j1)).mul_lin (edgeVal3_isLin k2 m2 j2)).mul_lin
    (edgeVal3_isLin k3 m3 j3)).mul_lin (edgeVal3_isLin k4 m4 j4)).mul_lin
    (edgeVal3_isLin k5 m5 j5)

private lemma evalPoly2_hasPoly7 (ts : List (ℕ × ℕ × ℕ))
    (hdeg : ts.all (fun t => decide (t.1 < 7 ∧ t.2.1 < 7)) = true) :
    HasPoly 7 (evalPoly2Nat ts) (evalPoly2R ts) := by
  induction ts with
  | nil => exact HasPoly.zero 7
  | cons hd tl ih =>
    rcases hd with ⟨p1, p2, c⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hdeg
    exact (HasPoly.monom p1 p2 c hdeg.1.1 hdeg.1.2).add (ih hdeg.2)

private lemma hasPoly7_eq_of_kronecker {fN gN : ℕ → ℕ → ℕ} {fR gR : ℝ → ℝ → ℝ}
    (hf : HasPoly 7 fN fR) (hg : HasPoly 7 gN gR)
    (hf1 : fN 1 1 < 2 ^ 20) (hg1 : gN 1 1 < 2 ^ 20)
    (heq : fN (2 ^ 140) (2 ^ 20) = gN (2 ^ 140) (2 ^ 20)) :
    ∀ w1 w2 : ℝ, fR w1 w2 = gR w1 w2 := by
  rcases hf with ⟨A, hAN, hAR⟩
  rcases hg with ⟨B, hBN, hBR⟩
  have hA_lt : ∀ i j : Fin 7, A i j < 2 ^ 20 := fun i j => by
    have hle : A i j ≤ ∑ p : Fin 7, ∑ q : Fin 7, A p q * 1 ^ p.val * 1 ^ q.val := by
      calc A i j = A i j * 1 ^ i.val * 1 ^ j.val := by simp
        _ ≤ ∑ q : Fin 7, A i q * 1 ^ i.val * 1 ^ q.val :=
            Finset.single_le_sum (f := fun q : Fin 7 => A i q * 1 ^ i.val * 1 ^ q.val)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        _ ≤ ∑ p : Fin 7, ∑ q : Fin 7, A p q * 1 ^ p.val * 1 ^ q.val :=
            Finset.single_le_sum (f := fun p : Fin 7 => ∑ q : Fin 7, A p q * 1 ^ p.val * 1 ^ q.val)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [← hAN 1 1] at hle; omega
  have hB_lt : ∀ i j : Fin 7, B i j < 2 ^ 20 := fun i j => by
    have hle : B i j ≤ ∑ p : Fin 7, ∑ q : Fin 7, B p q * 1 ^ p.val * 1 ^ q.val := by
      calc B i j = B i j * 1 ^ i.val * 1 ^ j.val := by simp
        _ ≤ ∑ q : Fin 7, B i q * 1 ^ i.val * 1 ^ q.val :=
            Finset.single_le_sum (f := fun q : Fin 7 => B i q * 1 ^ i.val * 1 ^ q.val)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        _ ≤ ∑ p : Fin 7, ∑ q : Fin 7, B p q * 1 ^ p.val * 1 ^ q.val :=
            Finset.single_le_sum (f := fun p : Fin 7 => ∑ q : Fin 7, B p q * 1 ^ p.val * 1 ^ q.val)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [← hBN 1 1] at hle; omega
  have hkr := kronecker_bivariate_inj (2 ^ 20) (by norm_num) A B hA_lt hB_lt (by
    rw [show (2 ^ 20 : ℕ) ^ 7 = 2 ^ 140 by norm_num, ← hAN, ← hBN]; exact heq)
  intro w1 w2
  rw [hAR, hBR, hkr]

private lemma k4_poly_of_kronecker (useW6j : Bool) (k0 k1 k2 k3 k4 k5 : ℕ) (slots : List ℕ)
    (probe3 : Bool) (r : ℕ) (ts : List (ℕ × ℕ × ℕ))
    (hdeg : ts.all (fun t => decide (t.1 < 7 ∧ t.2.1 < 7)) = true)
    (h1eq : k4EvalNat useW6j k0 k1 k2 k3 k4 k5 slots probe3 r 1 1 = evalPoly2Nat ts 1 1)
    (h1lt : evalPoly2Nat ts 1 1 < 2 ^ 20)
    (hkeq : k4EvalNat useW6j k0 k1 k2 k3 k4 k5 slots probe3 r (2 ^ 140) (2 ^ 20) =
            evalPoly2Nat ts (2 ^ 140) (2 ^ 20)) :
    ∀ w1 w2 : ℝ, k4EvalR useW6j k0 k1 k2 k3 k4 k5 slots probe3 r w1 w2 = evalPoly2R ts w1 w2 :=
  hasPoly7_eq_of_kronecker
    (k4Eval_hasPoly7 useW6j k0 k1 k2 k3 k4 k5 slots probe3 r)
    (evalPoly2_hasPoly7 ts hdeg)
    (h1eq.symm ▸ h1lt) h1lt hkeq

/-! ### Kernel Kronecker Certificates for All 28 Exact `K₄` Polynomials (Zero `native_decide`) -/

private lemma k4_sp4_ex_cert : ∀ (r : Fin 4) (w1 w2 : ℝ),
    k4EvalR true 0 0 0 1 0 0 [1, 2, 3] true r.val w1 w2 = evalPoly2R (sp4Ex36 r) w1 w2 := by
  intro r; fin_cases r <;>
    exact k4_poly_of_kronecker true 0 0 0 1 0 0 [1, 2, 3] true _ _ rfl rfl (by decide) rfl

private lemma k4_d1_ex_r012 : ∀ r : Fin 3, ∀ w1 w2 : ℝ,
    k4EvalR true 2 0 0 0 0 0 [0, 1, 2, 3] false r.val w1 w2 =
      evalPoly2R (d1Ex36 ⟨r.val, by omega⟩) w1 w2 := by
  intro r; fin_cases r <;>
    exact k4_poly_of_kronecker true 2 0 0 0 0 0 [0, 1, 2, 3] false _ _ rfl rfl (by decide) rfl

private lemma k4_d1_ex_r3 : ∀ w1 w2 : ℝ,
    k4EvalR true 2 0 0 0 0 0 [0, 1, 2, 3] false 3 w1 w2 = evalPoly2R (d1Ex36 3) w1 w2 :=
  k4_poly_of_kronecker true 2 0 0 0 0 0 [0, 1, 2, 3] false 3 (d1Ex36 3) rfl rfl (by decide) rfl

private lemma k4_d1_ex_r4 : ∀ w1 w2 : ℝ,
    k4EvalR true 2 0 0 0 0 0 [0, 1, 2, 3] false 4 w1 w2 = evalPoly2R (d1Ex36 4) w1 w2 :=
  k4_poly_of_kronecker true 2 0 0 0 0 0 [0, 1, 2, 3] false 4 (d1Ex36 4) rfl rfl (by decide) rfl

private lemma k4_d1_ex_cert : ∀ (r : Fin 5) (w1 w2 : ℝ),
    k4EvalR true 2 0 0 0 0 0 [0, 1, 2, 3] false r.val w1 w2 = evalPoly2R (d1Ex36 r) w1 w2 := by
  intro r
  match r with
  | ⟨0, _⟩ => exact k4_d1_ex_r012 0
  | ⟨1, _⟩ => exact k4_d1_ex_r012 1
  | ⟨2, _⟩ => exact k4_d1_ex_r012 2
  | ⟨3, _⟩ => exact k4_d1_ex_r3
  | ⟨4, _⟩ => exact k4_d1_ex_r4

private lemma k4_d3_ex_cert : ∀ (r : Fin 5) (w1 w2 : ℝ),
    k4EvalR true 2 2 0 2 0 0 [0, 1, 2, 3] false r.val w1 w2 = evalPoly2R (d3Ex36 r) w1 w2 := by
  intro r; fin_cases r <;>
    exact k4_poly_of_kronecker true 2 2 0 2 0 0 [0, 1, 2, 3] false _ _ rfl rfl (by decide) rfl

private lemma k4_sp4_ab_cert : ∀ (r : Fin 4) (w1 w2 : ℝ),
    k4EvalR false 0 0 0 1 0 0 [1, 2, 3] true r.val w1 w2 = evalPoly2R (sp4Ab1 r) w1 w2 := by
  intro r; fin_cases r <;>
    exact k4_poly_of_kronecker false 0 0 0 1 0 0 [1, 2, 3] true _ _ rfl rfl (by decide) rfl

private lemma k4_d1_ab_r012 : ∀ r : Fin 3, ∀ w1 w2 : ℝ,
    k4EvalR false 2 0 0 0 0 0 [0, 1, 2, 3] false r.val w1 w2 =
      evalPoly2R (d1Ab1 ⟨r.val, by omega⟩) w1 w2 := by
  intro r; fin_cases r <;>
    exact k4_poly_of_kronecker false 2 0 0 0 0 0 [0, 1, 2, 3] false _ _ rfl rfl (by decide) rfl

private lemma k4_d1_ab_r3 : ∀ w1 w2 : ℝ,
    k4EvalR false 2 0 0 0 0 0 [0, 1, 2, 3] false 3 w1 w2 = evalPoly2R (d1Ab1 3) w1 w2 :=
  k4_poly_of_kronecker false 2 0 0 0 0 0 [0, 1, 2, 3] false 3 (d1Ab1 3) rfl rfl (by decide) rfl

private lemma k4_d1_ab_r4 : ∀ w1 w2 : ℝ,
    k4EvalR false 2 0 0 0 0 0 [0, 1, 2, 3] false 4 w1 w2 = evalPoly2R (d1Ab1 4) w1 w2 :=
  k4_poly_of_kronecker false 2 0 0 0 0 0 [0, 1, 2, 3] false 4 (d1Ab1 4) rfl rfl (by decide) rfl

private lemma k4_d1_ab_cert : ∀ (r : Fin 5) (w1 w2 : ℝ),
    k4EvalR false 2 0 0 0 0 0 [0, 1, 2, 3] false r.val w1 w2 = evalPoly2R (d1Ab1 r) w1 w2 := by
  intro r
  match r with
  | ⟨0, _⟩ => exact k4_d1_ab_r012 0
  | ⟨1, _⟩ => exact k4_d1_ab_r012 1
  | ⟨2, _⟩ => exact k4_d1_ab_r012 2
  | ⟨3, _⟩ => exact k4_d1_ab_r3
  | ⟨4, _⟩ => exact k4_d1_ab_r4

private lemma k4_d3_ab_cert : ∀ (r : Fin 5) (w1 w2 : ℝ),
    k4EvalR false 2 2 0 2 0 0 [0, 1, 2, 3] false r.val w1 w2 = evalPoly2R (d3Ab1 r) w1 w2 := by
  intro r; fin_cases r <;>
    exact k4_poly_of_kronecker false 2 2 0 2 0 0 [0, 1, 2, 3] false _ _ rfl rfl (by decide) rfl

/-- **Kernel-Verified Exact `K₄` Polynomial Certificate (`k4_fin3_poly_cert`)**:
Verifies directly in Lean's kernel (pure `rfl` + formally proved Kronecker base-`2^20` polynomial
injectivity, zero `native_decide`) that:
1. `nzTuples3.length = 47` (exact triangle-allowed subset of `Fin 3^6`),
2. `nzTups3ExLit` equals `nzTuples3` mapped with literal `w6j36` (`= 36 * wigner6jSq`), and
3. For ALL real `(w1, w2) : ℝ × ℝ`, all 28 bivariate polynomial tables (`sp4Ex36`, `d1Ex36`,
   `d3Ex36`, `sp4Ab1`, `d1Ab1`, `d3Ab1`) equal the direct real `K₄` contraction `k4EvalR` summed
   over `nzTuples3` with literal `36 * wigner6jSq` (resp. `1`). -/
theorem k4_fin3_poly_cert :
    nzTuples3.length = 47 ∧
    nzTuples3.map (fun (a, b, c, d, e, f) =>
      (a.val, b.val, c.val, d.val, e.val, f.val, w6j36 a b c d e f)) = nzTups3ExLit ∧
    (∀ (r : Fin 4) (w1 w2 : ℝ),
      k4EvalR true 0 0 0 1 0 0 [1, 2, 3] true r.val w1 w2 = evalPoly2R (sp4Ex36 r) w1 w2) ∧
    (∀ (r : Fin 5) (w1 w2 : ℝ),
      k4EvalR true 2 0 0 0 0 0 [0, 1, 2, 3] false r.val w1 w2 = evalPoly2R (d1Ex36 r) w1 w2) ∧
    (∀ (r : Fin 5) (w1 w2 : ℝ),
      k4EvalR true 2 2 0 2 0 0 [0, 1, 2, 3] false r.val w1 w2 = evalPoly2R (d3Ex36 r) w1 w2) ∧
    (∀ (r : Fin 4) (w1 w2 : ℝ),
      k4EvalR false 0 0 0 1 0 0 [1, 2, 3] true r.val w1 w2 = evalPoly2R (sp4Ab1 r) w1 w2) ∧
    (∀ (r : Fin 5) (w1 w2 : ℝ),
      k4EvalR false 2 0 0 0 0 0 [0, 1, 2, 3] false r.val w1 w2 = evalPoly2R (d1Ab1 r) w1 w2) ∧
    (∀ (r : Fin 5) (w1 w2 : ℝ),
      k4EvalR false 2 2 0 2 0 0 [0, 1, 2, 3] false r.val w1 w2 = evalPoly2R (d3Ab1 r) w1 w2) :=
  ⟨by decide, nzTups3ExLit_eq, k4_sp4_ex_cert, k4_d1_ex_cert, k4_d3_ex_cert,
    k4_sp4_ab_cert, k4_d1_ab_cert, k4_d3_ab_cert⟩

private lemma evalPoly2R_nonneg (ts : List (ℕ × ℕ × ℕ)) {w1 w2 : ℝ}
    (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) : 0 ≤ evalPoly2R ts w1 w2 := by
  induction ts with
  | nil => simp [evalPoly2R]
  | cons hd tl ih =>
    rcases hd with ⟨p1, p2, c⟩
    simp only [evalPoly2R]
    exact add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg c) (pow_nonneg h1 p1))
      (pow_nonneg h2 p2)) ih

private lemma evalPoly2R_mono (ts : List (ℕ × ℕ × ℕ)) {w1 w1' w2 w2' : ℝ}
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

private lemma rpow_cube_root_bounds :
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

/-- Exact `DMAX = 3` `SU(2)` bare fixed-point step `(a4, a34, a33) ↦ (a4', a34', a33')`
using exact `6j²` (`sp4Ex36 / 36`) and exact `K₃` (`1/d`) couplings at `(u12, u1, c4, c3)`. -/
noncomputable def su2BareStep (u12 u1 c4 c3 : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let w1 := c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12
  let w2 := c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1
  let v1 := c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12
  let v2 := c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1
  let k3_c0 := (1 / 2 : ℝ) * v1 ^ 2
  let k3_c1 := 1 + v1 + v1 * v2 + (1 / 3 : ℝ) * v2 ^ 2
  let a4_n := u12 ^ 2 * (∑ r : Fin 4, (evalPoly2R (sp4Ex36 r) w1 w2 / 36) * x.2.1 ^ r.val)
  let a34_n := u12 ^ 2 * (k3_c0 + k3_c1 * x.2.2)
  let a33_n := u12 ^ 2 * (k3_c0 + k3_c1 * x.1)
  (a4_n, a34_n, a33_n)

/-- Exact `DMAX = 3` `SU(2)` bare contraction observables `(k4_d1, k4_d3, k3_d3)`. -/
noncomputable def su2BareObs (u12 u1 c4 c3 : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let w1 := c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12
  let w2 := c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1
  let b4 := (2 : ℝ) ^ ((1 : ℝ) / 3) / c4
  let b3 := (2 : ℝ) ^ ((1 : ℝ) / 3) / c3
  let k4_d1 := b4 * (∑ r : Fin 5, (evalPoly2R (d1Ex36 r) w1 w2 / 36) * x.2.1 ^ r.val)
  let k4_d3 := b4 ^ 3 * (∑ r : Fin 5, (evalPoly2R (d3Ex36 r) w1 w2 / 36) * x.2.1 ^ r.val)
  let k3_d3 := b3 ^ 3 * ((1 / 2 : ℝ) + 3 * x.1 * x.2.2)
  (k4_d1, k4_d3, k3_d3)

/-- **Section 3 Exact `DMAX = 3` Racah–Wigner `6j²` Bare `SU(2)` Contraction at `β = 51/50`
(`su2_exact_6j_bare_contraction_102`)**:
Directly from literal `YMMassGap.su2WilsonRatio (51 / 50)` (`u_{1/2}, u_1`) at our certified
credits `(certC4, certC3) = (1128/1000, 1075/1000)`:
1. Proves the exact Knaster–Tarski post-fixed-point `(17/1000, 6/1000, 7/1000)` dominates
   every iterate `su2BareStep^[n] (0, 0, 0)`, and
2. Proves all three bare contraction observables strictly contract:
   `k4_d1 < 32/100 < 1`, `k4_d3 < 73/100 < 1`, and `k3_d3 < 81/100 < 1`. -/
theorem su2_exact_6j_bare_contraction_102 :
    let u12 := su2WilsonRatio (51 / 50) 1
    let u1 := su2WilsonRatio (51 / 50) 2
    let xStar : ℝ × ℝ × ℝ := (17 / 1000, 6 / 1000, 7 / 1000)
    (∀ n : ℕ,
      let xn := (su2BareStep u12 u1 certC4 certC3)^[n] (0, 0, 0)
      0 ≤ xn.1 ∧ xn.1 ≤ xStar.1 ∧
      0 ≤ xn.2.1 ∧ xn.2.1 ≤ xStar.2.1 ∧
      0 ≤ xn.2.2 ∧ xn.2.2 ≤ xStar.2.2) ∧
    (let obs := su2BareObs u12 u1 certC4 certC3 xStar;
      obs.1 < 32 / 100 ∧ obs.2.1 < 73 / 100 ∧ obs.2.2 < 81 / 100) := by
  intro u12 u1 xStar
  rcases literal_su2_u1_bessel_enclosures_102 with
    ⟨hu12_lo, hu12_hi, hu1_lo, hu1_hi, _, _, _, _, _, _⟩
  rcases rpow_cube_root_bounds with ⟨_, h21_hi, _, h22_hi, _, h32_hi⟩
  have hu12_nn : 0 ≤ u12 := by dsimp only [u12]; linarith
  have hu1_nn : 0 ≤ u1 := by dsimp only [u1]; linarith
  set w1 := certC4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12
  set w2 := certC4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1
  set v1 := certC3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12
  set v2 := certC3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1
  set w1h : ℝ := (1128 / 1000) * (15875 / 10000) * (244619 / 1000000)
  set w2h : ℝ := (1128 / 1000) * (20801 / 10000) * (40715 / 1000000)
  set v1h : ℝ := (1075 / 1000) * (15875 / 10000) * (244619 / 1000000)
  set v2h : ℝ := (1075 / 1000) * (20801 / 10000) * (40715 / 1000000)
  have hw1_nn : 0 ≤ w1 := by dsimp only [w1, certC4]; positivity
  have hw2_nn : 0 ≤ w2 := by dsimp only [w2, certC4]; positivity
  have hv1_nn : 0 ≤ v1 := by dsimp only [v1, certC3]; positivity
  have hv2_nn : 0 ≤ v2 := by dsimp only [v2, certC3]; positivity
  have hw1_le : w1 ≤ w1h := by
    dsimp only [w1, w1h, certC4]
    have h1 : (2 : ℝ) ^ ((2 : ℝ) / 3) * u12 ≤ (15875 / 10000) * (244619 / 1000000) :=
      mul_le_mul h22_hi.le hu12_hi.le hu12_nn (by norm_num)
    nlinarith
  have hw2_le : w2 ≤ w2h := by
    dsimp only [w2, w2h, certC4]
    have h1 : (3 : ℝ) ^ ((2 : ℝ) / 3) * u1 ≤ (20801 / 10000) * (40715 / 1000000) :=
      mul_le_mul h32_hi.le hu1_hi.le hu1_nn (by norm_num)
    nlinarith
  have hv1_le : v1 ≤ v1h := by
    dsimp only [v1, v1h, certC3]
    have h1 : (2 : ℝ) ^ ((2 : ℝ) / 3) * u12 ≤ (15875 / 10000) * (244619 / 1000000) :=
      mul_le_mul h22_hi.le hu12_hi.le hu12_nn (by norm_num)
    nlinarith
  have hv2_le : v2 ≤ v2h := by
    dsimp only [v2, v2h, certC3]
    have h1 : (3 : ℝ) ^ ((2 : ℝ) / 3) * u1 ≤ (20801 / 10000) * (40715 / 1000000) :=
      mul_le_mul h32_hi.le hu1_hi.le hu1_nn (by norm_num)
    nlinarith
  have hu12_sq : u12 ^ 2 ≤ (244619 / 1000000 : ℝ) ^ 2 := by nlinarith
  have hsp4_ub :
      (244619 / 1000000 : ℝ) ^ 2 *
        (∑ r : Fin 4, (evalPoly2R (sp4Ex36 r) w1h w2h / 36) * (6 / 1000 : ℝ) ^ r.val) ≤
      17 / 1000 := by
    norm_num [w1h, w2h, Fin.sum_univ_succ, sp4Ex36, evalPoly2R]
  have ha34_ub :
      (244619 / 1000000 : ℝ) ^ 2 *
        ((1 / 2 : ℝ) * v1h ^ 2 + (1 + v1h + v1h * v2h + (1 / 3 : ℝ) * v2h ^ 2) * (7 / 1000)) ≤
      6 / 1000 := by
    norm_num [v1h, v2h]
  have ha33_ub :
      (244619 / 1000000 : ℝ) ^ 2 *
        ((1 / 2 : ℝ) * v1h ^ 2 + (1 + v1h + v1h * v2h + (1 / 3 : ℝ) * v2h ^ 2) * (17 / 1000)) ≤
      7 / 1000 := by
    norm_num [v1h, v2h]
  have hstep_box : ∀ x : ℝ × ℝ × ℝ,
      0 ≤ x.1 → x.1 ≤ 17 / 1000 →
      0 ≤ x.2.1 → x.2.1 ≤ 6 / 1000 →
      0 ≤ x.2.2 → x.2.2 ≤ 7 / 1000 →
      let y := su2BareStep u12 u1 certC4 certC3 x
      0 ≤ y.1 ∧ y.1 ≤ 17 / 1000 ∧
      0 ≤ y.2.1 ∧ y.2.1 ≤ 6 / 1000 ∧
      0 ≤ y.2.2 ∧ y.2.2 ≤ 7 / 1000 := by
    intro x hx1 hx1u hx2 hx2u hx3 hx3u
    dsimp only [su2BareStep]
    have hsum_nn : 0 ≤ ∑ r : Fin 4, (evalPoly2R (sp4Ex36 r) w1 w2 / 36) * x.2.1 ^ r.val :=
      Finset.sum_nonneg fun r _ =>
        mul_nonneg (div_nonneg (evalPoly2R_nonneg _ hw1_nn hw2_nn) (by norm_num))
          (pow_nonneg hx2 r.val)
    have hsum_le :
        (∑ r : Fin 4, (evalPoly2R (sp4Ex36 r) w1 w2 / 36) * x.2.1 ^ r.val) ≤
        (∑ r : Fin 4, (evalPoly2R (sp4Ex36 r) w1h w2h / 36) * (6 / 1000 : ℝ) ^ r.val) := by
      refine Finset.sum_le_sum fun r _ => ?_
      exact mul_le_mul
        (div_le_div_of_nonneg_right (evalPoly2R_mono _ hw1_nn hw1_le hw2_nn hw2_le) (by norm_num))
        (pow_le_pow_left₀ hx2 hx2u r.val) (pow_nonneg hx2 r.val)
        (div_nonneg (evalPoly2R_nonneg _ (by dsimp only [w1h]; positivity) (by dsimp only [w2h]; positivity)) (by norm_num))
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
  constructor
  · intro n
    induction n with
    | zero => dsimp only [xStar]; norm_num
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hstep_box _ ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2.1 ih.2.2.2.2.2
  · dsimp only [su2BareObs, xStar]
    have hb4_le : (2 : ℝ) ^ ((1 : ℝ) / 3) / certC4 ≤ (126 / 100) / (1128 / 1000) := by
      dsimp only [certC4]; exact div_le_div_of_nonneg_right h21_hi.le (by norm_num)
    have hb3_le : (2 : ℝ) ^ ((1 : ℝ) / 3) / certC3 ≤ (126 / 100) / (1075 / 1000) := by
      dsimp only [certC3]; exact div_le_div_of_nonneg_right h21_hi.le (by norm_num)
    have hd1_le :
        (∑ r : Fin 5, (evalPoly2R (d1Ex36 r) w1 w2 / 36) * (6 / 1000 : ℝ) ^ r.val) ≤
        (∑ r : Fin 5, (evalPoly2R (d1Ex36 r) w1h w2h / 36) * (6 / 1000 : ℝ) ^ r.val) :=
      Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (evalPoly2R_mono _ hw1_nn hw1_le hw2_nn hw2_le) (by norm_num))
          (by positivity)
    have hd3_le :
        (∑ r : Fin 5, (evalPoly2R (d3Ex36 r) w1 w2 / 36) * (6 / 1000 : ℝ) ^ r.val) ≤
        (∑ r : Fin 5, (evalPoly2R (d3Ex36 r) w1h w2h / 36) * (6 / 1000 : ℝ) ^ r.val) :=
      Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (evalPoly2R_mono _ hw1_nn hw1_le hw2_nn hw2_le) (by norm_num))
          (by positivity)
    have hd1_nn : 0 ≤ ∑ r : Fin 5, (evalPoly2R (d1Ex36 r) w1 w2 / 36) * (6 / 1000 : ℝ) ^ r.val :=
      Finset.sum_nonneg fun r _ =>
        mul_nonneg (div_nonneg (evalPoly2R_nonneg _ hw1_nn hw2_nn) (by norm_num)) (by positivity)
    have hd3_nn : 0 ≤ ∑ r : Fin 5, (evalPoly2R (d3Ex36 r) w1 w2 / 36) * (6 / 1000 : ℝ) ^ r.val :=
      Finset.sum_nonneg fun r _ =>
        mul_nonneg (div_nonneg (evalPoly2R_nonneg _ hw1_nn hw2_nn) (by norm_num)) (by positivity)
    have hd1_num : ((126 / 100 : ℝ) / (1128 / 1000)) *
        (∑ r : Fin 5, (evalPoly2R (d1Ex36 r) w1h w2h / 36) * (6 / 1000 : ℝ) ^ r.val) < 32 / 100 := by
      norm_num [w1h, w2h, Fin.sum_univ_succ, d1Ex36, evalPoly2R]
    have hd3_num : ((126 / 100 : ℝ) / (1128 / 1000)) ^ 3 *
        (∑ r : Fin 5, (evalPoly2R (d3Ex36 r) w1h w2h / 36) * (6 / 1000 : ℝ) ^ r.val) < 73 / 100 := by
      norm_num [w1h, w2h, Fin.sum_univ_succ, d3Ex36, evalPoly2R]
    have hk3_num : ((126 / 100 : ℝ) / (1075 / 1000)) ^ 3 *
        ((1 / 2 : ℝ) + 3 * (17 / 1000) * (7 / 1000)) < 81 / 100 := by
      norm_num
    refine ⟨?_, ?_, ?_⟩
    · exact lt_of_le_of_lt (mul_le_mul hb4_le hd1_le hd1_nn (by norm_num)) hd1_num
    · have hb43 : ((2 : ℝ) ^ ((1 : ℝ) / 3) / certC4) ^ 3 ≤ ((126 / 100 : ℝ) / (1128 / 1000)) ^ 3 :=
        pow_le_pow_left₀ (by dsimp only [certC4]; positivity) hb4_le 3
      exact lt_of_le_of_lt (mul_le_mul hb43 hd3_le hd3_nn (by norm_num)) hd3_num
    · have hb33 : ((2 : ℝ) ^ ((1 : ℝ) / 3) / certC3) ^ 3 ≤ ((126 / 100 : ℝ) / (1075 / 1000)) ^ 3 :=
        pow_le_pow_left₀ (by dsimp only [certC3]; positivity) hb3_le 3
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb33 (by norm_num)) hk3_num

end ExactK4PolyCert

/-! ## 4. Unconditional Section 4 Separation Controls at `β = 51/50 = 1.020` -/

section Section4Controls102

/-! ### 4A. Kernel-Verified `U(1)` Kirchhoff Charge Counts & Unconditional Divergence at `β = 51/50` -/

/-- Exact 7-slot `Nat` vector for degree-`≤ 6` univariate polynomials in `u`. -/
structure Vec7 where
  v0 : ℕ
  v1 : ℕ
  v2 : ℕ
  v3 : ℕ
  v4 : ℕ
  v5 : ℕ
  v6 : ℕ
  deriving DecidableEq

def Vec7.zero : Vec7 := ⟨0, 0, 0, 0, 0, 0, 0⟩

def Vec7.addAt (v : Vec7) (j c : ℕ) : Vec7 :=
  match j with
  | 0 => { v with v0 := v.v0 + c }
  | 1 => { v with v1 := v.v1 + c }
  | 2 => { v with v2 := v.v2 + c }
  | 3 => { v with v3 := v.v3 + c }
  | 4 => { v with v4 := v.v4 + c }
  | 5 => { v with v5 := v.v5 + c }
  | 6 => { v with v6 := v.v6 + c }
  | _ => v

/-- Binary radix tree (`depth 9`) mapping shifted 3D charge `(qx+4, qy+4, qz+4)` to `Nat` multiplicity. -/
inductive QTree9 where
  | empty : QTree9
  | leaf : ℕ → QTree9
  | node : QTree9 → QTree9 → QTree9

def QTree9.get : ℕ → QTree9 → ℕ → ℕ
  | _, .empty, _ => 0
  | 0, .leaf v, _ => v
  | d + 1, .node l r, idx =>
    if Nat.beq (idx % 2) 0 then QTree9.get d l (idx / 2) else QTree9.get d r (idx / 2)
  | _, _, _ => 0

def QTree9.add : ℕ → QTree9 → ℕ → ℕ → QTree9
  | 0, .empty, _, v => .leaf v
  | 0, .leaf w, _, v => .leaf (w + v)
  | d + 1, .empty, idx, v =>
    if Nat.beq (idx % 2) 0 then .node (QTree9.add d .empty (idx / 2) v) .empty
    else .node .empty (QTree9.add d .empty (idx / 2) v)
  | d + 1, .node l r, idx, v =>
    if Nat.beq (idx % 2) 0 then .node (QTree9.add d l (idx / 2) v) r
    else .node l (QTree9.add d r (idx / 2) v)
  | _, t, _, _ => t

def u1Edge3 (e : ℕ) : ℤ × ℤ :=
  match e with | 0 => (1, 0) | 1 => (0, 1) | _ => (-1, 1)

def u1Edge4 (e : ℕ) : ℤ × ℤ × ℤ :=
  match e with
  | 0 => (1, 0, 0) | 1 => (0, 1, 0) | 2 => (0, 0, 1)
  | 3 => (-1, 1, 0) | 4 => (-1, 0, 1) | _ => (0, -1, 1)

def u1ChargeKey (qx qy qz : ℤ) : ℕ :=
  (qx + 4).toNat * 64 + (qy + 4).toNat * 8 + (qz + 4).toNat

def u1K3Kirchhoff : Vec7 × Vec7 :=
  let cs : List ℤ := [-1, 0, 1]
  let es : List ℕ := [0, 1, 2]
  let ss : List ℤ := [-1, 1]
  cs.foldl (fun acc n0 =>
    cs.foldl (fun acc n1 =>
      cs.foldl (fun acc n2 =>
        let du := n0.natAbs + n1.natAbs + n2.natAbs
        let bx := n0 - n2
        let by_ := n1 + n2
        ss.foldl (fun (v0, v1) p =>
          let px := bx - p
          let py := by_ + p
          let v0' := if px == 0 && py == 0 then v0.addAt du 1 else v0
          let v1' := es.foldl (fun va e =>
            let (ex, ey) := u1Edge3 e
            ss.foldl (fun vb s =>
              if px + s * ex == 0 && py + s * ey == 0 then vb.addAt du 1 else vb) va) v1
          (v0', v1')) acc) acc) acc) (Vec7.zero, Vec7.zero)

def u1SlotList (m : ℕ) : List (ℤ × ℤ × ℤ) :=
  (k4SlotEdges m).flatMap fun e =>
    let (x, y, z) := u1Edge4 e
    [(x, y, z), (-x, -y, -z)]

def u1AddDelta (acc : List ((ℤ × ℤ × ℤ) × ℕ)) (k : ℤ × ℤ × ℤ) (c : ℕ) :
    List ((ℤ × ℤ × ℤ) × ℕ) :=
  match acc with
  | [] => [(k, c)]
  | (k0, c0) :: rest => if k0 == k then (k0, c0 + c) :: rest else (k0, c0) :: u1AddDelta rest k c

def u1ConvDelta (A : List ((ℤ × ℤ × ℤ) × ℕ)) (B : List (ℤ × ℤ × ℤ)) :
    List ((ℤ × ℤ × ℤ) × ℕ) :=
  A.foldl (fun acc ((x1, y1, z1), c1) =>
    B.foldl (fun acc' (x2, y2, z2) => u1AddDelta acc' (x1 + x2, y1 + y2, z1 + z2) c1) acc) []

def u1SlotTree (r : ℕ) : QTree9 :=
  let p0 : List ((ℤ × ℤ × ℤ) × ℕ) := [((-1, 1, 0), 1), ((1, -1, 0), 1)]
  let s1 := u1SlotList 1
  let s2 := u1SlotList 2
  let s3 := u1SlotList 3
  let deltas : List ((ℤ × ℤ × ℤ) × ℕ) :=
    match r with
    | 0 => p0
    | 1 => u1ConvDelta p0 s1 ++ u1ConvDelta p0 s2 ++ u1ConvDelta p0 s3
    | 2 => u1ConvDelta (u1ConvDelta p0 s1) s2 ++
           u1ConvDelta (u1ConvDelta p0 s1) s3 ++
           u1ConvDelta (u1ConvDelta p0 s2) s3
    | _ => u1ConvDelta (u1ConvDelta (u1ConvDelta p0 s1) s2) s3
  deltas.foldl (fun t ((dx, dy, dz), c) =>
    if -3 ≤ dx && dx ≤ 3 && -3 ≤ dy && dy ≤ 3 && -3 ≤ dz && dz ≤ 3 then
      QTree9.add 9 t (u1ChargeKey (-dx) (-dy) (-dz)) c
    else t) QTree9.empty

def u1K4Kirchhoff (r : ℕ) : Vec7 :=
  let tree := u1SlotTree r
  let cs : List ℤ := [-1, 0, 1]
  cs.foldl (fun v n0 =>
    cs.foldl (fun v n1 =>
      cs.foldl (fun v n2 =>
        cs.foldl (fun v n3 =>
          cs.foldl (fun v n4 =>
            cs.foldl (fun v n5 =>
              let qx := n0 - n3 - n4
              let qy := n1 + n3 - n5
              let qz := n2 + n4 + n5
              let mult := QTree9.get 9 tree (u1ChargeKey qx qy qz)
              if mult == 0 then v
              else
                let du := n0.natAbs + n1.natAbs + n2.natAbs + n3.natAbs + n4.natAbs + n5.natAbs
                v.addAt du mult) v) v) v) v) v) Vec7.zero

set_option maxRecDepth 8192 in
/-- **Kernel-Verified `U(1)` `K₃` and `K₄` Exact Fourier-Polynomial Certificate
(`u1_kirchhoff_poly_cert`)**:
Verifies directly from the Kirchhoff-neutral `U(1)` charge configurations on `K₃` (`3^3 = 27`)
and `K₄` (`3^6 = 729`) that:
- `2 * K3_0(u) = 2u + 2u²`, `2 * K3_1(u) = 2 + 4u + 8u² + 6u³`,
- `2 * k4_0(u) = 2u + 4u² + 4u³ + 8u⁴ + 6u⁵`,
- `2 * k4_1(u) = 2 + 12u + 52u² + 100u³ + 90u⁴ + 60u⁵ + 32u⁶`,
- `2 * k4_2(u) = 8 + 60u + 204u² + 440u³ + 564u⁴ + 348u⁵ + 56u⁶`,
- `2 * k4_3(u) = 8 + 88u + 352u² + 720u³ + 856u⁴ + 592u⁵ + 200u⁶`. -/
theorem u1_kirchhoff_poly_cert :
    u1K3Kirchhoff = (⟨0, 2, 2, 0, 0, 0, 0⟩, ⟨2, 4, 8, 6, 0, 0, 0⟩) ∧
    u1K4Kirchhoff 0 = ⟨0, 2, 4, 4, 8, 6, 0⟩ ∧
    u1K4Kirchhoff 1 = ⟨2, 12, 52, 100, 90, 60, 32⟩ ∧
    u1K4Kirchhoff 2 = ⟨8, 60, 204, 440, 564, 348, 56⟩ ∧
    u1K4Kirchhoff 3 = ⟨8, 88, 352, 720, 856, 592, 200⟩ := by
  decide

/-- Exact 4D `U(1)` `L = 4` boundary `(c4, c3, c2) = (1, 1, 0)` recursion step at ratio `u`. -/
def u1K3Poly0 (u : ℝ) : ℝ := u + u ^ 2
def u1K3Poly1 (u : ℝ) : ℝ := 1 + 2 * u + 4 * u ^ 2 + 3 * u ^ 3
def u1K4Poly0 (u : ℝ) : ℝ := u + 2 * u ^ 2 + 2 * u ^ 3 + 4 * u ^ 4 + 3 * u ^ 5
def u1K4Poly1 (u : ℝ) : ℝ := 1 + 6 * u + 26 * u ^ 2 + 50 * u ^ 3 + 45 * u ^ 4 + 30 * u ^ 5 + 16 * u ^ 6
def u1K4Poly2 (u : ℝ) : ℝ := 4 + 30 * u + 102 * u ^ 2 + 220 * u ^ 3 + 282 * u ^ 4 + 174 * u ^ 5 + 28 * u ^ 6
def u1K4Poly3 (u : ℝ) : ℝ := 4 + 44 * u + 176 * u ^ 2 + 360 * u ^ 3 + 428 * u ^ 4 + 296 * u ^ 5 + 100 * u ^ 6

def u1BareStep (u : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (u ^ 2 * (u1K4Poly0 u + u1K4Poly1 u * x.2.1 + u1K4Poly2 u * x.2.1 ^ 2 + u1K4Poly3 u * x.2.1 ^ 3),
   u ^ 2 * (u1K3Poly0 u + u1K3Poly1 u * x.2.2),
   u ^ 2 * (u1K3Poly0 u + u1K3Poly1 u * x.1))

private lemma u1BareStep_mono {u u' : ℝ} (hu : 0 ≤ u) (huu' : u ≤ u')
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

private lemma six_fifths_pow_ge (k : ℕ) : 1 + (k : ℝ) / 5 ≤ (6 / 5 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- **Section 4A Unconditional 4D Wilson `U(1)` Divergence at `β = 51/50 = 1.020`
(`u1_l4_divergence_at_102`)**:
Directly from literal `u := su2BesselI 1 (51/50) / su2BesselI 0 (51/50)` (`> 4534/10000`):
1. At iteration 6, `(u1BareStep u)^[6] (0, 0, 0) ≥ (4, 1, 2)`.
2. For all `k : ℕ`, `((u1BareStep u)^[6 + k] (0, 0, 0)).1 ≥ 4 * (6/5)^k` (exponential blowup).
3. Unconditional divergence to `+∞`: `∀ M : ℝ, ∃ n : ℕ, M < ((u1BareStep u)^[n] (0, 0, 0)).1`. -/
theorem u1_l4_divergence_at_102 :
    let u := su2BesselI 1 (51 / 50) / su2BesselI 0 (51 / 50)
    (∀ k : ℕ, 4 * (6 / 5 : ℝ) ^ k ≤ ((u1BareStep u)^[6 + k] (0, 0, 0)).1) ∧
    (∀ M : ℝ, ∃ n : ℕ, M < ((u1BareStep u)^[n] (0, 0, 0)).1) := by
  intro u
  have hu_lo : (4534 / 10000 : ℝ) < u := literal_su2_u1_bessel_enclosures_102.2.2.2.2.2.2.2.2.1
  set u0 : ℝ := 4534 / 10000
  have hu0_nn : 0 ≤ u0 := by dsimp only [u0]; norm_num
  have hu_ge : u0 ≤ u := hu_lo.le
  -- 6-step lower bound chain from (0, 0, 0) to (4, 1, 2)
  have hstep1 :
      (13 / 50 : ℝ) ≤ (u1BareStep u (0, 0, 0)).1 ∧
      (13 / 100 : ℝ) ≤ (u1BareStep u (0, 0, 0)).2.1 ∧
      (13 / 100 : ℝ) ≤ (u1BareStep u (0, 0, 0)).2.2 := by
    have hm := u1BareStep_mono hu0_nn hu_ge (0, 0, 0) (0, 0, 0) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    have hq1 : (13 / 50 : ℝ) ≤ (u1BareStep u0 (0, 0, 0)).1 := by
      norm_num [u1BareStep, u1K4Poly0, u1K4Poly1, u1K4Poly2, u1K4Poly3, u0]
    have hq2 : (13 / 100 : ℝ) ≤ (u1BareStep u0 (0, 0, 0)).2.1 := by
      norm_num [u1BareStep, u1K3Poly0, u1K3Poly1, u0]
    have hq3 : (13 / 100 : ℝ) ≤ (u1BareStep u0 (0, 0, 0)).2.2 := by
      norm_num [u1BareStep, u1K3Poly0, u1K3Poly1, u0]
    exact ⟨hq1.trans hm.1, hq2.trans hm.2.1, hq3.trans hm.2.2⟩
  have hstep2 :
      (101 / 100 : ℝ) ≤ ((u1BareStep u)^[2] (0, 0, 0)).1 ∧
      (21 / 100 : ℝ) ≤ ((u1BareStep u)^[2] (0, 0, 0)).2.1 ∧
      (29 / 100 : ℝ) ≤ ((u1BareStep u)^[2] (0, 0, 0)).2.2 := by
    have hm := u1BareStep_mono hu0_nn hu_ge (13 / 50, 13 / 100, 13 / 100) (u1BareStep u (0, 0, 0))
      (by norm_num) (by norm_num) (by norm_num) hstep1.1 hstep1.2.1 hstep1.2.2
    have hq1 : (101 / 100 : ℝ) ≤ (u1BareStep u0 (13 / 50, 13 / 100, 13 / 100)).1 := by
      norm_num [u1BareStep, u1K4Poly0, u1K4Poly1, u1K4Poly2, u1K4Poly3, u0]
    have hq2 : (21 / 100 : ℝ) ≤ (u1BareStep u0 (13 / 50, 13 / 100, 13 / 100)).2.1 := by
      norm_num [u1BareStep, u1K3Poly0, u1K3Poly1, u0]
    have hq3 : (29 / 100 : ℝ) ≤ (u1BareStep u0 (13 / 50, 13 / 100, 13 / 100)).2.2 := by
      norm_num [u1BareStep, u1K3Poly0, u1K3Poly1, u0]
    simpa [Function.iterate_succ_apply'] using ⟨hq1.trans hm.1, hq2.trans hm.2.1, hq3.trans hm.2.2⟩
  have hstep3 :
      (93 / 50 : ℝ) ≤ ((u1BareStep u)^[3] (0, 0, 0)).1 ∧
      (31 / 100 : ℝ) ≤ ((u1BareStep u)^[3] (0, 0, 0)).2.1 ∧
      (19 / 25 : ℝ) ≤ ((u1BareStep u)^[3] (0, 0, 0)).2.2 := by
    have hm := u1BareStep_mono hu0_nn hu_ge (101 / 100, 21 / 100, 29 / 100) ((u1BareStep u)^[2] (0, 0, 0))
      (by norm_num) (by norm_num) (by norm_num) hstep2.1 hstep2.2.1 hstep2.2.2
    have hq1 : (93 / 50 : ℝ) ≤ (u1BareStep u0 (101 / 100, 21 / 100, 29 / 100)).1 := by
      norm_num [u1BareStep, u1K4Poly0, u1K4Poly1, u1K4Poly2, u1K4Poly3, u0]
    have hq2 : (31 / 100 : ℝ) ≤ (u1BareStep u0 (101 / 100, 21 / 100, 29 / 100)).2.1 := by
      norm_num [u1BareStep, u1K3Poly0, u1K3Poly1, u0]
    have hq3 : (19 / 25 : ℝ) ≤ (u1BareStep u0 (101 / 100, 21 / 100, 29 / 100)).2.2 := by
      norm_num [u1BareStep, u1K3Poly0, u1K3Poly1, u0]
    simpa [Function.iterate_succ_apply'] using ⟨hq1.trans hm.1, hq2.trans hm.2.1, hq3.trans hm.2.2⟩
  have hstep4 :
      (7 / 2 : ℝ) ≤ ((u1BareStep u)^[4] (0, 0, 0)).1 ∧
      (3 / 5 : ℝ) ≤ ((u1BareStep u)^[4] (0, 0, 0)).2.1 ∧
      (32 / 25 : ℝ) ≤ ((u1BareStep u)^[4] (0, 0, 0)).2.2 := by
    have hm := u1BareStep_mono hu0_nn hu_ge (93 / 50, 31 / 100, 19 / 25) ((u1BareStep u)^[3] (0, 0, 0))
      (by norm_num) (by norm_num) (by norm_num) hstep3.1 hstep3.2.1 hstep3.2.2
    have hq1 : (7 / 2 : ℝ) ≤ (u1BareStep u0 (93 / 50, 31 / 100, 19 / 25)).1 := by
      norm_num [u1BareStep, u1K4Poly0, u1K4Poly1, u1K4Poly2, u1K4Poly3, u0]
    have hq2 : (3 / 5 : ℝ) ≤ (u1BareStep u0 (93 / 50, 31 / 100, 19 / 25)).2.1 := by
      norm_num [u1BareStep, u1K3Poly0, u1K3Poly1, u0]
    have hq3 : (32 / 25 : ℝ) ≤ (u1BareStep u0 (93 / 50, 31 / 100, 19 / 25)).2.2 := by
      norm_num [u1BareStep, u1K3Poly0, u1K3Poly1, u0]
    simpa [Function.iterate_succ_apply'] using ⟨hq1.trans hm.1, hq2.trans hm.2.1, hq3.trans hm.2.2⟩
  have hstep5 :
      (261 / 20 : ℝ) ≤ ((u1BareStep u)^[5] (0, 0, 0)).1 ∧
      (23 / 25 : ℝ) ≤ ((u1BareStep u)^[5] (0, 0, 0)).2.1 ∧
      (23 / 10 : ℝ) ≤ ((u1BareStep u)^[5] (0, 0, 0)).2.2 := by
    have hm := u1BareStep_mono hu0_nn hu_ge (7 / 2, 3 / 5, 32 / 25) ((u1BareStep u)^[4] (0, 0, 0))
      (by norm_num) (by norm_num) (by norm_num) hstep4.1 hstep4.2.1 hstep4.2.2
    have hq1 : (261 / 20 : ℝ) ≤ (u1BareStep u0 (7 / 2, 3 / 5, 32 / 25)).1 := by
      norm_num [u1BareStep, u1K4Poly0, u1K4Poly1, u1K4Poly2, u1K4Poly3, u0]
    have hq2 : (23 / 25 : ℝ) ≤ (u1BareStep u0 (7 / 2, 3 / 5, 32 / 25)).2.1 := by
      norm_num [u1BareStep, u1K3Poly0, u1K3Poly1, u0]
    have hq3 : (23 / 10 : ℝ) ≤ (u1BareStep u0 (7 / 2, 3 / 5, 32 / 25)).2.2 := by
      norm_num [u1BareStep, u1K3Poly0, u1K3Poly1, u0]
    simpa [Function.iterate_succ_apply'] using ⟨hq1.trans hm.1, hq2.trans hm.2.1, hq3.trans hm.2.2⟩
  have hstep6 :
      (4 : ℝ) ≤ ((u1BareStep u)^[6] (0, 0, 0)).1 ∧
      (1 : ℝ) ≤ ((u1BareStep u)^[6] (0, 0, 0)).2.1 ∧
      (2 : ℝ) ≤ ((u1BareStep u)^[6] (0, 0, 0)).2.2 := by
    have hm := u1BareStep_mono hu0_nn hu_ge (261 / 20, 23 / 25, 23 / 10) ((u1BareStep u)^[5] (0, 0, 0))
      (by norm_num) (by norm_num) (by norm_num) hstep5.1 hstep5.2.1 hstep5.2.2
    have hq1 : (4 : ℝ) ≤ (u1BareStep u0 (261 / 20, 23 / 25, 23 / 10)).1 := by
      norm_num [u1BareStep, u1K4Poly0, u1K4Poly1, u1K4Poly2, u1K4Poly3, u0]
    have hq2 : (1 : ℝ) ≤ (u1BareStep u0 (261 / 20, 23 / 25, 23 / 10)).2.1 := by
      norm_num [u1BareStep, u1K3Poly0, u1K3Poly1, u0]
    have hq3 : (2 : ℝ) ≤ (u1BareStep u0 (261 / 20, 23 / 25, 23 / 10)).2.2 := by
      norm_num [u1BareStep, u1K3Poly0, u1K3Poly1, u0]
    simpa [Function.iterate_succ_apply'] using ⟨hq1.trans hm.1, hq2.trans hm.2.1, hq3.trans hm.2.2⟩
  -- 1-step weighted invariant: J(t) := (a4 ≥ 4t, a34 ≥ t, a33 ≥ 2t) ⇒ J((6/5) t) for all t ≥ 1
  have hk3_lb : (3 / 5 : ℝ) ≤ u0 ^ 2 * u1K3Poly1 u0 := by
    norm_num [u1K3Poly1, u0]
  have hk4_lb : (24 : ℝ) ≤ u0 ^ 2 * u1K4Poly3 u0 := by
    norm_num [u1K4Poly3, u0]
  have hinv : ∀ (t : ℝ) (x : ℝ × ℝ × ℝ), 1 ≤ t →
      4 * t ≤ x.1 → t ≤ x.2.1 → 2 * t ≤ x.2.2 →
      4 * ((6 / 5 : ℝ) * t) ≤ (u1BareStep u x).1 ∧
      (6 / 5 : ℝ) * t ≤ (u1BareStep u x).2.1 ∧
      2 * ((6 / 5 : ℝ) * t) ≤ (u1BareStep u x).2.2 := by
    intro t x ht hx1 hx2 hx3
    have ht0 : 0 ≤ t := by linarith
    have hm := u1BareStep_mono hu0_nn hu_ge (4 * t, t, 2 * t) x (by linarith) ht0 (by linarith) hx1 hx2 hx3
    have h4_0 : 4 * ((6 / 5 : ℝ) * t) ≤ (u1BareStep u0 (4 * t, t, 2 * t)).1 := by
      dsimp only [u1BareStep]
      have hnon : 0 ≤ u1K4Poly0 u0 + u1K4Poly1 u0 * t + u1K4Poly2 u0 * t ^ 2 := by
        unfold u1K4Poly0 u1K4Poly1 u1K4Poly2 u0; positivity
      have ht3 : t ≤ t ^ 3 := by nlinarith
      have h1 : (u0 ^ 2 * u1K4Poly3 u0) * t ^ 3 ≤
          u0 ^ 2 * (u1K4Poly0 u0 + u1K4Poly1 u0 * t + u1K4Poly2 u0 * t ^ 2 + u1K4Poly3 u0 * t ^ 3) := by
        have := mul_nonneg (sq_nonneg u0) hnon; linarith
      have h2 : 24 * t ≤ (u0 ^ 2 * u1K4Poly3 u0) * t ^ 3 :=
        mul_le_mul hk4_lb ht3 ht0 (by linarith)
      exact (show 4 * ((6 / 5 : ℝ) * t) ≤ 24 * t by linarith).trans (h2.trans h1)
    have h34_0 : (6 / 5 : ℝ) * t ≤ (u1BareStep u0 (4 * t, t, 2 * t)).2.1 := by
      dsimp only [u1BareStep]
      have hp0 : 0 ≤ u1K3Poly0 u0 := by unfold u1K3Poly0 u0; positivity
      have h1 : (u0 ^ 2 * u1K3Poly1 u0) * (2 * t) ≤ u0 ^ 2 * (u1K3Poly0 u0 + u1K3Poly1 u0 * (2 * t)) := by
        have := mul_nonneg (sq_nonneg u0) hp0; linarith
      have h2 : (3 / 5 : ℝ) * (2 * t) ≤ (u0 ^ 2 * u1K3Poly1 u0) * (2 * t) :=
        mul_le_mul_of_nonneg_right hk3_lb (by linarith)
      exact (show (6 / 5 : ℝ) * t ≤ (3 / 5 : ℝ) * (2 * t) by linarith).trans (h2.trans h1)
    have h33_0 : 2 * ((6 / 5 : ℝ) * t) ≤ (u1BareStep u0 (4 * t, t, 2 * t)).2.2 := by
      dsimp only [u1BareStep]
      have hp0 : 0 ≤ u1K3Poly0 u0 := by unfold u1K3Poly0 u0; positivity
      have h1 : (u0 ^ 2 * u1K3Poly1 u0) * (4 * t) ≤ u0 ^ 2 * (u1K3Poly0 u0 + u1K3Poly1 u0 * (4 * t)) := by
        have := mul_nonneg (sq_nonneg u0) hp0; linarith
      have h2 : (3 / 5 : ℝ) * (4 * t) ≤ (u0 ^ 2 * u1K3Poly1 u0) * (4 * t) :=
        mul_le_mul_of_nonneg_right hk3_lb (by linarith)
      exact (show 2 * ((6 / 5 : ℝ) * t) ≤ (3 / 5 : ℝ) * (4 * t) by linarith).trans (h2.trans h1)
    exact ⟨h4_0.trans hm.1, h34_0.trans hm.2.1, h33_0.trans hm.2.2⟩
  have hblow : ∀ k : ℕ,
      4 * (6 / 5 : ℝ) ^ k ≤ ((u1BareStep u)^[6 + k] (0, 0, 0)).1 ∧
      (6 / 5 : ℝ) ^ k ≤ ((u1BareStep u)^[6 + k] (0, 0, 0)).2.1 ∧
      2 * (6 / 5 : ℝ) ^ k ≤ ((u1BareStep u)^[6 + k] (0, 0, 0)).2.2 := by
    intro k
    induction k with
    | zero => simpa using hstep6
    | succ m ih =>
      have hge1 : (1 : ℝ) ≤ (6 / 5 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have hnext := hinv ((6 / 5 : ℝ) ^ m) _ hge1 ih.1 ih.2.1 ih.2.2
      rw [show 6 + (m + 1) = (6 + m) + 1 by omega, Function.iterate_succ_apply']
      simpa only [pow_succ'] using hnext
  refine ⟨fun k => (hblow k).1, fun M => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (5 * max 0 M)
  refine ⟨6 + k, ?_⟩
  have h1 := (hblow k).1
  have h2 := six_fifths_pow_ge k
  have hM : M ≤ max 0 M := le_max_right 0 M
  nlinarith

/-! ### 4B. Unconditional Haar-Matched Abelianized `SU(2)` Global Failure at `β = 51/50` -/

/-- Exact `DMAX = 3` Haar-matched Abelianized `SU(2)` (`6j² = 1`, `1/d = 1`) recursion step,
retaining literal `SU(2)` character ratios `(u12, u1)` and spin multiplicities. -/
noncomputable def abBareStep (u12 u1 c4 c3 : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let w1 := c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12
  let w2 := c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1
  let v1 := c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12
  let v2 := c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1
  let k3_c0 := v1 ^ 2
  let k3_c1 := 1 + 2 * v1 + 2 * v1 * v2 + v2 ^ 2
  let a4_n := u12 ^ 2 * (∑ r : Fin 4, evalPoly2R (sp4Ab1 r) w1 w2 * x.2.1 ^ r.val)
  let a34_n := u12 ^ 2 * (k3_c0 + k3_c1 * x.2.2)
  let a33_n := u12 ^ 2 * (k3_c0 + k3_c1 * x.1)
  (a4_n, a34_n, a33_n)

/-- Exact `DMAX = 3` Haar-matched Abelianized `SU(2)` contraction observables `(k4_d1, k4_d3, k3_d3)`. -/
noncomputable def abBareObs (u12 u1 c4 c3 : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let w1 := c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12
  let w2 := c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1
  let b4 := (2 : ℝ) ^ ((1 : ℝ) / 3) / c4
  let b3 := (2 : ℝ) ^ ((1 : ℝ) / 3) / c3
  let k4_d1 := b4 * (∑ r : Fin 5, evalPoly2R (d1Ab1 r) w1 w2 * x.2.1 ^ r.val)
  let k4_d3 := b4 ^ 3 * (∑ r : Fin 5, evalPoly2R (d3Ab1 r) w1 w2 * x.2.1 ^ r.val)
  let k3_d3 := b3 ^ 3 * (1 + 6 * x.1 * x.2.2)
  (k4_d1, k4_d3, k3_d3)

/-- **Section 4B Unconditional Global Failure of Haar-Matched Abelianized `SU(2)` at `β = 51/50`
(`abelianized_su2_global_failure_at_102`)**:
Directly from literal `YMMassGap.su2WilsonRatio (51 / 50)` (`u_{1/2}, u_1`), proves for **EVERY**
continuous credit pair `(c4, c3) ∈ (0, ∞)²` that the Haar-matched Abelianized `SU(2)`
(`6j² ↦ 1`, `1/d ↦ 1`, `DMAX = 3` positive lower bound on all higher-spin truncations)
fails strictly above `1` already by iteration `n = 2`:
`1 < max (obs.1) (max (obs.2.1) (obs.2.2))`.
Thus genuine non-Abelian Racah–Wigner `6j²` suppression — not merely the `S³` Haar volume
or `SU(2)` character weights — is strictly required to cross `β = 51/50 = 1.020`. -/
theorem abelianized_su2_global_failure_at_102 :
    let u12 := su2WilsonRatio (51 / 50) 1
    let u1 := su2WilsonRatio (51 / 50) 2
    ∀ c4 c3 : ℝ, 0 < c4 → 0 < c3 →
      let x2 := (abBareStep u12 u1 c4 c3)^[2] (0, 0, 0)
      let obs := abBareObs u12 u1 c4 c3 x2
      1 < max obs.1 (max obs.2.1 obs.2.2) := by
  intro u12 u1 c4 c3 hc4 hc3 x2 obs
  rcases literal_su2_u1_bessel_enclosures_102 with
    ⟨hu12_lo, _, hu1_lo, _, _, _, _, _, _, _⟩
  rcases rpow_cube_root_bounds with ⟨h21_lo, _, h22_lo, _, h32_lo, _⟩
  have hu12_pos : 0 < u12 := by dsimp only [u12]; linarith
  have hu1_pos : 0 < u1 := by dsimp only [u1]; linarith
  set w1 := c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12
  set w2 := c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1
  set v1 := c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12
  set v2 := c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1
  have hw1_nn : 0 ≤ w1 := by dsimp only [w1]; positivity
  have hw2_nn : 0 ≤ w2 := by dsimp only [w2]; positivity
  have hv1_nn : 0 ≤ v1 := by dsimp only [v1]; positivity
  have hv2_nn : 0 ≤ v2 := by dsimp only [v2]; positivity
  have hx2_nn : 0 ≤ x2.1 ∧ 0 ≤ x2.2.1 ∧ 0 ≤ x2.2.2 := by
    have hstep_nn : ∀ x : ℝ × ℝ × ℝ, 0 ≤ x.1 → 0 ≤ x.2.1 → 0 ≤ x.2.2 →
        0 ≤ (abBareStep u12 u1 c4 c3 x).1 ∧
        0 ≤ (abBareStep u12 u1 c4 c3 x).2.1 ∧
        0 ≤ (abBareStep u12 u1 c4 c3 x).2.2 := fun x h1 h2 h3 => by
      dsimp only [abBareStep]
      refine ⟨mul_nonneg (sq_nonneg u12) (Finset.sum_nonneg fun r _ =>
          mul_nonneg (evalPoly2R_nonneg _ hw1_nn hw2_nn) (pow_nonneg h2 r.val)),
        by positivity, by positivity⟩
    have h1 := hstep_nn (0, 0, 0) le_rfl le_rfl le_rfl
    simpa [x2, Function.iterate_succ_apply'] using hstep_nn _ h1.1 h1.2.1 h1.2.2
  have hb4_cubed : ((2 : ℝ) ^ ((1 : ℝ) / 3) / c4) ^ 3 = 2 / c4 ^ 3 := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hb3_cubed : ((2 : ℝ) ^ ((1 : ℝ) / 3) / c3) ^ 3 = 2 / c3 ^ 3 := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  -- Case 1a: c4 ≤ 6/5 ⇒ k4_d3 ≥ 2 / c4^3 > 1
  by_cases hc4_lo : c4 ≤ 6 / 5
  · have hcut := (abelian_low_credit_cutoff hc4 hc4_lo).2
    have hd3_ge : 2 / c4 ^ 3 ≤ obs.2.1 := by
      dsimp only [obs, abBareObs]
      rw [hb4_cubed]
      have hsum_ge1 : (1 : ℝ) ≤ ∑ r : Fin 5, evalPoly2R (d3Ab1 r) w1 w2 * x2.2.1 ^ r.val := by
        have h0 : evalPoly2R (d3Ab1 0) w1 w2 * x2.2.1 ^ 0 ≤
            ∑ r : Fin 5, evalPoly2R (d3Ab1 r) w1 w2 * x2.2.1 ^ r.val :=
          Finset.single_le_sum (fun (r : Fin 5) _ =>
            mul_nonneg (evalPoly2R_nonneg _ hw1_nn hw2_nn) (pow_nonneg hx2_nn.2.1 r.val))
            (Finset.mem_univ (0 : Fin 5))
        have h0_ge1 : (1 : ℝ) ≤ evalPoly2R (d3Ab1 0) w1 w2 * x2.2.1 ^ 0 := by
          simp only [d3Ab1, evalPoly2R, pow_zero, mul_one, Nat.cast_one, Nat.cast_ofNat]
          nlinarith [pow_nonneg hw2_nn 2, pow_nonneg hw2_nn 3]
        exact h0_ge1.trans h0
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) (pow_pos hc4 3)]
    exact lt_of_lt_of_le hcut (hd3_ge.trans ((le_max_left _ _).trans (le_max_right _ _)))
  -- Case 1b: c3 ≤ 6/5 ⇒ k3_d3 ≥ 2 / c3^3 > 1
  · by_cases hc3_lo : c3 ≤ 6 / 5
    · have hcut := (abelian_low_credit_cutoff hc3 hc3_lo).2
      have hk3_ge : 2 / c3 ^ 3 ≤ obs.2.2 := by
        dsimp only [obs, abBareObs]
        rw [hb3_cubed]
        have hprod : 0 ≤ 6 * x2.1 * x2.2.2 := by nlinarith [hx2_nn.1, hx2_nn.2.2]
        nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) (pow_pos hc3 3)]
      exact lt_of_lt_of_le hcut (hk3_ge.trans ((le_max_right _ _).trans (le_max_right _ _)))
    -- Now 6/5 < c4 and 6/5 < c3
    · push Not at hc4_lo hc3_lo
      -- Case 2: 3/2 ≤ c4 ⇒ bare d1Ab1[0] term alone exceeds 1.02 > 1
      by_cases hc4_hi : 3 / 2 ≤ c4
      · set α1 : ℝ := (15874 / 10000) * (244617 / 1000000)
        set α2 : ℝ := (20800 / 10000) * (40713 / 1000000)
        have hα1_le : c4 * α1 ≤ w1 := by
          dsimp only [w1, α1]
          have h1 : (15874 / 10000 : ℝ) * (244617 / 1000000) ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) * u12 :=
            mul_le_mul h22_lo.le hu12_lo.le (by norm_num) (by positivity)
          nlinarith
        have hα2_le : c4 * α2 ≤ w2 := by
          dsimp only [w2, α2]
          have h1 : (20800 / 10000 : ℝ) * (40713 / 1000000) ≤ (3 : ℝ) ^ ((2 : ℝ) / 3) * u1 :=
            mul_le_mul h32_lo.le hu1_lo.le (by norm_num) (by positivity)
          nlinarith
        have hterm0_le :
            ((2 : ℝ) ^ ((1 : ℝ) / 3) / c4) * evalPoly2R (d1Ab1 0) w1 w2 ≤ obs.1 := by
          dsimp only [obs, abBareObs]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h0 := Finset.single_le_sum (f := fun r : Fin 5 => evalPoly2R (d1Ab1 r) w1 w2 * x2.2.1 ^ r.val)
            (fun r _ => mul_nonneg (evalPoly2R_nonneg _ hw1_nn hw2_nn) (pow_nonneg hx2_nn.2.1 r.val))
            (Finset.mem_univ (0 : Fin 5))
          simpa using h0
        have hpoly_lb : evalPoly2R (d1Ab1 0) (c4 * α1) (c4 * α2) ≤ evalPoly2R (d1Ab1 0) w1 w2 :=
          evalPoly2R_mono _ (by dsimp only [α1]; positivity) hα1_le
            (by dsimp only [α2]; positivity) hα2_le
        have hfactor : evalPoly2R (d1Ab1 0) (c4 * α1) (c4 * α2) / c4 =
            c4 * (2 * α1 ^ 2 + 6 * α1 ^ 2 * α2 ^ 2 * c4 ^ 2 +
              2 * α1 ^ 2 * α2 ^ 3 * c4 ^ 3 + 2 * α1 ^ 3 * c4 +
              4 * α1 ^ 3 * α2 * c4 ^ 2 + 2 * α1 ^ 3 * α2 ^ 2 * c4 ^ 3) := by
          simp only [d1Ab1, evalPoly2R]; field_simp [hc4.ne']; ring
        have hmon_c4 :
            (3 / 2 : ℝ) * (2 * α1 ^ 2 + 6 * α1 ^ 2 * α2 ^ 2 * (3 / 2 : ℝ) ^ 2 +
              2 * α1 ^ 2 * α2 ^ 3 * (3 / 2 : ℝ) ^ 3 + 2 * α1 ^ 3 * (3 / 2 : ℝ) +
              4 * α1 ^ 3 * α2 * (3 / 2 : ℝ) ^ 2 + 2 * α1 ^ 3 * α2 ^ 2 * (3 / 2 : ℝ) ^ 3) ≤
            evalPoly2R (d1Ab1 0) (c4 * α1) (c4 * α2) / c4 := by
          rw [hfactor]
          have hα1p : 0 ≤ α1 := by dsimp only [α1]; positivity
          have hα2p : 0 ≤ α2 := by dsimp only [α2]; positivity
          have hc4_2 : (3 / 2 : ℝ) ^ 2 ≤ c4 ^ 2 := pow_le_pow_left₀ (by norm_num) hc4_hi 2
          have hc4_3 : (3 / 2 : ℝ) ^ 3 ≤ c4 ^ 3 := pow_le_pow_left₀ (by norm_num) hc4_hi 3
          have hinner :
              (2 * α1 ^ 2 + 6 * α1 ^ 2 * α2 ^ 2 * (3 / 2 : ℝ) ^ 2 +
                2 * α1 ^ 2 * α2 ^ 3 * (3 / 2 : ℝ) ^ 3 + 2 * α1 ^ 3 * (3 / 2 : ℝ) +
                4 * α1 ^ 3 * α2 * (3 / 2 : ℝ) ^ 2 + 2 * α1 ^ 3 * α2 ^ 2 * (3 / 2 : ℝ) ^ 3) ≤
              (2 * α1 ^ 2 + 6 * α1 ^ 2 * α2 ^ 2 * c4 ^ 2 +
                2 * α1 ^ 2 * α2 ^ 3 * c4 ^ 3 + 2 * α1 ^ 3 * c4 +
                4 * α1 ^ 3 * α2 * c4 ^ 2 + 2 * α1 ^ 3 * α2 ^ 2 * c4 ^ 3) := by
            gcongr
          exact mul_le_mul hc4_hi hinner (by positivity) hc4.le
        have hnum2 : (1 : ℝ) < (12599 / 10000 : ℝ) *
            ((3 / 2 : ℝ) * (2 * α1 ^ 2 + 6 * α1 ^ 2 * α2 ^ 2 * (3 / 2 : ℝ) ^ 2 +
              2 * α1 ^ 2 * α2 ^ 3 * (3 / 2 : ℝ) ^ 3 + 2 * α1 ^ 3 * (3 / 2 : ℝ) +
              4 * α1 ^ 3 * α2 * (3 / 2 : ℝ) ^ 2 + 2 * α1 ^ 3 * α2 ^ 2 * (3 / 2 : ℝ) ^ 3)) := by
          norm_num [α1, α2]
        have hobs1_gt : 1 < obs.1 := by
          have h1 : (12599 / 10000 : ℝ) * (evalPoly2R (d1Ab1 0) (c4 * α1) (c4 * α2) / c4) ≤
              ((2 : ℝ) ^ ((1 : ℝ) / 3) / c4) * evalPoly2R (d1Ab1 0) w1 w2 := by
            rw [show ((2 : ℝ) ^ ((1 : ℝ) / 3) / c4) * evalPoly2R (d1Ab1 0) w1 w2 =
                (2 : ℝ) ^ ((1 : ℝ) / 3) * (evalPoly2R (d1Ab1 0) w1 w2 / c4) by ring]
            exact mul_le_mul h21_lo.le (div_le_div_of_nonneg_right hpoly_lb hc4.le)
              (div_nonneg (evalPoly2R_nonneg _ (mul_nonneg hc4.le (by dsimp only [α1]; positivity))
                (mul_nonneg hc4.le (by dsimp only [α2]; positivity))) hc4.le) (by positivity)
          exact lt_of_lt_of_le hnum2
            ((mul_le_mul_of_nonneg_left hmon_c4 (by norm_num)).trans (h1.trans hterm0_le))
        exact lt_of_lt_of_le hobs1_gt (le_max_left _ _)
      -- Case 3: c4 ∈ (6/5, 3/2) and c3 > 6/5 ⇒ 6-interval cover using a34^(2) ≥ 145/10000
      · push Not at hc4_hi
        set α1 : ℝ := (15874 / 10000) * (244617 / 1000000)
        set α2 : ℝ := (20800 / 10000) * (40713 / 1000000)
        have hα1p : 0 ≤ α1 := by dsimp only [α1]; positivity
        have hα2p : 0 ≤ α2 := by dsimp only [α2]; positivity
        -- Universal lower bound a34^(2) ≥ 145/10000 (depends ONLY on c3 > 6/5!)
        have ha34_lb : (145 / 10000 : ℝ) ≤ x2.2.1 := by
          have hv1_lb : (6 / 5 : ℝ) * α1 ≤ v1 := by
            dsimp only [v1, α1]; rw [mul_assoc]
            have h1 : (15874 / 10000 : ℝ) * (244617 / 1000000) ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) * u12 :=
              mul_le_mul h22_lo.le hu12_lo.le (by norm_num) (by positivity)
            exact mul_le_mul hc3_lo.le h1 (by positivity) hc3.le
          have hv2_lb : (6 / 5 : ℝ) * α2 ≤ v2 := by
            dsimp only [v2, α2]; rw [mul_assoc]
            have h1 : (20800 / 10000 : ℝ) * (40713 / 1000000) ≤ (3 : ℝ) ^ ((2 : ℝ) / 3) * u1 :=
              mul_le_mul h32_lo.le hu1_lo.le (by norm_num) (by positivity)
            exact mul_le_mul hc3_lo.le h1 (by positivity) hc3.le
          have hu12_sq : (244617 / 1000000 : ℝ) ^ 2 ≤ u12 ^ 2 := by nlinarith
          have hx2_eq : x2.2.1 = u12 ^ 2 *
              (v1 ^ 2 + (1 + 2 * v1 + 2 * v1 * v2 + v2 ^ 2) * (u12 ^ 2 * v1 ^ 2)) := by
            simp only [x2, Function.iterate_succ_apply', Function.iterate_zero_apply, abBareStep,
              mul_zero, add_zero, v1, v2]
          rw [hx2_eq]
          set v1l : ℝ := (6 / 5) * α1
          set v2l : ℝ := (6 / 5) * α2
          have h1 : (244617 / 1000000 : ℝ) ^ 2 * v1l ^ 2 ≤ u12 ^ 2 * v1 ^ 2 :=
            mul_le_mul hu12_sq (pow_le_pow_left₀ (by dsimp only [v1l]; positivity) hv1_lb 2)
              (by dsimp only [v1l]; positivity) (sq_nonneg u12)
          have h2 : 1 + 2 * v1l + 2 * v1l * v2l + v2l ^ 2 ≤
              1 + 2 * v1 + 2 * v1 * v2 + v2 ^ 2 := by
            have hvv : v1l * v2l ≤ v1 * v2 :=
              mul_le_mul hv1_lb hv2_lb (by dsimp only [v2l]; positivity) hv1_nn
            have hv2s : v2l ^ 2 ≤ v2 ^ 2 :=
              pow_le_pow_left₀ (by dsimp only [v2l]; positivity) hv2_lb 2
            linarith
          have hinner :
              v1l ^ 2 + (1 + 2 * v1l + 2 * v1l * v2l + v2l ^ 2) * ((244617 / 1000000 : ℝ) ^ 2 * v1l ^ 2) ≤
              v1 ^ 2 + (1 + 2 * v1 + 2 * v1 * v2 + v2 ^ 2) * (u12 ^ 2 * v1 ^ 2) := by
            have hv1s : v1l ^ 2 ≤ v1 ^ 2 :=
              pow_le_pow_left₀ (by dsimp only [v1l]; positivity) hv1_lb 2
            have hm := mul_le_mul h2 h1 (by dsimp only [v1l]; positivity) (by positivity)
            exact add_le_add hv1s hm
          have hmain := mul_le_mul hu12_sq hinner (by dsimp only [v1l, v2l]; positivity) (sq_nonneg u12)
          have hnum : (145 / 10000 : ℝ) ≤ (244617 / 1000000 : ℝ) ^ 2 *
              (v1l ^ 2 + (1 + 2 * v1l + 2 * v1l * v2l + v2l ^ 2) * ((244617 / 1000000 : ℝ) ^ 2 * v1l ^ 2)) := by
            norm_num [v1l, v2l, α1, α2]
          exact hnum.trans hmain
        -- Helper: on any subinterval [cLo, cHi] containing c4, lower-bound obs.1 and obs.2.1
        have hbox : ∀ cLo cHi : ℝ, 0 < cLo → cLo ≤ c4 → c4 ≤ cHi →
            ((12599 / 10000 : ℝ) / cHi) *
              (∑ r : Fin 5, evalPoly2R (d1Ab1 r) (cLo * α1) (cLo * α2) * (145 / 10000 : ℝ) ^ r.val) ≤ obs.1 ∧
            ((12599 / 10000 : ℝ) / cHi) ^ 3 *
              (∑ r : Fin 5, evalPoly2R (d3Ab1 r) (cLo * α1) (cLo * α2) * (145 / 10000 : ℝ) ^ r.val) ≤ obs.2.1 := by
          intro cLo cHi hcLo hc4l hc4u
          have hw1_l : cLo * α1 ≤ w1 := by
            dsimp only [w1, α1]; rw [mul_assoc]
            have h1 : (15874 / 10000 : ℝ) * (244617 / 1000000) ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) * u12 :=
              mul_le_mul h22_lo.le hu12_lo.le (by norm_num) (by positivity)
            exact mul_le_mul hc4l h1 (by positivity) hc4.le
          have hw2_l : cLo * α2 ≤ w2 := by
            dsimp only [w2, α2]; rw [mul_assoc]
            have h1 : (20800 / 10000 : ℝ) * (40713 / 1000000) ≤ (3 : ℝ) ^ ((2 : ℝ) / 3) * u1 :=
              mul_le_mul h32_lo.le hu1_lo.le (by norm_num) (by positivity)
            exact mul_le_mul hc4l h1 (by positivity) hc4.le
          have hb4_l : (12599 / 10000 : ℝ) / cHi ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) / c4 :=
            div_le_div₀ (by positivity) h21_lo.le hc4 hc4u
          have hd1_s :
              (∑ r : Fin 5, evalPoly2R (d1Ab1 r) (cLo * α1) (cLo * α2) * (145 / 10000 : ℝ) ^ r.val) ≤
              (∑ r : Fin 5, evalPoly2R (d1Ab1 r) w1 w2 * x2.2.1 ^ r.val) :=
            Finset.sum_le_sum fun r _ =>
              mul_le_mul (evalPoly2R_mono _ (mul_nonneg hcLo.le hα1p) hw1_l
                (mul_nonneg hcLo.le hα2p) hw2_l)
                (pow_le_pow_left₀ (by norm_num) ha34_lb r.val) (by positivity)
                (evalPoly2R_nonneg _ hw1_nn hw2_nn)
          have hd3_s :
              (∑ r : Fin 5, evalPoly2R (d3Ab1 r) (cLo * α1) (cLo * α2) * (145 / 10000 : ℝ) ^ r.val) ≤
              (∑ r : Fin 5, evalPoly2R (d3Ab1 r) w1 w2 * x2.2.1 ^ r.val) :=
            Finset.sum_le_sum fun r _ =>
              mul_le_mul (evalPoly2R_mono _ (mul_nonneg hcLo.le hα1p) hw1_l
                (mul_nonneg hcLo.le hα2p) hw2_l)
                (pow_le_pow_left₀ (by norm_num) ha34_lb r.val) (by positivity)
                (evalPoly2R_nonneg _ hw1_nn hw2_nn)
          have hd1_nn : 0 ≤ ∑ r : Fin 5, evalPoly2R (d1Ab1 r) (cLo * α1) (cLo * α2) * (145 / 10000 : ℝ) ^ r.val :=
            Finset.sum_nonneg fun r _ =>
              mul_nonneg (evalPoly2R_nonneg _ (mul_nonneg hcLo.le hα1p) (mul_nonneg hcLo.le hα2p)) (by positivity)
          have hd3_nn : 0 ≤ ∑ r : Fin 5, evalPoly2R (d3Ab1 r) (cLo * α1) (cLo * α2) * (145 / 10000 : ℝ) ^ r.val :=
            Finset.sum_nonneg fun r _ =>
              mul_nonneg (evalPoly2R_nonneg _ (mul_nonneg hcLo.le hα1p) (mul_nonneg hcLo.le hα2p)) (by positivity)
          dsimp only [obs, abBareObs]
          refine ⟨mul_le_mul hb4_l hd1_s hd1_nn (by positivity),
            mul_le_mul (pow_le_pow_left₀ (div_nonneg (by norm_num) (by linarith)) hb4_l 3)
              hd3_s hd3_nn (by positivity)⟩
        -- Split (6/5, 3/2) into 6 intervals of width 1/20
        by_cases h1 : c4 ≤ 25 / 20
        · have hb := (hbox (24 / 20) (25 / 20) (by norm_num) (by linarith) h1).2
          have hn : (1 : ℝ) < ((12599 / 10000 : ℝ) / (25 / 20)) ^ 3 *
              (∑ r : Fin 5, evalPoly2R (d3Ab1 r) ((24 / 20) * α1) ((24 / 20) * α2) * (145 / 10000 : ℝ) ^ r.val) := by
            norm_num [α1, α2, Fin.sum_univ_succ, d3Ab1, evalPoly2R]
          exact lt_of_lt_of_le hn (hb.trans ((le_max_left _ _).trans (le_max_right _ _)))
        · by_cases h2 : c4 ≤ 26 / 20
          · have hb := (hbox (25 / 20) (26 / 20) (by norm_num) (by linarith) h2).2
            have hn : (1 : ℝ) < ((12599 / 10000 : ℝ) / (26 / 20)) ^ 3 *
                (∑ r : Fin 5, evalPoly2R (d3Ab1 r) ((25 / 20) * α1) ((25 / 20) * α2) * (145 / 10000 : ℝ) ^ r.val) := by
              norm_num [α1, α2, Fin.sum_univ_succ, d3Ab1, evalPoly2R]
            exact lt_of_lt_of_le hn (hb.trans ((le_max_left _ _).trans (le_max_right _ _)))
          · by_cases h3 : c4 ≤ 27 / 20
            · have hb := (hbox (26 / 20) (27 / 20) (by norm_num) (by linarith) h3).1
              have hn : (1 : ℝ) < ((12599 / 10000 : ℝ) / (27 / 20)) *
                  (∑ r : Fin 5, evalPoly2R (d1Ab1 r) ((26 / 20) * α1) ((26 / 20) * α2) * (145 / 10000 : ℝ) ^ r.val) := by
                norm_num [α1, α2, Fin.sum_univ_succ, d1Ab1, evalPoly2R]
              exact lt_of_lt_of_le hn (hb.trans (le_max_left _ _))
            · by_cases h4 : c4 ≤ 28 / 20
              · have hb := (hbox (27 / 20) (28 / 20) (by norm_num) (by linarith) h4).1
                have hn : (1 : ℝ) < ((12599 / 10000 : ℝ) / (28 / 20)) *
                    (∑ r : Fin 5, evalPoly2R (d1Ab1 r) ((27 / 20) * α1) ((27 / 20) * α2) * (145 / 10000 : ℝ) ^ r.val) := by
                  norm_num [α1, α2, Fin.sum_univ_succ, d1Ab1, evalPoly2R]
                exact lt_of_lt_of_le hn (hb.trans (le_max_left _ _))
              · by_cases h5 : c4 ≤ 29 / 20
                · have hb := (hbox (28 / 20) (29 / 20) (by norm_num) (by linarith) h5).1
                  have hn : (1 : ℝ) < ((12599 / 10000 : ℝ) / (29 / 20)) *
                      (∑ r : Fin 5, evalPoly2R (d1Ab1 r) ((28 / 20) * α1) ((28 / 20) * α2) * (145 / 10000 : ℝ) ^ r.val) := by
                    norm_num [α1, α2, Fin.sum_univ_succ, d1Ab1, evalPoly2R]
                  exact lt_of_lt_of_le hn (hb.trans (le_max_left _ _))
                · have hb := (hbox (29 / 20) (30 / 20) (by norm_num) (by linarith) (by linarith)).1
                  have hn : (1 : ℝ) < ((12599 / 10000 : ℝ) / (30 / 20)) *
                      (∑ r : Fin 5, evalPoly2R (d1Ab1 r) ((29 / 20) * α1) ((29 / 20) * α2) * (145 / 10000 : ℝ) ^ r.val) := by
                    norm_num [α1, α2, Fin.sum_univ_succ, d1Ab1, evalPoly2R]
                  exact lt_of_lt_of_le hn (hb.trans (le_max_left _ _))

end Section4Controls102

/-! ## 5. Honest End-to-End Formal Boundary & Complete Separation Bridge at `β = 51/50` -/

noncomputable section EndToEndBridge

/-- **Explicit External Numerical Boundary (`Beta102ExternalNumericalCert`)**:
Isolates strictly the genuinely heavy numerical steps verified deterministically outside Lean's
kernel by `audit_certificate.py` (`mpmath.iv` interval arithmetic + ARM64 hardware
`FE_UPWARD`/`FE_DOWNWARD` directed-rounding C `pthreads` + `DMAX = 11` 37-channel audit):
1. The certified stride-3 `L = 4` polymer representation `Stride3PolymerRep` of literal
   `wilsonPartitionRect` at `β = 51/50` with our certified typed credits `(certC4, certC3, certC2)`
   and exponential margin `certAKP = 1/5000`;
2. The strict contraction factor `ρ_max ≤ 1` (`0.97508` in `certificate_102.json`).

Everything else — literal `SU(2)` Haar/Peter–Weyl/Clebsch–Gordan/Bessel/Wigner-`6j²` identities,
Section 0 `Q₃`-free geometry + Bollobás–Leader DP + universal `S³` peeling + `C_om(2k)=k²`,
Section 1 `4 × 7` decoupling coloring + `K = 7` Hölder + 5-moment LP soundness,
Section 2 9-orbit open-ear + 2-channel Perron + 9-orbit Collatz–Wielandt + 2-case Minkowski,
Section 3 `DMAX = 3` exact `6j²` bare contraction, Section 4 unconditional 4D `U(1)` divergence
and Haar-matched Abelianized `SU(2)` global failure, and the typed-KP → `TransferGap` /
`SelectedSectorGap` deduction — is proved **unconditionally inside Lean 4**. -/
structure Beta102ExternalNumericalCert where
  ρ_max : ℝ
  hρ_le : ρ_max ≤ 1
  rep : Stride3PolymerRep (51 / 50) certC4 certC3 certC2 certAKP ρ_max certBoxScale102

/-- **End-to-End 4D Wilson `SU(2)` vs `U(1)` Non-Abelian Separation Bridge at `β = 51/50 = 1.020`
(`su2_102_complete_separation_bridge`)**:
Assembles the complete unconditional Lean 4 certificates together with
`Beta102ExternalNumericalCert` to yield:
1. Literal 4D Wilson `SU(2)` vs `U(1)` coupling separation past `β_c^{U(1)} ≈ 1.011133`,
2. Unconditional divergence of 4D Wilson `U(1)` on `L = 4` at `β = 51/50`,
3. Unconditional global failure of Haar-matched Abelianized `SU(2)` (`6j² ↦ 1`) for ALL
   continuous `(c4, c3) ∈ (0, ∞)²`,
4. Unconditional `DMAX = 3` exact Racah–Wigner `6j²` bare `SU(2)` contraction strictly `< 1`,
5. Volume-uniform `TransferGap` on literal `wilsonPhysTransfer n n n (51 / 50)` for all
   `n ≥ 5400000`, and
6. Volume-uniform `SelectedSectorGap` on all 7 non-trivial `ℤ₂³` electric-flux sectors. -/
theorem su2_102_complete_separation_bridge (ext : Beta102ExternalNumericalCert) :
    ((51 / 50 : ℝ) > 1011133 / 1000000) ∧
    (∀ M : ℝ, ∃ n : ℕ,
      M < ((u1BareStep (su2BesselI 1 (51 / 50) / su2BesselI 0 (51 / 50)))^[n] (0, 0, 0)).1) ∧
    (∀ c4 c3 : ℝ, 0 < c4 → 0 < c3 →
      let x2 := (abBareStep (su2WilsonRatio (51 / 50) 1) (su2WilsonRatio (51 / 50) 2) c4 c3)^[2] (0, 0, 0)
      let obs := abBareObs (su2WilsonRatio (51 / 50) 1) (su2WilsonRatio (51 / 50) 2) c4 c3 x2
      1 < max obs.1 (max obs.2.1 obs.2.2)) ∧
    (let obs := su2BareObs (su2WilsonRatio (51 / 50) 1) (su2WilsonRatio (51 / 50) 2)
        certC4 certC3 (17 / 1000, 6 / 1000, 7 / 1000);
      obs.1 < 32 / 100 ∧ obs.2.1 < 73 / 100 ∧ obs.2.2 < 81 / 100) ∧
    rectDefect (3 * certBoxScale102) (51 / 50) ≤ 1 / 1000 ∧
    (∀ (n : ℕ) (hn : 3 * (3 * certBoxScale102) ≤ n) (a_time : ℝ), 0 < a_time →
      have : NeZero n := ⟨by unfold certBoxScale102 at hn; omega⟩
      TransferGap (wilsonPhysTransfer n n n (51 / 50)) (wilsonPhysVac n n n (51 / 50))
        (wilsonTopEig n n n (51 / 50)) a_time
        (Real.log (125 / 98) / (((3 * certBoxScale102 : ℕ) : ℝ) * a_time))) ∧
    (∀ (n : ℕ) (hn : 3 * (3 * certBoxScale102) ≤ n) (a_time : ℝ), 0 < a_time →
      ∀ (e : Fin 3 → Bool), e ≠ (fun _ => false) →
      have : NeZero n := ⟨by unfold certBoxScale102 at hn; omega⟩
      SelectedSectorGap (wilsonPhysTransfer n n n (51 / 50)) (fluxSector n n n e)
        (wilsonTopEig n n n (51 / 50)) a_time
        (Real.log (125 / 98) / (((3 * certBoxScale102 : ℕ) : ℝ) * a_time))) := by
  have hgap := wilson_102_transferGap_of_stride3_rep ext.hρ_le ext.rep
  exact ⟨by norm_num, u1_l4_divergence_at_102.2, abelianized_su2_global_failure_at_102,
    su2_exact_6j_bare_contraction_102.2, hgap.1, hgap.2.1, hgap.2.2⟩

end EndToEndBridge

end SU2Separation
