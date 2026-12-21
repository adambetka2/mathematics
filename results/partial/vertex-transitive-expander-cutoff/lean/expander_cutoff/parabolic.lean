module

public import expander_cutoff.basic
public import expander_cutoff.fisher_harnack
public import expander_cutoff.left_right
public import expander_cutoff.subadditive
public import expander_cutoff.advanced

/-!
# Parabolic Heat-Kernel PDE Theorems for Vertex-Transitive Expanders

Proves four heat-kernel-specific theorem families exploiting `∂_t p_t = L p_t` directly
(strictly beyond the `shift_lipschitz_barrier` no-go wall):

1. **Universal Poisson Time-Fisher Inequality** (`universal_time_fisher_bound`):
   For EVERY finite reversible Markov chain `K`, origin `o`, and `t > 0` with `p_t > 0`:
   `∑ x, (L p_t x)² / p_t x ≤ 1 / t` (sharp constant `1`, independent of degree,
   transitivity, curvature, and spectral gap!).

2. **Universal Entropy Concavity on EVERY Vertex-Transitive Graph**
   (`kl_data_processing`, `vt_entropy_diminishing_increments`, `vt_entropy_subadditive_real`,
   `vt_entropy_deriv_antitone`, `ent_second_hasDerivAt`, `vt_entropy_second_deriv_nonpos`):
   Via the exact mutual-information identity `H(u + h) - H(u) = I(X_h ; X_{u+h} | X_0 = o)`
   and KL data processing, Shannon entropy `u ↦ H(p_u)` is universally concave on EVERY
   vertex-transitive reversible Markov chain:
   - Diminishing increments: `H(u₂ + h) - H(u₂) ≤ H(u₁ + h) - H(u₁)` (`0 < u₁ ≤ u₂`, `h ≥ 0`),
   - Real subadditivity: `H(s + t) ≤ H(s) + H(t)` for all `s, t > 0`,
   - Decreasing entropy rate: `H'(u₂) ≤ H'(u₁)` (`0 < u₁ ≤ u₂`),
   - Non-positive second derivative: `H''(u) = E_{p_u}[ψ_u Φ_u] - E_{p_u}[ψ_u²] ≤ 0`,
     yielding `Cov_{p_u}(ψ_u, R_u) ≤ 2 E_{p_u}[ψ_u²] ≤ 2 / u`.

3. **Exact Local-KL Varentropy Evolution ODE & Sharp Local-KL Bihari Bound**
   (`localKLProd_nonneg`, `varentropy_hasDerivAt_local_kl`,
   `dirichlet_sub_four_entDeriv_nonpos_of_ratio`, `varentropy_le_local_kl_bihari`):
   Defining the pointwise nonnegative local KL entropy-production density
   `R_u(x) := (L ℓ_u)(x) + (L p_u)(x) / p_u(x) = ∑_y P(x, y) (p_u(y)/p_u(x) - 1 - log(p_u(y)/p_u(x))) ≥ 0`,
   every finite reversible Markov chain satisfies
   `V'(u) = (2 E_{p_u}(ℓ_u) - 4 H'(u)) + 2 Cov_{p_u}(ℓ_u, R_u)`.
   Moreover `2 E_{p_u}(ℓ_u) - 4 H'(u) ≤ 0` whenever edge ratios lie in `[e⁻³, e³]` (≤ 20.08),
   and unconditionally for every `0 < t₀ ≤ t`:
   `√V(p_t) ≤ √(V(p_{t₀}) + ∫_{t₀}^t max(0, 2 E_{p_u}(ℓ_u) - 4 H'(u)) du) + ∫_{t₀}^t √Var_{p_u}(R_u) du`.

4. **Exact Heat-Kernel Jensen-Gap Cancellation & Rényi-2 `L¹` Surprisal Concentration**
   (`jensenGapR_nonneg`, `jensenGapL_nonneg`, `inversion_defect_eq_jensen_gap_diff`,
   `jensen_gap_mean_le_renyi_gap`, `l1_surprisal_le_renyi2_gap`):
   On every finite group `Γ` with symmetric step law `W`, `P_s^R p_t = P_s^L p_t = p_{t+s}`
   yields pointwise nonnegative `J_s^R(x) := (P_s^R ℓ_t)(x) - ℓ_{t+s}(x) ≥ 0` and
   `J_s^L(x) := (P_s^L ℓ_t)(x) - ℓ_{t+s}(x) ≥ 0` with `2 δ̃_s = J_s^R - J_s^L` and
   `E_{p_{t-s}}[|δ̃_s|] ≤ E_{p_{t-s}}[J_s^R] = E_{p_{t-s}}[J_s^L] ≤ H₁(p_t) - H₂(p_t)` for ALL `s ∈ [0, t]`.
   In addition, every finite probability law `μ` satisfies
   `E_μ|−log μ − H₁(μ)| ≤ 2 (H₁(μ) − H₂(μ)) + 2 e⁻¹`, giving an unconditional `L¹` cutoff
   criterion for arbitrary (non-weakly-symmetric) vertex-transitive expanders with `H₁ - H₂ = o(log N)`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix
open Finset Filter Topology Real

namespace ExpanderCutoff

/-! ## 1. Universal Poisson Time-Fisher Inequality -/

section TimeFisher

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: exact Poisson 0th, 1st, 2nd factorial moment identities for `t : ℝ`. -/
private lemma poisson_moment0_hasSum (t : ℝ) :
    HasSum (fun k : ℕ => Real.exp (-t) * (t ^ k / (k.factorial : ℝ))) 1 := by
  have h := (RevKernel.hasSum_exp_real t).mul_left (Real.exp (-t))
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h

private lemma poisson_moment1_hasSum (t : ℝ) :
    HasSum (fun k : ℕ => Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (k : ℝ)) t := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  have h := (poisson_moment0_hasSum t).mul_left t
  rw [mul_one] at h
  refine h.congr_fun fun k => ?_
  have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [pow_succ, hfac]
  field_simp [hk1]

private lemma poisson_moment2_hasSum (t : ℝ) :
    HasSum (fun k : ℕ => Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * ((k : ℝ) * ((k : ℝ) - 1))) (t ^ 2) := by
  rw [← hasSum_nat_add_iff' 2]
  have h0 : ∑ i ∈ Finset.range 2, Real.exp (-t) * (t ^ i / (i.factorial : ℝ)) *
      ((i : ℝ) * ((i : ℝ) - 1)) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
  rw [h0, sub_zero]
  have h := (poisson_moment0_hasSum t).mul_left (t ^ 2)
  rw [mul_one] at h
  refine h.congr_fun fun k => ?_
  have hfac : ((k + 2).factorial : ℝ) =
      ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpow : t ^ (k + 2) = t ^ k * t ^ 2 := by ring
  have hsub : ((k + 2 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hpow, hfac, hsub]
  field_simp [hk2, hk1]

private lemma poisson_rel_var_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * ((k : ℝ) / t - 1) ^ 2) (1 / t) := by
  have h0 := (poisson_moment0_hasSum t).mul_right (1 : ℝ)
  have h1 := (poisson_moment1_hasSum t).mul_right ((1 - 2 * t) / t ^ 2)
  have h2 := (poisson_moment2_hasSum t).mul_right (1 / t ^ 2)
  have hsum := (h2.add h1).add h0
  have hval : t ^ 2 * (1 / t ^ 2) + t * ((1 - 2 * t) / t ^ 2) + 1 * 1 = 1 / t := by
    field_simp [ht.ne']; ring
  rw [hval] at hsum
  refine hsum.congr_fun fun k => ?_
  field_simp [ht.ne']; ring

/-- Helper: exact Poisson series for `(L p_t)(x) = genApply K.P (K.heatKernel t o) x`. -/
private lemma genApply_heatKernel_poisson_hasSum (K : RevKernel V) (o x : V) {t : ℝ} (ht : 0 < t) :
    HasSum
      (fun k : ℕ => Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (K.P ^ k) o x * ((k : ℝ) / t - 1))
      (genApply K.P (fun z => K.heatKernel t o z) x) := by
  have hP : HasSum
      (fun k : ℕ => Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (K.P ^ k) o x * ((k : ℝ) / t))
      (∑ y : V, K.P x y * K.heatKernel t o y) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_div, mul_zero, sub_zero]
    have hsum_y : HasSum
        (fun k : ℕ => ∑ y : V, K.P x y * (Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (K.P ^ k) o y))
        (∑ y : V, K.P x y * K.heatKernel t o y) :=
      hasSum_sum fun y _ => (K.heatKernel_poisson_hasSum t o y).mul_left (K.P x y)
    refine hsum_y.congr_fun fun k => ?_
    have hpow_step : ∑ y : V, (K.P ^ k) o y * K.P y x = (K.P ^ (k + 1)) o x := by
      rw [pow_succ, Matrix.mul_apply]
    have hsum_eq : ∑ y : V, K.P x y * (Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (K.P ^ k) o y) =
        Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (K.P ^ (k + 1)) o x := by
      calc ∑ y : V, K.P x y * (Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (K.P ^ k) o y)
          = Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * ∑ y : V, (K.P ^ k) o y * K.P y x := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by rw [K.symm x y]; ring
        _ = _ := by rw [hpow_step]
    rw [hsum_eq]
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [pow_succ, hfac]
    field_simp [ht.ne', hk1]
  have hsub := hP.sub (K.heatKernel_poisson_hasSum t o x)
  have hgen : (∑ y : V, K.P x y * K.heatKernel t o y) - K.heatKernel t o x =
      genApply K.P (fun z => K.heatKernel t o z) x := by
    unfold genApply
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, K.row_sum x, one_mul]
  rw [hgen] at hsub
  refine hsub.congr_fun fun k => ?_
  ring

/-- **Universal Poisson Time-Fisher Inequality (`universal_time_fisher_bound`)**:
For EVERY finite reversible Markov chain `K`, origin `o`, and `t > 0` with `p_t > 0`:
`∑ x, (L p_t x)² / p_t x ≤ 1 / t`!
Sharp universal constant `1` with ZERO degree, transitivity, curvature, or spectral-gap assumptions. -/
theorem universal_time_fisher_bound (K : RevKernel V) (o : V) {t : ℝ} (ht : 0 < t)
    (hpos : ∀ x, 0 < K.heatKernel t o x) :
    let p : V → ℝ := fun x => K.heatKernel t o x
    ∑ x, (genApply K.P p x) ^ 2 / p x ≤ 1 / t := by
  intro p
  let w : V → ℕ → ℝ := fun x k => Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (K.P ^ k) o x
  have hw_nn : ∀ x k, 0 ≤ w x k := fun x k =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ht.le k) (Nat.cast_nonneg _)))
      (K.pow_nonneg k o x)
  -- Each vertex term w x k * (k/t - 1)^2 is summable since (K.P ^ k) o x ≤ 1
  have hsum_sq_x : ∀ x, Summable (fun k : ℕ => w x k * ((k : ℝ) / t - 1) ^ 2) := by
    intro x
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hw_nn x k) (sq_nonneg _))
      (fun k => ?_) (poisson_rel_var_hasSum ht).summable
    have hP_le1 : (K.P ^ k) o x ≤ 1 := by
      have h1 : (K.P ^ k) o x ≤ ∑ y : V, (K.P ^ k) o y :=
        Finset.single_le_sum (fun y _ => K.pow_nonneg k o y) (Finset.mem_univ x)
      rwa [K.pow_row_sum k o] at h1
    dsimp only [w]
    have hcoeff_nn : 0 ≤ Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * ((k : ℝ) / t - 1) ^ 2 :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ht.le k) (Nat.cast_nonneg _)))
        (sq_nonneg _)
    calc Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (K.P ^ k) o x * ((k : ℝ) / t - 1) ^ 2
        = (Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * ((k : ℝ) / t - 1) ^ 2) * (K.P ^ k) o x := by ring
      _ ≤ (Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * ((k : ℝ) / t - 1) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hP_le1 hcoeff_nn
      _ = _ := mul_one _
  -- Pointwise Cauchy–Schwarz on partial sums passed to limit N → ∞
  have hpt : ∀ x, (genApply K.P p x) ^ 2 / p x ≤ ∑' k : ℕ, w x k * ((k : ℝ) / t - 1) ^ 2 := by
    intro x
    rw [div_le_iff₀ (hpos x)]
    have htendL : Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, w x k * ((k : ℝ) / t - 1)) ^ 2)
        atTop (𝓝 ((genApply K.P p x) ^ 2)) :=
      ((genApply_heatKernel_poisson_hasSum K o x ht).tendsto_sum_nat).pow 2
    have htendR : Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, w x k) *
          (∑ k ∈ Finset.range N, w x k * ((k : ℝ) / t - 1) ^ 2))
        atTop (𝓝 (p x * ∑' k : ℕ, w x k * ((k : ℝ) / t - 1) ^ 2)) :=
      ((K.heatKernel_poisson_hasSum t o x).tendsto_sum_nat).mul ((hsum_sq_x x).hasSum.tendsto_sum_nat)
    have hle_N : ∀ N : ℕ, (∑ k ∈ Finset.range N, w x k * ((k : ℝ) / t - 1)) ^ 2 ≤
        (∑ k ∈ Finset.range N, w x k) * (∑ k ∈ Finset.range N, w x k * ((k : ℝ) / t - 1) ^ 2) := by
      intro N
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
        (fun k => Real.sqrt (w x k))
        (fun k => Real.sqrt (w x k) * ((k : ℝ) / t - 1))
      have hl : ∑ k ∈ Finset.range N, Real.sqrt (w x k) * (Real.sqrt (w x k) * ((k : ℝ) / t - 1)) =
          ∑ k ∈ Finset.range N, w x k * ((k : ℝ) / t - 1) :=
        Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, Real.mul_self_sqrt (hw_nn x k)]
      have hr1 : ∑ k ∈ Finset.range N, (Real.sqrt (w x k)) ^ 2 = ∑ k ∈ Finset.range N, w x k :=
        Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hw_nn x k)
      have hr2 : ∑ k ∈ Finset.range N, (Real.sqrt (w x k) * ((k : ℝ) / t - 1)) ^ 2 =
          ∑ k ∈ Finset.range N, w x k * ((k : ℝ) / t - 1) ^ 2 :=
        Finset.sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (hw_nn x k)]
      rwa [hl, hr1, hr2] at hcs
    have hlim := le_of_tendsto_of_tendsto' htendL htendR hle_N
    linarith
  have htot : HasSum (fun k : ℕ => ∑ x : V, w x k * ((k : ℝ) / t - 1) ^ 2)
      (∑ x : V, ∑' k : ℕ, w x k * ((k : ℝ) / t - 1) ^ 2) :=
    hasSum_sum fun x _ => (hsum_sq_x x).hasSum
  have hsimp : (fun k : ℕ => ∑ x : V, w x k * ((k : ℝ) / t - 1) ^ 2) =
      fun k : ℕ => Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * ((k : ℝ) / t - 1) ^ 2 := by
    funext k
    dsimp only [w]
    calc ∑ x : V, Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (K.P ^ k) o x * ((k : ℝ) / t - 1) ^ 2
        = (Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * ((k : ℝ) / t - 1) ^ 2) * ∑ x : V, (K.P ^ k) o x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      _ = _ := by rw [K.pow_row_sum k o, mul_one]
  rw [hsimp] at htot
  have heq : ∑ x : V, ∑' k : ℕ, w x k * ((k : ℝ) / t - 1) ^ 2 = 1 / t :=
    htot.unique (poisson_rel_var_hasSum ht)
  calc ∑ x : V, (genApply K.P p x) ^ 2 / p x
      ≤ ∑ x : V, ∑' k : ℕ, w x k * ((k : ℝ) / t - 1) ^ 2 := Finset.sum_le_sum fun x _ => hpt x
    _ = 1 / t := heq

end TimeFisher

/-! ## 2. Universal Entropy Concavity on EVERY Vertex-Transitive Graph -/

section EntropyConcavity

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- **Elementary Finite KL Data-Processing Inequality (`kl_data_processing`)**:
For ANY finite Markov matrix `M` (nonnegative, row sums `1`) and positive distributions `ν, μ`:
`D_KL(ν M ‖ μ M) ≤ D_KL(ν ‖ μ)`. -/
theorem kl_data_processing {W : Type*} [Fintype W] (M : Matrix V W ℝ)
    (hM_nn : ∀ x y, 0 ≤ M x y) (hM_row : ∀ x, ∑ y, M x y = 1)
    {ν μ : V → ℝ} (hν_pos : ∀ x, 0 < ν x) (hμ_pos : ∀ x, 0 < μ x)
    (hMν_pos : ∀ y, 0 < ∑ x, ν x * M x y) (hMμ_pos : ∀ y, 0 < ∑ x, μ x * M x y) :
    kl (fun y => ∑ x, ν x * M x y) (fun y => ∑ x, μ x * M x y) ≤ kl ν μ := by
  unfold kl
  have hpt : ∀ y : W,
      (∑ x, ν x * M x y) * Real.log ((∑ x, ν x * M x y) / (∑ x, μ x * M x y)) ≤
        ∑ x, ν x * M x y * Real.log (ν x / μ x) := by
    intro y
    set A : ℝ := ∑ x, ν x * M x y
    set B : ℝ := ∑ x, μ x * M x y
    have hA : 0 < A := hMν_pos y
    have hB : 0 < B := hMμ_pos y
    have hterm : ∀ x : V,
        ν x * M x y * Real.log (A / B) + ν x * M x y - (A / B) * (μ x * M x y) ≤
          ν x * M x y * Real.log (ν x / μ x) := by
      intro x
      rcases eq_or_lt_of_le (hM_nn x y) with h0 | hpos
      · rw [← h0]; simp
      · have hax : 0 < ν x * M x y := mul_pos (hν_pos x) hpos
        have hbx : 0 < μ x * M x y := mul_pos (hμ_pos x) hpos
        have hr_pos : 0 < (A * μ x) / (B * ν x) :=
          div_pos (mul_pos hA (hμ_pos x)) (mul_pos hB (hν_pos x))
        have hlog := Real.log_le_sub_one_of_pos hr_pos
        have hlog_eq : Real.log ((A * μ x) / (B * ν x)) =
            Real.log (A / B) - Real.log (ν x / μ x) := by
          rw [Real.log_div (mul_pos hA (hμ_pos x)).ne' (mul_pos hB (hν_pos x)).ne',
              Real.log_mul hA.ne' (hμ_pos x).ne',
              Real.log_mul hB.ne' (hν_pos x).ne',
              Real.log_div hA.ne' hB.ne',
              Real.log_div (hν_pos x).ne' (hμ_pos x).ne']
          ring
        rw [hlog_eq] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hax.le
        have hrhs : ν x * M x y * (A * μ x / (B * ν x) - 1) =
            (A / B) * (μ x * M x y) - ν x * M x y := by
          field_simp [hB.ne', (hν_pos x).ne']
        linarith
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hterm x
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
    have hcancel : A * Real.log (A / B) + A - A / B * B = A * Real.log (A / B) := by
      field_simp [hB.ne']; ring
    dsimp only [A, B] at hcancel ⊢
    linarith
  calc ∑ y : W, (∑ x, ν x * M x y) * Real.log ((∑ x, ν x * M x y) / (∑ x, μ x * M x y))
      ≤ ∑ y : W, ∑ x : V, ν x * M x y * Real.log (ν x / μ x) := Finset.sum_le_sum fun y _ => hpt y
    _ = ∑ x : V, ν x * Real.log (ν x / μ x) * ∑ y : W, M x y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ x : V, ν x * Real.log (ν x / μ x) := by simp [hM_row]

/-- Helper: on any vertex-transitive chain, Shannon entropy is independent of starting vertex. -/
private lemma vt_ent_eq_origin {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    {K : RevKernel V} (A : TransitiveAction K Γ) (u : ℝ) (x : V) :
    ent (fun y => K.heatKernel u x y) = ent (fun y => K.heatKernel u A.o y) := by
  obtain ⟨g, hg⟩ := A.trans x
  unfold ent
  congr 1
  let e : V ≃ V :=
    { toFun := fun y => A.act g y
      invFun := fun y => A.act g⁻¹ y
      left_inv := fun y => by dsimp only; rw [← A.act_mul, inv_mul_cancel, A.act_one]
      right_inv := fun y => by dsimp only; rw [← A.act_mul, mul_inv_cancel, A.act_one] }
  rw [← Fintype.sum_equiv e
    (fun y => K.heatKernel u x (A.act g y) * Real.log (K.heatKernel u x (A.act g y)))
    (fun y => K.heatKernel u x y * Real.log (K.heatKernel u x y)) (fun _ => rfl)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← hg, A.heatKernel_preserves u g A.o y]

/-- Helper: exact mutual information identity on any vertex-transitive chain:
`H(p_{u + h}) - H(p_u) = D_KL(π_{h,u} ‖ p_h ⊗ p_{u+h})`, where `π_{h,u}(x, y) = P_h(o, x) P_u(x, y)`. -/
private lemma vt_ent_diff_eq_kl {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    {K : RevKernel V} (A : TransitiveAction K Γ) {u h : ℝ}
    (hpos_h : ∀ x, 0 < K.heatKernel h A.o x)
    (hpos_u : ∀ x y, 0 < K.heatKernel u x y)
    (hpos_uh : ∀ y, 0 < K.heatKernel (u + h) A.o y) :
    ent (fun y => K.heatKernel (u + h) A.o y) - ent (fun y => K.heatKernel u A.o y) =
      kl (fun p : V × V => K.heatKernel h A.o p.1 * K.heatKernel u p.1 p.2)
         (fun p : V × V => K.heatKernel h A.o p.1 * K.heatKernel (u + h) A.o p.2) := by
  unfold kl
  rw [Fintype.sum_prod_type]
  have hterm : ∀ x y : V,
      K.heatKernel h A.o x * K.heatKernel u x y *
        Real.log ((K.heatKernel h A.o x * K.heatKernel u x y) /
          (K.heatKernel h A.o x * K.heatKernel (u + h) A.o y)) =
      K.heatKernel h A.o x * (K.heatKernel u x y * Real.log (K.heatKernel u x y)) -
      (K.heatKernel h A.o x * K.heatKernel u x y) * Real.log (K.heatKernel (u + h) A.o y) := by
    intro x y
    have hcancel : (K.heatKernel h A.o x * K.heatKernel u x y) /
        (K.heatKernel h A.o x * K.heatKernel (u + h) A.o y) =
        K.heatKernel u x y / K.heatKernel (u + h) A.o y :=
      mul_div_mul_left _ _ (hpos_h x).ne'
    rw [hcancel, Real.log_div (hpos_u x y).ne' (hpos_uh y).ne']; ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  have h1 : ∑ x : V, ∑ y : V, K.heatKernel h A.o x * (K.heatKernel u x y * Real.log (K.heatKernel u x y)) =
      -ent (fun y => K.heatKernel u A.o y) := by
    have hinner : ∀ x : V, ∑ y : V, K.heatKernel h A.o x * (K.heatKernel u x y * Real.log (K.heatKernel u x y)) =
        K.heatKernel h A.o x * (-ent (fun y => K.heatKernel u A.o y)) := by
      intro x
      rw [← Finset.mul_sum]
      congr 1
      have h := vt_ent_eq_origin A u x
      unfold ent at h ⊢; linarith
    simp_rw [hinner, ← Finset.sum_mul, K.heatKernel_row_sum h A.o, one_mul]
  have h2 : ∑ x : V, ∑ y : V, K.heatKernel h A.o x * K.heatKernel u x y *
        Real.log (K.heatKernel (u + h) A.o y) =
      -ent (fun y => K.heatKernel (u + h) A.o y) := by
    rw [Finset.sum_comm]
    have hinner : ∀ y : V, ∑ x : V, K.heatKernel h A.o x * K.heatKernel u x y *
          Real.log (K.heatKernel (u + h) A.o y) =
        K.heatKernel (u + h) A.o y * Real.log (K.heatKernel (u + h) A.o y) := by
      intro y
      rw [← Finset.sum_mul]
      congr 1
      have hadd := congr_fun (congr_fun (K.heatKernel_add h u) A.o) y
      rw [Matrix.mul_apply, add_comm] at hadd
      exact hadd.symm
    simp_rw [hinner]; unfold ent; ring
  rw [h1, h2]; ring

/-- **Universal Diminishing Entropy Increments on EVERY Vertex-Transitive Graph
(`vt_entropy_diminishing_increments`)**:
For EVERY vertex-transitive reversible Markov chain `(K, Γ, A)` (ZERO curvature, ZERO degree,
ZERO Cayley, ZERO weak-symmetry assumptions!), `0 < u₁ ≤ u₂`, and `0 < h`:
`H(p_{u₂ + h}) - H(p_{u₂}) ≤ H(p_{u₁ + h}) - H(p_{u₁})`! -/
theorem vt_entropy_diminishing_increments {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    {K : RevKernel V} (A : TransitiveAction K Γ) {u₁ u₂ h : ℝ}
    (hu : u₁ ≤ u₂)
    (hpos_h : ∀ x, 0 < K.heatKernel h A.o x)
    (hpos_u1 : ∀ x y, 0 < K.heatKernel u₁ x y)
    (hpos_u2 : ∀ x y, 0 < K.heatKernel u₂ x y)
    (hpos_u1h : ∀ y, 0 < K.heatKernel (u₁ + h) A.o y)
    (hpos_u2h : ∀ y, 0 < K.heatKernel (u₂ + h) A.o y) :
    ent (fun y => K.heatKernel (u₂ + h) A.o y) - ent (fun y => K.heatKernel u₂ A.o y) ≤
      ent (fun y => K.heatKernel (u₁ + h) A.o y) - ent (fun y => K.heatKernel u₁ A.o y) := by
  rw [vt_ent_diff_eq_kl A hpos_h hpos_u2 hpos_u2h,
      vt_ent_diff_eq_kl A hpos_h hpos_u1 hpos_u1h]
  set v : ℝ := u₂ - u₁
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  let M : Matrix (V × V) (V × V) ℝ :=
    Matrix.of fun p q => (if p.1 = q.1 then (1 : ℝ) else 0) * K.heatKernel v p.2 q.2
  have hM_nn : ∀ p q, 0 ≤ M p q := fun p q => by
    simp only [M, Matrix.of_apply]
    exact mul_nonneg (by split_ifs <;> norm_num) (K.heatKernel_nonneg hv p.2 q.2)
  have hM_row : ∀ p, ∑ q, M p q = 1 := fun p => by
    simp only [M, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single p.1]
    · simp only [↓reduceIte, one_mul, K.heatKernel_row_sum v p.2]
    · intro x _ hx; simp [Ne.symm hx]
    · intro hm; exact absurd (Finset.mem_univ p.1) hm
  let ν : V × V → ℝ := fun p => K.heatKernel h A.o p.1 * K.heatKernel u₁ p.1 p.2
  let μ : V × V → ℝ := fun p => K.heatKernel h A.o p.1 * K.heatKernel (u₁ + h) A.o p.2
  have hpush_ν : ∀ q : V × V, ∑ p : V × V, ν p * M p q =
      K.heatKernel h A.o q.1 * K.heatKernel u₂ q.1 q.2 := by
    intro q
    simp only [ν, M, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single q.1]
    · simp only [↓reduceIte, one_mul]
      calc ∑ y : V, K.heatKernel h A.o q.1 * K.heatKernel u₁ q.1 y * K.heatKernel v y q.2
          = K.heatKernel h A.o q.1 * ∑ y : V, K.heatKernel u₁ q.1 y * K.heatKernel v y q.2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        _ = K.heatKernel h A.o q.1 * K.heatKernel (u₁ + v) q.1 q.2 := by
            have hadd := congr_fun (congr_fun (K.heatKernel_add u₁ v) q.1) q.2
            rw [Matrix.mul_apply] at hadd; rw [← hadd]
        _ = K.heatKernel h A.o q.1 * K.heatKernel u₂ q.1 q.2 := by
            have : u₁ + v = u₂ := by dsimp only [v]; ring
            rw [this]
    · intro x _ hx; simp [hx]
    · intro hm; exact absurd (Finset.mem_univ q.1) hm
  have hpush_μ : ∀ q : V × V, ∑ p : V × V, μ p * M p q =
      K.heatKernel h A.o q.1 * K.heatKernel (u₂ + h) A.o q.2 := by
    intro q
    simp only [μ, M, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single q.1]
    · simp only [↓reduceIte, one_mul]
      calc ∑ y : V, K.heatKernel h A.o q.1 * K.heatKernel (u₁ + h) A.o y * K.heatKernel v y q.2
          = K.heatKernel h A.o q.1 * ∑ y : V, K.heatKernel (u₁ + h) A.o y * K.heatKernel v y q.2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        _ = K.heatKernel h A.o q.1 * K.heatKernel ((u₁ + h) + v) A.o q.2 := by
            have hadd := congr_fun (congr_fun (K.heatKernel_add (u₁ + h) v) A.o) q.2
            rw [Matrix.mul_apply] at hadd; rw [← hadd]
        _ = K.heatKernel h A.o q.1 * K.heatKernel (u₂ + h) A.o q.2 := by
            have : (u₁ + h) + v = u₂ + h := by dsimp only [v]; ring
            rw [this]
    · intro x _ hx; simp [hx]
    · intro hm; exact absurd (Finset.mem_univ q.1) hm
  have hdp := kl_data_processing M hM_nn hM_row
    (fun p => mul_pos (hpos_h p.1) (hpos_u1 p.1 p.2))
    (fun p => mul_pos (hpos_h p.1) (hpos_u1h p.2))
    (fun q => by rw [hpush_ν q]; exact mul_pos (hpos_h q.1) (hpos_u2 q.1 q.2))
    (fun q => by rw [hpush_μ q]; exact mul_pos (hpos_h q.1) (hpos_u2h q.2))
  have hfn1 : (fun q => ∑ p, ν p * M p q) = fun q => K.heatKernel h A.o q.1 * K.heatKernel u₂ q.1 q.2 :=
    funext hpush_ν
  have hfn2 : (fun q => ∑ p, μ p * M p q) = fun q => K.heatKernel h A.o q.1 * K.heatKernel (u₂ + h) A.o q.2 :=
    funext hpush_μ
  rwa [hfn1, hfn2] at hdp

/-- **Universal Continuous Subadditivity of Entropy on Vertex-Transitive Graphs
(`vt_entropy_subadditive_real`)**:
For EVERY irreducible vertex-transitive reversible Markov chain and ALL real `s, t > 0`:
`H(p_{s + t}) ≤ H(p_s) + H(p_t)` (strictly extending `vt_entropy_subadditive` to arbitrary real times). -/
theorem vt_entropy_subadditive_real {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    {K : RevKernel V} (A : TransitiveAction K Γ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hpos : ∀ r > 0, ∀ x y, 0 < K.heatKernel r x y) :
    ent (fun y => K.heatKernel (s + t) A.o y) ≤
      ent (fun y => K.heatKernel s A.o y) + ent (fun y => K.heatKernel t A.o y) := by
  -- Use kl (p_s ⊗_{step} P_t) (p_s ⊗ p_{s+t}) ≥ 0? Wait: we want H(s+t) - H(t) ≤ H(s),
  -- i.e. I(X_s ; X_{s+t}) ≤ H(X_s) = H(p_s)!
  -- Direct 6-line proof: H(X_s, X_{s+t}) = H(X_s) + H(X_{s+t} | X_s) = H(p_s) + H(p_t),
  -- and H(X_{s+t}) ≤ H(X_s, X_{s+t}) since π(x, y) ≤ p_{s+t}(y) for all x, y!
  have hjoint : ent (fun y => K.heatKernel (s + t) A.o y) ≤
      ent (fun p : V × V => K.heatKernel s A.o p.1 * K.heatKernel t p.1 p.2) := by
    unfold ent
    rw [Fintype.sum_prod_type]
    -- Show ∑_x ∑_y π(x,y) log π(x,y) ≤ ∑_y p_{s+t}(y) log p_{s+t}(y)
    have hle : ∑ x : V, ∑ y : V,
        K.heatKernel s A.o x * K.heatKernel t x y * Real.log (K.heatKernel s A.o x * K.heatKernel t x y) ≤
        ∑ y : V, K.heatKernel (s + t) A.o y * Real.log (K.heatKernel (s + t) A.o y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun y _ => ?_
      have hadd := congr_fun (congr_fun (K.heatKernel_add s t) A.o) y
      rw [Matrix.mul_apply] at hadd
      have hterm : ∀ x : V,
          K.heatKernel s A.o x * K.heatKernel t x y * Real.log (K.heatKernel s A.o x * K.heatKernel t x y) ≤
          K.heatKernel s A.o x * K.heatKernel t x y * Real.log (K.heatKernel (s + t) A.o y) := by
        intro x
        have hpxy : 0 < K.heatKernel s A.o x * K.heatKernel t x y :=
          mul_pos (hpos s hs A.o x) (hpos t ht x y)
        have hle_y : K.heatKernel s A.o x * K.heatKernel t x y ≤ K.heatKernel (s + t) A.o y := by
          rw [hadd]
          exact Finset.single_le_sum
            (fun z _ => mul_nonneg (K.heatKernel_nonneg hs.le A.o z) (K.heatKernel_nonneg ht.le z y))
            (Finset.mem_univ x)
        exact mul_le_mul_of_nonneg_left (Real.log_le_log hpxy hle_y) hpxy.le
      calc ∑ x : V, K.heatKernel s A.o x * K.heatKernel t x y *
              Real.log (K.heatKernel s A.o x * K.heatKernel t x y)
          ≤ ∑ x : V, K.heatKernel s A.o x * K.heatKernel t x y *
              Real.log (K.heatKernel (s + t) A.o y) := Finset.sum_le_sum fun x _ => hterm x
        _ = (∑ x : V, K.heatKernel s A.o x * K.heatKernel t x y) *
              Real.log (K.heatKernel (s + t) A.o y) := (Finset.sum_mul _ _ _).symm
        _ = K.heatKernel (s + t) A.o y * Real.log (K.heatKernel (s + t) A.o y) := by rw [← hadd]
    linarith
  have hchain : ent (fun p : V × V => K.heatKernel s A.o p.1 * K.heatKernel t p.1 p.2) =
      ent (fun x => K.heatKernel s A.o x) + ent (fun y => K.heatKernel t A.o y) := by
    unfold ent
    rw [Fintype.sum_prod_type]
    have hterm : ∀ x y : V,
        K.heatKernel s A.o x * K.heatKernel t x y * Real.log (K.heatKernel s A.o x * K.heatKernel t x y) =
        (K.heatKernel s A.o x * Real.log (K.heatKernel s A.o x)) * K.heatKernel t x y +
        K.heatKernel s A.o x * (K.heatKernel t x y * Real.log (K.heatKernel t x y)) := by
      intro x y
      rw [Real.log_mul (hpos s hs A.o x).ne' (hpos t ht x y).ne']; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : ∑ x : V, ∑ y : V, (K.heatKernel s A.o x * Real.log (K.heatKernel s A.o x)) * K.heatKernel t x y =
        ∑ x : V, K.heatKernel s A.o x * Real.log (K.heatKernel s A.o x) := by
      refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, K.heatKernel_row_sum t x, mul_one]
    have h2 : ∑ x : V, ∑ y : V, K.heatKernel s A.o x * (K.heatKernel t x y * Real.log (K.heatKernel t x y)) =
        ∑ y : V, K.heatKernel t A.o y * Real.log (K.heatKernel t A.o y) := by
      have hin : ∀ x : V, ∑ y : V, K.heatKernel s A.o x * (K.heatKernel t x y * Real.log (K.heatKernel t x y)) =
          K.heatKernel s A.o x * ∑ y : V, K.heatKernel t A.o y * Real.log (K.heatKernel t A.o y) := by
        intro x
        rw [← Finset.mul_sum]
        congr 1
        have h := vt_ent_eq_origin A t x
        unfold ent at h; linarith
      simp_rw [hin, ← Finset.sum_mul, K.heatKernel_row_sum s A.o, one_mul]
    rw [h1, h2]; ring
  linarith

/-- **Universal Monotone Decreasing Entropy Production Rate (`vt_entropy_deriv_antitone`)**:
For EVERY irreducible vertex-transitive reversible Markov chain and ALL `0 < u₁ ≤ u₂`:
`H'(u₂) ≤ H'(u₁)`! -/
theorem vt_entropy_deriv_antitone {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    {K : RevKernel V} (A : TransitiveAction K Γ) {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu : u₁ ≤ u₂)
    (hpos : ∀ r > 0, ∀ x y, 0 < K.heatKernel r x y) :
    (∑ x, K.heatKernel u₂ A.o x * genApply K.P (fun z => -Real.log (K.heatKernel u₂ A.o z)) x) ≤
      ∑ x, K.heatKernel u₁ A.o x * genApply K.P (fun z => -Real.log (K.heatKernel u₁ A.o z)) x := by
  let H : ℝ → ℝ := fun r => ent (fun y => K.heatKernel r A.o y)
  let Hp1 : ℝ := ∑ x, K.heatKernel u₁ A.o x * genApply K.P (fun z => -Real.log (K.heatKernel u₁ A.o z)) x
  let Hp2 : ℝ := ∑ x, K.heatKernel u₂ A.o x * genApply K.P (fun z => -Real.log (K.heatKernel u₂ A.o z)) x
  have hd1 : HasDerivAt H Hp1 u₁ := ent_hasDerivAt K A.o fun x => hpos u₁ hu₁ A.o x
  have hd2 : HasDerivAt H Hp2 u₂ := ent_hasDerivAt K A.o fun x => hpos u₂ (lt_of_lt_of_le hu₁ hu) A.o x
  have ht1 : Tendsto (fun h : ℝ => (H (u₁ + h) - H u₁) / h) (𝓝[>] (0 : ℝ)) (𝓝 Hp1) := by
    have hcomp : HasDerivAt (fun h : ℝ => H (u₁ + h)) Hp1 0 := by
      have hd1' : HasDerivAt H Hp1 (u₁ + 0) := by rwa [add_zero]
      have h1 := hd1'.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add u₁)
      have hfun : (H ∘ fun h => u₁ + h) = fun h => H (u₁ + h) := rfl
      rw [hfun] at h1
      simpa using h1
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun h hh => ne_of_gt hh
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left (nhdsWithin_mono 0 hsub)
    have hsl' : Tendsto (fun h : ℝ => slope (fun h => H (u₁ + h)) 0 h) (𝓝[>] (0 : ℝ)) (𝓝 Hp1) := hsl
    simpa [slope_def_field] using hsl'
  have ht2 : Tendsto (fun h : ℝ => (H (u₂ + h) - H u₂) / h) (𝓝[>] (0 : ℝ)) (𝓝 Hp2) := by
    have hcomp : HasDerivAt (fun h : ℝ => H (u₂ + h)) Hp2 0 := by
      have hd2' : HasDerivAt H Hp2 (u₂ + 0) := by rwa [add_zero]
      have h1 := hd2'.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add u₂)
      have hfun : (H ∘ fun h => u₂ + h) = fun h => H (u₂ + h) := rfl
      rw [hfun] at h1
      simpa using h1
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun h hh => ne_of_gt hh
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left (nhdsWithin_mono 0 hsub)
    have hsl' : Tendsto (fun h : ℝ => slope (fun h => H (u₂ + h)) 0 h) (𝓝[>] (0 : ℝ)) (𝓝 Hp2) := hsl
    simpa [slope_def_field] using hsl'
  refine le_of_tendsto_of_tendsto ht2 ht1 ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  have hinc := vt_entropy_diminishing_increments A hu
    (fun x => hpos h hh' A.o x)
    (hpos u₁ hu₁) (hpos u₂ (lt_of_lt_of_le hu₁ hu))
    (fun y => hpos (u₁ + h) (by linarith) A.o y)
    (fun y => hpos (u₂ + h) (by linarith) A.o y)
  exact div_le_div_of_nonneg_right hinc hh'.le

/-- Helper: `HasDerivAt` for `s ↦ K.heatKernel s o x` equals `genApply K.P (K.heatKernel t o) x`. -/
private lemma heatKernel_hasDerivAt_genApply' (K : RevKernel V) (o : V) (t : ℝ) (x : V) :
    HasDerivAt (fun s => K.heatKernel s o x) (genApply K.P (fun z => K.heatKernel t o z) x) t := by
  have h1 := K.heatKernel_hasDerivAt_right t o x
  refine h1.congr_deriv ?_
  rw [Matrix.mul_apply]
  unfold genApply RevKernel.gen
  simp only [Matrix.sub_apply, Matrix.one_apply, mul_sub, Finset.sum_sub_distrib]
  have h1x : ∑ y : V, K.heatKernel t o y * (if y = x then (1 : ℝ) else 0) = K.heatKernel t o x := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [hyx]
    · intro hm; exact absurd (Finset.mem_univ x) hm
  rw [h1x, ← Finset.sum_mul, K.row_sum x, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun y _ => by rw [K.symm x y]; ring

/-- **Exact Parabolic Second Derivative of Entropy (`ent_second_hasDerivAt`)**:
For EVERY finite reversible Markov chain `K`, origin `o`, and `u` with `p_u > 0`:
`H''(u) = E_{p_u}[ψ_u * Φ_u] - E_{p_u}[ψ_u²]`, where `ψ_u = (L p_u) / p_u` and `Φ_u = L ℓ_u`. -/
theorem ent_second_hasDerivAt (K : RevKernel V) (o : V) {u : ℝ}
    (hpos : ∀ x, 0 < K.heatKernel u o x) :
    let p : V → ℝ := fun x => K.heatKernel u o x
    let ell : V → ℝ := fun x => -Real.log (p x)
    let psi : V → ℝ := fun x => genApply K.P p x / p x
    let Phi : V → ℝ := fun x => genApply K.P ell x
    HasDerivAt
      (fun s => ∑ x, K.heatKernel s o x * genApply K.P (fun z => -Real.log (K.heatKernel s o z)) x)
      ((∑ x, p x * (psi x * Phi x)) - ∑ x, p x * (psi x) ^ 2) u := by
  intro p ell psi Phi
  have hdp : ∀ x, HasDerivAt (fun s => K.heatKernel s o x) (genApply K.P p x) u :=
    fun x => heatKernel_hasDerivAt_genApply' K o u x
  have hd_ell : ∀ x, HasDerivAt (fun s => -Real.log (K.heatKernel s o x)) (-psi x) u :=
    fun x => ((hdp x).log (hpos x).ne').neg
  have hd_Phi : ∀ x, HasDerivAt
      (fun s => genApply K.P (fun z => -Real.log (K.heatKernel s o z)) x)
      (genApply K.P (fun z => -psi z) x) u := by
    intro x
    unfold genApply
    exact HasDerivAt.fun_sum (u := Finset.univ) fun y _ =>
      ((hd_ell y).sub (hd_ell x)).const_mul (K.P x y)
  have hterm : ∀ x, HasDerivAt
      (fun s => K.heatKernel s o x * genApply K.P (fun z => -Real.log (K.heatKernel s o z)) x)
      (genApply K.P p x * Phi x + p x * genApply K.P (fun z => -psi z) x) u :=
    fun x => (hdp x).mul (hd_Phi x)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun x _ => hterm x
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  have h1 : ∑ x, genApply K.P p x * Phi x = ∑ x, p x * (psi x * Phi x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hne : p x ≠ 0 := (hpos x).ne'
    dsimp only [psi]; field_simp [hne]
  have h2 : ∑ x, p x * genApply K.P (fun z => -psi z) x = -∑ x, p x * (psi x) ^ 2 := by
    have hsym := sum_mul_genApply_symm K p (fun z => -psi z)
    rw [hsym]
    calc ∑ x, genApply K.P p x * (-psi x)
        = ∑ x, -(p x * (psi x) ^ 2) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hne : p x ≠ 0 := (hpos x).ne'
          dsimp only [psi]; field_simp [hne]
      _ = -∑ x, p x * (psi x) ^ 2 := by rw [Finset.sum_neg_distrib]
  rw [h1, h2]; ring

/-- **Universal Entropy Concavity (`vt_entropy_second_deriv_nonpos`)**:
On EVERY irreducible vertex-transitive reversible Markov chain and EVERY `u > 0`:
1. `H''(u) = E_{p_u}[ψ_u Φ_u] - E_{p_u}[ψ_u²] ≤ 0`,
2. Consequently, letting `R_u = Φ_u + ψ_u ≥ 0` be the local KL entropy-production density,
   `E_{p_u}[ψ_u R_u] ≤ 2 E_{p_u}[ψ_u²] ≤ 2 / u`! -/
theorem vt_entropy_second_deriv_nonpos {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    {K : RevKernel V} (A : TransitiveAction K Γ) {u : ℝ} (hu : 0 < u)
    (hpos : ∀ r > 0, ∀ x y, 0 < K.heatKernel r x y) :
    let p : V → ℝ := fun x => K.heatKernel u A.o x
    let ell : V → ℝ := fun x => -Real.log (p x)
    let psi : V → ℝ := fun x => genApply K.P p x / p x
    let Phi : V → ℝ := fun x => genApply K.P ell x
    (∑ x, p x * (psi x * Phi x)) - (∑ x, p x * (psi x) ^ 2) ≤ 0 ∧
    (∑ x, p x * (psi x * (Phi x + psi x))) ≤ 2 / u := by
  intro p ell psi Phi
  let f : ℝ → ℝ := fun s =>
    ∑ x, K.heatKernel s A.o x * genApply K.P (fun z => -Real.log (K.heatKernel s A.o z)) x
  let d : ℝ := (∑ x, p x * (psi x * Phi x)) - (∑ x, p x * (psi x) ^ 2)
  have hd : HasDerivAt f d u := ent_second_hasDerivAt K A.o fun x => hpos u hu A.o x
  have ht : Tendsto (fun h : ℝ => (f (u + h) - f u) / h) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    have hcomp : HasDerivAt (fun h : ℝ => f (u + h)) d 0 := by
      have hd' : HasDerivAt f d (u + 0) := by rwa [add_zero]
      have h1 := hd'.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add u)
      have hfun : (f ∘ fun h => u + h) = fun h => f (u + h) := rfl
      rw [hfun] at h1
      simpa using h1
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun h hh => ne_of_gt hh
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left (nhdsWithin_mono 0 hsub)
    have hsl' : Tendsto (fun h : ℝ => slope (fun h => f (u + h)) 0 h) (𝓝[>] (0 : ℝ)) (𝓝 d) := hsl
    simpa [slope_def_field] using hsl'
  have hnonpos : d ≤ 0 := by
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 < h := hh
    have hant := vt_entropy_deriv_antitone A hu (by linarith : u ≤ u + h) hpos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hh'.le
  refine ⟨hnonpos, ?_⟩
  have htf := universal_time_fisher_bound K A.o hu (fun x => hpos u hu A.o x)
  have hpsi2 : ∑ x, p x * (psi x) ^ 2 = ∑ x, (genApply K.P p x) ^ 2 / p x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hne : p x ≠ 0 := (hpos u hu A.o x).ne'
    dsimp only [psi]; field_simp [hne]
  have hsplit : ∑ x, p x * (psi x * (Phi x + psi x)) =
      (∑ x, p x * (psi x * Phi x)) + ∑ x, p x * (psi x) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  dsimp only [d] at hnonpos
  rw [hsplit]
  have hle1 : ∑ x, p x * (psi x) ^ 2 ≤ 1 / u := by rw [hpsi2]; exact htf
  have h2u : 2 * (1 / u) = 2 / u := by ring
  linarith

end EntropyConcavity

/-! ## 3. Exact Local-KL Varentropy Evolution ODE & Sharp Local-KL Bihari Bound -/

section LocalKLVarentropy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pointwise local KL entropy-production density:
`R_p(x) := (L (-log p))(x) + (L p)(x) / p(x) = ∑ y, P(x, y) (p(y)/p(x) - 1 - log(p(y)/p(x)))`. -/
def localKLProd (P : Matrix V V ℝ) (p : V → ℝ) (x : V) : ℝ :=
  genApply P (fun z => -Real.log (p z)) x + genApply P p x / p x

/-- Pointwise non-negativity `0 ≤ localKLProd K.P p x` for every positive `p`. -/
theorem localKLProd_nonneg (K : RevKernel V) {p : V → ℝ} (hpos : ∀ x, 0 < p x) (x : V) :
    0 ≤ localKLProd K.P p x := by
  have heq : localKLProd K.P p x =
      ∑ y, K.P x y * (p y / p x - 1 - Real.log (p y / p x)) := by
    unfold localKLProd genApply
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Real.log_div (hpos y).ne' (hpos x).ne']
    field_simp [(hpos x).ne']; ring
  rw [heq]
  refine Finset.sum_nonneg fun y _ => mul_nonneg (K.nonneg x y) ?_
  have hlog := Real.log_le_sub_one_of_pos (div_pos (hpos y) (hpos x))
  linarith

/-- **Exact Local-KL Varentropy Evolution ODE (`varentropy_hasDerivAt_local_kl`)**:
For EVERY finite reversible Markov chain `K`, origin `o`, and `u` with `p_u > 0`:
`V'(u) = (2 E_{p_u}(ℓ_u) - 4 H'(u)) + 2 Cov_{p_u}(ℓ_u, R_u)`!
This eliminates `ψ_u = L p_u / p_u` completely via the exact identity `Cov(ℓ_u, ψ_u) = H'(u)`,
doubling the negative dissipation term from `-2 H'(u)` to `-4 H'(u)`. -/
theorem varentropy_hasDerivAt_local_kl (K : RevKernel V) (o : V) {u : ℝ}
    (hpos : ∀ x, 0 < K.heatKernel u o x) :
    let p : V → ℝ := fun x => K.heatKernel u o x
    let ell : V → ℝ := fun x => -Real.log (p x)
    let H : ℝ := ent p
    let Hp : ℝ := ∑ x, p x * genApply K.P ell x
    let R : V → ℝ := fun x => localKLProd K.P p x
    HasDerivAt (fun s => varentropy (fun x => K.heatKernel s o x))
      ((2 * dirichlet K.P p ell ell - 4 * Hp) +
        2 * ∑ x, p x * (ell x - H) * (R x - Hp)) u := by
  intro p ell H Hp R
  have hbase := varentropy_hasDerivAt K o hpos
  refine hbase.congr_deriv ?_
  have hsum_L0 : ∑ x : V, genApply K.P p x = 0 := by
    have h := sum_mul_genApply_symm K (fun _ => (1 : ℝ)) p
    have h1 : ∀ x, genApply K.P (fun _ => (1 : ℝ)) x = 0 := fun x => by simp [genApply]
    simp only [one_mul, h1, zero_mul, Finset.sum_const_zero] at h
    exact h
  have hcov_psi : ∑ x, p x * (ell x - H) * (genApply K.P p x / p x) = Hp := by
    have hpt : ∀ x, p x * (ell x - H) * (genApply K.P p x / p x) =
        ell x * genApply K.P p x - H * genApply K.P p x := by
      intro x
      have hne : p x ≠ 0 := (hpos x).ne'
      field_simp [hne]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_L0, mul_zero, sub_zero]
    rw [sum_mul_genApply_symm K ell p]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hsplit : ∑ x, p x * (ell x - H) * (R x - Hp) =
      (∑ x, p x * (ell x - H) * (genApply K.P ell x - Hp)) +
        ∑ x, p x * (ell x - H) * (genApply K.P p x / p x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by dsimp only [R, localKLProd]; ring
  rw [hsplit, hcov_psi]; ring

/-- **Negative Drift of `2 E(ℓ) - 4 H'` under Bounded Neighbor Ratios
(`dirichlet_sub_four_entDeriv_nonpos_of_ratio`)**:
Whenever every positive edge `(x, y)` satisfies `|log(p x / p y)| ≤ 3` (ratio ≤ `e³ ≈ 20.08`),
`2 * dirichlet K.P p ell ell - 4 * H'(u) ≤ 0` holds POINTWISE edge-by-edge! -/
theorem dirichlet_sub_four_entDeriv_nonpos_of_ratio (K : RevKernel V) {p : V → ℝ}
    (hpos : ∀ x, 0 < p x)
    (hratio : ∀ x y, K.P x y ≠ 0 → |Real.log (p x / p y)| ≤ 3) :
    let ell : V → ℝ := fun x => -Real.log (p x)
    let Hp : ℝ := ∑ x, p x * genApply K.P ell x
    2 * dirichlet K.P p ell ell - 4 * Hp ≤ 0 := by
  intro ell Hp
  -- Elementary scalar inequality: for 0 ≤ s ≤ 3, s * (exp s + 1) ≤ 4 * (exp s - 1)
  have hscalar : ∀ s : ℝ, 0 ≤ s → s ≤ 3 → s * (Real.exp s + 1) ≤ 4 * (Real.exp s - 1) := by
    intro s hs0 hs3
    have htaylor : 1 + s + s ^ 2 / 2 + s ^ 3 / 6 ≤ Real.exp s := by
      have h := Real.sum_le_exp_of_nonneg hs0 4
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hpoly : 0 ≤ (4 - s) * (1 + s + s ^ 2 / 2 + s ^ 3 / 6) - (4 + s) := by
      have hfac : (4 - s) * (1 + s + s ^ 2 / 2 + s ^ 3 / 6) - (4 + s) =
          (s / 6) * ((3 - s) * (s ^ 2 + 2 * s + 4) + 4 * s) := by ring
      rw [hfac]
      have h1 : 0 ≤ (3 - s) * (s ^ 2 + 2 * s + 4) := mul_nonneg (by linarith) (by nlinarith)
      have h2 : 0 ≤ s / 6 := by linarith
      nlinarith
    have h4s : 0 ≤ 4 - s := by linarith
    have hmul := mul_le_mul_of_nonneg_left htaylor h4s
    linarith
  -- Symmetrize both sums over edges (x, y)
  have hE : 2 * dirichlet K.P p ell ell =
      (1 / 2 : ℝ) * ∑ x, ∑ y, K.P x y * (p x + p y) * (Real.log (p x) - Real.log (p y)) ^ 2 := by
    have h1 : 2 * dirichlet K.P p ell ell =
        ∑ x, ∑ y, K.P x y * p x * (Real.log (p x) - Real.log (p y)) ^ 2 := by
      unfold dirichlet ell
      rw [← mul_assoc]; norm_num
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have hswap : ∑ x, ∑ y, K.P x y * p x * (Real.log (p x) - Real.log (p y)) ^ 2 =
        ∑ x, ∑ y, K.P x y * p y * (Real.log (p x) - Real.log (p y)) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [K.symm y x]; ring
    have h2 : 2 * (2 * dirichlet K.P p ell ell) =
        ∑ x, ∑ y, K.P x y * (p x + p y) * (Real.log (p x) - Real.log (p y)) ^ 2 := by
      calc 2 * (2 * dirichlet K.P p ell ell)
          = (2 * dirichlet K.P p ell ell) + (2 * dirichlet K.P p ell ell) := by ring
        _ = (∑ x, ∑ y, K.P x y * p x * (Real.log (p x) - Real.log (p y)) ^ 2) +
            (∑ x, ∑ y, K.P x y * p y * (Real.log (p x) - Real.log (p y)) ^ 2) := by
              rw [h1]; nth_rw 2 [hswap]
        _ = _ := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun y _ => by ring
    linarith
  have hHp : 4 * Hp =
      2 * ∑ x, ∑ y, K.P x y * (p x - p y) * (Real.log (p x) - Real.log (p y)) := by
    have h1 : Hp = ∑ x, ∑ y, K.P x y * p x * (Real.log (p x) - Real.log (p y)) := by
      dsimp only [Hp, genApply, ell]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    have hswap : ∑ x, ∑ y, K.P x y * p x * (Real.log (p x) - Real.log (p y)) =
        ∑ x, ∑ y, K.P x y * (-p y) * (Real.log (p x) - Real.log (p y)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [K.symm y x]; ring
    have h2 : 2 * Hp = ∑ x, ∑ y, K.P x y * (p x - p y) * (Real.log (p x) - Real.log (p y)) := by
      calc 2 * Hp = Hp + Hp := by ring
        _ = (∑ x, ∑ y, K.P x y * p x * (Real.log (p x) - Real.log (p y))) +
            (∑ x, ∑ y, K.P x y * (-p y) * (Real.log (p x) - Real.log (p y))) := by
              rw [h1]; nth_rw 2 [hswap]
        _ = _ := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun y _ => by ring
    linarith
  rw [hE, hHp]
  have hdiff : (1 / 2 : ℝ) * ∑ x, ∑ y, K.P x y * (p x + p y) * (Real.log (p x) - Real.log (p y)) ^ 2 -
      2 * ∑ x, ∑ y, K.P x y * (p x - p y) * (Real.log (p x) - Real.log (p y)) =
      (1 / 2 : ℝ) * ∑ x, ∑ y, K.P x y *
        ((p x + p y) * (Real.log (p x) - Real.log (p y)) ^ 2 -
          4 * (p x - p y) * (Real.log (p x) - Real.log (p y))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hdiff]
  refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_
  refine Finset.sum_nonpos fun x _ => Finset.sum_nonpos fun y _ => ?_
  by_cases hP0 : K.P x y = 0
  · simp [hP0]
  · refine mul_nonpos_of_nonneg_of_nonpos (K.nonneg x y) ?_
    have hbd := hratio x y hP0
    rw [Real.log_div (hpos x).ne' (hpos y).ne'] at hbd
    rcases le_total (p y) (p x) with hle | hle
    · set s := Real.log (p x) - Real.log (p y)
      have hs0 : 0 ≤ s := sub_nonneg.mpr (Real.log_le_log (hpos y) hle)
      have hs3 : s ≤ 3 := by rwa [abs_of_nonneg hs0] at hbd
      have hexp : p x = p y * Real.exp s := by
        dsimp only [s]; rw [Real.exp_sub, Real.exp_log (hpos x), Real.exp_log (hpos y)]
        field_simp [(hpos y).ne']
      have hsc := hscalar s hs0 hs3
      have hrew : (p x + p y) * s ^ 2 - 4 * (p x - p y) * s =
          p y * s * (s * (Real.exp s + 1) - 4 * (Real.exp s - 1)) := by
        rw [hexp]; ring
      rw [hrew]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hpos y).le hs0) (by linarith)
    · set s := Real.log (p y) - Real.log (p x)
      have hs0 : 0 ≤ s := sub_nonneg.mpr (Real.log_le_log (hpos x) hle)
      have hneg : Real.log (p x) - Real.log (p y) = -s := by dsimp only [s]; ring
      have hs3 : s ≤ 3 := by rw [hneg, abs_neg, abs_of_nonneg hs0] at hbd; exact hbd
      have hexp : p y = p x * Real.exp s := by
        dsimp only [s]; rw [Real.exp_sub, Real.exp_log (hpos y), Real.exp_log (hpos x)]
        field_simp [(hpos x).ne']
      have hsc := hscalar s hs0 hs3
      have hrew : (p x + p y) * (Real.log (p x) - Real.log (p y)) ^ 2 -
          4 * (p x - p y) * (Real.log (p x) - Real.log (p y)) =
          p x * s * (s * (Real.exp s + 1) - 4 * (Real.exp s - 1)) := by
        rw [hneg, hexp]; ring
      rw [hrew]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hpos x).le hs0) (by linarith)

/-- Helper: finite sums of continuous real functions on `Icc t₀ t`. -/
private lemma continuousOn_sum_finset' {ι : Type*} (s : Finset ι) (φ : ι → ℝ → ℝ) {S : Set ℝ}
    (hφ : ∀ a ∈ s, ContinuousOn (φ a) S) : ContinuousOn (fun r => ∑ a ∈ s, φ a r) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hfun : (fun r => ∑ b ∈ insert a s, φ b r) = fun r => φ a r + ∑ b ∈ s, φ b r := by
      funext r; exact Finset.sum_insert ha
    rw [hfun]
    exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hφ b (Finset.mem_insert_of_mem hb))

/-- **Sharp Local-KL Bihari Varentropy Bound (`varentropy_le_local_kl_bihari`)**:
For EVERY finite reversible Markov kernel `K`, origin `o`, and `0 < t₀ ≤ t` with `p_u > 0`:
`√V(p_t) ≤ √(V(p_{t₀}) + ∫_{t₀}^t max 0 (2 E_{p_u}(ℓ_u) - 4 H'(u)) du) + ∫_{t₀}^t √Var_{p_u}(R_u) du`.
Strictly sharpens `varentropy_le_entropy_prod_var`: in the smooth regime (where neighbor ratios
are `≤ e³`), the first integral vanishes identically, leaving `√V(p_t) ≤ √V(p_{t₀}) + ∫ √Var(R_u) du`! -/
theorem varentropy_le_local_kl_bihari (K : RevKernel V) (o : V) {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hpos : ∀ u ∈ Set.Icc t₀ t, ∀ x, 0 < K.heatKernel u o x) :
    let drift : ℝ → ℝ := fun u =>
      let p : V → ℝ := fun x => K.heatKernel u o x
      let ell : V → ℝ := fun x => -Real.log (p x)
      let Hp : ℝ := ∑ x, p x * genApply K.P ell x
      max 0 (2 * dirichlet K.P p ell ell - 4 * Hp)
    let varR : ℝ → ℝ := fun u =>
      let p : V → ℝ := fun x => K.heatKernel u o x
      let ell : V → ℝ := fun x => -Real.log (p x)
      let Hp : ℝ := ∑ x, p x * genApply K.P ell x
      let R : V → ℝ := fun x => localKLProd K.P p x
      ∑ x, p x * (R x - Hp) ^ 2
    Real.sqrt (varentropy (fun x => K.heatKernel t o x)) ≤
      Real.sqrt (varentropy (fun x => K.heatKernel t₀ o x) + ∫ u in t₀..t, drift u) +
        ∫ u in t₀..t, Real.sqrt (varR u) := by
  intro drift varR
  let Vfn : ℝ → ℝ := fun u => varentropy (fun x => K.heatKernel u o x)
  let V' : ℝ → ℝ := fun u =>
    let p : V → ℝ := fun x => K.heatKernel u o x
    let ell : V → ℝ := fun x => -Real.log (p x)
    let H : ℝ := ent p
    let Hp : ℝ := ∑ x, p x * genApply K.P ell x
    let R : V → ℝ := fun x => localKLProd K.P p x
    (2 * dirichlet K.P p ell ell - 4 * Hp) + 2 * ∑ x, p x * (ell x - H) * (R x - Hp)
  have hV_nn : ∀ u ∈ Set.Icc t₀ t, 0 ≤ Vfn u := fun u hu =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hpos u hu x).le (sq_nonneg _)
  have hderiv : ∀ u ∈ Set.Icc t₀ t, HasDerivAt Vfn (V' u) u := fun u hu =>
    varentropy_hasDerivAt_local_kl K o (hpos u hu)
  have hp_cont : ∀ x : V, ContinuousOn (fun u => K.heatKernel u o x) (Set.Icc t₀ t) :=
    fun x => (K.heatKernel_continuous o x).continuousOn
  have hell_cont : ∀ x : V, ContinuousOn (fun u => -Real.log (K.heatKernel u o x)) (Set.Icc t₀ t) :=
    fun x => ((hp_cont x).log fun u hu => (hpos u hu x).ne').neg
  have hLell_cont : ∀ x : V, ContinuousOn
      (fun u => genApply K.P (fun z => -Real.log (K.heatKernel u o z)) x) (Set.Icc t₀ t) := by
    intro x; unfold genApply
    exact continuousOn_sum_finset' Finset.univ _ fun y _ =>
      continuousOn_const.mul ((hell_cont y).sub (hell_cont x))
  have hLp_cont : ∀ x : V, ContinuousOn
      (fun u => genApply K.P (fun z => K.heatKernel u o z) x) (Set.Icc t₀ t) := by
    intro x; unfold genApply
    exact continuousOn_sum_finset' Finset.univ _ fun y _ =>
      continuousOn_const.mul ((hp_cont y).sub (hp_cont x))
  have hR_cont : ∀ x : V, ContinuousOn
      (fun u => localKLProd K.P (fun z => K.heatKernel u o z) x) (Set.Icc t₀ t) :=
    fun x => (hLell_cont x).add ((hLp_cont x).div (hp_cont x) fun u hu => (hpos u hu x).ne')
  have hHp_cont : ContinuousOn
      (fun u => ∑ x, K.heatKernel u o x *
        genApply K.P (fun z => -Real.log (K.heatKernel u o z)) x) (Set.Icc t₀ t) :=
    continuousOn_sum_finset' Finset.univ _ fun x _ => (hp_cont x).mul (hLell_cont x)
  have hA_cont : ContinuousOn drift (Set.Icc t₀ t) := by
    have hdir_cont : ContinuousOn
        (fun u => dirichlet K.P (fun x => K.heatKernel u o x)
          (fun x => -Real.log (K.heatKernel u o x)) (fun x => -Real.log (K.heatKernel u o x)))
        (Set.Icc t₀ t) := by
      unfold dirichlet
      refine continuousOn_const.mul (continuousOn_sum_finset' Finset.univ _ fun x _ =>
        continuousOn_sum_finset' Finset.univ _ fun y _ => ?_)
      exact (((hp_cont x).mul continuousOn_const).mul ((hell_cont y).sub (hell_cont x))).mul
        ((hell_cont y).sub (hell_cont x))
    have hraw : ContinuousOn (fun u =>
        2 * dirichlet K.P (fun x => K.heatKernel u o x)
          (fun x => -Real.log (K.heatKernel u o x)) (fun x => -Real.log (K.heatKernel u o x)) -
        4 * ∑ x, K.heatKernel u o x *
          genApply K.P (fun z => -Real.log (K.heatKernel u o z)) x) (Set.Icc t₀ t) :=
      (continuousOn_const.mul hdir_cont).sub (continuousOn_const.mul hHp_cont)
    have hdrift_eq : drift = fun u =>
        ((2 * dirichlet K.P (fun x => K.heatKernel u o x)
          (fun x => -Real.log (K.heatKernel u o x)) (fun x => -Real.log (K.heatKernel u o x)) -
          4 * ∑ x, K.heatKernel u o x *
            genApply K.P (fun z => -Real.log (K.heatKernel u o z)) x) +
         |2 * dirichlet K.P (fun x => K.heatKernel u o x)
          (fun x => -Real.log (K.heatKernel u o x)) (fun x => -Real.log (K.heatKernel u o x)) -
          4 * ∑ x, K.heatKernel u o x *
            genApply K.P (fun z => -Real.log (K.heatKernel u o z)) x|) / 2 := by
      funext u; dsimp only [drift]
      set y := 2 * dirichlet K.P (fun x => K.heatKernel u o x)
          (fun x => -Real.log (K.heatKernel u o x)) (fun x => -Real.log (K.heatKernel u o x)) -
          4 * ∑ x, K.heatKernel u o x *
            genApply K.P (fun z => -Real.log (K.heatKernel u o z)) x
      rcases le_total 0 y with h | h
      · rw [max_eq_right h, abs_of_nonneg h]; ring
      · rw [max_eq_left h, abs_of_nonpos h]; ring
    rw [hdrift_eq]
    exact (hraw.add hraw.abs).div_const 2
  have hB_cont : ContinuousOn (fun u => Real.sqrt (varR u)) (Set.Icc t₀ t) := by
    refine ContinuousOn.sqrt ?_
    exact continuousOn_sum_finset' Finset.univ _ fun x _ =>
      (hp_cont x).mul (((hR_cont x).sub hHp_cont).pow 2)
  have hineq : ∀ u ∈ Set.Icc t₀ t,
      V' u ≤ drift u + 2 * Real.sqrt (varR u) * Real.sqrt (Vfn u) := by
    intro u hu
    set p : V → ℝ := fun x => K.heatKernel u o x
    set ell : V → ℝ := fun x => -Real.log (p x)
    set H : ℝ := ent p
    set Hp : ℝ := ∑ x, p x * genApply K.P ell x
    set R : V → ℝ := fun x => localKLProd K.P p x
    have hvarR_nn : 0 ≤ varR u := Finset.sum_nonneg fun x _ => mul_nonneg (hpos u hu x).le (sq_nonneg _)
    have hcov_le : ∑ x, p x * (ell x - H) * (R x - Hp) ≤
        Real.sqrt (varR u) * Real.sqrt (Vfn u) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
        (fun x => Real.sqrt (p x) * (R x - Hp))
        (fun x => Real.sqrt (p x) * (ell x - H))
      have hlhs : ∑ x, (Real.sqrt (p x) * (R x - Hp)) * (Real.sqrt (p x) * (ell x - H)) =
          ∑ x, p x * (ell x - H) * (R x - Hp) :=
        Finset.sum_congr rfl fun x _ => by
          have hsq := Real.mul_self_sqrt (hpos u hu x).le
          calc (Real.sqrt (p x) * (R x - Hp)) * (Real.sqrt (p x) * (ell x - H))
              = (Real.sqrt (p x) * Real.sqrt (p x)) * (ell x - H) * (R x - Hp) := by ring
            _ = _ := by rw [hsq]
      have hr1 : ∑ x, (Real.sqrt (p x) * (R x - Hp)) ^ 2 = varR u :=
        Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (hpos u hu x).le]
      have hr2 : ∑ x, (Real.sqrt (p x) * (ell x - H)) ^ 2 = Vfn u :=
        Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (hpos u hu x).le]
      rw [hlhs, hr1, hr2] at hcs
      have hprod_nn : 0 ≤ Real.sqrt (varR u) * Real.sqrt (Vfn u) := by positivity
      have hsq_prod : (Real.sqrt (varR u) * Real.sqrt (Vfn u)) ^ 2 = varR u * Vfn u := by
        rw [mul_pow, Real.sq_sqrt hvarR_nn, Real.sq_sqrt (hV_nn u hu)]
      nlinarith
    have hmax : 2 * dirichlet K.P p ell ell - 4 * Hp ≤ drift u := le_max_right _ _
    dsimp only [V']
    linarith
  exact bihari_sqrt_bound ht hV_nn hderiv (fun u _ => le_max_left _ _)
    (fun _ _ => Real.sqrt_nonneg _) hA_cont hB_cont hineq

end LocalKLVarentropy

/-! ## 4. Exact Heat-Kernel Jensen-Gap Defect Cancellation & Rényi-2 `L¹` Concentration -/

section JensenGapAndRenyi2

/-- **Elementary Finite Rényi-2 `L¹` Surprisal Concentration (`l1_surprisal_le_renyi2_gap`)**:
For EVERY strictly positive probability distribution `μ` on a finite set `V`,
letting `H₁(μ) = -∑ μ log μ` and `H₂(μ) = -log (∑ μ²)`:
`∑ x, μ x * |-log (μ x) - H₁(μ)| ≤ 2 * (H₁(μ) - H₂(μ)) + 2 * exp (-1)`.
Paired with `l1_surprisal_to_tv_window`, any vertex-transitive expander sequence with
`H₁(p_t) - H₂(p_t) = o(log |V|)` at entropic mixing exhibits total-variation cutoff! -/
theorem l1_surprisal_le_renyi2_gap {V : Type*} [Fintype V] [DecidableEq V]
    {μ : V → ℝ} (hpos : ∀ x, 0 < μ x) (hsum : ∑ x, μ x = 1) :
    ∑ x, μ x * |-Real.log (μ x) - ent μ| ≤
      2 * (ent μ + Real.log (∑ x, (μ x) ^ 2)) + 2 * Real.exp (-1) := by
  set H : ℝ := ent μ
  set E : Finset V := Finset.univ.filter fun x => -Real.log (μ x) < H
  set q : ℝ := ∑ x ∈ E, μ x
  -- Since ∑ μ (ell - H) = 0, ∑ μ |ell - H| = 2 ∑_{x ∈ E} μ (H - ell)!
  have hmean0 : ∑ x, μ x * (-Real.log (μ x) - H) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    have hH : ∑ x, μ x * (-Real.log (μ x)) = H := by
      dsimp only [H]; unfold ent; simp [mul_neg, Finset.sum_neg_distrib]
    linarith
  have habs_eq : ∑ x, μ x * |-Real.log (μ x) - H| = 2 * ∑ x ∈ E, μ x * (H - (-Real.log (μ x))) := by
    have h1 : ∀ x : V, μ x * |-Real.log (μ x) - H| =
        μ x * (-Real.log (μ x) - H) +
          if x ∈ E then 2 * (μ x * (H - (-Real.log (μ x)))) else 0 := by
      intro x
      by_cases hx : x ∈ E
      · have hlt : -Real.log (μ x) < H := (Finset.mem_filter.mp hx).2
        simp only [hx, ↓reduceIte, abs_of_neg (show -Real.log (μ x) - H < 0 by linarith)]
        ring
      · have hge : H ≤ -Real.log (μ x) := by
          by_contra hlt; push Not at hlt
          exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩)
        simp only [hx, ↓reduceIte, abs_of_nonneg (show 0 ≤ -Real.log (μ x) - H by linarith)]
        ring
    simp_rw [h1, Finset.sum_add_distrib, hmean0, zero_add]
    rw [← Finset.sum_filter]
    have hfe : Finset.univ.filter (fun x => x ∈ E) = E := by ext x; simp
    rw [hfe, ← Finset.mul_sum]
  rw [habs_eq]
  have hrenyi_nn : 0 ≤ H + Real.log (∑ x, (μ x) ^ 2) := by
    -- By Jensen on log: ∑ μ x * log (μ x) ≤ log (∑ μ x ^ 2), i.e., -H ≤ log (∑ μ^2)
    have hS2_pos : 0 < ∑ x, (μ x) ^ 2 := by
      have hne : Nonempty V := by
        by_contra h
        rw [not_nonempty_iff] at h
        have h0 : ∑ x : V, μ x = 0 := by simp
        linarith
      obtain ⟨x₀⟩ := hne
      exact Finset.sum_pos (fun x _ => sq_pos_of_pos (hpos x)) ⟨x₀, Finset.mem_univ x₀⟩
    have hpt : ∀ x : V, μ x * Real.log (μ x / ∑ y, (μ y) ^ 2) ≤
        μ x * (μ x / ∑ y, (μ y) ^ 2 - 1) :=
      fun x => mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hpos x) hS2_pos)) (hpos x).le
    have hsum_le := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    have hlhs : ∑ x, μ x * Real.log (μ x / ∑ y, (μ y) ^ 2) =
        -H - Real.log (∑ y, (μ y) ^ 2) := by
      have hterm : ∀ x, μ x * Real.log (μ x / ∑ y, (μ y) ^ 2) =
          μ x * Real.log (μ x) - μ x * Real.log (∑ y, (μ y) ^ 2) :=
        fun x => by rw [Real.log_div (hpos x).ne' hS2_pos.ne']; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
      dsimp only [H]; unfold ent; ring
    have hrhs : ∑ x, μ x * (μ x / ∑ y, (μ y) ^ 2 - 1) = 0 := by
      have hterm : ∀ x, μ x * (μ x / ∑ y, (μ y) ^ 2 - 1) =
          (μ x) ^ 2 / (∑ y, (μ y) ^ 2) - μ x := fun x => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, div_self hS2_pos.ne', hsum, sub_self]
    linarith
  have hq_nn : 0 ≤ q := Finset.sum_nonneg fun x _ => (hpos x).le
  rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
  · have hE_empty : E = ∅ := by
      by_contra hne
      obtain ⟨x₀, hx₀⟩ := Finset.ne_empty_iff_nonempty.mp hne
      have hle := Finset.single_le_sum (fun x _ => (hpos x).le) hx₀
      have := hpos x₀
      dsimp only [q] at hq0; linarith
    rw [hE_empty, Finset.sum_empty, mul_zero]
    have : 0 < Real.exp (-1) := Real.exp_pos _
    linarith
  · -- q > 0: apply log_le_sub_one_of_pos on E!
    have hE_ne : E.Nonempty := by
      by_contra hnot; rw [Finset.not_nonempty_iff_eq_empty] at hnot
      dsimp only [q] at hq_pos; rw [hnot, Finset.sum_empty] at hq_pos; linarith
    set S_E : ℝ := ∑ x ∈ E, (μ x) ^ 2
    have hSE_pos : 0 < S_E := Finset.sum_pos (fun x _ => sq_pos_of_pos (hpos x)) hE_ne
    have hSE_le : S_E ≤ ∑ x : V, (μ x) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg (μ x)
    have hq_le1 : q ≤ 1 := by
      calc q = ∑ x ∈ E, μ x := rfl
        _ ≤ ∑ x : V, μ x := Finset.sum_le_univ_sum_of_nonneg fun x => (hpos x).le
        _ = 1 := hsum
    have hjensen_E : ∑ x ∈ E, μ x * Real.log (μ x) ≤ q * Real.log (S_E / q) := by
      have hpt : ∀ x ∈ E, μ x * Real.log (q * μ x / S_E) ≤ μ x * (q * μ x / S_E - 1) :=
        fun x _ => mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (mul_pos hq_pos (hpos x)) hSE_pos)) (hpos x).le
      have hsum_le := Finset.sum_le_sum hpt
      have hlhs : ∑ x ∈ E, μ x * Real.log (q * μ x / S_E) =
          (∑ x ∈ E, μ x * Real.log (μ x)) - q * Real.log (S_E / q) := by
        have hterm : ∀ x ∈ E, μ x * Real.log (q * μ x / S_E) =
            μ x * Real.log (μ x) - μ x * Real.log (S_E / q) := by
          intro x _
          rw [Real.log_div (mul_pos hq_pos (hpos x)).ne' hSE_pos.ne',
              Real.log_mul hq_pos.ne' (hpos x).ne',
              Real.log_div hSE_pos.ne' hq_pos.ne']
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hrhs : ∑ x ∈ E, μ x * (q * μ x / S_E - 1) = 0 := by
        have hterm : ∀ x ∈ E, μ x * (q * μ x / S_E - 1) =
            (q / S_E) * (μ x) ^ 2 - μ x := fun x _ => by ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
        change (q / S_E) * S_E - q = 0
        field_simp [hSE_pos.ne']; ring
      linarith
    have hqlog : -q * Real.log q ≤ Real.exp (-1) := by
      have hpos_arg : 0 < Real.exp (-1) / q := div_pos (Real.exp_pos _) hq_pos
      have hlog := Real.log_le_sub_one_of_pos hpos_arg
      rw [Real.log_div (Real.exp_pos _).ne' hq_pos.ne', Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hq_pos.le
      have hrhs : q * (Real.exp (-1) / q - 1) = Real.exp (-1) - q := by field_simp [hq_pos.ne']
      linarith
    have hrew_E : ∑ x ∈ E, μ x * (H - (-Real.log (μ x))) =
        q * H + ∑ x ∈ E, μ x * Real.log (μ x) := by
      have hterm : ∀ x ∈ E, μ x * (H - (-Real.log (μ x))) =
          μ x * H + μ x * Real.log (μ x) := fun x _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hlog_SE : Real.log (S_E / q) ≤ Real.log (∑ x, (μ x) ^ 2) - Real.log q := by
      rw [Real.log_div hSE_pos.ne' hq_pos.ne']
      linarith [Real.log_le_log hSE_pos hSE_le]
    have hmain : q * H + ∑ x ∈ E, μ x * Real.log (μ x) ≤
        q * (H + Real.log (∑ x, (μ x) ^ 2)) + (-q * Real.log q) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_SE hq_pos.le
      linarith
    have hq_mul : q * (H + Real.log (∑ x, (μ x) ^ 2)) ≤ H + Real.log (∑ x, (μ x) ^ 2) := by
      nlinarith
    rw [hrew_E]
    linarith

variable {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]

namespace CayleyWalk

/-- Right heat-kernel Jensen gap `J_s^R(x) := (P_s^R ℓ_t)(x) - ℓ_{t+s}(x)`. -/
def jensenGapR (W : CayleyWalk Γ) (t s : ℝ) (x : Γ) : ℝ :=
  W.rightKernel.applySemi s (fun z => -Real.log (W.rightKernel.heatKernel t 1 z)) x -
    (-Real.log (W.rightKernel.heatKernel (t + s) 1 x))

/-- Left heat-kernel Jensen gap `J_s^L(x) := (P_s^L ℓ_t)(x) - ℓ_{t+s}(x)`. -/
def jensenGapL (W : CayleyWalk Γ) (t s : ℝ) (x : Γ) : ℝ :=
  W.leftKernel.applySemi s (fun z => -Real.log (W.rightKernel.heatKernel t 1 z)) x -
    (-Real.log (W.rightKernel.heatKernel (t + s) 1 x))

/-- Helper: right and left semigroups both satisfy `P_s^R p_t = P_s^L p_t = p_{t+s}`. -/
private lemma applyRight_heat_eq (W : CayleyWalk Γ) (t s : ℝ) (x : Γ) :
    ∑ y, W.rightKernel.heatKernel s x y * W.rightKernel.heatKernel t 1 y =
      W.rightKernel.heatKernel (t + s) 1 x := by
  have hadd := congr_fun (congr_fun (W.rightKernel.heatKernel_add t s) 1) x
  rw [Matrix.mul_apply] at hadd
  rw [hadd]
  refine Finset.sum_congr rfl fun y _ => by rw [W.rightKernel.heatKernel_symm_apply s x y]; ring

private lemma applyLeft_heat_eq (W : CayleyWalk Γ) (t s : ℝ) (x : Γ) :
    ∑ y, W.leftKernel.heatKernel s x y * W.rightKernel.heatKernel t 1 y =
      W.rightKernel.heatKernel (t + s) 1 x := by
  have hadd := congr_fun (congr_fun (W.leftKernel.heatKernel_add t s) 1) x
  rw [Matrix.mul_apply] at hadd
  rw [← W.leftHeat_one_eq_rightHeat_one (t + s) x, hadd]
  refine Finset.sum_congr rfl fun y _ => by
    rw [W.leftHeat_one_eq_rightHeat_one t y, W.leftKernel.heatKernel_symm_apply s x y]; ring

/-- **Pointwise Non-Negativity of Right Heat-Kernel Jensen Gap (`jensenGapR_nonneg`)**:
For EVERY `t`, `s ≥ 0`, and `x ∈ Γ` (with `p_t > 0`, `p_{t+s} > 0`): `0 ≤ J_s^R(x)`. -/
theorem jensenGapR_nonneg (W : CayleyWalk Γ) {t s : ℝ} (hs : 0 ≤ s)
    (hpos_t : ∀ z, 0 < W.rightKernel.heatKernel t 1 z)
    (hpos_ts : ∀ z, 0 < W.rightKernel.heatKernel (t + s) 1 z) (x : Γ) :
    0 ≤ W.jensenGapR t s x := by
  unfold jensenGapR RevKernel.applySemi
  simp only [Matrix.mulVec, dotProduct]
  have hpt : ∀ y : Γ, W.rightKernel.heatKernel s x y *
      Real.log (W.rightKernel.heatKernel t 1 y / W.rightKernel.heatKernel (t + s) 1 x) ≤
      W.rightKernel.heatKernel s x y *
        (W.rightKernel.heatKernel t 1 y / W.rightKernel.heatKernel (t + s) 1 x - 1) :=
    fun y => mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hpos_t y) (hpos_ts x)))
      (W.rightKernel.heatKernel_nonneg hs x y)
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt y
  have hlhs : ∑ y, W.rightKernel.heatKernel s x y *
      Real.log (W.rightKernel.heatKernel t 1 y / W.rightKernel.heatKernel (t + s) 1 x) =
      -(∑ y, W.rightKernel.heatKernel s x y * -Real.log (W.rightKernel.heatKernel t 1 y)) -
        Real.log (W.rightKernel.heatKernel (t + s) 1 x) := by
    have hterm : ∀ y, W.rightKernel.heatKernel s x y *
        Real.log (W.rightKernel.heatKernel t 1 y / W.rightKernel.heatKernel (t + s) 1 x) =
        -(W.rightKernel.heatKernel s x y * -Real.log (W.rightKernel.heatKernel t 1 y)) -
          W.rightKernel.heatKernel s x y * Real.log (W.rightKernel.heatKernel (t + s) 1 x) :=
      fun y => by rw [Real.log_div (hpos_t y).ne' (hpos_ts x).ne']; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
      W.rightKernel.heatKernel_row_sum s x, one_mul]
  have hrhs : ∑ y, W.rightKernel.heatKernel s x y *
      (W.rightKernel.heatKernel t 1 y / W.rightKernel.heatKernel (t + s) 1 x - 1) = 0 := by
    have hterm : ∀ y, W.rightKernel.heatKernel s x y *
        (W.rightKernel.heatKernel t 1 y / W.rightKernel.heatKernel (t + s) 1 x - 1) =
        (W.rightKernel.heatKernel s x y * W.rightKernel.heatKernel t 1 y) /
          W.rightKernel.heatKernel (t + s) 1 x - W.rightKernel.heatKernel s x y :=
      fun y => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, W.applyRight_heat_eq t s x,
      div_self (hpos_ts x).ne', W.rightKernel.heatKernel_row_sum s x, sub_self]
  linarith

/-- **Pointwise Non-Negativity of Left Heat-Kernel Jensen Gap (`jensenGapL_nonneg`)**:
For EVERY `t`, `s ≥ 0`, and `x ∈ Γ` (with `p_t > 0`, `p_{t+s} > 0`): `0 ≤ J_s^L(x)`. -/
theorem jensenGapL_nonneg (W : CayleyWalk Γ) {t s : ℝ} (hs : 0 ≤ s)
    (hpos_t : ∀ z, 0 < W.rightKernel.heatKernel t 1 z)
    (hpos_ts : ∀ z, 0 < W.rightKernel.heatKernel (t + s) 1 z) (x : Γ) :
    0 ≤ W.jensenGapL t s x := by
  unfold jensenGapL RevKernel.applySemi
  simp only [Matrix.mulVec, dotProduct]
  have hpt : ∀ y : Γ, W.leftKernel.heatKernel s x y *
      Real.log (W.rightKernel.heatKernel t 1 y / W.rightKernel.heatKernel (t + s) 1 x) ≤
      W.leftKernel.heatKernel s x y *
        (W.rightKernel.heatKernel t 1 y / W.rightKernel.heatKernel (t + s) 1 x - 1) :=
    fun y => mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hpos_t y) (hpos_ts x)))
      (W.leftKernel.heatKernel_nonneg hs x y)
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt y
  have hlhs : ∑ y, W.leftKernel.heatKernel s x y *
      Real.log (W.rightKernel.heatKernel t 1 y / W.rightKernel.heatKernel (t + s) 1 x) =
      -(∑ y, W.leftKernel.heatKernel s x y * -Real.log (W.rightKernel.heatKernel t 1 y)) -
        Real.log (W.rightKernel.heatKernel (t + s) 1 x) := by
    have hterm : ∀ y, W.leftKernel.heatKernel s x y *
        Real.log (W.rightKernel.heatKernel t 1 y / W.rightKernel.heatKernel (t + s) 1 x) =
        -(W.leftKernel.heatKernel s x y * -Real.log (W.rightKernel.heatKernel t 1 y)) -
          W.leftKernel.heatKernel s x y * Real.log (W.rightKernel.heatKernel (t + s) 1 x) :=
      fun y => by rw [Real.log_div (hpos_t y).ne' (hpos_ts x).ne']; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
      W.leftKernel.heatKernel_row_sum s x, one_mul]
  have hrhs : ∑ y, W.leftKernel.heatKernel s x y *
      (W.rightKernel.heatKernel t 1 y / W.rightKernel.heatKernel (t + s) 1 x - 1) = 0 := by
    have hterm : ∀ y, W.leftKernel.heatKernel s x y *
        (W.rightKernel.heatKernel t 1 y / W.rightKernel.heatKernel (t + s) 1 x - 1) =
        (W.leftKernel.heatKernel s x y * W.rightKernel.heatKernel t 1 y) /
          W.rightKernel.heatKernel (t + s) 1 x - W.leftKernel.heatKernel s x y :=
      fun y => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, W.applyLeft_heat_eq t s x,
      div_self (hpos_ts x).ne', W.leftKernel.heatKernel_row_sum s x, sub_self]
  linarith

/-- **Exact Heat-Kernel Jensen-Gap Defect Cancellation (`inversion_defect_eq_jensen_gap_diff`)**:
`2 δ̃_s(x) = (P_s^R ℓ_t)(x) - (P_s^L ℓ_t)(x) = J_s^R(x) - J_s^L(x)`. -/
theorem inversion_defect_eq_jensen_gap_diff (W : CayleyWalk Γ) (t s : ℝ) (x : Γ) :
    W.rightKernel.applySemi s (fun z => -Real.log (W.rightKernel.heatKernel t 1 z)) x -
      W.leftKernel.applySemi s (fun z => -Real.log (W.rightKernel.heatKernel t 1 z)) x =
      W.jensenGapR t s x - W.jensenGapL t s x := by
  unfold jensenGapR jensenGapL; ring

/-- **Universal `s`-Independent Rényi-2 Gap Bound on Heat-Kernel Jensen Gaps & Inversion Defect
(`jensen_gap_mean_le_renyi_gap`)**:
For EVERY finite group `Γ`, symmetric step law `W`, and `0 ≤ s ≤ t` (with positive heat kernels):
1. `E_{p_{t-s}}[J_s^R] = E_{p_{t-s}}[J_s^L]`,
2. `E_{p_{t-s}}[|δ̃_s|] ≤ E_{p_{t-s}}[J_s^R] ≤ H(p_t) + log p_{2t}(1) = H₁(p_t) - H₂(p_t)`! -/
theorem jensen_gap_mean_le_renyi_gap (W : CayleyWalk Γ) {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hpos_t : ∀ z, 0 < W.rightKernel.heatKernel t 1 z)
    (hpos_ts : ∀ z, 0 < W.rightKernel.heatKernel (t + s) 1 z)
    (hpos_2t : 0 < W.rightKernel.heatKernel (2 * t) 1 1) :
    let ell : Γ → ℝ := fun z => -Real.log (W.rightKernel.heatKernel t 1 z)
    let dtil : Γ → ℝ := fun x =>
      (W.rightKernel.applySemi s ell x - W.leftKernel.applySemi s ell x) / 2
    (∑ x, W.rightKernel.heatKernel (t - s) 1 x * W.jensenGapR t s x =
      ∑ x, W.rightKernel.heatKernel (t - s) 1 x * W.jensenGapL t s x) ∧
    (∑ x, W.rightKernel.heatKernel (t - s) 1 x * |dtil x| ≤
      ∑ x, W.rightKernel.heatKernel (t - s) 1 x * W.jensenGapR t s x) ∧
    (∑ x, W.rightKernel.heatKernel (t - s) 1 x * W.jensenGapR t s x ≤
      ent (fun z => W.rightKernel.heatKernel t 1 z) + Real.log (W.rightKernel.heatKernel (2 * t) 1 1)) := by
  intro ell dtil
  have hmeanR : ∑ x, W.rightKernel.heatKernel (t - s) 1 x * W.rightKernel.applySemi s ell x =
      ent (fun z => W.rightKernel.heatKernel t 1 z) := by
    unfold RevKernel.applySemi
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hck : ∀ y : Γ, ∑ x, W.rightKernel.heatKernel (t - s) 1 x *
        (W.rightKernel.heatKernel s x y * ell y) = W.rightKernel.heatKernel t 1 y * ell y := by
      intro y
      have hadd := congr_fun (congr_fun (W.rightKernel.heatKernel_add (t - s) s) 1) y
      rw [sub_add_cancel, Matrix.mul_apply] at hadd
      calc ∑ x, W.rightKernel.heatKernel (t - s) 1 x * (W.rightKernel.heatKernel s x y * ell y)
          = (∑ x, W.rightKernel.heatKernel (t - s) 1 x * W.rightKernel.heatKernel s x y) * ell y := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
        _ = W.rightKernel.heatKernel t 1 y * ell y := by rw [← hadd]
    simp_rw [hck]; unfold ent ell; simp [mul_neg, Finset.sum_neg_distrib]
  have hmeanL : ∑ x, W.rightKernel.heatKernel (t - s) 1 x * W.leftKernel.applySemi s ell x =
      ent (fun z => W.rightKernel.heatKernel t 1 z) := by
    unfold RevKernel.applySemi
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hck : ∀ y : Γ, ∑ x, W.rightKernel.heatKernel (t - s) 1 x *
        (W.leftKernel.heatKernel s x y * ell y) = W.rightKernel.heatKernel t 1 y * ell y := by
      intro y
      have hadd := congr_fun (congr_fun (W.leftKernel.heatKernel_add (t - s) s) 1) y
      rw [sub_add_cancel, Matrix.mul_apply] at hadd
      calc ∑ x, W.rightKernel.heatKernel (t - s) 1 x * (W.leftKernel.heatKernel s x y * ell y)
          = (∑ x, W.leftKernel.heatKernel (t - s) 1 x * W.leftKernel.heatKernel s x y) * ell y := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => by
              rw [W.leftHeat_one_eq_rightHeat_one (t - s) x]; ring
        _ = W.leftKernel.heatKernel t 1 y * ell y := by rw [← hadd]
        _ = W.rightKernel.heatKernel t 1 y * ell y := by rw [W.leftHeat_one_eq_rightHeat_one t y]
    simp_rw [hck]; unfold ent ell; simp [mul_neg, Finset.sum_neg_distrib]
  have heq_mean : ∑ x, W.rightKernel.heatKernel (t - s) 1 x * W.jensenGapR t s x =
      ∑ x, W.rightKernel.heatKernel (t - s) 1 x * W.jensenGapL t s x := by
    unfold jensenGapR jensenGapL
    have hR : ∑ x, W.rightKernel.heatKernel (t - s) 1 x *
        (W.rightKernel.applySemi s ell x - -Real.log (W.rightKernel.heatKernel (t + s) 1 x)) =
        (∑ x, W.rightKernel.heatKernel (t - s) 1 x * W.rightKernel.applySemi s ell x) -
          ∑ x, W.rightKernel.heatKernel (t - s) 1 x * (-Real.log (W.rightKernel.heatKernel (t + s) 1 x)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => mul_sub _ _ _
    have hL : ∑ x, W.rightKernel.heatKernel (t - s) 1 x *
        (W.leftKernel.applySemi s ell x - -Real.log (W.rightKernel.heatKernel (t + s) 1 x)) =
        (∑ x, W.rightKernel.heatKernel (t - s) 1 x * W.leftKernel.applySemi s ell x) -
          ∑ x, W.rightKernel.heatKernel (t - s) 1 x * (-Real.log (W.rightKernel.heatKernel (t + s) 1 x)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => mul_sub _ _ _
    change ∑ x, W.rightKernel.heatKernel (t - s) 1 x *
        (W.rightKernel.applySemi s ell x - -Real.log (W.rightKernel.heatKernel (t + s) 1 x)) =
      ∑ x, W.rightKernel.heatKernel (t - s) 1 x *
        (W.leftKernel.applySemi s ell x - -Real.log (W.rightKernel.heatKernel (t + s) 1 x))
    rw [hR, hL, hmeanR, hmeanL]
  have hL1_le : ∑ x, W.rightKernel.heatKernel (t - s) 1 x * |dtil x| ≤
      ∑ x, W.rightKernel.heatKernel (t - s) 1 x * W.jensenGapR t s x := by
    have hpt : ∀ x, |dtil x| ≤ (W.jensenGapR t s x + W.jensenGapL t s x) / 2 := by
      intro x
      have hJR := W.jensenGapR_nonneg hs hpos_t hpos_ts x
      have hJL := W.jensenGapL_nonneg hs hpos_t hpos_ts x
      have hd : dtil x = (W.jensenGapR t s x - W.jensenGapL t s x) / 2 := by
        dsimp only [dtil]; rw [W.inversion_defect_eq_jensen_gap_diff t s x]
      rw [hd, abs_le]; constructor <;> linarith
    calc ∑ x, W.rightKernel.heatKernel (t - s) 1 x * |dtil x|
        ≤ ∑ x, W.rightKernel.heatKernel (t - s) 1 x *
            ((W.jensenGapR t s x + W.jensenGapL t s x) / 2) :=
          Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hpt x) (W.rightKernel.heatKernel_nonneg (by linarith) 1 x)
      _ = ((∑ x, W.rightKernel.heatKernel (t - s) 1 x * W.jensenGapR t s x) +
           (∑ x, W.rightKernel.heatKernel (t - s) 1 x * W.jensenGapL t s x)) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x, W.rightKernel.heatKernel (t - s) 1 x * W.jensenGapR t s x := by
          rw [heq_mean]; ring
  have hrenyi_le : ∑ x, W.rightKernel.heatKernel (t - s) 1 x * W.jensenGapR t s x ≤
      ent (fun z => W.rightKernel.heatKernel t 1 z) + Real.log (W.rightKernel.heatKernel (2 * t) 1 1) := by
    have hrew : ∑ x, W.rightKernel.heatKernel (t - s) 1 x * W.jensenGapR t s x =
        ent (fun z => W.rightKernel.heatKernel t 1 z) +
          ∑ x, W.rightKernel.heatKernel (t - s) 1 x * Real.log (W.rightKernel.heatKernel (t + s) 1 x) := by
      unfold jensenGapR
      have hterm : ∀ x, W.rightKernel.heatKernel (t - s) 1 x *
          (W.rightKernel.applySemi s ell x - -Real.log (W.rightKernel.heatKernel (t + s) 1 x)) =
          W.rightKernel.heatKernel (t - s) 1 x * W.rightKernel.applySemi s ell x +
            W.rightKernel.heatKernel (t - s) 1 x * Real.log (W.rightKernel.heatKernel (t + s) 1 x) :=
        fun x => by ring
      rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_add_distrib, hmeanR]
    rw [hrew]
    -- Jensen on log: ∑ p_{t-s}(x) log p_{t+s}(x) ≤ log (∑ p_{t-s}(x) p_{t+s}(x)) = log p_{2t}(1)!
    have hck2t : ∑ x, W.rightKernel.heatKernel (t - s) 1 x * W.rightKernel.heatKernel (t + s) 1 x =
        W.rightKernel.heatKernel (2 * t) 1 1 := by
      have hadd := congr_fun (congr_fun (W.rightKernel.heatKernel_add (t - s) (t + s)) 1) 1
      rw [Matrix.mul_apply] at hadd
      have htime : (t - s) + (t + s) = 2 * t := by ring
      rw [htime] at hadd
      rw [hadd]
      refine Finset.sum_congr rfl fun x _ => by rw [W.rightKernel.heatKernel_symm_apply (t + s) x 1]
    have hpt : ∀ x, W.rightKernel.heatKernel (t - s) 1 x *
        Real.log (W.rightKernel.heatKernel (t + s) 1 x / W.rightKernel.heatKernel (2 * t) 1 1) ≤
        W.rightKernel.heatKernel (t - s) 1 x *
          (W.rightKernel.heatKernel (t + s) 1 x / W.rightKernel.heatKernel (2 * t) 1 1 - 1) :=
      fun x => mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (hpos_ts x) hpos_2t))
        (W.rightKernel.heatKernel_nonneg (by linarith) 1 x)
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    have hlhs : ∑ x, W.rightKernel.heatKernel (t - s) 1 x *
        Real.log (W.rightKernel.heatKernel (t + s) 1 x / W.rightKernel.heatKernel (2 * t) 1 1) =
        (∑ x, W.rightKernel.heatKernel (t - s) 1 x * Real.log (W.rightKernel.heatKernel (t + s) 1 x)) -
          Real.log (W.rightKernel.heatKernel (2 * t) 1 1) := by
      have hterm : ∀ x, W.rightKernel.heatKernel (t - s) 1 x *
          Real.log (W.rightKernel.heatKernel (t + s) 1 x / W.rightKernel.heatKernel (2 * t) 1 1) =
          W.rightKernel.heatKernel (t - s) 1 x * Real.log (W.rightKernel.heatKernel (t + s) 1 x) -
            W.rightKernel.heatKernel (t - s) 1 x * Real.log (W.rightKernel.heatKernel (2 * t) 1 1) :=
        fun x => by rw [Real.log_div (hpos_ts x).ne' hpos_2t.ne']; ring
      rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_sub_distrib, ← Finset.sum_mul,
        W.rightKernel.heatKernel_row_sum (t - s) 1, one_mul]
    have hrhs : ∑ x, W.rightKernel.heatKernel (t - s) 1 x *
        (W.rightKernel.heatKernel (t + s) 1 x / W.rightKernel.heatKernel (2 * t) 1 1 - 1) = 0 := by
      have hterm : ∀ x, W.rightKernel.heatKernel (t - s) 1 x *
          (W.rightKernel.heatKernel (t + s) 1 x / W.rightKernel.heatKernel (2 * t) 1 1 - 1) =
          (W.rightKernel.heatKernel (t - s) 1 x * W.rightKernel.heatKernel (t + s) 1 x) /
            W.rightKernel.heatKernel (2 * t) 1 1 - W.rightKernel.heatKernel (t - s) 1 x :=
        fun x => by ring
      rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_sub_distrib, ← Finset.sum_div,
        hck2t, div_self hpos_2t.ne', W.rightKernel.heatKernel_row_sum (t - s) 1, sub_self]
    linarith
  exact ⟨heq_mean, hL1_le, hrenyi_le⟩

end CayleyWalk

end JensenGapAndRenyi2

end ExpanderCutoff
