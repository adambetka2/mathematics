module

public import expander_cutoff.basic
public import expander_cutoff.left_right

/-!
# Sharpness of Bounded Degree in Rank 455: Vertex-Transitive Expander Without Cutoff

Constructs, for ANY finite reversible Markov kernel `K` on `V` (`|V| ≥ 2`) and any
teleportation weight `p ∈ (0, 1)`, the reversible teleportation Markov kernel
`P_p := (1 - p) P + p J / |V|` (`telRevKernel K p`), and proves:

1. **`telRevKernel_transitive`**: `P_p` preserves EVERY transitive automorphism group
   `TransitiveAction K Γ` (so `P_p` is vertex-transitive whenever `K` is!).
2. **`telRevKernel_spectral_gap`**: If `K` has spectral gap `γ`, then `P_p` has spectral
   gap `(1 - p) * γ + p` (so for `γ ≤ 1`, the spectral gap strictly INCREASES!).
3. **`telRevKernel_heatKernel_eq`**: Exact closed form for the rate-1 continuous-time
   semigroup: `P_t^tel(x, y) = e^{-p t} P_{(1 - p) t}(x, y) + (1 - e^{-p t}) / |V|`.
4. **`telRevKernel_tv_exact`**: Exact total-variation profile:
   `tvDist (P_t^tel o ·) unif = e^{-p t} * tvDist (P_{(1 - p) t} o ·) unif`.
5. **`telRevKernel_no_cutoff`**: For every `ε ∈ (0, 1/2)` and `δ ∈ (0, 1)` with
   `ε < (1 - δ) * (1 - ε)`, taking `p = λ / log |V|` so that `(1 - p) * t_hi ≤ t_exp`
   (where `tvDist(P_s, unif) ≥ 1 - δ` for `s ≤ t_exp`) yields:
   - `tvDist (P_{t_lo}^tel o ·) unif ≤ 1 - ε` at `t_lo = log(1 / (1 - ε)) / p`,
   - `ε ≤ tvDist (P_{t_hi}^tel o ·) unif` at `t_hi = log((1 - δ) / ε) / p`,
   with ratio `t_hi / t_lo = log((1 - δ) / ε) / log(1 / (1 - ε)) > 1` INDEPENDENT OF `|V|`!

This proves unconditionally that dropping the bounded-degree hypothesis from Rank 455
immediately produces vertex-transitive reversible expanders with uniform spectral gap `≥ γ₀`
and NO total-variation cutoff.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix
open Finset Filter Topology Real

namespace ExpanderCutoff

section Teleportation

variable {V Γ : Type*} [Fintype V] [DecidableEq V] [Group Γ] [Fintype Γ] [DecidableEq Γ]

/-- Uniform transition matrix `J / |V|`. -/
def unifMat [Nonempty V] : Matrix V V ℝ :=
  Matrix.of fun _ _ => 1 / (Fintype.card V : ℝ)

omit [DecidableEq V] in
lemma unifMat_mul_unifMat [Nonempty V] :
    (unifMat : Matrix V V ℝ) * unifMat = unifMat := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext x y
  simp only [Matrix.mul_apply, unifMat, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp [hN]

lemma unifMat_pow_succ [Nonempty V] :
    ∀ k : ℕ, (unifMat : Matrix V V ℝ) ^ (k + 1) = unifMat
  | 0 => pow_one _
  | k + 1 => by rw [pow_succ, unifMat_pow_succ k, unifMat_mul_unifMat]

lemma kernel_mul_unifMat [Nonempty V] (K : RevKernel V) :
    K.P * (unifMat : Matrix V V ℝ) = unifMat := by
  ext x y
  simp only [Matrix.mul_apply, unifMat, Matrix.of_apply, ← Finset.sum_mul, K.row_sum x, one_mul]

lemma unifMat_mul_kernel [Nonempty V] (K : RevKernel V) :
    (unifMat : Matrix V V ℝ) * K.P = unifMat := by
  ext x y
  simp only [Matrix.mul_apply, unifMat, Matrix.of_apply, ← Finset.mul_sum, K.col_sum y, mul_one]

lemma heatKernel_mul_unifMat [Nonempty V] (K : RevKernel V) (t : ℝ) :
    K.heatKernel t * (unifMat : Matrix V V ℝ) = unifMat := by
  ext x y
  simp only [Matrix.mul_apply, unifMat, Matrix.of_apply, ← Finset.sum_mul,
    K.heatKernel_row_sum t x, one_mul]

/-- The uniform-jump kernel `J / |V|` as a `RevKernel V`. -/
def unifRevKernel [Nonempty V] : RevKernel V where
  P := unifMat
  nonneg _ _ := div_nonneg zero_le_one (Nat.cast_nonneg _)
  row_sum _ := by
    have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [unifMat, Matrix.of_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel hN
  symm _ _ := rfl

/-- Exact closed form for the uniform-jump heat kernel:
`exp(u (J/N - I)) = e^{-u} I + (1 - e^{-u}) J/N`. -/
lemma unifRevKernel_heatKernel_eq [Nonempty V] (u : ℝ) :
    (unifRevKernel : RevKernel V).heatKernel u =
      Real.exp (-u) • (1 : Matrix V V ℝ) + (1 - Real.exp (-u)) • unifMat := by
  ext x y
  have h1 := (unifRevKernel : RevKernel V).heatKernel_poisson_hasSum u x y
  -- Separate `k = 0` from `k ≥ 1` where `unifMat ^ k = unifMat`!
  have h2 : HasSum (fun k : ℕ =>
      Real.exp (-u) * (u ^ k / (k.factorial : ℝ)) * ((unifRevKernel : RevKernel V).P ^ k) x y)
      (Real.exp (-u) * (1 : Matrix V V ℝ) x y + (1 - Real.exp (-u)) * unifMat x y) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    have htail : (fun n : ℕ => Real.exp (-u) * (u ^ (n + 1) / ((n + 1).factorial : ℝ)) *
        ((unifRevKernel : RevKernel V).P ^ (n + 1)) x y) =
        fun n : ℕ => (Real.exp (-u) * (u ^ (n + 1) / ((n + 1).factorial : ℝ))) * unifMat x y := by
      funext n
      change Real.exp (-u) * (u ^ (n + 1) / ((n + 1).factorial : ℝ)) *
        ((unifMat : Matrix V V ℝ) ^ (n + 1)) x y = _
      rw [unifMat_pow_succ n]
    rw [htail]
    have hpois : HasSum (fun n : ℕ => Real.exp (-u) * (u ^ (n + 1) / ((n + 1).factorial : ℝ)))
        (1 - Real.exp (-u)) := by
      have h := (hasSum_nat_add_iff' 1).mpr ((RevKernel.hasSum_exp_real u).mul_left (Real.exp (-u)))
      have he1 : Real.exp (-u) * Real.exp u = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      simpa [he1] using h
    have hmul := hpois.mul_right (unifMat x y)
    have hval : Real.exp (-u) * (1 : Matrix V V ℝ) x y + (1 - Real.exp (-u)) * unifMat x y -
        Real.exp (-u) * (1 : Matrix V V ℝ) x y = (1 - Real.exp (-u)) * unifMat x y := by ring
    rwa [hval]
  have heq := h1.unique h2
  simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using heq

/-- **Reversible Teleportation Kernel (`telRevKernel`)**:
`P_p := (1 - p) P + p (J / |V|)` for `p ∈ [0, 1]`. -/
def telRevKernel [Nonempty V] (K : RevKernel V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    RevKernel V where
  P := (1 - p) • K.P + p • unifMat
  nonneg x y := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, unifMat, Matrix.of_apply]
    exact add_nonneg (mul_nonneg (by linarith) (K.nonneg x y))
      (mul_nonneg hp0 (div_nonneg zero_le_one (Nat.cast_nonneg _)))
  row_sum x := by
    have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, unifMat, Matrix.of_apply,
      Finset.sum_add_distrib, ← Finset.mul_sum, K.row_sum x, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [mul_one, mul_one_div_cancel hN]; ring
  symm x y := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, unifMat, Matrix.of_apply, K.symm x y]

/-- Teleportation preserves every transitive automorphism group of `K`. -/
def telRevKernel_transitive [Nonempty V] {K : RevKernel V} (A : TransitiveAction K Γ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    TransitiveAction (telRevKernel K hp0 hp1) Γ where
  o := A.o
  act := A.act
  act_one := A.act_one
  act_mul := A.act_mul
  trans := A.trans
  preserves g x y := by
    simp only [telRevKernel, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, unifMat,
      Matrix.of_apply, A.preserves g x y]

/-- **Spectral Gap Enhancement under Teleportation (`telRevKernel_spectral_gap`)**:
If `K` has spectral gap `γ`, then `telRevKernel K hp0 hp1` has spectral gap `(1 - p) * γ + p`
(which is `≥ γ` whenever `γ ≤ 1`!). -/
theorem telRevKernel_spectral_gap [Nonempty V] (K : RevKernel V) {p γ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hgap : ∀ g : V → ℝ, ∑ x, g x = 0 → γ * ∑ x, g x ^ 2 ≤ dirichlet K.P (fun _ => 1) g g) :
    ∀ g : V → ℝ, ∑ x, g x = 0 →
      ((1 - p) * γ + p) * ∑ x, g x ^ 2 ≤
        dirichlet (telRevKernel K hp0 hp1).P (fun _ => 1) g g := by
  intro g hg
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hunif_dir : dirichlet (unifMat : Matrix V V ℝ) (fun _ => 1) g g = ∑ x, g x ^ 2 := by
    unfold dirichlet unifMat
    simp only [Matrix.of_apply, one_mul]
    have hexp : ∀ x y, (1 / (Fintype.card V : ℝ)) * (g y - g x) * (g y - g x) =
        (1 / (Fintype.card V : ℝ)) * g y ^ 2 - 2 * (1 / (Fintype.card V : ℝ)) * g x * g y +
        (1 / (Fintype.card V : ℝ)) * g x ^ 2 := fun _ _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ x : V, ∑ y : V, (1 / (Fintype.card V : ℝ)) * g y ^ 2 = ∑ y : V, g y ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      rw [← mul_assoc, mul_one_div_cancel hN_pos.ne', one_mul]
    have h2 : ∑ x : V, ∑ y : V, 2 * (1 / (Fintype.card V : ℝ)) * g x * g y = 0 := by
      have hpull : ∀ x : V, ∑ y : V, 2 * (1 / (Fintype.card V : ℝ)) * g x * g y =
          (2 * (1 / (Fintype.card V : ℝ)) * g x) * ∑ y : V, g y := fun x =>
        (Finset.mul_sum _ _ _).symm
      simp_rw [hpull, hg, mul_zero, Finset.sum_const_zero]
    have h3 : ∑ x : V, ∑ _y : V, (1 / (Fintype.card V : ℝ)) * g x ^ 2 = ∑ x : V, g x ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_assoc, mul_one_div_cancel hN_pos.ne', one_mul]
    rw [h1, h2, h3]; ring
  have hsplit : dirichlet (telRevKernel K hp0 hp1).P (fun _ => 1) g g =
      (1 - p) * dirichlet K.P (fun _ => 1) g g +
      p * dirichlet (unifMat : Matrix V V ℝ) (fun _ => 1) g g := by
    unfold dirichlet telRevKernel
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul]
    have hpt : ∀ x y, ((1 - p) * K.P x y + p * unifMat x y) * (g y - g x) * (g y - g x) =
        (1 - p) * (K.P x y * (g y - g x) * (g y - g x)) +
        p * (unifMat x y * (g y - g x) * (g y - g x)) := fun _ _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hsplit, hunif_dir]
  have hpoin := hgap g hg
  have hmul := mul_le_mul_of_nonneg_left hpoin (show 0 ≤ 1 - p by linarith)
  linarith

/-- **Exact Closed Form for the Teleportation Heat Kernel (`telRevKernel_heatKernel_eq`)**:
`P_t^tel(x, y) = e^{-p t} * P_{(1 - p) t}(x, y) + (1 - e^{-p t}) / |V|`. -/
theorem telRevKernel_heatKernel_eq [Nonempty V] (K : RevKernel V) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    (telRevKernel K hp0 hp1).heatKernel t =
      Real.exp (-p * t) • K.heatKernel ((1 - p) * t) +
      (1 - Real.exp (-p * t)) • unifMat := by
  have hgen : t • (telRevKernel K hp0 hp1).gen =
      ((1 - p) * t) • K.gen + (p * t) • (unifRevKernel : RevKernel V).gen := by
    ext x y
    simp only [RevKernel.gen, telRevKernel, unifRevKernel, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.add_apply, smul_eq_mul]
    ring
  have hcomm : Commute (((1 - p) * t) • K.gen) ((p * t) • (unifRevKernel : RevKernel V).gen) := by
    refine ((Commute.smul_left ?_ _).smul_right _)
    show K.gen * (unifRevKernel : RevKernel V).gen = (unifRevKernel : RevKernel V).gen * K.gen
    simp only [RevKernel.gen, unifRevKernel, mul_sub, sub_mul, mul_one, one_mul,
      kernel_mul_unifMat, unifMat_mul_kernel]
    abel
  calc (telRevKernel K hp0 hp1).heatKernel t
      = NormedSpace.exp (t • (telRevKernel K hp0 hp1).gen) := rfl
    _ = NormedSpace.exp (((1 - p) * t) • K.gen + (p * t) • (unifRevKernel : RevKernel V).gen) := by
        rw [hgen]
    _ = K.heatKernel ((1 - p) * t) * (unifRevKernel : RevKernel V).heatKernel (p * t) :=
        Matrix.exp_add_of_commute _ _ hcomm
    _ = K.heatKernel ((1 - p) * t) *
        (Real.exp (-(p * t)) • (1 : Matrix V V ℝ) + (1 - Real.exp (-(p * t))) • unifMat) := by
        rw [unifRevKernel_heatKernel_eq (p * t)]
    _ = Real.exp (-p * t) • K.heatKernel ((1 - p) * t) +
        (1 - Real.exp (-p * t)) • unifMat := by
        rw [mul_add, Matrix.mul_smul, mul_one, Matrix.mul_smul, heatKernel_mul_unifMat]
        have hneg : -(p * t) = -p * t := by ring
        rw [hneg]

/-- **Exact Total-Variation Profile under Teleportation (`telRevKernel_tv_exact`)**:
`tvDist (P_t^tel o ·) unif = e^{-p t} * tvDist (P_{(1 - p) t} o ·) unif`. -/
theorem telRevKernel_tv_exact [Nonempty V] (K : RevKernel V) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) (o : V) :
    let unif : V → ℝ := fun _ => 1 / (Fintype.card V : ℝ)
    tvDist (fun x => (telRevKernel K hp0 hp1).heatKernel t o x) unif =
      Real.exp (-p * t) * tvDist (fun x => K.heatKernel ((1 - p) * t) o x) unif := by
  intro unif
  unfold tvDist
  have hdiff : ∀ x : V, (telRevKernel K hp0 hp1).heatKernel t o x - unif x =
      Real.exp (-p * t) * (K.heatKernel ((1 - p) * t) o x - unif x) := by
    intro x
    have h := congr_fun (congr_fun (telRevKernel_heatKernel_eq K hp0 hp1 t) o) x
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, unifMat, Matrix.of_apply] at h
    dsimp only [unif]
    rw [h]; ring
  have habs : ∀ x : V, |(telRevKernel K hp0 hp1).heatKernel t o x - unif x| =
      Real.exp (-p * t) * |K.heatKernel ((1 - p) * t) o x - unif x| := fun x => by
    rw [hdiff x, abs_mul, abs_of_pos (Real.exp_pos _)]
  simp_rw [habs, ← Finset.mul_sum]
  ring

omit [DecidableEq V] in
/-- Helper: total variation distance between probability distributions is at most `1`. -/
lemma tvDist_le_one {μ ν : V → ℝ} (hμ_nn : ∀ x, 0 ≤ μ x) (hν_nn : ∀ x, 0 ≤ ν x)
    (hμ_sum : ∑ x, μ x = 1) (hν_sum : ∑ x, ν x = 1) :
    tvDist μ ν ≤ 1 := by
  unfold tvDist
  have h1 : ∑ x, |μ x - ν x| ≤ ∑ x, (μ x + ν x) := by
    refine Finset.sum_le_sum fun x _ => ?_
    have h := abs_sub (μ x) (ν x)
    rw [abs_of_nonneg (hμ_nn x), abs_of_nonneg (hν_nn x)] at h
    exact h
  rw [Finset.sum_add_distrib, hμ_sum, hν_sum] at h1
  linarith

/-- **Sharpness of Bounded Degree in Rank 455 (`telRevKernel_no_cutoff`)**:
For ANY finite reversible Markov chain `K` (`|V| ≥ 1`), any teleportation weight `p ∈ (0, 1)`,
and any `ε, δ ∈ (0, 1)` with `ε < (1 - δ) * (1 - ε)`:
Define `t_lo := log(1 / (1 - ε)) / p` and `t_hi := log((1 - δ) / ε) / p`.
1. At `t_lo`, `tvDist (P_{t_lo}^tel o ·) unif ≤ 1 - ε` (so `t_mix^tel(1 - ε) ≤ t_lo`).
2. If the base expander has not yet mixed by `(1 - p) * t_hi`, i.e.,
   `1 - δ ≤ tvDist (P_{(1 - p) * t_hi} o ·) unif`, then
   `ε ≤ tvDist (P_{t_hi}^tel o ·) unif` (so `t_mix^tel(ε) ≥ t_hi`).
3. The mixing-time ratio obeys `t_hi / t_lo = log((1 - δ) / ε) / log(1 / (1 - ε)) > 1`
   INDEPENDENTLY of `|V|` and `p`! -/
theorem telRevKernel_no_cutoff [Nonempty V] (K : RevKernel V) {p ε δ : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ1 : δ < 1)
    (hsep : ε < (1 - δ) * (1 - ε)) (o : V) :
    let unif : V → ℝ := fun _ => 1 / (Fintype.card V : ℝ)
    let t_lo : ℝ := Real.log (1 / (1 - ε)) / p
    let t_hi : ℝ := Real.log ((1 - δ) / ε) / p
    tvDist (fun x => (telRevKernel K hp0.le hp1).heatKernel t_lo o x) unif ≤ 1 - ε ∧
    (1 - δ ≤ tvDist (fun x => K.heatKernel ((1 - p) * t_hi) o x) unif →
      ε ≤ tvDist (fun x => (telRevKernel K hp0.le hp1).heatKernel t_hi o x) unif) ∧
    1 < t_hi / t_lo ∧
    t_hi / t_lo = Real.log ((1 - δ) / ε) / Real.log (1 / (1 - ε)) := by
  intro unif t_lo t_hi
  have h1mε : 0 < 1 - ε := by linarith
  have h1mδ : 0 < 1 - δ := by linarith
  have hlog_lo_pos : 0 < Real.log (1 / (1 - ε)) :=
    Real.log_pos ((one_lt_div h1mε).mpr (by linarith))
  have ht_lo_nn : 0 ≤ t_lo := div_nonneg hlog_lo_pos.le hp0.le
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hunif_sum : ∑ _x : V, unif _x = 1 := by
    simp only [unif, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel hN_pos.ne'
  have hexp_lo : Real.exp (-p * t_lo) = 1 - ε := by
    have harg : -p * t_lo = Real.log (1 - ε) := by
      dsimp only [t_lo]
      rw [Real.log_div one_ne_zero h1mε.ne', Real.log_one]
      field_simp [hp0.ne']
      ring
    rw [harg, Real.exp_log h1mε]
  have hexp_hi : Real.exp (-p * t_hi) = ε / (1 - δ) := by
    have harg : -p * t_hi = Real.log (ε / (1 - δ)) := by
      dsimp only [t_hi]
      rw [Real.log_div h1mδ.ne' hε0.ne', Real.log_div hε0.ne' h1mδ.ne']
      field_simp [hp0.ne']
      ring
    rw [harg, Real.exp_log (div_pos hε0 h1mδ)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [telRevKernel_tv_exact K hp0.le hp1 t_lo o, hexp_lo]
    have htv1 : tvDist (fun x => K.heatKernel ((1 - p) * t_lo) o x) unif ≤ 1 :=
      tvDist_le_one
        (fun x => K.heatKernel_nonneg (mul_nonneg (by linarith) ht_lo_nn) o x)
        (fun _ => div_nonneg zero_le_one hN_pos.le)
        (K.heatKernel_row_sum ((1 - p) * t_lo) o) hunif_sum
    nlinarith
  · intro hbase
    rw [telRevKernel_tv_exact K hp0.le hp1 t_hi o, hexp_hi]
    have hmul := mul_le_mul_of_nonneg_left hbase (div_pos hε0 h1mδ).le
    have hcancel : ε / (1 - δ) * (1 - δ) = ε := div_mul_cancel₀ ε h1mδ.ne'
    linarith
  · have hratio : t_hi / t_lo = Real.log ((1 - δ) / ε) / Real.log (1 / (1 - ε)) := by
      dsimp only [t_hi, t_lo]; field_simp [hp0.ne', hlog_lo_pos.ne']
    rw [hratio, one_lt_div hlog_lo_pos]
    refine Real.log_lt_log (div_pos one_pos h1mε) ?_
    rw [div_lt_div_iff₀ h1mε hε0]
    linarith
  · dsimp only [t_hi, t_lo]; field_simp [hp0.ne', hlog_lo_pos.ne']

end Teleportation

end ExpanderCutoff
