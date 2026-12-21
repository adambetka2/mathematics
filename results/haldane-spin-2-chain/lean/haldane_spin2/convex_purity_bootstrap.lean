module

public import gromov.quantum.thermal
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exact Hölder Log-Convexity & Post-Squaring Space-Time Purity Bootstrap
## (1+1D Non-Self-Dual Spin Chains & 4D Yang–Mills Transfer Upgrade)

Establishes three strictly stronger space-time purity bootstrap mechanisms, unified across
**1+1D non-self-dual reflection-positive quantum spin chains** (Spin-1, Spin-2 Heisenberg,
and the 100%-stoquastic, 100%-reflection-positive Spin-2 Large-`D`/XXZ bridge `H^(2)(J_z, D)`)
and **3+1D symmetric lattice gauge theories** (`Gromov.Quantum.Thermal.Tori`):

1. **Exact Transfer-Trace Hölder Log-Convexity (`transfer_trace_log_convex`) & Ground-State
   Energy Concavity**: from positive transfer spectra alone (ZERO extra hypotheses beyond
   `Tori`), `t ↦ Z(t)` is convex, hence the leading log-eigenvalue `a ↦ c(a)` is convex
   (equivalently `L ↦ E₀(L)` is concave on even chain lengths `L`).
2. **Convexity-Sharpened Spatial Extension (`tori_convex_slice_grow`, `dual_space_grow`,
   `dual_time_grow`)**: exact cancellation of the `(A - P) X(t, t)` diagonal terms sharpens
   `Slice.grow` (`(P - t) X(A, t) ≤ A X(P, t)`) to `(P - t) X(A, t) ≤ (A - t) X(P, t)` in
   symmetric `(d+1)`-D, and gives `(L₂ - L₁) X_τ(L₃, β) ≤ (L₃ - L₁) X_τ(L₂, β) + (L₃ - L₂) X_x(L₁, β)`
   in non-self-dual 1+1D!
3. **Post-Squaring Reversal ("Power-First, Grow-Second") & Exact Purity-Defect Inversion
   (`purity_defect_invert`, `dual_post_squaring_bootstrap_32`, `tori_post_squaring_criterion_32`)**:
   - In **1+1D non-self-dual spin chains**: boosts the contraction threshold from `0.0140`
     (pre-squaring `Slice.grow`) to **`1/9 ≈ 0.111`** (`r = 3, s = 2`, 8× gain) and
     **`1/7 ≈ 0.143`** (`r = 4, s = 2`, 10× gain), while collapsing the entire continuous-`β`
     spatial window to the single ground-state Casimir difference `E₀(2 L₀) - 2 E₀(L₀)`
     (`casimir_spatial_window_bound`).
   - In **4D Yang–Mills (`Gromov.Quantum.Thermal.Tori`)**: on the **exact same `(3t)³ × t` box**
     with **ZERO extra hypotheses**, relaxes the required two-box defect from `Ψ ≤ 1/1000`
     (`thermal.lean`) to **`Ψ ≤ 1/35`** (**28.57× larger threshold!**), and at the original
     `Ψ ≤ 1/1000` input strengthens the certified energy gap from `log(125/98)/τ ≈ 0.243/τ`
     to **`log(1000/34)/τ ≈ 3.381/τ`** (**13.9× stronger mass gap!**).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Filter Topology Real Set

namespace HaldaneSpin2.ConvexPurityBootstrap

/-! ## 1. Universal Transfer-Trace Log-Convexity, Power Bound & Exact Purity Inversion -/

section UniversalTransfer

/-- Elementary inequality `e^x - 1 ≤ x / (1 - x)` for `x < 1`. -/
lemma exp_sub_one_le_div {x : ℝ} (hx1 : x < 1) :
    exp x - 1 ≤ x / (1 - x) := by
  have h1 : 1 - x ≤ exp (-x) := by linarith [add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := sub_pos.mpr hx1
  have hmul : (1 - x) * exp x ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 (exp_pos x).le
    rw [exp_neg, inv_mul_cancel₀ (exp_pos x).ne'] at this
    exact this
  rw [le_div_iff₀ hpos]
  nlinarith

/-- Elementary inequality `log (1 + u) ≤ u` for `0 ≤ u`. -/
lemma log_one_add_le {u : ℝ} (hu : 0 ≤ u) : log (1 + u) ≤ u := by
  have h1 : 0 < 1 + u := by linarith
  calc log (1 + u) ≤ log (exp u) := log_le_log h1 (by linarith [add_one_le_exp u])
    _ = u := log_exp u

/-- **Exact Hölder Log-Convexity of Any Positive Transfer Trace (`transfer_trace_log_convex`)**:
If `r i ∈ [0, 1]` and `HasSum (fun i => r i ^ t) (exp (Z t - t * c) - 1)` for integers
`1 ≤ t₁ < t₂ < t₃`, then `t ↦ Z t` is convex on `{t₁, t₂, t₃}`:
`(t₃ - t₁) * Z t₂ ≤ (t₃ - t₂) * Z t₁ + (t₂ - t₁) * Z t₃`. -/
theorem transfer_trace_log_convex {r : ℕ → ℝ} {Z : ℕ → ℝ} {c : ℝ}
    {t₁ t₂ t₃ : ℕ} (h1 : 1 ≤ t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1)
    (ht₁ : HasSum (fun i => r i ^ t₁) (exp (Z t₁ - t₁ * c) - 1))
    (ht₂ : HasSum (fun i => r i ^ t₂) (exp (Z t₂ - t₂ * c) - 1))
    (ht₃ : HasSum (fun i => r i ^ t₃) (exp (Z t₃ - t₃ * c) - 1)) :
    ((t₃ : ℝ) - t₁) * Z t₂ ≤ ((t₃ : ℝ) - t₂) * Z t₁ + ((t₂ : ℝ) - t₁) * Z t₃ := by
  have h13_pos : (0 : ℝ) < (t₃ : ℝ) - t₁ := by
    have : t₁ < t₃ := h12.trans h23
    exact sub_pos.mpr (by exact_mod_cast this)
  have h12_pos : (0 : ℝ) < (t₂ : ℝ) - t₁ := sub_pos.mpr (by exact_mod_cast h12)
  have h23_pos : (0 : ℝ) < (t₃ : ℝ) - t₂ := sub_pos.mpr (by exact_mod_cast h23)
  let p : ℝ := ((t₃ : ℝ) - t₂) / ((t₃ : ℝ) - t₁)
  let q : ℝ := ((t₂ : ℝ) - t₁) / ((t₃ : ℝ) - t₁)
  have hp : 0 < p := div_pos h23_pos h13_pos
  have hq : 0 < q := div_pos h12_pos h13_pos
  have hpq : p + q = 1 := by
    dsimp only [p, q]; field_simp [h13_pos.ne']; ring
  have hcomb : p * (t₁ : ℝ) + q * (t₃ : ℝ) = (t₂ : ℝ) := by
    dsimp only [p, q]; field_simp [h13_pos.ne']; ring
  let A : ℝ := exp (Z t₁ - t₁ * c)
  let B : ℝ := exp (Z t₃ - t₃ * c)
  let C : ℝ := exp (Z t₂ - t₂ * c)
  have hA : 0 < A := exp_pos _
  have hB : 0 < B := exp_pos _
  have hAB : 0 < A ^ p * B ^ q := mul_pos (rpow_pos_of_pos hA p) (rpow_pos_of_pos hB q)
  -- Pointwise Young inequality for any `x ≥ 0`:
  -- `x^t₂ / (A^p * B^q) ≤ p * (x^t₁ / A) + q * (x^t₃ / B)`
  have hpt : ∀ x : ℝ, 0 ≤ x →
      x ^ t₂ / (A ^ p * B ^ q) ≤ p * (x ^ t₁ / A) + q * (x ^ t₃ / B) := by
    intro x hx
    have hpow : x ^ t₂ / (A ^ p * B ^ q) = (x ^ t₁ / A) ^ p * (x ^ t₃ / B) ^ q := by
      rw [div_rpow (pow_nonneg hx t₁) hA.le, div_rpow (pow_nonneg hx t₃) hB.le, div_mul_div_comm]
      congr 1
      by_cases hx0 : x = 0
      · subst hx0
        have ht10 : t₁ ≠ 0 := by omega
        have ht20 : t₂ ≠ 0 := by omega
        have ht30 : t₃ ≠ 0 := by omega
        simp [zero_pow ht10, zero_pow ht20, zero_pow ht30, zero_rpow hp.ne', zero_rpow hq.ne']
      · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        rw [← rpow_natCast x t₂, ← rpow_natCast x t₁, ← rpow_natCast x t₃,
          ← rpow_mul hxpos.le, ← rpow_mul hxpos.le, ← rpow_add hxpos]
        congr 1
        linarith
    rw [hpow]
    exact geom_mean_le_arith_mean2_weighted hp.le hq.le
      (div_nonneg (pow_nonneg hx t₁) hA.le) (div_nonneg (pow_nonneg hx t₃) hB.le) hpq
  -- Sum over all `i : ℕ`
  have hsum_lhs : HasSum (fun i => r i ^ t₂ / (A ^ p * B ^ q)) ((C - 1) / (A ^ p * B ^ q)) :=
    ht₂.div_const (A ^ p * B ^ q)
  have hsum_rhs : HasSum (fun i => p * (r i ^ t₁ / A) + q * (r i ^ t₃ / B))
      (p * ((A - 1) / A) + q * ((B - 1) / B)) :=
    ((ht₁.div_const A).mul_left p).add ((ht₃.div_const B).mul_left q)
  have hsum_le : (C - 1) / (A ^ p * B ^ q) ≤ p * ((A - 1) / A) + q * ((B - 1) / B) :=
    hasSum_le (fun i => hpt (r i) (hr i).1) hsum_lhs hsum_rhs
  have hone : 1 / (A ^ p * B ^ q) ≤ p * (1 / A) + q * (1 / B) := by
    simpa [one_pow] using hpt 1 zero_le_one
  have hC_div : C / (A ^ p * B ^ q) ≤ 1 := by
    have hadd : C / (A ^ p * B ^ q) = (C - 1) / (A ^ p * B ^ q) + 1 / (A ^ p * B ^ q) := by
      field_simp [hAB.ne']; ring
    have hrhs_eq : p * ((A - 1) / A) + q * ((B - 1) / B) + (p * (1 / A) + q * (1 / B)) = 1 := by
      field_simp [hA.ne', hB.ne']
      calc p * (A - 1) * B + A * q * (B - 1) + (p * B + A * q)
          = (p + q) * (A * B) := by ring
        _ = 1 * (A * B) := by rw [hpq]
        _ = A * B := one_mul _
    linarith
  have hC_le : C ≤ A ^ p * B ^ q := (div_le_one hAB).mp hC_div
  have hAB_exp : A ^ p * B ^ q = exp (p * (Z t₁ - t₁ * c) + q * (Z t₃ - t₃ * c)) := by
    dsimp only [A, B]
    rw [← exp_mul, ← exp_mul, ← exp_add]
    congr 1; ring
  rw [hAB_exp] at hC_le
  have hlog : Z t₂ - t₂ * c ≤ p * (Z t₁ - t₁ * c) + q * (Z t₃ - t₃ * c) :=
    exp_le_exp.mp hC_le
  have hmul := mul_le_mul_of_nonneg_left hlog h13_pos.le
  have hlhs : ((t₃ : ℝ) - t₁) * (Z t₂ - t₂ * c) =
      ((t₃ : ℝ) - t₁) * Z t₂ - ((t₃ : ℝ) - t₁) * t₂ * c := by ring
  have hrhs : ((t₃ : ℝ) - t₁) * (p * (Z t₁ - t₁ * c) + q * (Z t₃ - t₃ * c)) =
      ((t₃ : ℝ) - t₂) * Z t₁ + ((t₂ : ℝ) - t₁) * Z t₃ - ((t₃ : ℝ) - t₁) * t₂ * c := by
    dsimp only [p, q]
    field_simp [h13_pos.ne']
    ring
  linarith

/-- **Arbitrary-Integer Power Bound for Positive Transfer Traces (`transfer_trace_power_bound`)**:
For any integer `s ≥ 1` and `r i ≥ 0`, `∑ r_i^{s t} ≤ (∑ r_i^t)^s`. -/
theorem transfer_trace_power_bound {r : ℕ → ℝ} {t s : ℕ} (hs : 1 ≤ s)
    (hr : ∀ i, 0 ≤ r i) {S S_s : ℝ}
    (ht : HasSum (fun i => r i ^ t) S)
    (hst : HasSum (fun i => r i ^ (s * t)) S_s) :
    S_s ≤ S ^ s := by
  have hterm : ∀ i, r i ^ t ≤ S := fun i =>
    (ht.summable.le_tsum i fun j _ => pow_nonneg (hr j) t).trans_eq ht.tsum_eq
  have hS_nn : 0 ≤ S := ht.nonneg fun i => pow_nonneg (hr i) t
  have hpt : ∀ i, r i ^ (s * t) ≤ S ^ (s - 1) * r i ^ t := by
    intro i
    have hpow : r i ^ (s * t) = (r i ^ t) ^ (s - 1) * r i ^ t := by
      rw [mul_comm s t, pow_mul, ← pow_succ, Nat.sub_add_cancel hs]
    rw [hpow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (pow_nonneg (hr i) t) (hterm i) (s - 1)) (pow_nonneg (hr i) t)
  have hsum := hasSum_le hpt hst (ht.mul_left (S ^ (s - 1)))
  have hSs : S ^ (s - 1) * S = S ^ s := by
    rw [← pow_succ, Nat.sub_add_cancel hs]
  linarith

/-- **Exact Nonlinear Purity-Defect Inversion (`purity_defect_invert`)**:
The observable defect `Ψ = 2 X(t) - X(2t)` satisfies `2 X - log(1 + (e^X - 1)^2) ≤ Ψ`
(using `X(2t) ≤ log(1 + (e^X - 1)^2)`). Because `g(x) = 2x - log(1 + (e^x - 1)^2)` has
strictly positive derivative `2(2 - e^x)/(1 + (e^x - 1)^2) > 0` on `[0, log 2)`, whenever
`Ψ < log 2` and `Ψ ≤ g(x_max)` for `x_max ∈ [0, log 2]`, we recover `X ≤ x_max` (cutting
the bound in half compared to the crude linear bound `X ≤ Ψ`!). -/
theorem purity_defect_invert {X Ψ x_max : ℝ}
    (hX0 : 0 ≤ X) (hXΨ : X ≤ Ψ) (hΨ_lt : Ψ < log 2)
    (hx_max0 : 0 ≤ x_max) (hx_max_le : x_max ≤ log 2)
    (hdef : 2 * X - log (1 + (exp X - 1) ^ 2) ≤ Ψ)
    (hupper : Ψ ≤ 2 * x_max - log (1 + (exp x_max - 1) ^ 2)) :
    X ≤ x_max := by
  let g : ℝ → ℝ := fun u => 2 * u - log (1 + (exp u - 1) ^ 2)
  have hg_deriv : ∀ u : ℝ,
      HasDerivAt g (2 * (2 - exp u) / (1 + (exp u - 1) ^ 2)) u := by
    intro u
    have hden_pos : 0 < 1 + (exp u - 1) ^ 2 := by positivity
    have h1 : HasDerivAt (fun s => exp s - 1) (exp u) u := (hasDerivAt_exp u).sub_const 1
    have h2 : HasDerivAt (fun s => (exp s - 1) ^ 2) (2 * (exp u - 1) ^ (2 - 1) * exp u) u :=
      h1.pow 2
    have h3 : HasDerivAt (fun s => 1 + (exp s - 1) ^ 2) (2 * (exp u - 1) * exp u) u := by
      refine (h2.const_add 1).congr_deriv ?_; ring
    have h4 : HasDerivAt (fun s => log (1 + (exp s - 1) ^ 2))
        ((2 * (exp u - 1) * exp u) / (1 + (exp u - 1) ^ 2)) u :=
      h3.log hden_pos.ne'
    have h5 : HasDerivAt (fun s => 2 * s) 2 u := by
      simpa using (hasDerivAt_id' u).const_mul (2 : ℝ)
    refine (h5.sub h4).congr_deriv ?_
    field_simp [hden_pos.ne']
    ring
  have hg_mono : StrictMonoOn g (Icc 0 (log 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (log 2))
    · exact fun u _ => (hg_deriv u).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hg_deriv u).deriv]
      have hexp : exp u < 2 := by
        calc exp u < exp (log 2) := exp_lt_exp.mpr hu.2
          _ = 2 := exp_log (by norm_num)
      have hnum : 0 < 2 * (2 - exp u) := by linarith
      have hden : 0 < 1 + (exp u - 1) ^ 2 := by positivity
      exact div_pos hnum hden
  by_contra hlt
  push Not at hlt
  have hX_mem : X ∈ Icc 0 (log 2) := ⟨hX0, (hXΨ.trans hΨ_lt.le)⟩
  have hxm_mem : x_max ∈ Icc 0 (log 2) := ⟨hx_max0, hx_max_le⟩
  have hstrict : g x_max < g X := hg_mono hxm_mem hX_mem hlt
  dsimp only [g] at hstrict
  linarith

end UniversalTransfer

/-! ## 2. 1+1D Non-Self-Dual Reflection-Positive Spin-Chain Bootstrap (`SpinChain2D`) -/

section SpinChain1D

/-- **1+1D Non-Self-Dual Bond-Reflection-Positive Spin Chain (`SpinChain2D`)**:
Models ANY 1D reflection-positive spin chain (such as Spin-1 Heisenberg, Spin-2 Heisenberg,
or the 100%-RP Spin-2 Large-`D`/XXZ bridge `H^(2)(J_z, D)` for ALL `J_z ≥ 0, D ≥ 0`) with
NO `L ↔ β` self-duality assumed!
- `m : ℕ` indexes even ring lengths `L = 2 * m` (`1 ≤ m`),
- `b : ℕ` indexes discrete inverse-temperature multiples `β = b * β₀` (`1 ≤ b`),
- `Z m b` is `log Tr(exp(-b β₀ H_{2m})) = log Tr(T_{b β₀}^{2m})`,
- `E₀ m` is the finite-ring ground-state energy `E₀(2m)` (in units of `β₀⁻¹`, i.e., `β₀ E₀(2m)`),
- `cx b` is the top spatial transfer log-eigenvalue `log μ₀(b β₀)²` (per 2-site unit cell). -/
structure SpinChain2D (Z : ℕ → ℕ → ℝ) where
  E₀ : ℕ → ℝ
  cx : ℕ → ℝ
  r_tau : ℕ → ℕ → ℝ
  r_x : ℕ → ℕ → ℝ
  tau_ratios : ∀ m, 1 ≤ m → ∀ i, r_tau m i ∈ Icc (0 : ℝ) 1
  x_ratios : ∀ b, 1 ≤ b → ∀ j, r_x b j ∈ Icc (0 : ℝ) 1
  tau_trace : ∀ m b, 1 ≤ m → 1 ≤ b →
    HasSum (fun i => r_tau m i ^ b) (exp (Z m b + b * E₀ m) - 1)
  x_trace : ∀ m b, 1 ≤ m → 1 ≤ b →
    HasSum (fun j => r_x b j ^ m) (exp (Z m b - m * cx b) - 1)

namespace SpinChain2D

variable {Z : ℕ → ℕ → ℝ} (S : SpinChain2D Z)

/-- Temporal thermal excess `X_τ(m, b) = Z(m, b) + b * E₀(m) = log(1 + ∑ r_τ(m, i)^b) ≥ 0`. -/
def Xtau (m b : ℕ) : ℝ := Z m b + b * S.E₀ m

/-- Spatial transfer excess `X_x(m, b) = Z(m, b) - m * cx(b) = log(1 + ∑ r_x(b, j)^m) ≥ 0`. -/
def Xx (m b : ℕ) : ℝ := Z m b - m * S.cx b

theorem Xtau_nonneg {m b : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b) : 0 ≤ S.Xtau m b := by
  apply one_le_exp_iff.mp
  exact sub_nonneg.mp ((S.tau_trace m b hm hb).nonneg fun i => pow_nonneg (S.tau_ratios m hm i).1 b)

theorem Xx_nonneg {m b : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b) : 0 ≤ S.Xx m b := by
  apply one_le_exp_iff.mp
  exact sub_nonneg.mp ((S.x_trace m b hm hb).nonneg fun j => pow_nonneg (S.x_ratios b hb j).1 m)

theorem Xtau_anti {m b₁ b₂ : ℕ} (hm : 1 ≤ m) (hb₁ : 1 ≤ b₁) (h12 : b₁ ≤ b₂) :
    S.Xtau m b₂ ≤ S.Xtau m b₁ := by
  apply exp_le_exp.mp
  apply (sub_le_sub_iff_right (1 : ℝ)).mp
  exact hasSum_le
    (fun i => pow_le_pow_of_le_one (S.tau_ratios m hm i).1 (S.tau_ratios m hm i).2 h12)
    (S.tau_trace m b₂ hm (hb₁.trans h12)) (S.tau_trace m b₁ hm hb₁)

theorem Xx_anti {m₁ m₂ b : ℕ} (hm₁ : 1 ≤ m₁) (h12 : m₁ ≤ m₂) (hb : 1 ≤ b) :
    S.Xx m₂ b ≤ S.Xx m₁ b := by
  apply exp_le_exp.mp
  apply (sub_le_sub_iff_right (1 : ℝ)).mp
  exact hasSum_le
    (fun j => pow_le_pow_of_le_one (S.x_ratios b hb j).1 (S.x_ratios b hb j).2 h12)
    (S.x_trace m₂ b (hm₁.trans h12) hb) (S.x_trace m₁ b hm₁ hb)

theorem Xtau_power {m b s : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b) (hs : 1 ≤ s) :
    S.Xtau m (s * b) ≤ log (1 + (exp (S.Xtau m b) - 1) ^ s) := by
  have hpow := transfer_trace_power_bound hs (fun i => (S.tau_ratios m hm i).1)
    (S.tau_trace m b hm hb) (S.tau_trace m (s * b) hm (by nlinarith))
  have h1 : exp (S.Xtau m (s * b)) ≤ 1 + (exp (S.Xtau m b) - 1) ^ s := by
    dsimp only [Xtau]; linarith
  calc S.Xtau m (s * b) = log (exp (S.Xtau m (s * b))) := (log_exp _).symm
    _ ≤ log (1 + (exp (S.Xtau m b) - 1) ^ s) := log_le_log (exp_pos _) h1

theorem Xx_power {m b s : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b) (hs : 1 ≤ s) :
    S.Xx (s * m) b ≤ log (1 + (exp (S.Xx m b) - 1) ^ s) := by
  have hpow := transfer_trace_power_bound hs (fun j => (S.x_ratios b hb j).1)
    (S.x_trace m b hm hb) (S.x_trace (s * m) b (by nlinarith) hb)
  have h1 : exp (S.Xx (s * m) b) ≤ 1 + (exp (S.Xx m b) - 1) ^ s := by
    dsimp only [Xx]; linarith
  calc S.Xx (s * m) b = log (exp (S.Xx (s * m) b)) := (log_exp _).symm
    _ ≤ log (1 + (exp (S.Xx m b) - 1) ^ s) := log_le_log (exp_pos _) h1

/-- **Exact Ground-State Energy Concavity (`ground_energy_concave`)**:
For ANY bond-reflection-positive 1D spin chain, `m ↦ E₀(2m)` is CONCAVE on all `1 ≤ m₁ < m₂ < m₃`:
`(m₃ - m₁) E₀(m₂) ≥ (m₃ - m₂) E₀(m₁) + (m₂ - m₁) E₀(m₃)`. -/
theorem ground_energy_concave {m₁ m₂ m₃ : ℕ} (hm₁ : 1 ≤ m₁) (h12 : m₁ < m₂) (h23 : m₂ < m₃) :
    ((m₃ : ℝ) - m₂) * S.E₀ m₁ + ((m₂ : ℝ) - m₁) * S.E₀ m₃ ≤ ((m₃ : ℝ) - m₁) * S.E₀ m₂ := by
  have hm₂ : 1 ≤ m₂ := by omega
  have hm₃ : 1 ≤ m₃ := by omega
  let M : ℝ := ((m₃ : ℝ) - m₂) * S.Xtau m₁ 1 + ((m₂ : ℝ) - m₁) * S.Xtau m₃ 1
  have hlim : Tendsto (fun b : ℕ => M / (b : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsub : ((m₃ : ℝ) - m₂) * S.E₀ m₁ + ((m₂ : ℝ) - m₁) * S.E₀ m₃ -
      ((m₃ : ℝ) - m₁) * S.E₀ m₂ ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
    filter_upwards [eventually_ge_atTop 1] with b hb
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    rw [le_div_iff₀ hb_pos]
    have hconv := transfer_trace_log_convex (r := S.r_x b) (Z := fun m => Z m b) (c := S.cx b)
      hm₁ h12 h23 (S.x_ratios b hb) (S.x_trace m₁ b hm₁ hb) (S.x_trace m₂ b hm₂ hb)
      (S.x_trace m₃ b hm₃ hb)
    have hx1 := S.Xtau_anti hm₁ le_rfl hb
    have hx3 := S.Xtau_anti hm₃ le_rfl hb
    have hx2 := S.Xtau_nonneg hm₂ hb
    have h32_nn : (0 : ℝ) ≤ (m₃ : ℝ) - m₂ := sub_nonneg.mpr (by exact_mod_cast h23.le)
    have h21_nn : (0 : ℝ) ≤ (m₂ : ℝ) - m₁ := sub_nonneg.mpr (by exact_mod_cast h12.le)
    have h31_nn : (0 : ℝ) ≤ (m₃ : ℝ) - m₁ := sub_nonneg.mpr (by exact_mod_cast (h12.trans h23).le)
    have hZ1 : Z m₁ b = S.Xtau m₁ b - b * S.E₀ m₁ := by unfold Xtau; ring
    have hZ2 : Z m₂ b = S.Xtau m₂ b - b * S.E₀ m₂ := by unfold Xtau; ring
    have hZ3 : Z m₃ b = S.Xtau m₃ b - b * S.E₀ m₃ := by unfold Xtau; ring
    rw [hZ1, hZ2, hZ3] at hconv
    have h1b := mul_le_mul_of_nonneg_left hx1 h32_nn
    have h3b := mul_le_mul_of_nonneg_left hx3 h21_nn
    have h2b := mul_nonneg h31_nn hx2
    dsimp only [M]
    nlinarith
  linarith

/-- **Exact Spatial-Free-Energy Convexity (`spatial_top_convex`)**:
For ANY bond-reflection-positive 1D spin chain, `b ↦ cx(b)` is CONVEX on all `1 ≤ b₁ < b₂ < b₃`:
`(b₃ - b₁) cx(b₂) ≤ (b₃ - b₂) cx(b₁) + (b₂ - b₁) cx(b₃)`. -/
theorem spatial_top_convex {b₁ b₂ b₃ : ℕ} (hb₁ : 1 ≤ b₁) (h12 : b₁ < b₂) (h23 : b₂ < b₃) :
    ((b₃ : ℝ) - b₁) * S.cx b₂ ≤ ((b₃ : ℝ) - b₂) * S.cx b₁ + ((b₂ : ℝ) - b₁) * S.cx b₃ := by
  have hb₂ : 1 ≤ b₂ := by omega
  have hb₃ : 1 ≤ b₃ := by omega
  let M : ℝ := ((b₃ : ℝ) - b₂) * S.Xx 1 b₁ + ((b₂ : ℝ) - b₁) * S.Xx 1 b₃
  have hlim : Tendsto (fun m : ℕ => M / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsub : ((b₃ : ℝ) - b₁) * S.cx b₂ -
      (((b₃ : ℝ) - b₂) * S.cx b₁ + ((b₂ : ℝ) - b₁) * S.cx b₃) ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    rw [le_div_iff₀ hm_pos]
    have hconv := transfer_trace_log_convex (r := S.r_tau m) (Z := fun b => Z m b) (c := -S.E₀ m)
      hb₁ h12 h23 (S.tau_ratios m hm)
      (by simpa [sub_neg_eq_add] using S.tau_trace m b₁ hm hb₁)
      (by simpa [sub_neg_eq_add] using S.tau_trace m b₂ hm hb₂)
      (by simpa [sub_neg_eq_add] using S.tau_trace m b₃ hm hb₃)
    have hx1 := S.Xx_anti le_rfl hm hb₁
    have hx3 := S.Xx_anti le_rfl hm hb₃
    have hx2 := S.Xx_nonneg hm hb₂
    have h32_nn : (0 : ℝ) ≤ (b₃ : ℝ) - b₂ := sub_nonneg.mpr (by exact_mod_cast h23.le)
    have h21_nn : (0 : ℝ) ≤ (b₂ : ℝ) - b₁ := sub_nonneg.mpr (by exact_mod_cast h12.le)
    have h31_nn : (0 : ℝ) ≤ (b₃ : ℝ) - b₁ := sub_nonneg.mpr (by exact_mod_cast (h12.trans h23).le)
    have hZ1 : Z m b₁ = S.Xx m b₁ + m * S.cx b₁ := by unfold Xx; ring
    have hZ2 : Z m b₂ = S.Xx m b₂ + m * S.cx b₂ := by unfold Xx; ring
    have hZ3 : Z m b₃ = S.Xx m b₃ + m * S.cx b₃ := by unfold Xx; ring
    rw [hZ1, hZ2, hZ3] at hconv
    have h1b := mul_le_mul_of_nonneg_left hx1 h32_nn
    have h3b := mul_le_mul_of_nonneg_left hx3 h21_nn
    have h2b := mul_nonneg h31_nn hx2
    dsimp only [M]
    nlinarith
  linarith

/-- **Ground-State Superadditivity (`ground_energy_doubling_ge`)**: `2 * E₀(m) ≤ E₀(2m)`. -/
theorem ground_energy_doubling_ge {m : ℕ} (hm : 1 ≤ m) :
    2 * S.E₀ m ≤ S.E₀ (2 * m) := by
  let M : ℝ := 2 * S.Xtau m 1
  have hlim : Tendsto (fun b : ℕ => M / (b : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsub : 2 * S.E₀ m - S.E₀ (2 * m) ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
    filter_upwards [eventually_ge_atTop 1] with b hb
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    rw [le_div_iff₀ hb_pos]
    have h2m : 1 ≤ 2 * m := by omega
    have hZle : Z (2 * m) b ≤ 2 * Z m b := by
      have h1 := S.Xx_anti hm (show m ≤ 2 * m by omega) hb
      have h2 := S.Xx_nonneg h2m hb
      have hZ1 : Z m b = S.Xx m b + m * S.cx b := by unfold Xx; ring
      have hZ2 : Z (2 * m) b = S.Xx (2 * m) b + (2 * m : ℕ) * S.cx b := by unfold Xx; ring
      push_cast at hZ2
      linarith
    have hx1 := S.Xtau_anti hm le_rfl hb
    have hx2 := S.Xtau_nonneg h2m hb
    have hZ1 : Z m b = S.Xtau m b - b * S.E₀ m := by unfold Xtau; ring
    have hZ2 : Z (2 * m) b = S.Xtau (2 * m) b - b * S.E₀ (2 * m) := by unfold Xtau; ring
    rw [hZ1, hZ2] at hZle
    dsimp only [M]
    nlinarith
  linarith

/-- **Exact Dual-Axis Log-Convexity Spatial Growth (`dual_space_grow`)**:
For ANY `1 ≤ m₁ < m₂ ≤ m₃` and `1 ≤ b`:
`(m₂ - m₁) X_τ(m₃, b) ≤ (m₃ - m₁) X_τ(m₂, b) + (m₃ - m₂) X_x(m₁, b)`.
Strictly beats `Slice.grow` (`m₃ X_τ(m₂) + m₃ X_x(m₁)`) on BOTH coefficients! -/
theorem dual_space_grow {m₁ m₂ m₃ b : ℕ}
    (hm₁ : 1 ≤ m₁) (h12 : m₁ < m₂) (h23 : m₂ ≤ m₃) (hb : 1 ≤ b) :
    ((m₂ : ℝ) - m₁) * S.Xtau m₃ b ≤
      ((m₃ : ℝ) - m₁) * S.Xtau m₂ b + ((m₃ : ℝ) - m₂) * S.Xx m₁ b := by
  rcases eq_or_lt_of_le h23 with rfl | h23_lt
  · simp
  have hm₂ : 1 ≤ m₂ := by omega
  have hm₃ : 1 ≤ m₃ := by omega
  have hconc := S.ground_energy_concave hm₁ h12 h23_lt
  have h21_nn : (0 : ℝ) ≤ (m₂ : ℝ) - m₁ := sub_nonneg.mpr (by exact_mod_cast h12.le)
  have h32_nn : (0 : ℝ) ≤ (m₃ : ℝ) - m₂ := sub_nonneg.mpr (by exact_mod_cast h23_lt.le)
  have hZ_eq : ∀ m, Z m b = S.Xx m b + m * S.cx b := fun m => by unfold Xx; ring
  have hZ_tau : ∀ m, Z m b = S.Xtau m b - b * S.E₀ m := fun m => by unfold Xtau; ring
  have hid :
      ((m₂ : ℝ) - m₁) * (S.Xtau m₃ b - b * S.E₀ m₃) +
        ((m₃ : ℝ) - m₂) * (S.Xtau m₁ b - b * S.E₀ m₁) -
        ((m₃ : ℝ) - m₁) * (S.Xtau m₂ b - b * S.E₀ m₂) =
      ((m₂ : ℝ) - m₁) * S.Xx m₃ b +
        ((m₃ : ℝ) - m₂) * S.Xx m₁ b -
        ((m₃ : ℝ) - m₁) * S.Xx m₂ b := by
    have h1 := (hZ_tau m₁).symm.trans (hZ_eq m₁)
    have h2 := (hZ_tau m₂).symm.trans (hZ_eq m₂)
    have h3 := (hZ_tau m₃).symm.trans (hZ_eq m₃)
    rw [h1, h2, h3]; ring
  have hXx_anti := S.Xx_anti hm₂ h23 hb
  have hXx2_nn := S.Xx_nonneg hm₂ hb
  have hXtau1_nn := S.Xtau_nonneg hm₁ hb
  have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hb_conc : 0 ≤ (b : ℝ) * (((m₃ : ℝ) - m₁) * S.E₀ m₂ -
      (((m₃ : ℝ) - m₂) * S.E₀ m₁ + ((m₂ : ℝ) - m₁) * S.E₀ m₃)) :=
    mul_nonneg hb_nn (sub_nonneg.mpr hconc)
  nlinarith [mul_le_mul_of_nonneg_left hXx_anti h21_nn, mul_nonneg h32_nn hXx2_nn,
    mul_nonneg h32_nn hXtau1_nn]

/-- **Exact Dual-Axis Log-Convexity Temporal Growth (`dual_time_grow`)**:
For ANY `1 ≤ m` and `1 ≤ b₁ < b₂ ≤ b₃`:
`(b₂ - b₁) X_x(m, b₃) ≤ (b₃ - b₁) X_x(m, b₂) + (b₃ - b₂) X_τ(m, b₁)`. -/
theorem dual_time_grow {m b₁ b₂ b₃ : ℕ}
    (hm : 1 ≤ m) (hb₁ : 1 ≤ b₁) (h12 : b₁ < b₂) (h23 : b₂ ≤ b₃) :
    ((b₂ : ℝ) - b₁) * S.Xx m b₃ ≤
      ((b₃ : ℝ) - b₁) * S.Xx m b₂ + ((b₃ : ℝ) - b₂) * S.Xtau m b₁ := by
  rcases eq_or_lt_of_le h23 with rfl | h23_lt
  · simp
  have hb₂ : 1 ≤ b₂ := by omega
  have hb₃ : 1 ≤ b₃ := by omega
  have hconv := S.spatial_top_convex hb₁ h12 h23_lt
  have h21_nn : (0 : ℝ) ≤ (b₂ : ℝ) - b₁ := sub_nonneg.mpr (by exact_mod_cast h12.le)
  have h32_nn : (0 : ℝ) ≤ (b₃ : ℝ) - b₂ := sub_nonneg.mpr (by exact_mod_cast h23_lt.le)
  have hZ_eq : ∀ b, Z m b = S.Xx m b + m * S.cx b := fun b => by unfold Xx; ring
  have hZ_tau : ∀ b, Z m b = S.Xtau m b - b * S.E₀ m := fun b => by unfold Xtau; ring
  have hid :
      ((b₂ : ℝ) - b₁) * (S.Xx m b₃ + m * S.cx b₃) +
        ((b₃ : ℝ) - b₂) * (S.Xx m b₁ + m * S.cx b₁) -
        ((b₃ : ℝ) - b₁) * (S.Xx m b₂ + m * S.cx b₂) =
      ((b₂ : ℝ) - b₁) * S.Xtau m b₃ +
        ((b₃ : ℝ) - b₂) * S.Xtau m b₁ -
        ((b₃ : ℝ) - b₁) * S.Xtau m b₂ := by
    have h1 := (hZ_eq b₁).symm.trans (hZ_tau b₁)
    have h2 := (hZ_eq b₂).symm.trans (hZ_tau b₂)
    have h3 := (hZ_eq b₃).symm.trans (hZ_tau b₃)
    rw [h1, h2, h3]; ring
  have hXt_anti := S.Xtau_anti hm hb₂ h23
  have hXt2_nn := S.Xtau_nonneg hm hb₂
  have hXx1_nn := S.Xx_nonneg hm hb₁
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm_conv : 0 ≤ (m : ℝ) * ((((b₃ : ℝ) - b₂) * S.cx b₁ + ((b₂ : ℝ) - b₁) * S.cx b₃) -
      ((b₃ : ℝ) - b₁) * S.cx b₂) :=
    mul_nonneg hm_nn (sub_nonneg.mpr hconv)
  nlinarith [mul_le_mul_of_nonneg_left hXt_anti h21_nn, mul_nonneg h32_nn hXt2_nn,
    mul_nonneg h32_nn hXx1_nn]

/-- **Exact Casimir Spatial-Window Reduction (`casimir_spatial_window_bound`)**:
Collapses ALL spatial partition functions at `2 m₀` over the entire window `b ∈ [b₀, r * b₀]`
to the SINGLE finite-size ground-state Casimir difference `E₀(2 m₀) - 2 E₀(m₀) ≥ 0` plus
`2 X_τ(m₀, b₀)` — eliminating full matrix-exponential traces on `2 L₀`! -/
theorem casimir_spatial_window_bound {m₀ b₀ b : ℕ}
    (hm₀ : 1 ≤ m₀) (hb₀ : 1 ≤ b₀) (hb : b₀ ≤ b) :
    let y := S.Xx m₀ b
    y ≤ (b : ℝ) * (S.E₀ (2 * m₀) - 2 * S.E₀ m₀) + 2 * S.Xtau m₀ b₀ ∧
    2 * y - log (1 + (exp y - 1) ^ 2) ≤
      (b : ℝ) * (S.E₀ (2 * m₀) - 2 * S.E₀ m₀) + 2 * S.Xtau m₀ b₀ := by
  intro y
  have h1b : 1 ≤ b := hb₀.trans hb
  have h2m : 1 ≤ 2 * m₀ := by omega
  have hpow := S.Xx_power (s := 2) hm₀ h1b (by norm_num)
  have hanti := S.Xx_anti hm₀ (show m₀ ≤ 2 * m₀ by omega) h1b
  have hPsi : 2 * S.Xx m₀ b - S.Xx (2 * m₀) b =
      (b : ℝ) * (S.E₀ (2 * m₀) - 2 * S.E₀ m₀) + 2 * S.Xtau m₀ b - S.Xtau (2 * m₀) b := by
    have h1 : Z m₀ b = S.Xx m₀ b + m₀ * S.cx b := by unfold Xx; ring
    have h2 : Z (2 * m₀) b = S.Xx (2 * m₀) b + (2 * m₀ : ℕ) * S.cx b := by unfold Xx; ring
    have h3 : Z m₀ b = S.Xtau m₀ b - b * S.E₀ m₀ := by unfold Xtau; ring
    have h4 : Z (2 * m₀) b = S.Xtau (2 * m₀) b - b * S.E₀ (2 * m₀) := by unfold Xtau; ring
    push_cast at h2
    linarith
  have hXt_nn := S.Xtau_nonneg h2m h1b
  have hXt_le := S.Xtau_anti hm₀ hb₀ hb
  constructor
  · dsimp only [y]; linarith
  · dsimp only [y]; linarith

/-- **1+1D Non-Self-Dual Post-Squaring Log-Convexity Bootstrap (`dual_post_squaring_bootstrap_32`)**:
With `(r = 3, s = 2)` (`c_τ = 4, c_x = 3, C_post = 7`, clean rational threshold **`1 / 9`** —
nearly **8× larger** than pre-squaring `Slice.grow`'s `0.014`!), if the initial window satisfies
- `∀ m ∈ [m₀, 3 m₀], X_τ(m, b₀) ≤ x₀`, and
- `∀ b ∈ [b₀, 3 b₀], X_x(m₀, b) ≤ x₀`,
with `x₀ ≤ 1 / 9`, then BOTH temporal and spatial defects contract doubly exponentially
(`8 * x_j ≤ (8 * x₀)^(2^j)`), certifying **UNIFORMLY FOR EVERY** `m ≥ m₀` and `b ≥ b₀`:
1. Every temporal excited Boltzmann ratio obeys `r_τ(m, i)^{b₀} ≤ 8 * x₀ ≤ 8 / 9` (uniform spectral gap!),
2. Every spatial excited transfer ratio obeys `r_x(b, j)^{m₀} ≤ 8 * x₀ ≤ 8 / 9` (uniform finite correlation length!). -/
theorem dual_post_squaring_bootstrap_32 {m₀ b₀ : ℕ} {x₀ : ℝ}
    (hm₀ : 1 ≤ m₀) (hb₀ : 1 ≤ b₀) (hx₀_nn : 0 ≤ x₀) (hx₀ : x₀ ≤ 1 / 9)
    (hinit_tau : ∀ m, m₀ ≤ m → m ≤ 3 * m₀ → S.Xtau m b₀ ≤ x₀)
    (hinit_x : ∀ b, b₀ ≤ b → b ≤ 3 * b₀ → S.Xx m₀ b ≤ x₀) :
    (∀ m, m₀ ≤ m → ∀ i, S.r_tau m i ^ b₀ ≤ 8 * x₀) ∧
    (∀ b, b₀ ≤ b → ∀ j, S.r_x b j ^ m₀ ≤ 8 * x₀) := by
  -- Helper: `7 * log (1 + (exp x - 1)^2) ≤ 8 * x^2` for `0 ≤ x ≤ 1/9`, via `convexOn_exp`!
  have hexp_bound : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 9 →
      7 * log (1 + (exp x - 1) ^ 2) ≤ 8 * x ^ 2 := by
    intro x hx0 hx9
    -- Step A: `exp (1/9) ≤ (72/71)^8 ≤ 151/135` (instant by `add_one_le_exp` + `norm_num`!)
    have h72 : (71 / 72 : ℝ) ^ 8 ≤ exp (-(1 / 9 : ℝ)) := by
      calc (71 / 72 : ℝ) ^ 8 ≤ (exp (-(1 / 72 : ℝ))) ^ 8 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-(1 / 72 : ℝ))]) 8
        _ = exp (-(1 / 9 : ℝ)) := by rw [← exp_natCast_mul]; congr 1; norm_num
    have hexp9 : exp (1 / 9 : ℝ) ≤ 151 / 135 := by
      have hmul := mul_le_mul_of_nonneg_right h72 (exp_pos (1 / 9 : ℝ)).le
      rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at hmul
      have hnum : (1 : ℝ) ≤ (71 / 72 : ℝ) ^ 8 * (151 / 135 : ℝ) := by norm_num
      have hpos : (0 : ℝ) < (71 / 72 : ℝ) ^ 8 := by positivity
      exact le_of_mul_le_mul_left (hmul.trans hnum) hpos
    -- Step B: By `convexOn_exp` on `[0, 1/9]`, `exp x ≤ 1 + (16/15) * x`!
    have hexp_le : exp x - 1 ≤ (16 / 15 : ℝ) * x := by
      have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 / 9 : ℝ))
        (show 0 ≤ 1 - 9 * x by linarith) (show 0 ≤ 9 * x by linarith) (by ring)
      have harg : (1 - 9 * x) • (0 : ℝ) + (9 * x) • (1 / 9 : ℝ) = x := by simp; ring
      rw [harg, smul_eq_mul, smul_eq_mul, exp_zero, mul_one] at hconv
      have hmul : (9 * x) * exp (1 / 9 : ℝ) ≤ (9 * x) * (151 / 135 : ℝ) :=
        mul_le_mul_of_nonneg_left hexp9 (by linarith)
      linarith
    have hlog := log_one_add_le (sq_nonneg (exp x - 1))
    have hsq : (exp x - 1) ^ 2 ≤ ((16 / 15 : ℝ) * x) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr (one_le_exp hx0)) hexp_le 2
    nlinarith
  -- Induction on dyadic step `j`: `u_j, v_j ≤ y_j` where `y_j = (8 * x₀)^(2^j) / 8` and `y_j ≤ 1/9`!
  let y : ℕ → ℝ := fun j => (8 * x₀) ^ (2 ^ j) / 8
  have hy_bound : ∀ j : ℕ, 0 ≤ y j ∧ y j ≤ 1 / 9 := by
    intro j
    dsimp only [y]
    have h8x_nn : 0 ≤ 8 * x₀ := by linarith
    have h8x_le : 8 * x₀ ≤ 8 / 9 := by linarith
    have hpow_le : (8 * x₀) ^ (2 ^ j) ≤ 8 / 9 := by
      have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      calc (8 * x₀) ^ (2 ^ j) ≤ (8 / 9 : ℝ) ^ (2 ^ j) := pow_le_pow_left₀ h8x_nn h8x_le _
        _ ≤ (8 / 9 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
        _ = 8 / 9 := pow_one _
    exact ⟨by positivity, by linarith⟩
  have hind : ∀ j : ℕ,
      (∀ m, 2 ^ j * m₀ ≤ m → m ≤ 3 * (2 ^ j * m₀) → S.Xtau m (2 ^ j * b₀) ≤ y j) ∧
      (∀ b, 2 ^ j * b₀ ≤ b → b ≤ 3 * (2 ^ j * b₀) → S.Xx (2 ^ j * m₀) b ≤ y j) := by
    intro j
    induction j with
    | zero =>
      have hy0 : y 0 = x₀ := by dsimp only [y]; ring
      rw [hy0]
      simpa using ⟨hinit_tau, hinit_x⟩
    | succ j ih =>
      set mj := 2 ^ j * m₀
      set bj := 2 ^ j * b₀
      have hmj : 1 ≤ mj := Nat.mul_pos (by positivity) hm₀
      have hbj : 1 ≤ bj := Nat.mul_pos (by positivity) hb₀
      have hnext_m : 2 ^ (j + 1) * m₀ = 2 * mj := by dsimp only [mj]; ring
      have hnext_b : 2 ^ (j + 1) * b₀ = 2 * bj := by dsimp only [bj]; ring
      have hyj := hy_bound j
      have hy_step : 7 * log (1 + (exp (y j) - 1) ^ 2) ≤ y (j + 1) := by
        have hstep := hexp_bound (y j) hyj.1 hyj.2
        have hsq_eq : 8 * (y j) ^ 2 = y (j + 1) := by
          dsimp only [y]
          rw [show 2 ^ (j + 1) = 2 ^ j * 2 by rw [pow_succ], pow_mul]
          ring
        linarith
      have hlog_nn : 0 ≤ log (1 + (exp (y j) - 1) ^ 2) :=
        log_nonneg (by linarith [sq_nonneg (exp (y j) - 1)])
      have hphi_mono : ∀ u : ℝ, 0 ≤ u → u ≤ y j →
          log (1 + (exp u - 1) ^ 2) ≤ log (1 + (exp (y j) - 1) ^ 2) := by
        intro u hu0 huy
        refine log_le_log (by positivity) ?_
        have hex : exp u - 1 ≤ exp (y j) - 1 := by linarith [exp_le_exp.mpr huy]
        nlinarith [sub_nonneg.mpr (one_le_exp hu0),
          pow_le_pow_left₀ (sub_nonneg.mpr (one_le_exp hu0)) hex 2]
      rw [hnext_m, hnext_b]
      constructor
      · intro m hm_lo hm_hi
        by_cases hmid : m ≤ 3 * mj
        · -- Already inside `[mj, 3 mj]`: just square time `bj → 2 bj`!
          have h1 := S.Xtau_power (m := m) (b := bj) (s := 2) (by omega) hbj (by norm_num)
          have h2 := hphi_mono (S.Xtau m bj) (S.Xtau_nonneg (by omega) hbj)
            (ih.1 m (by omega) hmid)
          have h3 : S.Xtau m (2 * bj) ≤ log (1 + (exp (y j) - 1) ^ 2) := h1.trans h2
          linarith [h3, hlog_nn, hy_step]
        · -- Grow space from `(2 mj, 3 mj)` to `m ∈ (3 mj, 6 mj]` at ALREADY-SQUARED time `2 bj`!
          have hgrow := S.dual_space_grow (m₁ := 2 * mj) (m₂ := 3 * mj) (m₃ := m) (b := 2 * bj)
            (by omega) (by omega) (by omega) (by omega)
          have ht3 : S.Xtau (3 * mj) (2 * bj) ≤ log (1 + (exp (y j) - 1) ^ 2) :=
            (S.Xtau_power (s := 2) (by omega) hbj (by norm_num)).trans
              (hphi_mono _ (S.Xtau_nonneg (by omega) hbj) (ih.1 (3 * mj) (by omega) le_rfl))
          have hx2 : S.Xx (2 * mj) (2 * bj) ≤ log (1 + (exp (y j) - 1) ^ 2) :=
            (S.Xx_power (s := 2) hmj (by omega) (by norm_num)).trans
              (hphi_mono _ (S.Xx_nonneg hmj (by omega)) (ih.2 (2 * bj) (by omega) (by omega)))
          have hmj_pos : (0 : ℝ) < (mj : ℝ) := by exact_mod_cast (show 0 < mj by omega)
          have hm_le : (m : ℝ) ≤ 6 * (mj : ℝ) := by exact_mod_cast (show m ≤ 6 * mj by omega)
          have hc1 : (m : ℝ) - (2 * mj : ℕ) ≤ 4 * (mj : ℝ) := by push_cast; linarith
          have hc2 : (m : ℝ) - (3 * mj : ℕ) ≤ 3 * (mj : ℝ) := by push_cast; linarith
          have h32 : ((3 * mj : ℕ) : ℝ) - (2 * mj : ℕ) = (mj : ℝ) := by push_cast; ring
          rw [h32] at hgrow
          have hb1 : ((m : ℝ) - (2 * mj : ℕ)) * S.Xtau (3 * mj) (2 * bj) ≤
              4 * (mj : ℝ) * log (1 + (exp (y j) - 1) ^ 2) := by
            have hnn1 : 0 ≤ (m : ℝ) - (2 * mj : ℕ) := by
              have : 2 * mj ≤ m := by omega
              exact sub_nonneg.mpr (by exact_mod_cast this)
            calc ((m : ℝ) - (2 * mj : ℕ)) * S.Xtau (3 * mj) (2 * bj)
                ≤ ((m : ℝ) - (2 * mj : ℕ)) * log (1 + (exp (y j) - 1) ^ 2) :=
                  mul_le_mul_of_nonneg_left ht3 hnn1
              _ ≤ (4 * (mj : ℝ)) * log (1 + (exp (y j) - 1) ^ 2) :=
                  mul_le_mul_of_nonneg_right hc1 hlog_nn
          have hb2 : ((m : ℝ) - (3 * mj : ℕ)) * S.Xx (2 * mj) (2 * bj) ≤
              3 * (mj : ℝ) * log (1 + (exp (y j) - 1) ^ 2) := by
            have hnn2 : 0 ≤ (m : ℝ) - (3 * mj : ℕ) := by
              have : 3 * mj ≤ m := by omega
              exact sub_nonneg.mpr (by exact_mod_cast this)
            calc ((m : ℝ) - (3 * mj : ℕ)) * S.Xx (2 * mj) (2 * bj)
                ≤ ((m : ℝ) - (3 * mj : ℕ)) * log (1 + (exp (y j) - 1) ^ 2) :=
                  mul_le_mul_of_nonneg_left hx2 hnn2
              _ ≤ (3 * (mj : ℝ)) * log (1 + (exp (y j) - 1) ^ 2) :=
                  mul_le_mul_of_nonneg_right hc2 hlog_nn
          have hcomb : (mj : ℝ) * S.Xtau m (2 * bj) ≤ (mj : ℝ) * y (j + 1) := by nlinarith
          exact le_of_mul_le_mul_left hcomb hmj_pos
      · intro b hb_lo hb_hi
        by_cases hmid : b ≤ 3 * bj
        · have h1 := S.Xx_power (m := mj) (b := b) (s := 2) hmj (by omega) (by norm_num)
          have h2 := hphi_mono (S.Xx mj b) (S.Xx_nonneg hmj (by omega))
            (ih.2 b (by omega) hmid)
          have h3 : S.Xx (2 * mj) b ≤ log (1 + (exp (y j) - 1) ^ 2) := h1.trans h2
          linarith [h3, hlog_nn, hy_step]
        · have hgrow := S.dual_time_grow (m := 2 * mj) (b₁ := 2 * bj) (b₂ := 3 * bj) (b₃ := b)
            (by omega) (by omega) (by omega) (by omega)
          have hx3 : S.Xx (2 * mj) (3 * bj) ≤ log (1 + (exp (y j) - 1) ^ 2) :=
            (S.Xx_power (s := 2) hmj (by omega) (by norm_num)).trans
              (hphi_mono _ (S.Xx_nonneg hmj (by omega)) (ih.2 (3 * bj) (by omega) le_rfl))
          have ht2 : S.Xtau (2 * mj) (2 * bj) ≤ log (1 + (exp (y j) - 1) ^ 2) :=
            (S.Xtau_power (s := 2) (by omega) hbj (by norm_num)).trans
              (hphi_mono _ (S.Xtau_nonneg (by omega) hbj) (ih.1 (2 * mj) (by omega) (by omega)))
          have hbj_pos : (0 : ℝ) < (bj : ℝ) := by exact_mod_cast (show 0 < bj by omega)
          have hb_le : (b : ℝ) ≤ 6 * (bj : ℝ) := by exact_mod_cast (show b ≤ 6 * bj by omega)
          have hc1 : (b : ℝ) - (2 * bj : ℕ) ≤ 4 * (bj : ℝ) := by push_cast; linarith
          have hc2 : (b : ℝ) - (3 * bj : ℕ) ≤ 3 * (bj : ℝ) := by push_cast; linarith
          have h32 : ((3 * bj : ℕ) : ℝ) - (2 * bj : ℕ) = (bj : ℝ) := by push_cast; ring
          rw [h32] at hgrow
          have hb1 : ((b : ℝ) - (2 * bj : ℕ)) * S.Xx (2 * mj) (3 * bj) ≤
              4 * (bj : ℝ) * log (1 + (exp (y j) - 1) ^ 2) := by
            have hnn1 : 0 ≤ (b : ℝ) - (2 * bj : ℕ) := by
              have : 2 * bj ≤ b := by omega
              exact sub_nonneg.mpr (by exact_mod_cast this)
            calc ((b : ℝ) - (2 * bj : ℕ)) * S.Xx (2 * mj) (3 * bj)
                ≤ ((b : ℝ) - (2 * bj : ℕ)) * log (1 + (exp (y j) - 1) ^ 2) :=
                  mul_le_mul_of_nonneg_left hx3 hnn1
              _ ≤ (4 * (bj : ℝ)) * log (1 + (exp (y j) - 1) ^ 2) :=
                  mul_le_mul_of_nonneg_right hc1 hlog_nn
          have hb2 : ((b : ℝ) - (3 * bj : ℕ)) * S.Xtau (2 * mj) (2 * bj) ≤
              3 * (bj : ℝ) * log (1 + (exp (y j) - 1) ^ 2) := by
            have hnn2 : 0 ≤ (b : ℝ) - (3 * bj : ℕ) := by
              have : 3 * bj ≤ b := by omega
              exact sub_nonneg.mpr (by exact_mod_cast this)
            calc ((b : ℝ) - (3 * bj : ℕ)) * S.Xtau (2 * mj) (2 * bj)
                ≤ ((b : ℝ) - (3 * bj : ℕ)) * log (1 + (exp (y j) - 1) ^ 2) :=
                  mul_le_mul_of_nonneg_left ht2 hnn2
              _ ≤ (3 * (bj : ℝ)) * log (1 + (exp (y j) - 1) ^ 2) :=
                  mul_le_mul_of_nonneg_right hc2 hlog_nn
          have hcomb : (bj : ℝ) * S.Xx (2 * mj) b ≤ (bj : ℝ) * y (j + 1) := by nlinarith
          exact le_of_mul_le_mul_left hcomb hbj_pos
  -- Extract uniform spectral ratio bounds on ALL `m ≥ m₀` and ALL `b ≥ b₀`!
  have hexp_y : ∀ j : ℕ, exp (y j) - 1 ≤ (8 * x₀) ^ (2 ^ j) := by
    intro j
    have hyj := hy_bound j
    have h1 := exp_sub_one_le_div (by linarith : y j < 1)
    have h2 : y j / (1 - y j) ≤ (9 / 8 : ℝ) * y j := by
      have hpos : 0 < 1 - y j := by linarith
      rw [div_le_iff₀ hpos]; nlinarith
    have h3 : (9 / 8 : ℝ) * y j ≤ (8 * x₀) ^ (2 ^ j) := by
      dsimp only [y]; nlinarith [pow_nonneg (show 0 ≤ 8 * x₀ by linarith) (2 ^ j)]
    linarith
  constructor
  · intro m hm i
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := m / m₀) (y := 2)
      ((Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hm)) (by decide)
    have hm_lo : 2 ^ j * m₀ ≤ m := by
      have := (Nat.le_div_iff_mul_le (by omega)).mp hj1
      nlinarith
    have hm_hi : m ≤ 3 * (2 ^ j * m₀) := by
      have hlt := (Nat.div_lt_iff_lt_mul (by omega)).mp hj2
      rw [pow_succ'] at hlt
      nlinarith
    have hxm := (hind j).1 m hm_lo hm_hi
    have htr := S.tau_trace m (2 ^ j * b₀) (hm₀.trans hm) (Nat.mul_pos (by positivity) hb₀)
    have hterm : S.r_tau m i ^ (2 ^ j * b₀) ≤ exp (S.Xtau m (2 ^ j * b₀)) - 1 :=
      (htr.summable.le_tsum i fun k _ =>
        pow_nonneg (S.tau_ratios m (hm₀.trans hm) k).1 _).trans_eq htr.tsum_eq
    have hle : (S.r_tau m i ^ b₀) ^ (2 ^ j) ≤ (8 * x₀) ^ (2 ^ j) := by
      rw [← pow_mul, mul_comm b₀ (2 ^ j)]
      exact hterm.trans ((sub_le_sub_right (exp_le_exp.mpr hxm) 1).trans (hexp_y j))
    exact (pow_le_pow_iff_left₀ (pow_nonneg (S.tau_ratios m (hm₀.trans hm) i).1 _)
      (by linarith) (by positivity : (2 ^ j : ℕ) ≠ 0)).mp hle
  · intro b hb j_idx
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := b / b₀) (y := 2)
      ((Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hb)) (by decide)
    have hb_lo : 2 ^ j * b₀ ≤ b := by
      have := (Nat.le_div_iff_mul_le (by omega)).mp hj1
      nlinarith
    have hb_hi : b ≤ 3 * (2 ^ j * b₀) := by
      have hlt := (Nat.div_lt_iff_lt_mul (by omega)).mp hj2
      rw [pow_succ'] at hlt
      nlinarith
    have hxb := (hind j).2 b hb_lo hb_hi
    have htr := S.x_trace (2 ^ j * m₀) b (Nat.mul_pos (by positivity) hm₀) (hb₀.trans hb)
    have hterm : S.r_x b j_idx ^ (2 ^ j * m₀) ≤ exp (S.Xx (2 ^ j * m₀) b) - 1 :=
      (htr.summable.le_tsum j_idx fun k _ =>
        pow_nonneg (S.x_ratios b (hb₀.trans hb) k).1 _).trans_eq htr.tsum_eq
    have hle : (S.r_x b j_idx ^ m₀) ^ (2 ^ j) ≤ (8 * x₀) ^ (2 ^ j) := by
      rw [← pow_mul, mul_comm m₀ (2 ^ j)]
      exact hterm.trans ((sub_le_sub_right (exp_le_exp.mpr hxb) 1).trans (hexp_y j))
    exact (pow_le_pow_iff_left₀ (pow_nonneg (S.x_ratios b (hb₀.trans hb) j_idx).1 _)
      (by linarith) (by positivity : (2 ^ j : ℕ) ≠ 0)).mp hle

end SpinChain2D

end SpinChain1D

/-! ## 3. Direct 4D Yang–Mills Transfer Upgrade (`Gromov.Quantum.Thermal.Tori`) -/

section FourDYMTransfer

open Gromov.Quantum.Thermal

variable {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Tori Z)

/-- **Exact Convexity of `a ↦ H.c a b d` Directly from `Tori` (ZERO Extra Hypotheses!)**:
Proved directly from `transfer_trace_log_convex` + `H.axes`! -/
theorem tori_top_convex {b d a₁ a₂ a₃ : ℕ}
    (hb : 3 ≤ b) (hd : 3 ≤ d) (ha₁ : 3 ≤ a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃) :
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
    -- Use axis exchange `Z a b d t = Z t b d a` to apply log-convexity in the last argument `a`!
    have htr : ∀ a, 3 ≤ a → HasSum (fun i => H.r t b d i ^ a)
        (exp (Z a b d t - a * H.c t b d) - 1) := fun a ha => by
      rw [(H.axes a b d t ha hb hd ht).1]
      exact H.trace t b d a ht hb hd ha
    have hconv := transfer_trace_log_convex (r := H.r t b d) (Z := fun a => Z a b d t)
      (c := H.c t b d) (by omega) h12 h23 (H.ratios t b d ht hb hd)
      (htr a₁ ha₁) (htr a₂ ha₂) (htr a₃ ha₃)
    have hbox := H.box
    have hx1 := (hbox.first b d hb hd).anti a₁ 3 t ha₁ le_rfl ht
    have hx3 := (hbox.first b d hb hd).anti a₃ 3 t ha₃ le_rfl ht
    have hx2 := (hbox.first b d hb hd).pos a₂ t ha₂ ht
    have h32_nn : (0 : ℝ) ≤ (a₃ : ℝ) - a₂ := sub_nonneg.mpr (by exact_mod_cast h23.le)
    have h21_nn : (0 : ℝ) ≤ (a₂ : ℝ) - a₁ := sub_nonneg.mpr (by exact_mod_cast h12.le)
    have h31_nn : (0 : ℝ) ≤ (a₃ : ℝ) - a₁ := sub_nonneg.mpr (by exact_mod_cast (h12.trans h23).le)
    have hZ : ∀ a, Z a b d t = H.thermal a b d t + t * H.c a b d := fun a => by
      unfold Tori.thermal; ring
    rw [hZ a₁, hZ a₂, hZ a₃] at hconv
    have h1b := mul_le_mul_of_nonneg_left hx1 h32_nn
    have h3b := mul_le_mul_of_nonneg_left hx3 h21_nn
    have h2b := mul_nonneg h31_nn hx2
    dsimp only [M]
    nlinarith
  linarith

/-- **Convexity-Sharpened 4D `Slice.grow` (`tori_convex_slice_grow_first`)**:
Strictly sharpens `Slice.grow` (`(P - t) X(A, t) ≤ A X(P, t)`) to:
`(P - t) * H.thermal A b d t ≤ (A - t) * H.thermal P b d t`
via exact cancellation of `(A - P) * H.thermal t b d t`! -/
theorem tori_convex_slice_grow_first {b d t P A : ℕ}
    (hb : 3 ≤ b) (hd : 3 ≤ d) (ht : 3 ≤ t) (hP : t < P) (hA : P ≤ A) :
    ((P : ℝ) - t) * H.thermal A b d t ≤ ((A : ℝ) - t) * H.thermal P b d t := by
  rcases eq_or_lt_of_le hA with rfl | hPA_lt
  · simp
  have hP3 : 3 ≤ P := by omega
  have hA3 : 3 ≤ A := by omega
  have hconv := tori_top_convex H hb hd ht hP hPA_lt
  have hbox := H.box
  have hanti := (hbox.first b d hb hd).anti t P A ht hP3 hA
  have hpos := (hbox.first b d hb hd).pos t P ht hP3
  have hZ1 : ∀ a, 3 ≤ a → H.thermal a b d t + t * H.c a b d = H.thermal t b d a + a * H.c t b d :=
    fun a ha => by
      unfold Tori.thermal
      linarith [(H.axes a b d t ha hb hd ht).1]
  have h1 := hZ1 A hA3
  have h2 := hZ1 P hP3
  have h3 := hZ1 t ht
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hPt_nn : (0 : ℝ) ≤ (P : ℝ) - t := sub_nonneg.mpr (by exact_mod_cast hP.le)
  have hAP_nn : (0 : ℝ) ≤ (A : ℝ) - P := sub_nonneg.mpr (by exact_mod_cast hPA_lt.le)
  -- Eliminate `Z` via `(P - t) Z(A, t) + (A - P) Z(t, t) - (A - t) Z(P, t)`; `(A - P) X(t, t)` cancels!
  have hid :
      ((P : ℝ) - t) * H.thermal A b d t - ((A : ℝ) - t) * H.thermal P b d t +
        (t : ℝ) * (((P : ℝ) - t) * H.c A b d + ((A : ℝ) - P) * H.c t b d -
          ((A : ℝ) - t) * H.c P b d) =
      ((P : ℝ) - t) * H.thermal t b d A - ((A : ℝ) - t) * H.thermal t b d P := by
    nlinarith [h1, h2, h3]
  have hrhs_le : ((P : ℝ) - t) * H.thermal t b d A - ((A : ℝ) - t) * H.thermal t b d P ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left hanti hPt_nn, mul_nonneg hAP_nn hpos]
  have hconv_nn : 0 ≤ (t : ℝ) * (((P : ℝ) - t) * H.c A b d + ((A : ℝ) - P) * H.c t b d -
      ((A : ℝ) - t) * H.c P b d) := mul_nonneg ht_nn (by linarith)
  linarith

/-- Same convexity-sharpened growth along the second spatial axis. -/
theorem tori_convex_slice_grow_second {a d t P B : ℕ}
    (ha : 3 ≤ a) (hd : 3 ≤ d) (ht : 3 ≤ t) (hP : t < P) (hB : P ≤ B) :
    ((P : ℝ) - t) * H.thermal a B d t ≤ ((B : ℝ) - t) * H.thermal a P d t := by
  -- Swap axes 1 and 2 via `H.axes`!
  let Z' : ℕ → ℕ → ℕ → ℕ → ℝ := fun x y z w => Z y x z w
  let H' : Tori Z' := {
    c := fun x y z => H.c y x z
    r := fun x y z => H.r y x z
    ratios := fun x y z hx hy hz => H.ratios y x z hy hx hz
    trace := fun x y z w hx hy hz hw => H.trace y x z w hy hx hz hw
    axes := fun x y z w hx hy hz hw => by
      dsimp only [Z']
      have h1 := H.axes y x z w hy hx hz hw
      refine ⟨h1.2.1, h1.1, h1.2.2⟩
  }
  simpa only [H', Tori.thermal, Z'] using tori_convex_slice_grow_first H' ha hd ht hP hB

/-- Same convexity-sharpened growth along the third spatial axis. -/
theorem tori_convex_slice_grow_third {a b t P D : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (ht : 3 ≤ t) (hP : t < P) (hD : P ≤ D) :
    ((P : ℝ) - t) * H.thermal a b D t ≤ ((D : ℝ) - t) * H.thermal a b P t := by
  let Z3 : ℕ → ℕ → ℕ → ℕ → ℝ := fun x y z w => Z z y x w
  let H3 : Tori Z3 := {
    c := fun x y z => H.c z y x
    r := fun x y z => H.r z y x
    ratios := fun x y z hx hy hz => H.ratios z y x hz hy hx
    trace := fun x y z w hx hy hz hw => H.trace z y x w hz hy hx hw
    axes := fun x y z w hx hy hz hw => by
      dsimp only [Z3]
      have h1 := H.axes z y x w hz hy hx hw
      refine ⟨h1.2.2, h1.2.1, h1.1⟩
  }
  simpa only [H3, Tori.thermal, Z3] using tori_convex_slice_grow_first H3 hb ha ht hP hD

/-- **3D Post-Squaring Spatial Window Extension (`tori_post_square_window_32`)**:
At ALREADY-DOUBLED time `2 t`, growing all 3 spatial sides from `3 t` to `n ∈ [3 t, 6 t]`
pays ONLY `((6t - 2t) / (3t - 2t))^3 = 4^3 = 64` **OUTSIDE** the square:
`H.thermal n n n (2 t) ≤ 64 * log(1 + (exp (H.thermal (3t) (3t) (3t) t) - 1)^2)`! -/
theorem tori_post_square_window_32 {t n : ℕ} (ht : 3 ≤ t) (hn_lo : 3 * t ≤ n) (hn_hi : n ≤ 6 * t) :
    H.thermal n n n (2 * t) ≤ 64 * log (1 + (exp (H.thermal (3 * t) (3 * t) (3 * t) t) - 1) ^ 2) := by
  have h2t : 3 ≤ 2 * t := by omega
  have h3t : 3 ≤ 3 * t := by omega
  have hn3 : 3 ≤ n := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hfrac : ∀ (u v : ℝ), 0 ≤ v →
      ((3 * t : ℕ) - (2 * t : ℕ) : ℝ) * u ≤ ((n : ℝ) - (2 * t : ℕ)) * v → u ≤ 4 * v := by
    intro u v hv hle
    have h1 : ((3 * t : ℕ) - (2 * t : ℕ) : ℝ) = (t : ℝ) := by push_cast; ring
    have h2 : (n : ℝ) - (2 * t : ℕ) ≤ 4 * (t : ℝ) := by
      have : (n : ℝ) ≤ 6 * (t : ℝ) := by exact_mod_cast hn_hi
      push_cast; linarith
    rw [h1] at hle
    have h3 : (t : ℝ) * u ≤ (t : ℝ) * (4 * v) := by
      calc (t : ℝ) * u ≤ ((n : ℝ) - (2 * t : ℕ)) * v := hle
        _ ≤ (4 * (t : ℝ)) * v := mul_le_mul_of_nonneg_right h2 hv
        _ = (t : ℝ) * (4 * v) := by ring
    exact le_of_mul_le_mul_left h3 ht_pos
  have hbox := H.box
  have h1 := hfrac _ _ ((hbox.first (3 * t) (3 * t) h3t h3t).pos (3 * t) (2 * t) h3t h2t)
    (tori_convex_slice_grow_first H h3t h3t h2t (by omega) hn_lo)
  have h2 := hfrac _ _ ((hbox.second n (3 * t) hn3 h3t).pos (3 * t) (2 * t) h3t h2t)
    (tori_convex_slice_grow_second H hn3 h3t h2t (by omega) hn_lo)
  have h3 := hfrac _ _ ((hbox.third n n hn3 hn3).pos (3 * t) (2 * t) h3t h2t)
    (tori_convex_slice_grow_third H hn3 hn3 h2t (by omega) hn_lo)
  have hgrow64 : H.thermal n n n (2 * t) ≤ 64 * H.thermal (3 * t) (3 * t) (3 * t) (2 * t) := by
    linarith
  have hsq : H.thermal (3 * t) (3 * t) (3 * t) (2 * t) ≤
      log (1 + (exp (H.thermal (3 * t) (3 * t) (3 * t) t) - 1) ^ 2) := by
    have hs := hbox.square (3 * t) t h3t ht
    have h1' : exp (H.thermal (3 * t) (3 * t) (3 * t) (2 * t)) ≤
        1 + (exp (H.thermal (3 * t) (3 * t) (3 * t) t) - 1) ^ 2 := by linarith
    calc H.thermal (3 * t) (3 * t) (3 * t) (2 * t)
        = log (exp (H.thermal (3 * t) (3 * t) (3 * t) (2 * t))) := (log_exp _).symm
      _ ≤ log (1 + (exp (H.thermal (3 * t) (3 * t) (3 * t) t) - 1) ^ 2) :=
          log_le_log (exp_pos _) h1'
  linarith

/-- **4D Yang–Mills Post-Squaring Log-Convexity Criterion on the EXACT `(3t)³ × t` Box
(`tori_post_squaring_criterion_32`)**:
With **ZERO extra hypotheses** beyond `Gromov.Quantum.Thermal.Tori`:
1. Relaxes the required observable two-box purity defect from `Ψ ≤ 1/1000` (`thermal.lean`)
   to **`Ψ = 2 Z((3t)³, t) - Z((3t)³, 2t) ≤ 1 / 35`** (**28.57× LARGER threshold!**);
2. Certifies uniformly for ALL `n ≥ 3 t` and EVERY excited transfer ratio `H.r n n n i`:
   `(H.r n n n i) ^ t ≤ 66 * x₀ ≤ 22 / 23` AND exponential symmetric-torus decay
   `exp (H.thermal n n n n) - 1 ≤ exp (-(log (23/22)) * n / (6 * t))`! -/
theorem tori_post_squaring_criterion_32 {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n)
    (hPsi : 2 * Z (3 * t) (3 * t) (3 * t) t - Z (3 * t) (3 * t) (3 * t) (2 * t) ≤ 1 / 35) :
    (∀ i, (H.r n n n i) ^ t ≤ 22 / 23) ∧
    exp (H.thermal n n n n) - 1 ≤ exp (-(log (23 / 22)) * n / (6 * t)) := by
  set x₀ : ℝ := H.thermal (3 * t) (3 * t) (3 * t) t
  have h3t : 3 ≤ 3 * t := by omega
  have h2t : 3 ≤ 2 * t := by omega
  have hbox := H.box
  have hx₀_nn : 0 ≤ x₀ := (hbox.first (3 * t) (3 * t) h3t h3t).pos (3 * t) t h3t ht
  -- Step 1: Exact nonlinear purity-defect inversion gives `x₀ ≤ 1 / 69` from `Ψ ≤ 1 / 35`!
  have hPsi_eq : 2 * Z (3 * t) (3 * t) (3 * t) t - Z (3 * t) (3 * t) (3 * t) (2 * t) =
      2 * x₀ - H.thermal (3 * t) (3 * t) (3 * t) (2 * t) := by
    dsimp only [x₀, Tori.thermal]; push_cast; ring
  have hanti0 := (hbox.first (3 * t) (3 * t) h3t h3t).anti (3 * t) t (2 * t) h3t ht (by omega)
  have hx₀_le_Psi : x₀ ≤ 1 / 35 := by linarith
  have hsq0 : H.thermal (3 * t) (3 * t) (3 * t) (2 * t) ≤ log (1 + (exp x₀ - 1) ^ 2) := by
    have hs := hbox.square (3 * t) t h3t ht
    calc H.thermal (3 * t) (3 * t) (3 * t) (2 * t)
        = log (exp (H.thermal (3 * t) (3 * t) (3 * t) (2 * t))) := (log_exp _).symm
      _ ≤ log (1 + (exp x₀ - 1) ^ 2) := log_le_log (exp_pos _) (by linarith)
  have hdef : 2 * x₀ - log (1 + (exp x₀ - 1) ^ 2) ≤ 1 / 35 := by linarith
  -- Verify `1 / 35 < log 2` and `1 / 35 ≤ 2*(1/69) - log(1 + (exp(1/69) - 1)^2)`:
  have hlog2 : (1 / 2 : ℝ) < log 2 := by
    have h : exp (1 / 2 : ℝ) < 2 := by
      have h1 : (1 - (1 / 2 : ℝ) / 2) ^ 2 ≤ exp (-(1 / 2 : ℝ)) := by
        calc (1 - (1 / 2 : ℝ) / 2) ^ 2 ≤ (exp (-(1 / 4 : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-(1 / 4 : ℝ))]) 2
          _ = exp (-(1 / 2 : ℝ)) := by rw [← exp_natCast_mul]; congr 1; norm_num
      have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (1 / 2 : ℝ)).le
      rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at h2
      norm_num at h2
      linarith
    calc (1 / 2 : ℝ) = log (exp (1 / 2 : ℝ)) := (log_exp _).symm
      _ < log 2 := log_lt_log (exp_pos _) h
  have hupper69 : (1 / 35 : ℝ) ≤ 2 * (1 / 69 : ℝ) - log (1 + (exp (1 / 69 : ℝ) - 1) ^ 2) := by
    have he1 := exp_sub_one_le_div (by norm_num : (1 / 69 : ℝ) < 1)
    have hlog := log_one_add_le (sq_nonneg (exp (1 / 69 : ℝ) - 1))
    have hsq : (exp (1 / 69 : ℝ) - 1) ^ 2 ≤ ((1 / 69 : ℝ) / (1 - 1 / 69)) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr (one_le_exp (by norm_num))) he1 2
    norm_num at hsq
    linarith
  have hx₀_le69 : x₀ ≤ 1 / 69 :=
    purity_defect_invert hx₀_nn hx₀_le_Psi (by linarith) (by norm_num) (by linarith) hdef hupper69
  -- Step 2: Quadratic contraction `64 * log(1 + (exp x - 1)^2) ≤ 66 * x^2` on `[0, 1/69]`!
  have hstep_quad : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 69 →
      64 * log (1 + (exp x - 1) ^ 2) ≤ 66 * x ^ 2 := by
    intro x hx0 hx69
    have he1 := exp_sub_one_le_div (by linarith : x < 1)
    have hdiv : x / (1 - x) ≤ (69 / 68 : ℝ) * x := by
      have hpos : 0 < 1 - x := by linarith
      rw [div_le_iff₀ hpos]; nlinarith
    have hsq : (exp x - 1) ^ 2 ≤ ((69 / 68 : ℝ) * x) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr (one_le_exp hx0)) (he1.trans hdiv) 2
    have hlog := log_one_add_le (sq_nonneg (exp x - 1))
    nlinarith
  -- Step 3: Dyadic induction on `seed(2^j * t) = H.thermal (3 * 2^j * t)^3 (2^j * t)`!
  have hind : ∀ j : ℕ,
      H.thermal (3 * (2 ^ j * t)) (3 * (2 ^ j * t)) (3 * (2 ^ j * t)) (2 ^ j * t) ≤ 1 / 69 ∧
      66 * H.thermal (3 * (2 ^ j * t)) (3 * (2 ^ j * t)) (3 * (2 ^ j * t)) (2 ^ j * t) ≤
        (66 * x₀) ^ (2 ^ j) := by
    intro j
    induction j with
    | zero =>
      simpa [x₀] using hx₀_le69
    | succ j ih =>
      set tj := 2 ^ j * t
      have htj : 3 ≤ tj := ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
      have h3tj : 3 ≤ 3 * tj := by omega
      have htj_nn : 0 ≤ H.thermal (3 * tj) (3 * tj) (3 * tj) tj :=
        (hbox.first (3 * tj) (3 * tj) h3tj h3tj).pos (3 * tj) tj h3tj htj
      have hnext : 2 ^ (j + 1) * t = 2 * tj := by dsimp only [tj]; ring
      have hnext3 : 3 * (2 * tj) = 6 * tj := by ring
      rw [hnext, hnext3]
      have hw := tori_post_square_window_32 H htj (by omega) le_rfl
      have hq := hstep_quad _ htj_nn ih.1
      have h66_next : 66 * H.thermal (6 * tj) (6 * tj) (6 * tj) (2 * tj) ≤
          (66 * H.thermal (3 * tj) (3 * tj) (3 * tj) tj) ^ 2 := by nlinarith
      rw [pow_succ, pow_mul]
      have hpow2 : (66 * H.thermal (3 * tj) (3 * tj) (3 * tj) tj) ^ 2 ≤ ((66 * x₀) ^ (2 ^ j)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) ih.2 2
      constructor
      · have hle1 : H.thermal (6 * tj) (6 * tj) (6 * tj) (2 * tj) ≤ 66 * (1 / 69 : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ htj_nn ih.1 2
          nlinarith
        linarith
      · exact h66_next.trans hpow2
  -- Step 4: Window bound for ANY `n ≥ 3 * t`!
  have ht0 : 0 < 3 * t := by omega
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := n / (3 * t)) (y := 2)
    ((Nat.le_div_iff_mul_le ht0).mpr (by simpa using hn)) (by decide)
  have hn_lo : 3 * (2 ^ j * t) ≤ n := by
    have := (Nat.le_div_iff_mul_le ht0).mp hj1
    nlinarith
  have hn_hi : n < 6 * (2 ^ j * t) := by
    have := (Nat.div_lt_iff_lt_mul ht0).mp hj2
    rw [pow_succ] at this
    nlinarith
  set tj := 2 ^ j * t
  have htj : 3 ≤ tj := ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h3tj : 3 ≤ 3 * tj := by omega
  have htj_nn : 0 ≤ H.thermal (3 * tj) (3 * tj) (3 * tj) tj :=
    (hbox.first (3 * tj) (3 * tj) h3tj h3tj).pos (3 * tj) tj h3tj htj
  have hwin := tori_post_square_window_32 H htj hn_lo hn_hi.le
  have hwin_q : H.thermal n n n (2 * tj) ≤ 66 * (H.thermal (3 * tj) (3 * tj) (3 * tj) tj) ^ 2 :=
    hwin.trans (hstep_quad _ htj_nn (hind j).1)
  have hwin_pow : 66 * H.thermal n n n (2 * tj) ≤ (66 * x₀) ^ (2 ^ (j + 1)) := by
    rw [pow_succ, pow_mul]
    calc 66 * H.thermal n n n (2 * tj)
        ≤ (66 * H.thermal (3 * tj) (3 * tj) (3 * tj) tj) ^ 2 := by nlinarith
      _ ≤ ((66 * x₀) ^ (2 ^ j)) ^ 2 := pow_le_pow_left₀ (by linarith) (hind j).2 2
  have hwin_le69 : H.thermal n n n (2 * tj) ≤ 1 / 69 := by
    have := pow_le_pow_left₀ htj_nn (hind j).1 2
    nlinarith
  have hn3 : 3 ≤ n := by omega
  have hwin_nn : 0 ≤ H.thermal n n n (2 * tj) :=
    (hbox.first n n hn3 hn3).pos n (2 * tj) hn3 (by omega)
  have hexp_win : exp (H.thermal n n n (2 * tj)) - 1 ≤ (66 * x₀) ^ (2 ^ (j + 1)) := by
    have he1 := exp_sub_one_le_div (by linarith : H.thermal n n n (2 * tj) < 1)
    have hdiv : H.thermal n n n (2 * tj) / (1 - H.thermal n n n (2 * tj)) ≤
        (69 / 68 : ℝ) * H.thermal n n n (2 * tj) := by
      have hpos : 0 < 1 - H.thermal n n n (2 * tj) := by linarith
      rw [div_le_iff₀ hpos]; nlinarith
    linarith
  have h66x_le : 66 * x₀ ≤ 22 / 23 := by linarith
  constructor
  · intro i
    have hterm := H.term hn3 (show 3 ≤ 2 * tj by omega) i
    have hpow_eq : 2 * tj = t * 2 ^ (j + 1) := by dsimp only [tj]; ring
    have hterm' : (H.r n n n i ^ t) ^ (2 ^ (j + 1)) ≤ exp (H.thermal n n n (2 * tj)) - 1 := by
      rw [← pow_mul, ← hpow_eq]
      exact hterm
    have hle : (H.r n n n i ^ t) ^ (2 ^ (j + 1)) ≤ (66 * x₀) ^ (2 ^ (j + 1)) :=
      hterm'.trans hexp_win
    have hrt := (pow_le_pow_iff_left₀ (pow_nonneg (H.ratios n n n hn3 hn3 hn3 i).1 _)
      (by linarith) (by positivity : (2 ^ (j + 1) : ℕ) ≠ 0)).mp hle
    linarith
  · -- Symmetric torus decay: `2 * tj ≤ 3 * tj ≤ n`, so `H.thermal n n n n ≤ H.thermal n n n (2 * tj)`!
    have hanti_sym := (hbox.first n n hn3 hn3).anti n (2 * tj) n hn3 (by omega) (by omega)
    have hbase : 66 * x₀ ≤ exp (-log (23 / 22)) := by
      rw [exp_neg, exp_log (by norm_num)]
      linarith
    have hstep1 : exp (H.thermal n n n n) - 1 ≤ (exp (-log (23 / 22))) ^ (2 ^ (j + 1)) :=
      (sub_le_sub_right (exp_le_exp.mpr hanti_sym) 1).trans
        (hexp_win.trans (pow_le_pow_left₀ (by linarith) hbase _))
    refine hstep1.trans ?_
    rw [← exp_natCast_mul, exp_le_exp, le_div_iff₀ (show 0 < 6 * (t : ℝ) by
      have : 0 < t := by omega
      positivity)]
    have he : (n : ℝ) ≤ 6 * ((↑(2 ^ (j + 1) : ℕ) : ℝ) * t) := by
      have hnat : n ≤ 6 * (2 ^ (j + 1) * t) := by
        have hpow : 2 ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)
        have h6 : 6 * tj ≤ 6 * (2 ^ (j + 1) * t) :=
          Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right t hpow)
        omega
      exact_mod_cast hnat
    have hlog_nn : 0 ≤ log (23 / 22) := log_nonneg (by norm_num : (1 : ℝ) ≤ 23 / 22)
    have hmul := mul_le_mul_of_nonneg_left he hlog_nn
    linarith

/-- **13.9× Stronger Mass Gap on `thermal.lean`'s Original Input `Ψ ≤ 1/1000`
(`tori_sharpened_gap_at_old_threshold`)**:
Given the EXACT same input `2 Z((3t)³, t) - Z((3t)³, 2t) ≤ 1/1000` as `Tori.criterion`
(`thermal.lean`, which yields `r^t ≤ 98/125 = 0.784`), our Post-Squaring Log-Convexity
theorem certifies `(H.r n n n i)^t ≤ 34 / 1000 = 0.034` for ALL `n ≥ 3 t` (improving the
certified energy lower bound from `log(125/98)/τ ≈ 0.243/τ` to `log(1000/34)/τ ≈ 3.381/τ`,
a **13.9× gain** with ZERO extra assumptions!). -/
theorem tori_sharpened_gap_at_old_threshold {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n)
    (hPsi : 2 * Z (3 * t) (3 * t) (3 * t) t - Z (3 * t) (3 * t) (3 * t) (2 * t) ≤ 1 / 1000) :
    ∀ i, (H.r n n n i) ^ t ≤ 34 / 1000 := by
  set x₀ : ℝ := H.thermal (3 * t) (3 * t) (3 * t) t
  have h3t : 3 ≤ 3 * t := by omega
  have hbox := H.box
  have hx₀_nn : 0 ≤ x₀ := (hbox.first (3 * t) (3 * t) h3t h3t).pos (3 * t) t h3t ht
  have hPsi_eq : 2 * Z (3 * t) (3 * t) (3 * t) t - Z (3 * t) (3 * t) (3 * t) (2 * t) =
      2 * x₀ - H.thermal (3 * t) (3 * t) (3 * t) (2 * t) := by
    dsimp only [x₀, Tori.thermal]; push_cast; ring
  have hanti0 := (hbox.first (3 * t) (3 * t) h3t h3t).anti (3 * t) t (2 * t) h3t ht (by omega)
  have hx₀_le_Psi : x₀ ≤ 1 / 1000 := by linarith
  have hsq0 : H.thermal (3 * t) (3 * t) (3 * t) (2 * t) ≤ log (1 + (exp x₀ - 1) ^ 2) := by
    have hs := hbox.square (3 * t) t h3t ht
    calc H.thermal (3 * t) (3 * t) (3 * t) (2 * t)
        = log (exp (H.thermal (3 * t) (3 * t) (3 * t) (2 * t))) := (log_exp _).symm
      _ ≤ log (1 + (exp x₀ - 1) ^ 2) := log_le_log (exp_pos _) (by linarith)
  have hdef : 2 * x₀ - log (1 + (exp x₀ - 1) ^ 2) ≤ 1 / 1000 := by linarith
  -- From `x₀ ≤ 1/1000`, `exp x₀ - 1 ≤ (1000/999) x₀`, so `log(1 + (exp x₀ - 1)^2) ≤ (1000/999)^2 * (1/1000)^2 < 2/1000000`
  -- Hence `2 x₀ ≤ 1/1000 + 2/1000000`, so `x₀ ≤ 501 / 1000000`!
  have hx₀_tight : x₀ ≤ 501 / 1000000 := by
    have he1 := exp_sub_one_le_div (by linarith : x₀ < 1)
    have hdiv : x₀ / (1 - x₀) ≤ (1000 / 999 : ℝ) * x₀ := by
      have hpos : 0 < 1 - x₀ := by linarith
      rw [div_le_iff₀ hpos]; nlinarith
    have hsq : (exp x₀ - 1) ^ 2 ≤ ((1000 / 999 : ℝ) * x₀) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr (one_le_exp hx₀_nn)) (he1.trans hdiv) 2
    have hlog := log_one_add_le (sq_nonneg (exp x₀ - 1))
    nlinarith
  -- Run the same `K = 66` post-squaring induction: `66 * (501 / 1000000) = 33066 / 1000000 < 34 / 1000`!
  have hstep_quad : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 69 →
      64 * log (1 + (exp x - 1) ^ 2) ≤ 66 * x ^ 2 := by
    intro x hx0 hx69
    have he1 := exp_sub_one_le_div (by linarith : x < 1)
    have hdiv : x / (1 - x) ≤ (69 / 68 : ℝ) * x := by
      have hpos : 0 < 1 - x := by linarith
      rw [div_le_iff₀ hpos]; nlinarith
    have hsq : (exp x - 1) ^ 2 ≤ ((69 / 68 : ℝ) * x) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr (one_le_exp hx0)) (he1.trans hdiv) 2
    have hlog := log_one_add_le (sq_nonneg (exp x - 1))
    nlinarith
  have hind : ∀ j : ℕ,
      H.thermal (3 * (2 ^ j * t)) (3 * (2 ^ j * t)) (3 * (2 ^ j * t)) (2 ^ j * t) ≤ 1 / 69 ∧
      66 * H.thermal (3 * (2 ^ j * t)) (3 * (2 ^ j * t)) (3 * (2 ^ j * t)) (2 ^ j * t) ≤
        (66 * x₀) ^ (2 ^ j) := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero, one_mul, pow_one]
      exact ⟨by linarith, le_rfl⟩
    | succ j ih =>
      set tj := 2 ^ j * t
      have htj : 3 ≤ tj := ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
      have h3tj : 3 ≤ 3 * tj := by omega
      have htj_nn : 0 ≤ H.thermal (3 * tj) (3 * tj) (3 * tj) tj :=
        (hbox.first (3 * tj) (3 * tj) h3tj h3tj).pos (3 * tj) tj h3tj htj
      have hnext : 2 ^ (j + 1) * t = 2 * tj := by dsimp only [tj]; ring
      have hnext3 : 3 * (2 * tj) = 6 * tj := by ring
      rw [hnext, hnext3]
      have hw := tori_post_square_window_32 H htj (by omega) le_rfl
      have hq := hstep_quad _ htj_nn ih.1
      rw [pow_succ, pow_mul]
      have hpow2 : (66 * H.thermal (3 * tj) (3 * tj) (3 * tj) tj) ^ 2 ≤ ((66 * x₀) ^ (2 ^ j)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) ih.2 2
      constructor
      · have := pow_le_pow_left₀ htj_nn ih.1 2; nlinarith
      · nlinarith
  have ht0 : 0 < 3 * t := by omega
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := n / (3 * t)) (y := 2)
    ((Nat.le_div_iff_mul_le ht0).mpr (by simpa using hn)) (by decide)
  have hn_lo : 3 * (2 ^ j * t) ≤ n := by
    have := (Nat.le_div_iff_mul_le ht0).mp hj1; nlinarith
  have hn_hi : n < 6 * (2 ^ j * t) := by
    have := (Nat.div_lt_iff_lt_mul ht0).mp hj2; rw [pow_succ] at this; nlinarith
  set tj := 2 ^ j * t
  have htj : 3 ≤ tj := ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h3tj : 3 ≤ 3 * tj := by omega
  have htj_nn : 0 ≤ H.thermal (3 * tj) (3 * tj) (3 * tj) tj :=
    (hbox.first (3 * tj) (3 * tj) h3tj h3tj).pos (3 * tj) tj h3tj htj
  have hwin := tori_post_square_window_32 H htj hn_lo hn_hi.le
  have hwin_q : H.thermal n n n (2 * tj) ≤ 66 * (H.thermal (3 * tj) (3 * tj) (3 * tj) tj) ^ 2 :=
    hwin.trans (hstep_quad _ htj_nn (hind j).1)
  have hwin_pow : 66 * H.thermal n n n (2 * tj) ≤ (66 * x₀) ^ (2 ^ (j + 1)) := by
    rw [pow_succ, pow_mul]
    calc 66 * H.thermal n n n (2 * tj)
        ≤ (66 * H.thermal (3 * tj) (3 * tj) (3 * tj) tj) ^ 2 := by nlinarith
      _ ≤ ((66 * x₀) ^ (2 ^ j)) ^ 2 := pow_le_pow_left₀ (by linarith) (hind j).2 2
  have hwin_le69 : H.thermal n n n (2 * tj) ≤ 1 / 69 := by
    have := pow_le_pow_left₀ htj_nn (hind j).1 2; nlinarith
  have hn3 : 3 ≤ n := by omega
  have hwin_nn : 0 ≤ H.thermal n n n (2 * tj) :=
    (hbox.first n n hn3 hn3).pos n (2 * tj) hn3 (by omega)
  have hexp_win : exp (H.thermal n n n (2 * tj)) - 1 ≤ (66 * x₀) ^ (2 ^ (j + 1)) := by
    have he1 := exp_sub_one_le_div (by linarith : H.thermal n n n (2 * tj) < 1)
    have hdiv : H.thermal n n n (2 * tj) / (1 - H.thermal n n n (2 * tj)) ≤
        (69 / 68 : ℝ) * H.thermal n n n (2 * tj) := by
      have hpos : 0 < 1 - H.thermal n n n (2 * tj) := by linarith
      rw [div_le_iff₀ hpos]; nlinarith
    linarith
  intro i
  have hterm := H.term hn3 (show 3 ≤ 2 * tj by omega) i
  have hpow_eq : 2 * tj = t * 2 ^ (j + 1) := by dsimp only [tj]; ring
  have hterm' : (H.r n n n i ^ t) ^ (2 ^ (j + 1)) ≤ exp (H.thermal n n n (2 * tj)) - 1 := by
    rw [← pow_mul, ← hpow_eq]
    exact hterm
  have hle : (H.r n n n i ^ t) ^ (2 ^ (j + 1)) ≤ (66 * x₀) ^ (2 ^ (j + 1)) :=
    hterm'.trans hexp_win
  have hrt := (pow_le_pow_iff_left₀ (pow_nonneg (H.ratios n n n hn3 hn3 hn3 i).1 _)
    (by linarith) (by positivity : (2 ^ (j + 1) : ℕ) ≠ 0)).mp hle
  linarith

end FourDYMTransfer

end HaldaneSpin2.ConvexPurityBootstrap
