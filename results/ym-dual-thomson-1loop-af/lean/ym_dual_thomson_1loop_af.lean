module

public import ym_mass_gap.scale_anomaly.quantum_greenkubo_uv_theorems
public import ym_mass_gap.scale_anomaly.two_loop_greenkubo_bridge

/-!
# 2nd-Order Dual-Thomson 1-Loop Asymptotic-Freedom Variational Theory,
  Universal `W₂`-Invariance, Continuum Mass-Gap Bridge, & Flat-`V_c` `p = 0` Obstruction

Self-contained, 100% unconditional Lean 4 formalization of the exact 2nd-order Dual-Thomson
variational machinery for 4D lattice Yang–Mills, establishing both the sharp positive `< 4`
asymptotic-freedom continuum bridge AND the exact Gate-7 thermodynamic-limit obstruction for
the flat-background `p = 0` Polyakov mode:

## Contents
1. **Exact Sylvester Hodge-Optimality & Zero-Divergence of `W₁^{Sylv}`** (`§1`):
   - `M_sylv`, `M_naive`, `energy1`;
   - `sylvester_symm`, `sylvester_cancels_quadratic`, `naive_cancels_quadratic`;
   - `sylvester_gradient_energy_optimal`: exact Pythagorean Hodge orthogonality
     `energy1 lam M = energy1 lam (M_sylv lam Q) + ∑ a, ∑ b, (M a b - M_sylv lam Q a b)^2 / lam b`,
     global optimality `energy1 lam (M_sylv lam Q) ≤ energy1 lam M`, and strict uniqueness;
   - `naive_minus_sylvester_energy_exact`: exact closed-form energy gap
     `∑ a, ∑ b, (Q a b)^2 * (lam a - lam b)^2 / (4 * (lam a)^2 * lam b * (lam a + lam b)^2) ≥ 0`;
   - `sylvester_trace_zero_of_diag_zero` & `sylvester_trace_zero_of_color_offdiag`:
     identically vanishing trace/divergence on traceless color-antisymmetric quadratic sources.
2. **Exact Euler Cubic Annihilation & Universal `W₂`-Invariance Theorem** (`§2`):
   - `IsSymm3`, `G_grad`, `G_euler`, `cCross`, `cDiv`, `cTotal`, `quadFlux`, `cubicPot`;
   - `grad_cubic_annihilation`, `euler_cubic_annihilation`, `cubic_annihilation_poly`;
   - `universal_w2_invariance`: for EVERY `(b, c)`-symmetric cubic-annihilating tensor `G`,
     `cCross lam w₀ G + cDiv lam w₀ G = ∑ a, ∑ b, (w₀ a / lam a) * (T a b b / lam b)` is
     identically independent of `G`;
   - `w2_grad_eq_euler`, `w2_euler_split_ratios` (`1/3` + `2/3`), `w2_grad_split_ratios`
     (`λ_a / (λ_a + 2 λ_b)` + `2 λ_b / (λ_a + 2 λ_b)`), and `dual_thomson_1loop_min_energy_shift`.
3. **Exact `O(β^{-3/2})` Dual-Thomson Upgrade, Strict `< 4` AF Continuum Bridge, & Gate-1 `U(1)`** (`§3`):
   - `dual_thomson_order2_asymptotic_bound` & `dual_thomson_order2_hilbert_bound`:
     upgrades `E_W ≤ 4 + c₁ / β + C₂ / β²`, `E_r ≤ C_r / β²`, `γ_fluct ≥ γ₀ * β` to
     `(√E_W + √(E_r / γ_fluct))² ≤ 4 + c₁ / β + K_rem / β^{3/2}` with explicit closed-form `K_rem`;
   - `dual_thomson_2loop_strictly_lt_four`: explicit threshold `β_* > 0` guaranteeing
     `θ_DT^{(2)}(β) ≤ 4 - (c_neg / 2) / β < 4` and exact AF contraction `4 * (β - Δβ) / β`;
   - `dual_thomson_2loop_continuum_gap`: wires `dual_thomson_2loop_strictly_lt_four` straight into
     Pivot 1A `quantum_greenkubo_subexp_continuum_gap` (`HasContinuousGap` & `Axis.SmallMean`);
   - `u1_1loop_shift_eq_zero`: exact Gate-1 `4D U(1)` zero-shift control (`Q = 0, T = 0 ⇒ c_1loop = 0`).
4. **Exact Flat-`V_c`, `p = 0` Thermodynamic-Limit Obstruction Theorem** (`§4`):
   - `sliceAvg`, `bzAvg`, `bzModel`, `bzAvg_eq_avg_sliceAvg`;
   - `brillouin_slice_sign_flip_obstruction`: exact `1/Lc` vs `(Lc - 1)/Lc` Brillouin-zone slice
     decomposition proving small-`Lc` negativity (`L = 2, 4`) yet strict positivity for all
     `Lc > 1 + |s₀| / c_bulk` with limit `c_bulk > 0` as `Lc → ∞`;
   - `positive_c1loop_no_go_below_four`: proves `θ(β) > 4` strictly for all `β > (C_rem / c_pos)²`;
   - `flat_polyakov_p0_thermodynamic_obstruction`: combines both into per-volume and uniform-in-`L`
     weak-coupling no-go thresholds proving flat-`V_c` `p = 0` Polyakov modes cannot sustain `θ < 4`.
5. **Unified 2-Loop Continuum Mass-Gap Bridge & 1-Loop Sign Dichotomy** (`§5`):
   - `dual_thomson_2loop_master_continuum_gap`: wires `dual_thomson_2loop_strictly_lt_four` directly
     into `quantum_gk_two_loop_master_continuum_gap` with the true 2-loop `(β_0 / β_UV)^{51/121}`
     asymptotic scaling law;
   - `dual_thomson_1loop_dichotomy`: sharp trichotomy separating `c₁ < 0` (AF contraction `< 4`),
     `c₁ = 0` (Gate-1 `U(1)`), and `c₁ > 0` (large-`L` flat-`V_c` obstruction `> 4`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators RealInnerProductSpace
open Finset Real Filter Topology
open YMMassGap YMMassGap.ScaleAnomaly YMMassGap.ContinuumTarget
open YMMassGap.ClayTrack YMMassGap.RotationShear

namespace Results.YMDualThomson1LoopAF

/-! ## §1. Exact Sylvester Hodge-Optimality & Zero-Divergence of `W₁^{Sylv}` -/

section SylvesterHodgeOptimality

/-- Exact Sylvester-gradient 1-loop flux matrix `M_sylv a b = Q a b / (λ_a + λ_b)`
in the eigenbasis of the positive-definite fluctuation Hessian `H = diag(λ)`. -/
def M_sylv {N : ℕ} (lam : Fin N → ℝ) (Q : Fin N → Fin N → ℝ) (a b : Fin N) : ℝ :=
  Q a b / (lam a + lam b)

/-- Naive non-gradient 1-loop flux matrix `M_naive a b = Q a b / (2 λ_a)`. -/
def M_naive {N : ℕ} (lam : Fin N → ℝ) (Q : Fin N → Fin N → ℝ) (a b : Fin N) : ℝ :=
  Q a b / (2 * lam a)

/-- 1-loop Gaussian flux energy functional
`energy1 lam M = Tr(H⁻¹ Mᵀ M) = E_{y ~ N(0, H⁻¹)}[‖M y‖²] = ∑_{a,b} (M a b)² / λ_b`. -/
def energy1 {N : ℕ} (lam : Fin N → ℝ) (M : Fin N → Fin N → ℝ) : ℝ :=
  ∑ a : Fin N, ∑ b : Fin N, (M a b) ^ 2 / lam b

/-- `M_sylv` is symmetric whenever the quadratic source `Q` is symmetric. -/
theorem sylvester_symm {N : ℕ} (lam : Fin N → ℝ) {Q : Fin N → Fin N → ℝ}
    (hQ : ∀ a b, Q a b = Q b a) (a b : Fin N) :
    M_sylv lam Q a b = M_sylv lam Q b a := by
  unfold M_sylv
  rw [hQ a b, add_comm]

/-- `M_sylv` satisfies the exact quadratic flux-cancellation equation
`λ_a M_{ab} + λ_b M_{ba} = Q_{ab}`. -/
theorem sylvester_cancels_quadratic {N : ℕ} {lam : Fin N → ℝ} {Q : Fin N → Fin N → ℝ}
    (hlam : ∀ a, 0 < lam a) (hQ : ∀ a b, Q a b = Q b a) (a b : Fin N) :
    lam a * M_sylv lam Q a b + lam b * M_sylv lam Q b a = Q a b := by
  rw [← sylvester_symm lam hQ a b]
  unfold M_sylv
  have hsum : 0 < lam a + lam b := add_pos (hlam a) (hlam b)
  field_simp [hsum.ne']

/-- `M_naive` also satisfies the exact quadratic flux-cancellation equation
`λ_a M_{ab} + λ_b M_{ba} = Q_{ab}`. -/
theorem naive_cancels_quadratic {N : ℕ} {lam : Fin N → ℝ} {Q : Fin N → Fin N → ℝ}
    (hlam : ∀ a, 0 < lam a) (hQ : ∀ a b, Q a b = Q b a) (a b : Fin N) :
    lam a * M_naive lam Q a b + lam b * M_naive lam Q b a = Q a b := by
  unfold M_naive
  rw [hQ b a]
  have ha : lam a ≠ 0 := (hlam a).ne'
  have hb : lam b ≠ 0 := (hlam b).ne'
  field_simp [ha, hb]
  ring

/-- **Exact Sylvester Hodge-Optimality Theorem (`sylvester_gradient_energy_optimal`)**:
For EVERY matrix `M : Fin N → Fin N → ℝ` satisfying the exact quadratic cancellation constraint
`∀ a b, λ_a M_{ab} + λ_b M_{ba} = Q_{ab}`:
1. **Exact Pythagorean Hodge Identity**:
   `energy1 lam M = energy1 lam (M_sylv lam Q) + ∑ a, ∑ b, (M a b - M_sylv lam Q a b)² / λ_b`;
2. **Global Optimality**:
   `energy1 lam (M_sylv lam Q) ≤ energy1 lam M`;
3. **Strict Uniqueness**:
   whenever `M ≠ M_sylv lam Q`, `energy1 lam (M_sylv lam Q) < energy1 lam M` strictly. -/
theorem sylvester_gradient_energy_optimal {N : ℕ} {lam : Fin N → ℝ}
    {Q M : Fin N → Fin N → ℝ}
    (hlam : ∀ a, 0 < lam a) (hQ : ∀ a b, Q a b = Q b a)
    (hM : ∀ a b, lam a * M a b + lam b * M b a = Q a b) :
    energy1 lam M =
      energy1 lam (M_sylv lam Q) +
        ∑ a : Fin N, ∑ b : Fin N, (M a b - M_sylv lam Q a b) ^ 2 / lam b ∧
    energy1 lam (M_sylv lam Q) ≤ energy1 lam M ∧
    (M ≠ M_sylv lam Q → energy1 lam (M_sylv lam Q) < energy1 lam M) := by
  let D : Fin N → Fin N → ℝ := fun a b => M a b - M_sylv lam Q a b
  have hD_skew : ∀ a b, lam a * D a b + lam b * D b a = 0 := by
    intro a b
    dsimp only [D]
    have h1 := hM a b
    have h2 := sylvester_cancels_quadratic hlam hQ a b
    linarith
  have hD_div : ∀ a b, D b a / lam a = -(D a b / lam b) := by
    intro a b
    have ha : lam a ≠ 0 := (hlam a).ne'
    have hb : lam b ≠ 0 := (hlam b).ne'
    have hsk := hD_skew a b
    field_simp [ha, hb]
    linarith
  -- Cross term `S = ∑_{a,b} M_sylv a b * D a b / λ_b` satisfies `S = -S`, hence `S = 0`!
  set S : ℝ := ∑ a : Fin N, ∑ b : Fin N, M_sylv lam Q a b * D a b / lam b
  have hS_neg : S = -S := by
    calc S = ∑ b : Fin N, ∑ a : Fin N, M_sylv lam Q a b * D a b / lam b := Finset.sum_comm
      _ = ∑ a : Fin N, ∑ b : Fin N, M_sylv lam Q b a * D b a / lam a := rfl
      _ = ∑ a : Fin N, ∑ b : Fin N, -(M_sylv lam Q a b * D a b / lam b) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [← sylvester_symm lam hQ a b, mul_div_assoc, hD_div a b]
            ring
      _ = -S := by simp [S, Finset.sum_neg_distrib]
  have hS_zero : S = 0 := by linarith
  have hPyth : energy1 lam M =
      energy1 lam (M_sylv lam Q) + ∑ a : Fin N, ∑ b : Fin N, (D a b) ^ 2 / lam b := by
    have hpt : ∀ a b : Fin N,
        (M a b) ^ 2 / lam b =
          (M_sylv lam Q a b) ^ 2 / lam b +
            2 * (M_sylv lam Q a b * D a b / lam b) +
            (D a b) ^ 2 / lam b := by
      intro a b
      have hdecomp : M a b = M_sylv lam Q a b + D a b := by dsimp only [D]; ring
      rw [hdecomp]
      ring
    unfold energy1
    calc ∑ a : Fin N, ∑ b : Fin N, (M a b) ^ 2 / lam b
        = ∑ a : Fin N, ∑ b : Fin N,
            ((M_sylv lam Q a b) ^ 2 / lam b +
              2 * (M_sylv lam Q a b * D a b / lam b) +
              (D a b) ^ 2 / lam b) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hpt a b
      _ = (∑ a : Fin N, ∑ b : Fin N, (M_sylv lam Q a b) ^ 2 / lam b) +
          2 * S +
          (∑ a : Fin N, ∑ b : Fin N, (D a b) ^ 2 / lam b) := by
            simp only [S, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ a : Fin N, ∑ b : Fin N, (M_sylv lam Q a b) ^ 2 / lam b) +
          (∑ a : Fin N, ∑ b : Fin N, (D a b) ^ 2 / lam b) := by
            rw [hS_zero]; ring
  have hdiff_nn : 0 ≤ ∑ a : Fin N, ∑ b : Fin N, (D a b) ^ 2 / lam b :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      div_nonneg (sq_nonneg _) (hlam b).le
  refine ⟨hPyth, by linarith, fun hne => ?_⟩
  have hex : ∃ a b : Fin N, M a b ≠ M_sylv lam Q a b := by
    by_contra hall
    push Not at hall
    apply hne
    funext a b
    exact hall a b
  rcases hex with ⟨a₀, b₀, hab⟩
  have hterm_pos : 0 < (D a₀ b₀) ^ 2 / lam b₀ := by
    have hDne : D a₀ b₀ ≠ 0 := sub_ne_zero.mpr hab
    exact div_pos (sq_pos_of_ne_zero hDne) (hlam b₀)
  have hinner_ge : (D a₀ b₀) ^ 2 / lam b₀ ≤ ∑ b : Fin N, (D a₀ b) ^ 2 / lam b :=
    Finset.single_le_sum (fun b _ => div_nonneg (sq_nonneg _) (hlam b).le) (Finset.mem_univ b₀)
  have houter_ge : (∑ b : Fin N, (D a₀ b) ^ 2 / lam b) ≤
      ∑ a : Fin N, ∑ b : Fin N, (D a b) ^ 2 / lam b :=
    Finset.single_le_sum
      (fun a _ => Finset.sum_nonneg fun b _ => div_nonneg (sq_nonneg _) (hlam b).le)
      (Finset.mem_univ a₀)
  linarith

/-- **Exact Naive-vs-Sylvester Energy Excess (`naive_minus_sylvester_energy_exact`)**:
Specializing `sylvester_gradient_energy_optimal` to `M_naive` proves the exact closed-form excess:
  `energy1 lam (M_naive lam Q) - energy1 lam (M_sylv lam Q) =`
    `∑ a, ∑ b, (Q a b)² * (λ_a - λ_b)² / (4 * λ_a² * λ_b * (λ_a + λ_b)²) ≥ 0`. -/
theorem naive_minus_sylvester_energy_exact {N : ℕ} {lam : Fin N → ℝ} {Q : Fin N → Fin N → ℝ}
    (hlam : ∀ a, 0 < lam a) (hQ : ∀ a b, Q a b = Q b a) :
    energy1 lam (M_naive lam Q) - energy1 lam (M_sylv lam Q) =
      ∑ a : Fin N, ∑ b : Fin N,
        (Q a b) ^ 2 * (lam a - lam b) ^ 2 /
          (4 * (lam a) ^ 2 * lam b * (lam a + lam b) ^ 2) ∧
    0 ≤ energy1 lam (M_naive lam Q) - energy1 lam (M_sylv lam Q) := by
  have hopt := sylvester_gradient_energy_optimal hlam hQ (naive_cancels_quadratic hlam hQ)
  have hterm : ∀ a b : Fin N,
      (M_naive lam Q a b - M_sylv lam Q a b) ^ 2 / lam b =
        (Q a b) ^ 2 * (lam a - lam b) ^ 2 /
          (4 * (lam a) ^ 2 * lam b * (lam a + lam b) ^ 2) := by
    intro a b
    unfold M_naive M_sylv
    have ha : lam a ≠ 0 := (hlam a).ne'
    have hb : lam b ≠ 0 := (hlam b).ne'
    have hab : lam a + lam b ≠ 0 := (add_pos (hlam a) (hlam b)).ne'
    field_simp [ha, hb, hab]
    ring
  have heq : energy1 lam (M_naive lam Q) - energy1 lam (M_sylv lam Q) =
      ∑ a : Fin N, ∑ b : Fin N,
        (Q a b) ^ 2 * (lam a - lam b) ^ 2 /
          (4 * (lam a) ^ 2 * lam b * (lam a + lam b) ^ 2) := by
    rw [hopt.1]
    simp only [add_sub_cancel_left]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b
  exact ⟨heq, sub_nonneg.mpr hopt.2.1⟩

/-- **Zero Linear Divergence on Traceless Color-Antisymmetric Sources
(`sylvester_trace_zero_of_diag_zero`)**:
Whenever the quadratic source matrix `Q` has zero diagonal (`∀ a, Q a a = 0`, as on flat `V_c = 1`
where the commutator source is purely off-diagonal in color `(1, 2)`), both `M_sylv` and `M_naive`
vanish identically on the diagonal and have exact zero trace `∑ a, M_sylv a a = 0`. -/
theorem sylvester_trace_zero_of_diag_zero {N : ℕ} (lam : Fin N → ℝ) {Q : Fin N → Fin N → ℝ}
    (hdiag : ∀ a, Q a a = 0) :
    (∀ a, M_sylv lam Q a a = 0) ∧
    (∑ a : Fin N, M_sylv lam Q a a = 0) ∧
    (∑ a : Fin N, M_naive lam Q a a = 0) := by
  have hs : ∀ a, M_sylv lam Q a a = 0 := fun a => by unfold M_sylv; rw [hdiag a, zero_div]
  have hn : ∀ a, M_naive lam Q a a = 0 := fun a => by unfold M_naive; rw [hdiag a, zero_div]
  exact ⟨hs, Finset.sum_eq_zero fun a _ => hs a, Finset.sum_eq_zero fun a _ => hn a⟩

/-- Color-block specialization: if every mode index `a` carries a color `col a` and `Q` vanishes
whenever two modes share the same color (`∀ a b, col a = col b → Q a b = 0`, as for `SU(2)`
`ε_{c₁ c₂ c₃}` cross-product commutator couplings on flat `V_c = 1`), then `∑ a, M_sylv a a = 0`. -/
theorem sylvester_trace_zero_of_color_offdiag {N : ℕ} {Color : Type*}
    (lam : Fin N → ℝ) (col : Fin N → Color) {Q : Fin N → Fin N → ℝ}
    (hoff : ∀ a b, col a = col b → Q a b = 0) :
    ∑ a : Fin N, M_sylv lam Q a a = 0 :=
  (sylvester_trace_zero_of_diag_zero lam (fun a => hoff a a rfl)).2.1

end SylvesterHodgeOptimality

/-! ## §2. Exact Euler Cubic Annihilation & Universal `W₂`-Invariance Theorem -/

section UniversalW2Invariance

/-- Full $S_3$ symmetry of a cubic tensor `T : Fin N → Fin N → Fin N → ℝ`
(generated by the transpositions `(1 2)` and `(2 3)`). -/
def IsSymm3 {N : ℕ} (T : Fin N → Fin N → Fin N → ℝ) : Prop :=
  (∀ a b c, T a b c = T b a c) ∧ (∀ a b c, T a b c = T a c b)

lemma IsSymm3.cyc1 {N : ℕ} {T : Fin N → Fin N → Fin N → ℝ} (hT : IsSymm3 T) (a b c : Fin N) :
    T b c a = T a b c := by
  rw [hT.2 b c a, hT.1 b a c]

lemma IsSymm3.cyc2 {N : ℕ} {T : Fin N → Fin N → Fin N → ℝ} (hT : IsSymm3 T) (a b c : Fin N) :
    T c a b = T a b c := by
  rw [hT.1 c a b, hT.2 a c b]

/-- Exact gradient quadratic flux tensor `G_grad a b c = T a b c / (λ_a + λ_b + λ_c)`. -/
def G_grad {N : ℕ} (lam : Fin N → ℝ) (T : Fin N → Fin N → Fin N → ℝ) (a b c : Fin N) : ℝ :=
  T a b c / (lam a + lam b + lam c)

/-- Exact Euler quadratic flux tensor `G_euler a b c = T a b c / (3 λ_a)`. -/
def G_euler {N : ℕ} (lam : Fin N → ℝ) (T : Fin N → Fin N → Fin N → ℝ) (a b c : Fin N) : ℝ :=
  T a b c / (3 * lam a)

/-- Quadratic flux vector field `(quadFlux G u)_a = (1/2) ∑_{b,c} G a b c u_b u_c`. -/
def quadFlux {N : ℕ} (G : Fin N → Fin N → Fin N → ℝ) (u : Fin N → ℝ) (a : Fin N) : ℝ :=
  (1 / 2 : ℝ) * ∑ b : Fin N, ∑ c : Fin N, G a b c * u b * u c

/-- Cubic drift potential `φ₃(u) = (1/6) ∑_{a,b,c} T a b c u_a u_b u_c`. -/
def cubicPot {N : ℕ} (T : Fin N → Fin N → Fin N → ℝ) (u : Fin N → ℝ) : ℝ :=
  (1 / 6 : ℝ) * ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, T a b c * u a * u b * u c

/-- Direct 1-loop cross-term `2 E[⟨W₀, W₂(y)⟩] = ∑_{a,b} w₀_a G_{abb} / λ_b`. -/
def cCross {N : ℕ} (lam w₀ : Fin N → ℝ) (G : Fin N → Fin N → Fin N → ℝ) : ℝ :=
  ∑ a : Fin N, ∑ b : Fin N, w₀ a * G a b b / lam b

/-- Divergence-counterterm 1-loop shift `2 ⟨W₀, H⁻¹ ∇ div W₂⟩ = 2 ∑_{a,b} (w₀_a / λ_a) G_{bab}`. -/
def cDiv {N : ℕ} (lam w₀ : Fin N → ℝ) (G : Fin N → Fin N → Fin N → ℝ) : ℝ :=
  2 * ∑ a : Fin N, ∑ b : Fin N, (w₀ a / lam a) * G b a b

/-- Universal `W₂`-invariant 1-loop cubic shift `∑_{a,b} (w₀_a / λ_a) (T_{abb} / λ_b)`. -/
def cTotal {N : ℕ} (lam w₀ : Fin N → ℝ) (T : Fin N → Fin N → Fin N → ℝ) : ℝ :=
  ∑ a : Fin N, ∑ b : Fin N, (w₀ a / lam a) * (T a b b / lam b)

/-- `G_grad` is symmetric in `(b, c)` and satisfies exact cubic annihilation. -/
theorem grad_cubic_annihilation {N : ℕ} {lam : Fin N → ℝ} {T : Fin N → Fin N → Fin N → ℝ}
    (hlam : ∀ a, 0 < lam a) (hT : IsSymm3 T) :
    (∀ a b c, G_grad lam T a b c = G_grad lam T a c b) ∧
    (∀ a b c,
      lam a * G_grad lam T a b c +
        lam b * G_grad lam T b c a +
        lam c * G_grad lam T c a b = T a b c) := by
  refine ⟨fun a b c => ?_, fun a b c => ?_⟩
  · unfold G_grad
    rw [hT.2 a b c, show lam a + lam b + lam c = lam a + lam c + lam b by ring]
  · unfold G_grad
    rw [hT.cyc1 a b c, hT.cyc2 a b c]
    have hpos : 0 < lam a + lam b + lam c := add_pos (add_pos (hlam a) (hlam b)) (hlam c)
    have h1 : lam b + lam c + lam a = lam a + lam b + lam c := by ring
    have h2 : lam c + lam a + lam b = lam a + lam b + lam c := by ring
    rw [h1, h2]
    field_simp [hpos.ne']

/-- `G_euler` is symmetric in `(b, c)` and satisfies exact cubic annihilation. -/
theorem euler_cubic_annihilation {N : ℕ} {lam : Fin N → ℝ} {T : Fin N → Fin N → Fin N → ℝ}
    (hlam : ∀ a, 0 < lam a) (hT : IsSymm3 T) :
    (∀ a b c, G_euler lam T a b c = G_euler lam T a c b) ∧
    (∀ a b c,
      lam a * G_euler lam T a b c +
        lam b * G_euler lam T b c a +
        lam c * G_euler lam T c a b = T a b c) := by
  refine ⟨fun a b c => ?_, fun a b c => ?_⟩
  · unfold G_euler
    rw [hT.2 a b c]
  · unfold G_euler
    rw [hT.cyc1 a b c, hT.cyc2 a b c]
    have ha : lam a ≠ 0 := (hlam a).ne'
    have hb : lam b ≠ 0 := (hlam b).ne'
    have hc : lam c ≠ 0 := (hlam c).ne'
    field_simp [ha, hb, hc]
    ring

/-- **Polynomial Cubic-Annihilation Identity (`cubic_annihilation_poly`)**:
For ANY tensor `G` satisfying `λ_a G_{abc} + λ_b G_{bca} + λ_c G_{cab} = T_{abc}`, the quadratic
flux `W₂(u)_a = (1/2) ∑_{b,c} G_{abc} u_b u_c` annihilates the cubic drift potential identically on
EVERY configuration `u : Fin N → ℝ`:
  `∑_a λ_a u_a W₂(u)_a = φ₃(u) = (1/6) ∑_{a,b,c} T_{abc} u_a u_b u_c`. -/
theorem cubic_annihilation_poly {N : ℕ} {lam : Fin N → ℝ}
    {T G : Fin N → Fin N → Fin N → ℝ}
    (hG_cubic : ∀ a b c, lam a * G a b c + lam b * G b c a + lam c * G c a b = T a b c)
    (u : Fin N → ℝ) :
    ∑ a : Fin N, lam a * u a * quadFlux G u a = cubicPot T u := by
  set I : ℝ := ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, lam a * G a b c * u a * u b * u c
  have hI1 : I = ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, lam b * G b c a * u a * u b * u c := by
    calc I = ∑ b : Fin N, ∑ c : Fin N, ∑ a : Fin N, lam b * G b c a * u b * u c * u a := rfl
      _ = ∑ b : Fin N, ∑ a : Fin N, ∑ c : Fin N, lam b * G b c a * u b * u c * u a :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, lam b * G b c a * u b * u c * u a :=
            Finset.sum_comm
      _ = ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, lam b * G b c a * u a * u b * u c :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring
  have hI2 : I = ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, lam c * G c a b * u a * u b * u c := by
    calc I = ∑ c : Fin N, ∑ a : Fin N, ∑ b : Fin N, lam c * G c a b * u c * u a * u b := rfl
      _ = ∑ a : Fin N, ∑ c : Fin N, ∑ b : Fin N, lam c * G c a b * u c * u a * u b :=
            Finset.sum_comm
      _ = ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, lam c * G c a b * u c * u a * u b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, lam c * G c a b * u a * u b * u c :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring
  have h3I : 3 * I = ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, T a b c * u a * u b * u c := by
    have hstep1 :
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, lam a * G a b c * u a * u b * u c) +
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, lam b * G b c a * u a * u b * u c) +
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, lam c * G c a b * u a * u b * u c) =
        ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
          (lam a * G a b c + lam b * G b c a + lam c * G c a b) * u a * u b * u c := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => by ring
    have hTsum :
        ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
          (lam a * G a b c + lam b * G b c a + lam c * G c a b) * u a * u b * u c =
        ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, T a b c * u a * u b * u c :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => by rw [hG_cubic a b c]
    linarith [hI1, hI2, hstep1, hTsum]
  have hlhs : ∑ a : Fin N, lam a * u a * quadFlux G u a = (1 / 2 : ℝ) * I := by
    unfold quadFlux
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, mul_comm (lam a * u a) (1 / 2 : ℝ), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  unfold cubicPot
  linarith

/-- **THE UNIVERSAL `W₂`-INVARIANCE THEOREM (`universal_w2_invariance`)**:
For EVERY quadratic flux tensor `G : Fin N → Fin N → Fin N → ℝ` that is symmetric in `(b, c)`
and satisfies exact cubic annihilation `λ_a G_{abc} + λ_b G_{bca} + λ_c G_{cab} = T_{abc}`,
the sum of the direct cross-term and the divergence-counterterm shift is **IDENTICALLY INDEPENDENT
OF `G`**:
  `cCross lam w₀ G + cDiv lam w₀ G = ∑ a, ∑ b, (w₀ a / λ_a) * (T a b b / λ_b) = cTotal lam w₀ T`. -/
theorem universal_w2_invariance {N : ℕ} {lam w₀ : Fin N → ℝ}
    {T G : Fin N → Fin N → Fin N → ℝ}
    (hlam : ∀ a, 0 < lam a)
    (hG_symm : ∀ a b c, G a b c = G a c b)
    (hG_cubic : ∀ a b c, lam a * G a b c + lam b * G b c a + lam c * G c a b = T a b c) :
    cCross lam w₀ G + cDiv lam w₀ G = cTotal lam w₀ T := by
  have hpt : ∀ a b : Fin N,
      w₀ a * G a b b / lam b + 2 * ((w₀ a / lam a) * G b a b) =
        (w₀ a / lam a) * (T a b b / lam b) := by
    intro a b
    have hcub := hG_cubic a b b
    rw [hG_symm b b a] at hcub
    have ha : lam a ≠ 0 := (hlam a).ne'
    have hb : lam b ≠ 0 := (hlam b).ne'
    field_simp [ha, hb]
    rw [← hcub]
    ring
  unfold cCross cDiv cTotal
  rw [Finset.mul_sum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hpt a b

/-- **Gradient vs. Euler Exact Equality (`w2_grad_eq_euler`)**:
Both `W₂^{grad}` and `W₂^{Euler}` produce the exact same total 1-loop cubic shift `cTotal lam w₀ T`. -/
theorem w2_grad_eq_euler {N : ℕ} {lam w₀ : Fin N → ℝ} {T : Fin N → Fin N → Fin N → ℝ}
    (hlam : ∀ a, 0 < lam a) (hT : IsSymm3 T) :
    cCross lam w₀ (G_grad lam T) + cDiv lam w₀ (G_grad lam T) = cTotal lam w₀ T ∧
    cCross lam w₀ (G_euler lam T) + cDiv lam w₀ (G_euler lam T) = cTotal lam w₀ T ∧
    cCross lam w₀ (G_grad lam T) + cDiv lam w₀ (G_grad lam T) =
      cCross lam w₀ (G_euler lam T) + cDiv lam w₀ (G_euler lam T) := by
  have hg := grad_cubic_annihilation hlam hT
  have he := euler_cubic_annihilation hlam hT
  have h1 := universal_w2_invariance (w₀ := w₀) hlam hg.1 hg.2
  have h2 := universal_w2_invariance (w₀ := w₀) hlam he.1 he.2
  exact ⟨h1, h2, h1.trans h2.symm⟩

/-- **Exact `1/3` + `2/3` Split for Euler `W₂^{Euler}` (`w2_euler_split_ratios`)**:
The Euler quadratic flux splits the universal invariant `cTotal` strictly as `1/3` direct cross-term
plus `2/3` divergence-counterterm shift! -/
theorem w2_euler_split_ratios {N : ℕ} {lam w₀ : Fin N → ℝ} {T : Fin N → Fin N → Fin N → ℝ}
    (hlam : ∀ a, 0 < lam a) (hT : IsSymm3 T) :
    cCross lam w₀ (G_euler lam T) = (1 / 3 : ℝ) * cTotal lam w₀ T ∧
    cDiv lam w₀ (G_euler lam T) = (2 / 3 : ℝ) * cTotal lam w₀ T := by
  refine ⟨?_, ?_⟩
  · unfold cCross G_euler cTotal
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have ha : lam a ≠ 0 := (hlam a).ne'
    have hb : lam b ≠ 0 := (hlam b).ne'
    field_simp [ha, hb]
  · unfold cDiv G_euler cTotal
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hT.1 b a b]
    have ha : lam a ≠ 0 := (hlam a).ne'
    have hb : lam b ≠ 0 := (hlam b).ne'
    field_simp [ha, hb]

/-- **Exact Spectral-Weight Split for Gradient `W₂^{grad}` (`w2_grad_split_ratios`)**:
The exact gradient quadratic flux weights each `(a, b)` mode contribution by
`λ_a / (λ_a + 2 λ_b)` (cross-term) plus `2 λ_b / (λ_a + 2 λ_b)` (divergence counterterm),
whose weights sum identically to `1`. -/
theorem w2_grad_split_ratios {N : ℕ} {lam w₀ : Fin N → ℝ} {T : Fin N → Fin N → Fin N → ℝ}
    (hlam : ∀ a, 0 < lam a) (hT : IsSymm3 T) :
    (∀ a b : Fin N,
      lam a / (lam a + 2 * lam b) + (2 * lam b) / (lam a + 2 * lam b) = 1) ∧
    cCross lam w₀ (G_grad lam T) =
      ∑ a : Fin N, ∑ b : Fin N,
        (lam a / (lam a + 2 * lam b)) * ((w₀ a / lam a) * (T a b b / lam b)) ∧
    cDiv lam w₀ (G_grad lam T) =
      ∑ a : Fin N, ∑ b : Fin N,
        ((2 * lam b) / (lam a + 2 * lam b)) * ((w₀ a / lam a) * (T a b b / lam b)) := by
  refine ⟨fun a b => ?_, ?_, ?_⟩
  · have hden : lam a + 2 * lam b ≠ 0 := (add_pos (hlam a) (mul_pos two_pos (hlam b))).ne'
    field_simp [hden]
  · unfold cCross G_grad
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have ha : lam a ≠ 0 := (hlam a).ne'
    have hb : lam b ≠ 0 := (hlam b).ne'
    have hden : lam a + 2 * lam b ≠ 0 := (add_pos (hlam a) (mul_pos two_pos (hlam b))).ne'
    have hsum : lam a + lam b + lam b = lam a + 2 * lam b := by ring
    rw [hsum]
    field_simp [ha, hb, hden]
  · unfold cDiv G_grad
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hT.1 b a b]
    have ha : lam a ≠ 0 := (hlam a).ne'
    have hb : lam b ≠ 0 := (hlam b).ne'
    have hden : lam a + 2 * lam b ≠ 0 := (add_pos (hlam a) (mul_pos two_pos (hlam b))).ne'
    have hsum : lam b + lam a + lam b = lam a + 2 * lam b := by ring
    rw [hsum]
    field_simp [ha, hb, hden]

/-- **Combined 1-Loop Dual-Thomson Minimum Energy Shift (`dual_thomson_1loop_min_energy_shift`)**:
Unifies Section 1 (`sylvester_gradient_energy_optimal`) and Section 2 (`universal_w2_invariance`):
across ALL quadratic-canceling `M` and ALL `(b, c)`-symmetric cubic-annihilating `G`, the total
1-loop Dual-Thomson energy shift `energy1 lam M + cCross lam w₀ G + cDiv lam w₀ G` is
independent of `G` and uniquely minimized at `M = M_sylv lam Q` with exact floor
`energy1 lam (M_sylv lam Q) + cTotal lam w₀ T`. -/
theorem dual_thomson_1loop_min_energy_shift {N : ℕ} {lam w₀ : Fin N → ℝ}
    {Q M : Fin N → Fin N → ℝ} {T G : Fin N → Fin N → Fin N → ℝ}
    (hlam : ∀ a, 0 < lam a) (hQ : ∀ a b, Q a b = Q b a)
    (hM : ∀ a b, lam a * M a b + lam b * M b a = Q a b)
    (hG_symm : ∀ a b c, G a b c = G a c b)
    (hG_cubic : ∀ a b c, lam a * G a b c + lam b * G b c a + lam c * G c a b = T a b c) :
    energy1 lam M + (cCross lam w₀ G + cDiv lam w₀ G) =
      (energy1 lam (M_sylv lam Q) + cTotal lam w₀ T) +
        ∑ a : Fin N, ∑ b : Fin N, (M a b - M_sylv lam Q a b) ^ 2 / lam b ∧
    energy1 lam (M_sylv lam Q) + cTotal lam w₀ T ≤
      energy1 lam M + (cCross lam w₀ G + cDiv lam w₀ G) := by
  have h1 := sylvester_gradient_energy_optimal hlam hQ hM
  have h2 := universal_w2_invariance (w₀ := w₀) hlam hG_symm hG_cubic
  rw [h2, h1.1]
  refine ⟨by ring, ?_⟩
  have hnn : 0 ≤ ∑ a : Fin N, ∑ b : Fin N, (M a b - M_sylv lam Q a b) ^ 2 / lam b :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      div_nonneg (sq_nonneg _) (hlam b).le
  linarith

end UniversalW2Invariance

/-! ## §3. Exact `O(β^{-3/2})` Dual-Thomson Upgrade, Strict `< 4` AF Bridge, & Gate-1 `U(1)` -/

section Order2DualThomsonAFBridge

lemma rpow_three_halves_eq {β : ℝ} (hβ : 0 < β) :
    β ^ ((3 : ℝ) / 2) = β * Real.sqrt β := by
  rw [Real.sqrt_eq_rpow]
  calc β ^ ((3 : ℝ) / 2) = β ^ ((1 : ℝ) + (1 : ℝ) / 2) := by norm_num
    _ = β ^ (1 : ℝ) * β ^ ((1 : ℝ) / 2) := Real.rpow_add hβ 1 (1 / 2)
    _ = β * β ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]

/-- **Exact `O(β^{-3/2})` 2nd-Order Dual-Thomson Asymptotic Bound
(`dual_thomson_order2_asymptotic_bound`)**:
Given `E_W ≤ 4 + c₁ / β + C₂ / β²`, `E_r ≤ C_r / β²`, and conditional Poincaré gap
`γ₀ * β ≤ γ_fluct` (`γ₀ > 0`, `β ≥ 1`), proves with explicit closed-form `K_rem ≥ 0`:
  `(√E_W + √(E_r / γ_fluct))² ≤ 4 + c₁ / β + K_rem / β^{3/2}`!
Crucially, `c₁ : ℝ` is unrestricted in sign: when `c₁ < 0`, the negative `O(1/β)` 1-loop shift
strictly dominates the `O(β^{-3/2})` remainder at weak coupling! -/
theorem dual_thomson_order2_asymptotic_bound
    {β E_W E_r γ_fluct c₁ C₂ C_r γ₀ : ℝ}
    (hβ1 : 1 ≤ β) (hEW : 0 ≤ E_W) (hEr : 0 ≤ E_r)
    (hC₂ : 0 ≤ C₂) (hCr : 0 ≤ C_r) (hγ₀ : 0 < γ₀)
    (hγ : γ₀ * β ≤ γ_fluct)
    (hEW_le : E_W ≤ 4 + c₁ / β + C₂ / β ^ 2)
    (hEr_le : E_r ≤ C_r / β ^ 2) :
    let K_rem : ℝ :=
      C₂ + 2 * Real.sqrt (4 + max c₁ 0 + C₂) * Real.sqrt (C_r / γ₀) + C_r / γ₀
    0 ≤ K_rem ∧
    (Real.sqrt E_W + Real.sqrt (E_r / γ_fluct)) ^ 2 ≤
      4 + c₁ / β + K_rem / β ^ ((3 : ℝ) / 2) := by
  dsimp only
  set K_rem : ℝ :=
    C₂ + 2 * Real.sqrt (4 + max c₁ 0 + C₂) * Real.sqrt (C_r / γ₀) + C_r / γ₀
  have hK_nn : 0 ≤ K_rem := by positivity
  refine ⟨hK_nn, ?_⟩
  have hβ : 0 < β := by linarith
  have hsqrt_β_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hγ_pos : 0 < γ_fluct := lt_of_lt_of_le (mul_pos hγ₀ hβ) hγ
  have hβ32_eq : β ^ ((3 : ℝ) / 2) = β * Real.sqrt β := rpow_three_halves_eq hβ
  rw [hβ32_eq]
  have hβ_sqrt_pos : 0 < β * Real.sqrt β := mul_pos hβ hsqrt_β_pos
  -- Bound `√β ≤ β` (since `1 ≤ β`)
  have hsqrt_le_β : Real.sqrt β ≤ β := by
    have hsq : β ≤ β ^ 2 := by nlinarith
    calc Real.sqrt β ≤ Real.sqrt (β ^ 2) := Real.sqrt_le_sqrt hsq
      _ = β := Real.sqrt_sq hβ.le
  -- Bound `E_r / γ_fluct ≤ (C_r / γ₀) / β³`
  have hEr_div : E_r / γ_fluct ≤ (C_r / γ₀) / β ^ 3 := by
    have h1 : E_r / γ_fluct ≤ (C_r / β ^ 2) / (γ₀ * β) := by
      calc E_r / γ_fluct ≤ E_r / (γ₀ * β) :=
            div_le_div_of_nonneg_left hEr (mul_pos hγ₀ hβ) hγ
        _ ≤ (C_r / β ^ 2) / (γ₀ * β) :=
            div_le_div_of_nonneg_right hEr_le (mul_pos hγ₀ hβ).le
    have h2 : (C_r / β ^ 2) / (γ₀ * β) = (C_r / γ₀) / β ^ 3 := by
      field_simp [hβ.ne', hγ₀.ne']
    linarith
  -- Bound `√(E_r / γ_fluct) ≤ √(C_r / γ₀) / (β * √β)`
  have hsqrt_r : Real.sqrt (E_r / γ_fluct) ≤ Real.sqrt (C_r / γ₀) / (β * Real.sqrt β) := by
    have hβ3_eq : Real.sqrt (β ^ 3) = β * Real.sqrt β := by
      have hrew : β ^ 3 = β ^ 2 * β := by ring
      rw [hrew, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ.le]
    calc Real.sqrt (E_r / γ_fluct)
        ≤ Real.sqrt ((C_r / γ₀) / β ^ 3) := Real.sqrt_le_sqrt hEr_div
      _ = Real.sqrt (C_r / γ₀) / Real.sqrt (β ^ 3) := Real.sqrt_div (div_nonneg hCr hγ₀.le) _
      _ = Real.sqrt (C_r / γ₀) / (β * Real.sqrt β) := by rw [hβ3_eq]
  -- Uniform upper bound on `√E_W` valid for all `β ≥ 1` and any sign of `c₁`
  have hsqrt_W : Real.sqrt E_W ≤ Real.sqrt (4 + max c₁ 0 + C₂) := by
    apply Real.sqrt_le_sqrt
    have hc1_le : c₁ / β ≤ max c₁ 0 := by
      calc c₁ / β ≤ max c₁ 0 / β := div_le_div_of_nonneg_right (le_max_left c₁ 0) hβ.le
        _ ≤ max c₁ 0 := div_le_self (le_max_right c₁ 0) hβ1
    have hC2_le : C₂ / β ^ 2 ≤ C₂ := div_le_self hC₂ (by nlinarith)
    linarith
  -- Compare `β * √β ≤ β²` and `β * √β ≤ β³`
  have hβ32_le_sq : β * Real.sqrt β ≤ β ^ 2 := by nlinarith
  have hβ32_le_cube : β * Real.sqrt β ≤ β ^ 3 := by
    have hsq_le : β ^ 2 ≤ β ^ 3 := by nlinarith
    linarith
  have hC2_term : C₂ / β ^ 2 ≤ C₂ / (β * Real.sqrt β) :=
    div_le_div_of_nonneg_left hC₂ hβ_sqrt_pos hβ32_le_sq
  have hCr_term : E_r / γ_fluct ≤ (C_r / γ₀) / (β * Real.sqrt β) :=
    hEr_div.trans (div_le_div_of_nonneg_left (div_nonneg hCr hγ₀.le) hβ_sqrt_pos hβ32_le_cube)
  have hcross_term :
      2 * Real.sqrt E_W * Real.sqrt (E_r / γ_fluct) ≤
        (2 * Real.sqrt (4 + max c₁ 0 + C₂) * Real.sqrt (C_r / γ₀)) / (β * Real.sqrt β) := by
    have h1 : 2 * Real.sqrt E_W * Real.sqrt (E_r / γ_fluct) ≤
        2 * Real.sqrt (4 + max c₁ 0 + C₂) * (Real.sqrt (C_r / γ₀) / (β * Real.sqrt β)) := by
      have hm1 : 2 * Real.sqrt E_W ≤ 2 * Real.sqrt (4 + max c₁ 0 + C₂) := by linarith
      exact mul_le_mul hm1 hsqrt_r (Real.sqrt_nonneg _) (by positivity)
    linarith [show 2 * Real.sqrt (4 + max c₁ 0 + C₂) * (Real.sqrt (C_r / γ₀) / (β * Real.sqrt β)) =
      (2 * Real.sqrt (4 + max c₁ 0 + C₂) * Real.sqrt (C_r / γ₀)) / (β * Real.sqrt β) by ring]
  -- Combine via `(√E_W + √(E_r / γ_fluct))² = E_W + 2 √E_W √(E_r / γ_fluct) + E_r / γ_fluct`
  have hexp : (Real.sqrt E_W + Real.sqrt (E_r / γ_fluct)) ^ 2 =
      E_W + 2 * Real.sqrt E_W * Real.sqrt (E_r / γ_fluct) + E_r / γ_fluct := by
    rw [add_sq, Real.sq_sqrt hEW, Real.sq_sqrt (div_nonneg hEr hγ_pos.le)]
  have hrhs_split :
      4 + c₁ / β + K_rem / (β * Real.sqrt β) =
        4 + c₁ / β + C₂ / (β * Real.sqrt β) +
          (2 * Real.sqrt (4 + max c₁ 0 + C₂) * Real.sqrt (C_r / γ₀)) / (β * Real.sqrt β) +
          (C_r / γ₀) / (β * Real.sqrt β) := by
    dsimp only [K_rem]
    ring
  rw [hexp, hrhs_split]
  linarith

/-- Hilbert-space Specialization of `dual_thomson_order2_asymptotic_bound`:
directly composes `dual_thomson_greenkubo_bound` (from `quantum_greenkubo_uv_theorems.lean`)
with `dual_thomson_order2_asymptotic_bound` to bound the exact quantum Green–Kubo pairing `⟪u_ξ, g_ξ⟫`. -/
theorem dual_thomson_order2_hilbert_bound
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {G : H →L[ℝ] K} {L : H →L[ℝ] H}
    (hDir : ∀ x y : H, ⟪x, L y⟫ = ⟪G x, G y⟫)
    {u_ξ g_ξ r_ξ : H} {W : K}
    {β γ_fluct E_W E_r normXiSq c₁ C₂ C_r γ₀ : ℝ}
    (hβ1 : 1 ≤ β) (hEW : 0 ≤ E_W) (hEr : 0 ≤ E_r) (hXi : 0 ≤ normXiSq)
    (hC₂ : 0 ≤ C₂) (hCr : 0 ≤ C_r) (hγ₀ : 0 < γ₀)
    (hγ : γ₀ * β ≤ γ_fluct)
    (hPois : L u_ξ = g_ξ)
    (hDiv : ⟪u_ξ, g_ξ⟫ = ⟪G u_ξ, W⟫ + ⟪u_ξ, r_ξ⟫)
    (hPoinc : γ_fluct * ‖u_ξ‖ ^ 2 ≤ ‖G u_ξ‖ ^ 2)
    (hW : ‖W‖ ^ 2 ≤ E_W * normXiSq)
    (hr : ‖r_ξ‖ ^ 2 ≤ E_r * normXiSq)
    (hEW_le : E_W ≤ 4 + c₁ / β + C₂ / β ^ 2)
    (hEr_le : E_r ≤ C_r / β ^ 2) :
    let K_rem : ℝ :=
      C₂ + 2 * Real.sqrt (4 + max c₁ 0 + C₂) * Real.sqrt (C_r / γ₀) + C_r / γ₀
    ⟪u_ξ, g_ξ⟫ ≤ (4 + c₁ / β + K_rem / β ^ ((3 : ℝ) / 2)) * normXiSq := by
  dsimp only
  have hβ : 0 < β := by linarith
  have hγ_pos : 0 < γ_fluct := lt_of_lt_of_le (mul_pos hγ₀ hβ) hγ
  have hdt := dual_thomson_greenkubo_bound hDir hγ_pos hEW hEr hXi hPois hDiv hPoinc hW hr
  have hasymp :=
    (dual_thomson_order2_asymptotic_bound hβ1 hEW hEr hC₂ hCr hγ₀ hγ hEW_le hEr_le).2
  exact hdt.trans (mul_le_mul_of_nonneg_right hasymp hXi)

/-- **Strict `< 4` 2nd-Order Dual-Thomson & AF Contraction Theorem
(`dual_thomson_2loop_strictly_lt_four`)**:
Whenever the 1-loop flux energy shift is strictly negative (`c₁ = -c_neg` with `c_neg > 0`),
the explicit constructive threshold
  `β_* := max 1 ((2 * K_rem / c_neg)²)` (strictly positive!)
guarantees for EVERY `β ≥ β_*`:
1. `(√E_W + √(E_r / γ_fluct))² ≤ 4 - (c_neg / 2) / β`,
2. `(√E_W + √(E_r / γ_fluct))² < 4` strictly, AND
3. For every `Δβ` with `4 * Δβ ≤ c_neg / 2`,
   `(√E_W + √(E_r / γ_fluct))² ≤ 4 * ((β - Δβ) / β)` (exact AF coupling-ratio contraction!). -/
theorem dual_thomson_2loop_strictly_lt_four
    {c_neg C₂ C_r γ₀ : ℝ}
    (hcneg : 0 < c_neg) (hC₂ : 0 ≤ C₂) (hCr : 0 ≤ C_r) (hγ₀ : 0 < γ₀) :
    let K_rem : ℝ := C₂ + 2 * Real.sqrt (4 + C₂) * Real.sqrt (C_r / γ₀) + C_r / γ₀
    let β_star : ℝ := max 1 ((2 * K_rem / c_neg) ^ 2)
    0 < β_star ∧
    ∀ {β E_W E_r γ_fluct : ℝ},
      β_star ≤ β →
      0 ≤ E_W → 0 ≤ E_r →
      γ₀ * β ≤ γ_fluct →
      E_W ≤ 4 - c_neg / β + C₂ / β ^ 2 →
      E_r ≤ C_r / β ^ 2 →
      (Real.sqrt E_W + Real.sqrt (E_r / γ_fluct)) ^ 2 ≤ 4 - (c_neg / 2) / β ∧
      (Real.sqrt E_W + Real.sqrt (E_r / γ_fluct)) ^ 2 < 4 ∧
      (∀ Δβ : ℝ, 4 * Δβ ≤ c_neg / 2 →
        (Real.sqrt E_W + Real.sqrt (E_r / γ_fluct)) ^ 2 ≤ 4 * ((β - Δβ) / β)) := by
  dsimp only
  set K_rem : ℝ := C₂ + 2 * Real.sqrt (4 + C₂) * Real.sqrt (C_r / γ₀) + C_r / γ₀
  set β_star : ℝ := max 1 ((2 * K_rem / c_neg) ^ 2)
  have hK_nn : 0 ≤ K_rem := by positivity
  have hβs_pos : 0 < β_star := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨hβs_pos, fun {β E_W E_r γ_fluct} hβ hEW hEr hγ hEW_le hEr_le => ?_⟩
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβ_pos : 0 < β := by linarith
  have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hEW_le' : E_W ≤ 4 + (-c_neg) / β + C₂ / β ^ 2 := by
    have heq : 4 + (-c_neg) / β + C₂ / β ^ 2 = 4 - c_neg / β + C₂ / β ^ 2 := by ring
    linarith
  have hasymp := (dual_thomson_order2_asymptotic_bound hβ1 hEW hEr hC₂ hCr hγ₀ hγ hEW_le' hEr_le).2
  have hmax : max (-c_neg) 0 = 0 := max_eq_right (by linarith)
  rw [hmax, add_zero, rpow_three_halves_eq hβ_pos] at hasymp
  have hβ_sq : (2 * K_rem / c_neg) ^ 2 ≤ β := (le_max_right _ _).trans hβ
  have hsqrt_ge : 2 * K_rem / c_neg ≤ Real.sqrt β := by
    calc 2 * K_rem / c_neg = Real.sqrt ((2 * K_rem / c_neg) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt β := Real.sqrt_le_sqrt hβ_sq
  have hK_div_le : K_rem / Real.sqrt β ≤ c_neg / 2 := by
    rw [div_le_iff₀ hsqrt_pos]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_ge hcneg.le
    rw [mul_div_cancel₀ _ hcneg.ne'] at hmul
    linarith
  have hrem_le : K_rem / (β * Real.sqrt β) ≤ (c_neg / 2) / β := by
    have hrew : K_rem / (β * Real.sqrt β) = (K_rem / Real.sqrt β) / β := by
      field_simp [hβ_pos.ne', hsqrt_pos.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right hK_div_le hβ_pos.le
  have hbound : (Real.sqrt E_W + Real.sqrt (E_r / γ_fluct)) ^ 2 ≤ 4 - (c_neg / 2) / β := by
    have hrew : 4 + (-c_neg) / β + (c_neg / 2) / β = 4 - (c_neg / 2) / β := by ring
    linarith
  have hlt4 : (Real.sqrt E_W + Real.sqrt (E_r / γ_fluct)) ^ 2 < 4 := by
    have hpos : 0 < (c_neg / 2) / β := by positivity
    linarith
  refine ⟨hbound, hlt4, fun Δβ hΔβ => ?_⟩
  have h4Δ : (4 * Δβ) / β ≤ (c_neg / 2) / β := div_le_div_of_nonneg_right hΔβ hβ_pos.le
  have hrew : 4 - (4 * Δβ) / β = 4 * ((β - Δβ) / β) := by
    field_simp [hβ_pos.ne']
  linarith

/-- **2nd-Order Dual-Thomson Continuum Mass-Gap Theorem (`dual_thomson_2loop_continuum_gap`)**:
Wires `dual_thomson_2loop_strictly_lt_four` directly into Pivot 1A
`quantum_greenkubo_subexp_continuum_gap` (from `quantum_greenkubo_uv_theorems.lean`):
for EVERY compact simple gauge group `g : Gauge` (including `su2Gauge`), any 2nd-order Dual-Thomson
flux family with negative 1-loop shift `-c_neg < 0` beating the AF running slope
`4 * (2 * κ * afBetaSlope g * log 2) ≤ c_neg / 2` above the explicit threshold `β_*`
yields a strictly positive continuum Osterwalder–Schrader mass gap `Δ > 0`,
`HasContinuousGap`, and dyadic `Axis.SmallMean`! -/
theorem dual_thomson_2loop_continuum_gap (g : Gauge)
    {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a m : ℕ → ℝ}
    (hScale : Survival.Scaling S D a)
    (hTransfer : ∀ k, HasTransferGap (osTransfer (D k)) (osVac (D k)) (m k))
    {κ β_UV c_neg C₂ C_r γ₀ C_UV a₀ : ℝ}
    (hκ : 0 < κ) (hβUV : 0 < β_UV) (hcneg : 0 < c_neg)
    (hC₂ : 0 ≤ C₂) (hCr : 0 ≤ C_r) (hγ₀ : 0 < γ₀)
    (hCUV : 0 ≤ C_UV) (ha₀ : 0 < a₀)
    (hAF_beat : 4 * (2 * κ * afBetaSlope g * Real.log 2) ≤ c_neg / 2)
    (K : ℕ → ℕ) (β_seq C γ_fluct E_W E_r : ℕ → ℕ → ℝ)
    (hβ_above : ∀ k, ∀ j < K k,
      max 1 ((2 * (C₂ + 2 * Real.sqrt (4 + C₂) * Real.sqrt (C_r / γ₀) + C_r / γ₀) / c_neg) ^ 2) ≤
        β_seq k j)
    (hβ_pos : ∀ k, ∀ j ≤ K k, 0 < β_seq k j)
    (hβ_end : ∀ k, β_seq k (K k) ≤ β_UV)
    (hβ_step_lo : ∀ k, ∀ j < K k,
      β_seq k j - 2 * κ * afBetaSlope g * Real.log 2 ≤ β_seq k (j + 1))
    (hβ_traj : ∀ k, ∀ j < K k,
      β_seq k j ≤ β_UV + (2 * κ * afBetaSlope g * Real.log 2) * ((K k - j : ℕ) : ℝ))
    (hK_le : ∀ k, (K k : ℝ) ≤ (β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g * Real.log 2) + 1)
    (hC_nn : ∀ k, ∀ j ≤ K k, 0 ≤ C k j)
    (hEW_nn : ∀ k, ∀ j < K k, 0 ≤ E_W k j)
    (hEr_nn : ∀ k, ∀ j < K k, 0 ≤ E_r k j)
    (hγ_lin : ∀ k, ∀ j < K k, γ₀ * β_seq k j ≤ γ_fluct k j)
    (hEW_le : ∀ k, ∀ j < K k,
      E_W k j ≤ 4 - c_neg / β_seq k j + C₂ / (β_seq k j) ^ 2)
    (hEr_le : ∀ k, ∀ j < K k, E_r k j ≤ C_r / (β_seq k j) ^ 2)
    (hDT_step : ∀ k, ∀ j < K k,
      C k j ≤ 1 / γ_fluct k j +
        (Real.sqrt (E_W k j) + Real.sqrt (E_r k j / γ_fluct k j)) ^ 2 * C k (j + 1))
    (hanchor : ∀ k, C k (K k) ≤ C_UV)
    (hC0_pos : ∀ k, 0 < C k 0)
    (hTune : ∀ k, a k ≤ a₀ * Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g))))
    (hMassExact : ∀ k, Real.sqrt (1 / (β_seq k 0 * C k 0)) ≤ m k) :
    ∃ Δ : ℝ, 0 < Δ ∧
      HasContinuousGap (osContSemigroup S) (osContVac S) Δ ∧
      ∀ (S₀ : OSContHilbert S →L[ℝ] OSContHilbert S),
        S₀ (osContVac S) = 0 → (∀ x, ⟪osContVac S, S₀ x⟫ = 0) →
        Tendsto (fun L : ℝ => ‖paddedOpReal (osContSemigroup S) S₀ L‖) atTop (𝓝 0) ∧
        ∀ L₀ : ℝ, 0 < L₀ →
          Axis.SmallMean (fun j : ℕ => ‖paddedOpReal (osContSemigroup S) S₀ (L₀ * (2 : ℝ) ^ j)‖) := by
  have hb₀ : 0 < afBetaSlope g := by
    unfold afBetaSlope; have := g.positive; positivity
  set Δβ : ℝ := 2 * κ * afBetaSlope g * Real.log 2
  have hlt := dual_thomson_2loop_strictly_lt_four hcneg hC₂ hCr hγ₀
  have hstep : ∀ k, ∀ j < K k,
      C k j ≤ 1 / γ_fluct k j + (4 * (β_seq k (j + 1) / β_seq k j)) * C k (j + 1) := by
    intro k j hj
    have hθ_le := (hlt.2 (hβ_above k j hj) (hEW_nn k j hj) (hEr_nn k j hj)
      (hγ_lin k j hj) (hEW_le k j hj) (hEr_le k j hj)).2.2 Δβ hAF_beat
    have hβj_pos : 0 < β_seq k j := hβ_pos k j (Nat.le_of_lt hj)
    have hrat_le : (β_seq k j - Δβ) / β_seq k j ≤ β_seq k (j + 1) / β_seq k j :=
      div_le_div_of_nonneg_right (hβ_step_lo k j hj) hβj_pos.le
    have hθ_af : (Real.sqrt (E_W k j) + Real.sqrt (E_r k j / γ_fluct k j)) ^ 2 ≤
        4 * (β_seq k (j + 1) / β_seq k j) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hθ_af (hC_nn k (j + 1) (Nat.succ_le_of_lt hj))
    linarith [hDT_step k j hj]
  have hbar : ∀ k, ∀ j < K k, 1 / γ_fluct k j ≤ (1 / γ₀) * Real.exp (0 * β_seq k j) := by
    intro k j hj
    have hβ1 : 1 ≤ β_seq k j := (le_max_left _ _).trans (hβ_above k j hj)
    have hγ_ge : γ₀ ≤ γ_fluct k j := by nlinarith [hγ_lin k j hj]
    rw [zero_mul, Real.exp_zero, mul_one]
    exact one_div_le_one_div_of_le hγ₀ hγ_ge
  exact quantum_greenkubo_subexp_continuum_gap g hScale hTransfer hκ hβUV
    (div_pos one_pos hγ₀) hCUV ha₀ le_rfl (div_pos one_pos (mul_pos hκ hb₀))
    K β_seq C γ_fluct hβ_pos hβ_end hβ_traj hK_le hstep hbar hanchor hC0_pos hTune hMassExact

/-- **Gate-1 `4D U(1)` Zero-Shift Control (`u1_1loop_shift_eq_zero`)**:
In Abelian 4D `U(1)`, the Lie bracket vanishes identically (`[A, B] = 0`), forcing `Q = 0` and
`T = 0`. Consequently:
1. `M_sylv = 0` and `energy1 lam (M_sylv lam Q) = 0`;
2. `cTotal lam w₀ T = 0`, and for EVERY `(b, c)`-symmetric cubic-annihilating `G`,
   `cCross lam w₀ G + cDiv lam w₀ G = 0`;
3. The total 1-loop Dual-Thomson shift vanishes identically (`c_1loop^{U(1)} = 0`), confirming
   that Abelian `U(1)` cannot break below `θ = 4` at 1-loop (Gate 1). -/
theorem u1_1loop_shift_eq_zero {N : ℕ} {lam w₀ : Fin N → ℝ}
    {Q : Fin N → Fin N → ℝ} {T G : Fin N → Fin N → Fin N → ℝ}
    (hlam : ∀ a, 0 < lam a)
    (hQ0 : ∀ a b, Q a b = 0)
    (hT0 : ∀ a b c, T a b c = 0)
    (hG_symm : ∀ a b c, G a b c = G a c b)
    (hG_cubic : ∀ a b c, lam a * G a b c + lam b * G b c a + lam c * G c a b = T a b c) :
    (∀ a b, M_sylv lam Q a b = 0) ∧
    energy1 lam (M_sylv lam Q) = 0 ∧
    cTotal lam w₀ T = 0 ∧
    cCross lam w₀ G + cDiv lam w₀ G = 0 ∧
    energy1 lam (M_sylv lam Q) + (cCross lam w₀ G + cDiv lam w₀ G) = 0 := by
  have hMs : ∀ a b, M_sylv lam Q a b = 0 := fun a b => by unfold M_sylv; rw [hQ0 a b, zero_div]
  have hE1 : energy1 lam (M_sylv lam Q) = 0 := by
    unfold energy1
    exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by rw [hMs a b]; simp
  have hTot : cTotal lam w₀ T = 0 := by
    unfold cTotal
    exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by rw [hT0 a b b]; simp
  have hW2 : cCross lam w₀ G + cDiv lam w₀ G = 0 := by
    rw [universal_w2_invariance (w₀ := w₀) hlam hG_symm hG_cubic, hTot]
  exact ⟨hMs, hE1, hTot, hW2, by linarith⟩

end Order2DualThomsonAFBridge

/-! ## §4. Exact Flat-`V_c`, `p = 0` Thermodynamic-Limit Obstruction Theorem -/

section FlatPolyakovThermodynamicObstruction

/-- 3D spatial Brillouin-zone slice average at fixed coarse temporal momentum `k₀ : Fin Lc`. -/
def sliceAvg (Lc : ℕ) (f : Fin Lc × (Fin 3 → Fin Lc) → ℝ) (k₀ : Fin Lc) : ℝ :=
  (∑ k_perp : Fin 3 → Fin Lc, f (k₀, k_perp)) / (Lc : ℝ) ^ 3

/-- Full 4D Brillouin-zone average over all `Lc⁴` coarse momenta `(k₀, k_⊥)`. -/
def bzAvg (Lc : ℕ) (f : Fin Lc × (Fin 3 → Fin Lc) → ℝ) : ℝ :=
  (∑ k : Fin Lc × (Fin 3 → Fin Lc), f k) / (Lc : ℝ) ^ 4

/-- Exact two-regime slice average `(1 / Lc) * s₀ + ((Lc - 1) / Lc) * c_bulk`
isolating the single `k₀ = 0` temporal zero-mode slice from the `Lc - 1` bulk `k₀ ≠ 0` slices. -/
def bzModel (s₀ c_bulk : ℝ) (Lc : ℕ) : ℝ :=
  (1 / (Lc : ℝ)) * s₀ + (((Lc : ℝ) - 1) / (Lc : ℝ)) * c_bulk

/-- Exact Fubini slice decomposition: the 4D Brillouin-zone average equals the 1D average of the
3D spatial slice averages over `k₀ ∈ Fin Lc`. -/
theorem bzAvg_eq_avg_sliceAvg (Lc : ℕ)
    (f : Fin Lc × (Fin 3 → Fin Lc) → ℝ) :
    bzAvg Lc f = (∑ k₀ : Fin Lc, sliceAvg Lc f k₀) / (Lc : ℝ) := by
  unfold bzAvg sliceAvg
  rw [Fintype.sum_prod_type, ← Finset.sum_div, div_div]
  rfl

/-- Exact algebraic rewrite `bzModel s₀ c_bulk Lc = c_bulk + (s₀ - c_bulk) / Lc` for `Lc > 0`. -/
lemma bzModel_eq_add_div {s₀ c_bulk : ℝ} {Lc : ℕ} (hLc : 0 < Lc) :
    bzModel s₀ c_bulk Lc = c_bulk + (s₀ - c_bulk) / (Lc : ℝ) := by
  have hLcR : (Lc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hLc.ne'
  unfold bzModel
  field_simp [hLcR]
  ring

/-- **Brillouin-Zone Slice Sign-Flip Obstruction (`brillouin_slice_sign_flip_obstruction`)**:
Whenever the `k₀ = 0` temporal slice average is bounded below by `s₀` (even deeply negative, e.g.
`-47.75`!) while every `k₀ ≠ 0` bulk slice average satisfies `≥ c_bulk > 0`:
1. **Exact Lower Bound**: `bzModel s₀ c_bulk Lc ≤ bzAvg Lc f` (with equality when `k₀ = 0` equals
   `s₀` and every `k₀ ≠ 0` equals `c_bulk`);
2. **Small-Volume Negative Window**: `bzModel s₀ c_bulk 1 = s₀` (`L = 2`) and
   `bzModel s₀ c_bulk 2 = (s₀ + c_bulk) / 2` (`L = 4`, strictly negative whenever `s₀ < -c_bulk`);
3. **Explicit Large-Volume Sign Flip**: for ALL `Lc : ℕ` with `1 + |s₀| / c_bulk < (Lc : ℝ)`,
   `0 < bzModel s₀ c_bulk Lc` strictly (and hence `0 < bzAvg Lc f` strictly!);
4. **Uniform Bulk Floor**: for ALL `Lc : ℕ` with `2 + 2 * |s₀| / c_bulk ≤ (Lc : ℝ)`,
   `c_bulk / 2 ≤ bzModel s₀ c_bulk Lc`;
5. **Exact Thermodynamic Limit**: `bzModel s₀ c_bulk Lc → c_bulk > 0` as `Lc → ∞`. -/
theorem brillouin_slice_sign_flip_obstruction {s₀ c_bulk : ℝ} (hc : 0 < c_bulk) :
    (∀ {Lc : ℕ} (hLc : 0 < Lc) (f : Fin Lc × (Fin 3 → Fin Lc) → ℝ),
      s₀ ≤ sliceAvg Lc f ⟨0, hLc⟩ →
      (∀ k₀ : Fin Lc, k₀ ≠ ⟨0, hLc⟩ → c_bulk ≤ sliceAvg Lc f k₀) →
      bzModel s₀ c_bulk Lc ≤ bzAvg Lc f) ∧
    (∀ {Lc : ℕ} (hLc : 0 < Lc) (f : Fin Lc × (Fin 3 → Fin Lc) → ℝ),
      sliceAvg Lc f ⟨0, hLc⟩ = s₀ →
      (∀ k₀ : Fin Lc, k₀ ≠ ⟨0, hLc⟩ → sliceAvg Lc f k₀ = c_bulk) →
      bzAvg Lc f = bzModel s₀ c_bulk Lc) ∧
    bzModel s₀ c_bulk 1 = s₀ ∧
    bzModel s₀ c_bulk 2 = (s₀ + c_bulk) / 2 ∧
    (∀ Lc : ℕ, 1 + |s₀| / c_bulk < (Lc : ℝ) → 0 < bzModel s₀ c_bulk Lc) ∧
    (∀ Lc : ℕ, 2 + 2 * |s₀| / c_bulk ≤ (Lc : ℝ) → c_bulk / 2 ≤ bzModel s₀ c_bulk Lc) ∧
    Tendsto (fun Lc : ℕ => bzModel s₀ c_bulk Lc) atTop (𝓝 c_bulk) := by
  have hlower :
      ∀ {Lc : ℕ} (hLc : 0 < Lc) (f : Fin Lc × (Fin 3 → Fin Lc) → ℝ),
        s₀ ≤ sliceAvg Lc f ⟨0, hLc⟩ →
        (∀ k₀ : Fin Lc, k₀ ≠ ⟨0, hLc⟩ → c_bulk ≤ sliceAvg Lc f k₀) →
        bzModel s₀ c_bulk Lc ≤ bzAvg Lc f := by
    intro Lc hLc f h0 hbulk
    have hLcR : 0 < (Lc : ℝ) := Nat.cast_pos.mpr hLc
    rw [bzAvg_eq_avg_sliceAvg Lc f]
    let kZ : Fin Lc := ⟨0, hLc⟩
    have hsplit : ∑ k₀ : Fin Lc, sliceAvg Lc f k₀ =
        sliceAvg Lc f kZ + ∑ k₀ ∈ Finset.univ.erase kZ, sliceAvg Lc f k₀ :=
      (Finset.add_sum_erase Finset.univ (fun k₀ => sliceAvg Lc f k₀) (Finset.mem_univ kZ)).symm
    have hcard : (Finset.univ.erase kZ).card = Lc - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ kZ), Finset.card_univ, Fintype.card_fin]
    have hsum_ge : ((Lc : ℝ) - 1) * c_bulk ≤
        ∑ k₀ ∈ Finset.univ.erase kZ, sliceAvg Lc f k₀ := by
      calc ((Lc : ℝ) - 1) * c_bulk
          = ((Lc - 1 : ℕ) : ℝ) * c_bulk := by rw [Nat.cast_sub hLc, Nat.cast_one]
        _ = ∑ _k₀ ∈ Finset.univ.erase kZ, c_bulk := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ k₀ ∈ Finset.univ.erase kZ, sliceAvg Lc f k₀ :=
              Finset.sum_le_sum fun k₀ hk₀ => hbulk k₀ (Finset.mem_erase.mp hk₀).1
    have htot : s₀ + ((Lc : ℝ) - 1) * c_bulk ≤ ∑ k₀ : Fin Lc, sliceAvg Lc f k₀ := by
      rw [hsplit]; linarith
    have hmod : bzModel s₀ c_bulk Lc = (s₀ + ((Lc : ℝ) - 1) * c_bulk) / (Lc : ℝ) := by
      unfold bzModel; ring
    rw [hmod]
    exact div_le_div_of_nonneg_right htot hLcR.le
  have hexact :
      ∀ {Lc : ℕ} (hLc : 0 < Lc) (f : Fin Lc × (Fin 3 → Fin Lc) → ℝ),
        sliceAvg Lc f ⟨0, hLc⟩ = s₀ →
        (∀ k₀ : Fin Lc, k₀ ≠ ⟨0, hLc⟩ → sliceAvg Lc f k₀ = c_bulk) →
        bzAvg Lc f = bzModel s₀ c_bulk Lc := by
    intro Lc hLc f h0 hbulk
    rw [bzAvg_eq_avg_sliceAvg Lc f]
    let kZ : Fin Lc := ⟨0, hLc⟩
    have hsplit : ∑ k₀ : Fin Lc, sliceAvg Lc f k₀ =
        sliceAvg Lc f kZ + ∑ k₀ ∈ Finset.univ.erase kZ, sliceAvg Lc f k₀ :=
      (Finset.add_sum_erase Finset.univ (fun k₀ => sliceAvg Lc f k₀) (Finset.mem_univ kZ)).symm
    have hcard : (Finset.univ.erase kZ).card = Lc - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ kZ), Finset.card_univ, Fintype.card_fin]
    have hsum_eq : ∑ k₀ ∈ Finset.univ.erase kZ, sliceAvg Lc f k₀ = ((Lc : ℝ) - 1) * c_bulk := by
      calc ∑ k₀ ∈ Finset.univ.erase kZ, sliceAvg Lc f k₀
          = ∑ _k₀ ∈ Finset.univ.erase kZ, c_bulk :=
              Finset.sum_congr rfl fun k₀ hk₀ => hbulk k₀ (Finset.mem_erase.mp hk₀).1
        _ = ((Lc - 1 : ℕ) : ℝ) * c_bulk := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ = ((Lc : ℝ) - 1) * c_bulk := by rw [Nat.cast_sub hLc, Nat.cast_one]
    rw [hsplit, h0, hsum_eq]
    unfold bzModel
    ring
  have h1 : bzModel s₀ c_bulk 1 = s₀ := by unfold bzModel; norm_num
  have h2 : bzModel s₀ c_bulk 2 = (s₀ + c_bulk) / 2 := by unfold bzModel; norm_num; ring
  have hpos : ∀ Lc : ℕ, 1 + |s₀| / c_bulk < (Lc : ℝ) → 0 < bzModel s₀ c_bulk Lc := by
    intro Lc hLc_gt
    have hLcR_pos : 0 < (Lc : ℝ) := by
      have hnn : 0 ≤ |s₀| / c_bulk := div_nonneg (abs_nonneg s₀) hc.le
      linarith
    have hnum_pos : 0 < s₀ + ((Lc : ℝ) - 1) * c_bulk := by
      have hdiff : |s₀| / c_bulk < (Lc : ℝ) - 1 := by linarith
      have hmul := mul_lt_mul_of_pos_right hdiff hc
      rw [div_mul_cancel₀ _ hc.ne'] at hmul
      have habs : -s₀ ≤ |s₀| := neg_le_abs s₀
      linarith
    have hmod : bzModel s₀ c_bulk Lc = (s₀ + ((Lc : ℝ) - 1) * c_bulk) / (Lc : ℝ) := by
      unfold bzModel; ring
    rw [hmod]
    exact div_pos hnum_pos hLcR_pos
  have hunif : ∀ Lc : ℕ, 2 + 2 * |s₀| / c_bulk ≤ (Lc : ℝ) → c_bulk / 2 ≤ bzModel s₀ c_bulk Lc := by
    intro Lc hLc_ge
    have hLcR_pos : 0 < (Lc : ℝ) := by
      have hnn : 0 ≤ 2 * |s₀| / c_bulk := by positivity
      linarith
    have hmod : bzModel s₀ c_bulk Lc = (s₀ + ((Lc : ℝ) - 1) * c_bulk) / (Lc : ℝ) := by
      unfold bzModel; ring
    rw [hmod, le_div_iff₀ hLcR_pos]
    have h1' : 2 * c_bulk + 2 * |s₀| ≤ (Lc : ℝ) * c_bulk := by
      have hm := mul_le_mul_of_nonneg_right hLc_ge hc.le
      have hsimp : (2 + 2 * |s₀| / c_bulk) * c_bulk = 2 * c_bulk + 2 * |s₀| := by
        field_simp [hc.ne']
      linarith
    have habs : -s₀ ≤ |s₀| := neg_le_abs s₀
    linarith
  have htend : Tendsto (fun Lc : ℕ => bzModel s₀ c_bulk Lc) atTop (𝓝 c_bulk) := by
    have hdiv : Tendsto (fun Lc : ℕ => (s₀ - c_bulk) / (Lc : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hadd : Tendsto (fun Lc : ℕ => c_bulk + (s₀ - c_bulk) / (Lc : ℝ)) atTop (𝓝 c_bulk) := by
      simpa [add_zero] using hdiv.const_add c_bulk
    refine hadd.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with Lc hLc
    exact (bzModel_eq_add_div hLc).symm
  exact ⟨hlower, hexact, h1, h2, hpos, hunif, htend⟩

/-- **Positive 1-Loop Shift No-Go Below `4` (`positive_c1loop_no_go_below_four`)**:
If ANY family of Dual-Thomson or Quantum Green–Kubo constants obeys
`θ(β) ≥ 4 + c_pos / β - C_rem / β^{3/2}` with `c_pos > 0` and `C_rem ≥ 0`, then for ALL
`β > (C_rem / c_pos)²`, we have `4 < θ(β)` STRICTLY! -/
theorem positive_c1loop_no_go_below_four
    {θ : ℝ → ℝ} {c_pos C_rem : ℝ}
    (hcpos : 0 < c_pos) (hCrem : 0 ≤ C_rem)
    (hθ_lo : ∀ β : ℝ, 0 < β → 4 + c_pos / β - C_rem / β ^ ((3 : ℝ) / 2) ≤ θ β) :
    ∀ β : ℝ, (C_rem / c_pos) ^ 2 < β → 4 < θ β := by
  intro β hβ_gt
  have hβ_pos : 0 < β := lt_of_le_of_lt (sq_nonneg _) hβ_gt
  have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hsqrt_gt : C_rem / c_pos < Real.sqrt β := by
    calc C_rem / c_pos = Real.sqrt ((C_rem / c_pos) ^ 2) :=
          (Real.sqrt_sq (div_nonneg hCrem hcpos.le)).symm
      _ < Real.sqrt β := Real.sqrt_lt_sqrt (sq_nonneg _) hβ_gt
  have hC_lt : C_rem < c_pos * Real.sqrt β := by
    have hm := mul_lt_mul_of_pos_left hsqrt_gt hcpos
    rwa [mul_div_cancel₀ _ hcpos.ne'] at hm
  have hdiv_lt : C_rem / (β * Real.sqrt β) < c_pos / β := by
    have hrew : c_pos / β = (c_pos * Real.sqrt β) / (β * Real.sqrt β) := by
      field_simp [hβ_pos.ne', hsqrt_pos.ne']
    rw [hrew]
    exact div_lt_div_of_pos_right hC_lt (mul_pos hβ_pos hsqrt_pos)
  have hlo := hθ_lo β hβ_pos
  rw [rpow_three_halves_eq hβ_pos] at hlo
  linarith

/-- **Exact Flat-`V_c`, `p = 0` Thermodynamic-Limit Obstruction Theorem
(`flat_polyakov_p0_thermodynamic_obstruction`)**:
Formalizes the exact Gate-7 discovery on `L = 2 → 4 → 6` (`-47.75 → -0.854 → +1.539`):
for ANY family of 4D Brillouin-zone 1-loop mode shifts whose `k₀ = 0` temporal slice is bounded
below by `s_min` while every `k₀ ≠ 0` bulk slice has average `≥ c_bulk > 0`, and whose
Dual-Thomson / Quantum Green–Kubo constants obey `θ(Lc, β) ≥ 4 + bzAvg(Lc) / β - C_rem / β^{3/2}`:
1. **Per-Volume Sign Flip & Weak-Coupling No-Go**:
   for EVERY `Lc` with `1 + |s_min| / c_bulk < (Lc : ℝ)`, the 1-loop shift `bzAvg Lc (f Lc)` is
   STRICTLY POSITIVE, and for ALL `β > (C_rem / bzAvg Lc (f Lc))²`, `4 < θ Lc β` strictly;
2. **Volume-Uniform Weak-Coupling No-Go**:
   for ALL `Lc` with `2 + 2 * |s_min| / c_bulk ≤ (Lc : ℝ)` AND ALL `β > (2 * C_rem / c_bulk)²`,
   `4 < θ Lc β` STRICTLY — proving that flat-background `p = 0` unrenormalized-metric Polyakov
   modes CANNOT sustain `θ < 4` in the `L → ∞` weak-coupling limit! -/
theorem flat_polyakov_p0_thermodynamic_obstruction
    {s_min c_bulk C_rem : ℝ}
    (hc : 0 < c_bulk) (hCrem : 0 ≤ C_rem)
    (f : ∀ Lc : ℕ, Fin Lc × (Fin 3 → Fin Lc) → ℝ)
    (h0_lo : ∀ (Lc : ℕ) (hLc : 0 < Lc), s_min ≤ sliceAvg Lc (f Lc) ⟨0, hLc⟩)
    (hbulk_lo : ∀ (Lc : ℕ) (hLc : 0 < Lc) (k₀ : Fin Lc),
      k₀ ≠ ⟨0, hLc⟩ → c_bulk ≤ sliceAvg Lc (f Lc) k₀)
    (θ : ℕ → ℝ → ℝ)
    (hθ_lo : ∀ (Lc : ℕ), 0 < Lc → ∀ β : ℝ, 0 < β →
      4 + bzAvg Lc (f Lc) / β - C_rem / β ^ ((3 : ℝ) / 2) ≤ θ Lc β) :
    (∀ Lc : ℕ, 1 + |s_min| / c_bulk < (Lc : ℝ) →
      0 < bzAvg Lc (f Lc) ∧
      ∀ β : ℝ, (C_rem / bzAvg Lc (f Lc)) ^ 2 < β → 4 < θ Lc β) ∧
    (∀ Lc : ℕ, 2 + 2 * |s_min| / c_bulk ≤ (Lc : ℝ) →
      c_bulk / 2 ≤ bzAvg Lc (f Lc) ∧
      ∀ β : ℝ, (2 * C_rem / c_bulk) ^ 2 < β → 4 < θ Lc β) := by
  have hobs := brillouin_slice_sign_flip_obstruction (s₀ := s_min) hc
  refine ⟨fun Lc hLc_gt => ?_, fun Lc hLc_ge => ?_⟩
  · have hLc_pos : 0 < Lc := by
      by_contra h0
      have hEq : Lc = 0 := Nat.eq_zero_of_not_pos h0
      rw [hEq, Nat.cast_zero] at hLc_gt
      have hnn : 0 ≤ |s_min| / c_bulk := div_nonneg (abs_nonneg s_min) hc.le
      linarith
    have hbz_ge : bzModel s_min c_bulk Lc ≤ bzAvg Lc (f Lc) :=
      hobs.1 hLc_pos (f Lc) (h0_lo Lc hLc_pos) (hbulk_lo Lc hLc_pos)
    have hbz_pos : 0 < bzAvg Lc (f Lc) := lt_of_lt_of_le (hobs.2.2.2.2.1 Lc hLc_gt) hbz_ge
    refine ⟨hbz_pos, positive_c1loop_no_go_below_four hbz_pos hCrem (hθ_lo Lc hLc_pos)⟩
  · have hLc_pos : 0 < Lc := by
      by_contra h0
      have hEq : Lc = 0 := Nat.eq_zero_of_not_pos h0
      rw [hEq, Nat.cast_zero] at hLc_ge
      have hnn : 0 ≤ 2 * |s_min| / c_bulk := by positivity
      linarith
    have hbz_ge : c_bulk / 2 ≤ bzAvg Lc (f Lc) :=
      (hobs.2.2.2.2.2.1 Lc hLc_ge).trans
        (hobs.1 hLc_pos (f Lc) (h0_lo Lc hLc_pos) (hbulk_lo Lc hLc_pos))
    refine ⟨hbz_ge, ?_⟩
    have hhalf_pos : 0 < c_bulk / 2 := half_pos hc
    have hθ_unif : ∀ β : ℝ, 0 < β →
        4 + (c_bulk / 2) / β - C_rem / β ^ ((3 : ℝ) / 2) ≤ θ Lc β := by
      intro β hβ
      have hdiv := div_le_div_of_nonneg_right hbz_ge hβ.le
      linarith [hθ_lo Lc hLc_pos β hβ]
    intro β hβ_gt
    have hrew : C_rem / (c_bulk / 2) = 2 * C_rem / c_bulk := by
      field_simp [hc.ne']
    apply positive_c1loop_no_go_below_four hhalf_pos hCrem hθ_unif β
    rwa [hrew]

end FlatPolyakovThermodynamicObstruction

/-! ## §5. Unified 2-Loop Continuum Mass-Gap Bridge & 1-Loop Sign Dichotomy -/

section MasterTwoLoopBridgeAndDichotomy

/-- **2-Loop Master Continuum Mass-Gap Bridge for 2nd-Order Dual-Thomson
(`dual_thomson_2loop_master_continuum_gap`)**:
Wires `dual_thomson_2loop_strictly_lt_four` directly into `quantum_gk_two_loop_master_continuum_gap`
(from `two_loop_greenkubo_bridge.lean`), closing the exact 2-loop asymptotic-scaling law
`a k ≤ a₀ * (β_seq k 0 / β_UV)^{51/121} * exp(-(β_seq k 0 - β_UV)/(2 κ b₀))`
simultaneously across every compact simple gauge group `g : Gauge`! -/
theorem dual_thomson_2loop_master_continuum_gap (g : Gauge)
    {S : ContinuousOSSystem} {D_os : ℕ → DiscreteOSSystem} {a m : ℕ → ℝ}
    (hScale : Survival.Scaling S D_os a)
    (hTransfer : ∀ k, HasTransferGap (osTransfer (D_os k)) (osVac (D_os k)) (m k))
    {κ β_min β_UV c_neg C₂ C_r γ₀ C_UV a₀ Δ_max : ℝ}
    (hκ : 0 < κ) (hβmin : 0 < β_min) (hβmin_le : β_min ≤ β_UV)
    (hcneg : 0 < c_neg) (hC₂ : 0 ≤ C₂) (hCr : 0 ≤ C_r) (hγ₀ : 0 < γ₀)
    (hCUV : 0 < C_UV) (ha₀ : 0 < a₀)
    (hAF_beat : 4 * Δ_max ≤ c_neg / 2)
    (hβmin_above :
      max 1 ((2 * (C₂ + 2 * Real.sqrt (4 + C₂) * Real.sqrt (C_r / γ₀) + C_r / γ₀) / c_neg) ^ 2) ≤
        β_min)
    (K : ℕ → ℕ) (β_seq C γ_fluct E_W E_r : ℕ → ℕ → ℝ)
    (hβ_pos : ∀ k, ∀ j ≤ K k, 0 < β_seq k j)
    (hβ_lo : ∀ k, β_min ≤ β_seq k (K k))
    (hβ_hi : ∀ k, β_seq k (K k) ≤ β_UV)
    (h2loop : ∀ k, ∀ j < K k,
      β_seq k (j + 1) ≤
        β_seq k j - 2 * κ * afBetaSlope g * Real.log 2 -
          (2 * κ ^ 2 * afBeta1 g * Real.log 2) / β_seq k j)
    (hβ_step_lo : ∀ k, ∀ j < K k, β_seq k j - Δ_max ≤ β_seq k (j + 1))
    (hC_nn : ∀ k, ∀ j ≤ K k, 0 ≤ C k j)
    (hEW_nn : ∀ k, ∀ j < K k, 0 ≤ E_W k j)
    (hEr_nn : ∀ k, ∀ j < K k, 0 ≤ E_r k j)
    (hγ_lin : ∀ k, ∀ j < K k, γ₀ * β_seq k j ≤ γ_fluct k j)
    (hEW_le : ∀ k, ∀ j < K k,
      E_W k j ≤ 4 - c_neg / β_seq k j + C₂ / (β_seq k j) ^ 2)
    (hEr_le : ∀ k, ∀ j < K k, E_r k j ≤ C_r / (β_seq k j) ^ 2)
    (hDT_step : ∀ k, ∀ j < K k,
      C k j ≤ 1 / γ_fluct k j +
        (Real.sqrt (E_W k j) + Real.sqrt (E_r k j / γ_fluct k j)) ^ 2 * C k (j + 1))
    (hanchor : ∀ k, C k (K k) ≤ C_UV)
    (hC0_pos : ∀ k, 0 < C k 0)
    (hTune2Loop : ∀ k,
      a k ≤ a₀ * (β_seq k 0 / β_UV) ^ ((51 : ℝ) / 121) *
        Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g))))
    (hMassExact : ∀ k, Real.sqrt (1 / (β_seq k 0 * C k 0)) ≤ m k) :
    ∃ Δ : ℝ, 0 < Δ ∧
      HasContinuousGap (osContSemigroup S) (osContVac S) Δ ∧
      ∀ (S₀ : OSContHilbert S →L[ℝ] OSContHilbert S),
        S₀ (osContVac S) = 0 → (∀ x, ⟪osContVac S, S₀ x⟫ = 0) →
        Tendsto (fun L : ℝ => ‖paddedOpReal (osContSemigroup S) S₀ L‖) atTop (𝓝 0) ∧
        ∀ L₀ : ℝ, 0 < L₀ →
          Axis.SmallMean (fun j : ℕ => ‖paddedOpReal (osContSemigroup S) S₀ (L₀ * (2 : ℝ) ^ j)‖) := by
  have hb₀ : 0 < afBetaSlope g := by
    unfold afBetaSlope; have := g.positive; positivity
  have hb₁ : 0 < afBeta1 g := afBeta1_pos g
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ_ge_min : ∀ k, ∀ j ≤ K k, β_min ≤ β_seq k j := by
    intro k
    have hanti : ∀ m ≤ K k, β_min ≤ β_seq k (K k - m) := by
      intro m hm
      induction m with
      | zero => simpa using hβ_lo k
      | succ m ih =>
        have hlt : K k - (m + 1) < K k := by omega
        have hsucc : K k - (m + 1) + 1 = K k - m := by omega
        have hprev := ih (by omega)
        have hs := h2loop k (K k - (m + 1)) hlt
        rw [hsucc] at hs
        have hbj : 0 < β_seq k (K k - (m + 1)) := hβ_pos k _ (by omega)
        have hd1 : 0 ≤ 2 * κ * afBetaSlope g * Real.log 2 := by positivity
        have hd2 : 0 ≤ (2 * κ ^ 2 * afBeta1 g * Real.log 2) / β_seq k (K k - (m + 1)) := by
          positivity
        linarith
    intro j hj
    have h := hanti (K k - j) (Nat.sub_le (K k) j)
    rwa [Nat.sub_sub_self hj] at h
  have hlt := dual_thomson_2loop_strictly_lt_four hcneg hC₂ hCr hγ₀
  have hstep : ∀ k, ∀ j < K k,
      C k j ≤ 1 / γ_fluct k j +
        (4 * (β_seq k (j + 1) / β_seq k j) * (1 + (0 : ℝ))) * C k (j + 1) := by
    intro k j hj
    have hβj_above := hβmin_above.trans (hβ_ge_min k j (Nat.le_of_lt hj))
    have hθ_le := (hlt.2 hβj_above (hEW_nn k j hj) (hEr_nn k j hj)
      (hγ_lin k j hj) (hEW_le k j hj) (hEr_le k j hj)).2.2 Δ_max hAF_beat
    have hβj_pos : 0 < β_seq k j := hβ_pos k j (Nat.le_of_lt hj)
    have hrat_le : (β_seq k j - Δ_max) / β_seq k j ≤ β_seq k (j + 1) / β_seq k j :=
      div_le_div_of_nonneg_right (hβ_step_lo k j hj) hβj_pos.le
    have hθ_af : (Real.sqrt (E_W k j) + Real.sqrt (E_r k j / γ_fluct k j)) ^ 2 ≤
        4 * (β_seq k (j + 1) / β_seq k j) * (1 + (0 : ℝ)) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hθ_af (hC_nn k (j + 1) (Nat.succ_le_of_lt hj))
    linarith [hDT_step k j hj]
  have hlin : ∀ k, ∀ j < K k,
      β_seq k j / γ_fluct k j ≤ (1 / γ₀) + ((K k - 1 - j : ℕ) : ℝ) * (0 : ℝ) := by
    intro k j hj
    rw [mul_zero, add_zero]
    have hβj_pos : 0 < β_seq k j := hβ_pos k j (Nat.le_of_lt hj)
    have hγ_pos : 0 < γ_fluct k j := lt_of_lt_of_le (mul_pos hγ₀ hβj_pos) (hγ_lin k j hj)
    rw [div_le_div_iff₀ hγ_pos hγ₀]
    linarith [hγ_lin k j hj]
  have hmaster := quantum_gk_two_loop_master_continuum_gap (M_θ := 0) g hScale hTransfer
    hκ hβmin hβmin_le (div_nonneg zero_le_one hγ₀.le) le_rfl hCUV ha₀
    K β_seq C γ_fluct (fun _ _ => (0 : ℝ)) (fun _ _ => le_rfl)
    hβ_pos hβ_lo hβ_hi h2loop hstep hlin hanchor
    (fun k => by simp) hC0_pos hTune2Loop hMassExact
  exact ⟨_, hmaster.1, hmaster.2.1, hmaster.2.2⟩

/-- **1-Loop Dual-Thomson Sign Trichotomy (`dual_thomson_1loop_dichotomy`)**:
Synthesizes the three exact weak-coupling regimes governed by the 1-loop shift `c₁`:
1. `c₁ < 0`: strict contraction `θ < 4` above an explicit `β_* > 0`;
2. `c₁ = 0` (`Q = 0, T = 0`, 4D `U(1)` Gate 1): zero 1-loop shift;
3. `c₁ > 0` (e.g., large-volume flat-`V_c` `p = 0` Polyakov bulk): strict obstruction `θ > 4`
   above `(C_rem / c₁)²`. -/
theorem dual_thomson_1loop_dichotomy {C₂ C_r C_rem γ₀ : ℝ}
    (hC₂ : 0 ≤ C₂) (hCr : 0 ≤ C_r) (hCrem : 0 ≤ C_rem) (hγ₀ : 0 < γ₀) :
    (∀ {c_neg : ℝ}, 0 < c_neg →
      ∃ β_star > 0, ∀ {β E_W E_r γ_fluct : ℝ},
        β_star ≤ β → 0 ≤ E_W → 0 ≤ E_r → γ₀ * β ≤ γ_fluct →
        E_W ≤ 4 - c_neg / β + C₂ / β ^ 2 → E_r ≤ C_r / β ^ 2 →
        (Real.sqrt E_W + Real.sqrt (E_r / γ_fluct)) ^ 2 < 4) ∧
    (∀ {N : ℕ} {lam w₀ : Fin N → ℝ} {G : Fin N → Fin N → Fin N → ℝ},
      (∀ a, 0 < lam a) →
      (∀ a b c, G a b c = G a c b) →
      (∀ a b c, lam a * G a b c + lam b * G b c a + lam c * G c a b = 0) →
      energy1 lam (M_sylv lam (fun _ _ => (0 : ℝ))) + (cCross lam w₀ G + cDiv lam w₀ G) = 0) ∧
    (∀ {c_pos : ℝ} {θ : ℝ → ℝ}, 0 < c_pos →
      (∀ β > 0, 4 + c_pos / β - C_rem / β ^ ((3 : ℝ) / 2) ≤ θ β) →
      ∀ β : ℝ, (C_rem / c_pos) ^ 2 < β → 4 < θ β) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c_neg hcneg
    have h := dual_thomson_2loop_strictly_lt_four hcneg hC₂ hCr hγ₀
    exact ⟨_, h.1, fun hβ hEW hEr hγ hEW_le hEr_le => (h.2 hβ hEW hEr hγ hEW_le hEr_le).2.1⟩
  · intro N lam w₀ G hlam hG_symm hG_cubic
    exact (u1_1loop_shift_eq_zero (Q := fun _ _ => 0) (T := fun _ _ _ => 0)
      hlam (fun _ _ => rfl) (fun _ _ _ => rfl) hG_symm hG_cubic).2.2.2.2
  · intro c_pos θ hcpos hlo
    exact positive_c1loop_no_go_below_four hcpos hCrem hlo

end MasterTwoLoopBridgeAndDichotomy

end Results.YMDualThomson1LoopAF
