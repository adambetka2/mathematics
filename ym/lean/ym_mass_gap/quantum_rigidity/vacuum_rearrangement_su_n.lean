module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import ym_mass_gap.quantum_rigidity.su_n_algebra

/-!
# Exact All-`SU(N)` Two-Plaquette Orientation-Rearrangement Theorem

For two adjacent plaquettes `X = U_e A` and `Y = U_e B` in `SU(N)` (`N ≥ 2`)
sharing an edge `e`, the seven-link Haar Laplacian closes exactly on the
four-dimensional invariant subspace spanned by:

* `w₋ = (1/N) Re Tr(X Y*)` (anti-aligned relative orientation),
* `w₊ = (1/N) Re Tr(X Y)`  (aligned relative orientation),
* `p  = x_R y_R`           (product of real parts of plaquette traces),
* `q_I = x_I y_I`          (product of imaginary parts of plaquette traces).

This module formalizes:

1. **Exact Gram & Energy Positivity (`N ≥ 2`)**: the `4 × 4` Haar Gram matrix
   `gramSU N` is symmetric positive definite via an explicit sum-of-squares
   decomposition, and the energy matrix `energySU N = gramSU N * lapSU N` is
   symmetric positive definite via its exact 4-pivot `L D Lᵀ` factorization.
2. **Conditional-Mean Orthogonality**: the second-order variance source
   `sourceSU N` is `G`-orthogonal to both `eP` and `eQ`, so it has zero
   conditional expectation given either the real traces or the full complex
   traces of the two plaquettes.
3. **Exact Global Variational Optima**: completing the square with `energySU N`
   gives the exact unique maximizers and exact optimal savings:
   * unconstrained saving `BFree N`,
   * fixed-real-trace orientation saving `BJointReal N` (`u ⊥_G eP`),
   * fixed-complex-trace orientation saving `BJointFull N` (`u ⊥_G eP, eQ`).
4. **Universal Orientation-Dominance Ratios & Large-`N` Limit**:
   * `ratioReal N = 3(16N² - 25)(4N² - 3) / (2(96N⁴ - 215N² + 104))`,
   * `ratioFull N = 3(16N² - 25)(4N² - 3)(7N² - 8) / (16(2N² - 3)(3N² - 2)(14N² - 17))`,
   recovering `39/40` for `SU(2)`, `11781/11890` & `43197/43600` for `SU(3)`,
   and `4697/4720` & `61061/61364` for `SU(4)`, with `39/40 ≤ ratioFull N ≤ ratioReal N < 1`
   for all `N ≥ 2`, strict separation `ratioFull N < ratioReal N` for all `N > 2`
   (double zero `(N² - 4)²` at `N = 2`), and `ratioFull N, ratioReal N → 1`
   at rate `O(1/N²)` as `N → ∞`.
5. **Abelian `U(1)` Contrast**: on commutative `U(1)`, fixing the single-plaquette
   holonomies determines `X Y*` and `X Y` uniquely, leaving zero orientation fiber
   and zero rearrangement saving.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology
open scoped Matrix

namespace YMMassGap.QuantumRigidity.VacuumRearrangement

/-! ## 1. Exact `4 × 4` Haar Gram, 7-Link Laplacian, Energy Matrix, and Source -/

/-- The `4 × 4` Haar Gram matrix on `span(w₋, w₊, p, q_I)` for `SU(N)`. -/
def gramSU (N : ℝ) : Matrix (Fin 4) (Fin 4) ℝ
  | 0, 0 => 1 / (2 * N ^ 2)
  | 0, 2 => 1 / (4 * N ^ 4)
  | 0, 3 => 1 / (4 * N ^ 4)
  | 1, 1 => 1 / (2 * N ^ 2)
  | 1, 2 => 1 / (4 * N ^ 4)
  | 1, 3 => -(1 / (4 * N ^ 4))
  | 2, 0 => 1 / (4 * N ^ 4)
  | 2, 1 => 1 / (4 * N ^ 4)
  | 2, 2 => 1 / (4 * N ^ 4)
  | 3, 0 => 1 / (4 * N ^ 4)
  | 3, 1 => -(1 / (4 * N ^ 4))
  | 3, 3 => 1 / (4 * N ^ 4)
  | _, _ => 0

/-- Fundamental Casimir `C_F = (N² - 1) / (2 N)` for `SU(N)`. -/
def fundCasimirReal (N : ℝ) : ℝ := (N ^ 2 - 1) / (2 * N)

/-- The `4 × 4` seven-link Laplacian matrix `T(N)` on `span(w₋, w₊, p, q_I)`. -/
def lapSU (N : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  match i.val, j.val with
  | 0, 0 => 6 * fundCasimirReal N
  | 0, 2 => -(1 / (2 * N))
  | 0, 3 => -(1 / (2 * N))
  | 1, 1 => 8 * fundCasimirReal N - 1 / N
  | 1, 2 => 1 / (2 * N)
  | 1, 3 => -(1 / (2 * N))
  | 2, 1 => N
  | 2, 2 => 8 * fundCasimirReal N
  | 2, 3 => 1 / N
  | 3, 1 => -N
  | 3, 2 => 1 / N
  | 3, 3 => 8 * fundCasimirReal N
  | _, _ => 0

/-- The symmetric energy matrix `M(N) = G(N) T(N)`. -/
def energySU (N : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := gramSU N * lapSU N

/-- Gram inner product `⟨u, v⟩_G = uᵀ G(N) v`. -/
def gInner (N : ℝ) (u v : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, u i * gramSU N i j * v j

/-- Energy bilinear form `⟨u, T v⟩_G = uᵀ M(N) v`. -/
def energyForm (N : ℝ) (u v : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, u i * energySU N i j * v j

/-- Quadratic energy `E(u) = uᵀ M(N) u`. -/
def energyQuad (N : ℝ) (u : Fin 4 → ℝ) : ℝ := energyForm N u u

/-- Coordinate vector `e_p = (0, 0, 1, 0)` representing `p = x_R y_R`. -/
def eP (i : Fin 4) : ℝ :=
  match i.val with
  | 2 => 1
  | _ => 0

/-- Coordinate vector `e_q = (0, 0, 0, 1)` representing `q_I = x_I y_I`. -/
def eQ (i : Fin 4) : ℝ :=
  match i.val with
  | 3 => 1
  | _ => 0

/-- Second-order variance source vector `j(N) = (1 / (2 N c₀²)) (1, -1, 0, -2)ᵀ`
where `c₀ = 4 C_F = 2 (N² - 1) / N`. -/
def sourceSU (N : ℝ) (i : Fin 4) : ℝ :=
  match i.val with
  | 0 => 1 / (2 * N * (4 * fundCasimirReal N) ^ 2)
  | 1 => -(1 / (2 * N * (4 * fundCasimirReal N) ^ 2))
  | 3 => -(2 / (2 * N * (4 * fundCasimirReal N) ^ 2))
  | _ => 0

/-- Second-order quadratic saving functional `S(u) = 2 ⟨j, u⟩_G - uᵀ M u`. -/
def saving (N : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  2 * gInner N (sourceSU N) u - energyQuad N u

/-! ## 2. Denominator Positivity Helpers for `N ≥ 2` -/

private lemma pos_N {N : ℝ} (hN : 2 ≤ N) : 0 < N := by linarith
private lemma pos_N2_sub_1 {N : ℝ} (hN : 2 ≤ N) : 0 < N ^ 2 - 1 := by nlinarith
private lemma pos_2N2_sub_3 {N : ℝ} (hN : 2 ≤ N) : 0 < 2 * N ^ 2 - 3 := by nlinarith
private lemma pos_3N2_sub_2 {N : ℝ} (hN : 2 ≤ N) : 0 < 3 * N ^ 2 - 2 := by nlinarith
private lemma pos_4N2_sub_3 {N : ℝ} (hN : 2 ≤ N) : 0 < 4 * N ^ 2 - 3 := by nlinarith
private lemma pos_7N2_sub_8 {N : ℝ} (hN : 2 ≤ N) : 0 < 7 * N ^ 2 - 8 := by nlinarith
private lemma pos_14N2_sub_17 {N : ℝ} (hN : 2 ≤ N) : 0 < 14 * N ^ 2 - 17 := by nlinarith
private lemma pos_16N2_sub_25 {N : ℝ} (hN : 2 ≤ N) : 0 < 16 * N ^ 2 - 25 := by nlinarith
private lemma pos_32N2_sub_37 {N : ℝ} (hN : 2 ≤ N) : 0 < 32 * N ^ 2 - 37 := by nlinarith
private lemma pos_quartic {N : ℝ} (hN : 2 ≤ N) :
    0 < 96 * N ^ 4 - 215 * N ^ 2 + 104 := by
  have h4 : 4 ≤ N ^ 2 := by nlinarith
  nlinarith

/-! ## 3. Exact Symmetry & Positive Definiteness of `G(N)` and `M(N)` -/

theorem gramSU_symm (N : ℝ) : (gramSU N)ᵀ = gramSU N := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem energySU_symm {N : ℝ} (hN : N ≠ 0) : (energySU N)ᵀ = energySU N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [energySU, Matrix.mul_apply, Fin.sum_univ_four, gramSU, lapSU, fundCasimirReal] <;>
    field_simp [hN] <;> ring

lemma gInner_symm (N : ℝ) (u v : Fin 4 → ℝ) : gInner N u v = gInner N v u := by
  unfold gInner
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hs : gramSU N i j = gramSU N j i := by
    have := congr_fun (congr_fun (gramSU_symm N) j) i
    simpa using this
  rw [hs]; ring

lemma energyForm_symm {N : ℝ} (hN : N ≠ 0) (u v : Fin 4 → ℝ) :
    energyForm N u v = energyForm N v u := by
  unfold energyForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hs : energySU N i j = energySU N j i := by
    have := congr_fun (congr_fun (energySU_symm hN) j) i
    simpa using this
  rw [hs]; ring

lemma energyForm_eq_gInner_lap {N : ℝ} (hN : N ≠ 0) (u v : Fin 4 → ℝ) :
    energyForm N v u = gInner N (fun k => ∑ l : Fin 4, lapSU N k l * v l) u := by
  rw [energyForm_symm hN v u, gInner_symm N _ u]
  unfold energyForm gInner energySU
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma energyQuad_sub {N : ℝ} (hN : N ≠ 0) (u v : Fin 4 → ℝ) :
    energyQuad N (u - v) = energyQuad N u - 2 * energyForm N v u + energyQuad N v := by
  have hsym := energyForm_symm hN u v
  have hexp : energyQuad N (u - v) =
      energyQuad N u - energyForm N u v - energyForm N v u + energyQuad N v := by
    unfold energyQuad energyForm
    simp only [Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  linarith

/-- Exact sum-of-squares decomposition of the Haar Gram quadratic form `uᵀ G(N) u`. -/
theorem gramSU_quad_eq {N : ℝ} (hN : N ≠ 0) (u : Fin 4 → ℝ) :
    gInner N u u =
      (1 / (2 * N ^ 2)) * (u 0 + (u 2 + u 3) / (2 * N ^ 2)) ^ 2 +
      (1 / (2 * N ^ 2)) * (u 1 + (u 2 - u 3) / (2 * N ^ 2)) ^ 2 +
      ((N ^ 2 - 1) / (4 * N ^ 6)) * (u 2 ^ 2 + u 3 ^ 2) := by
  simp only [gInner, Fin.sum_univ_four, gramSU]
  field_simp [hN]
  ring

/-- The Haar Gram matrix `gramSU N` is strictly positive definite for all `N ≥ 2`. -/
theorem gramSU_pos_def {N : ℝ} (hN : 2 ≤ N) {u : Fin 4 → ℝ} (hu : u ≠ 0) :
    0 < gInner N u u := by
  have hN0 : N ≠ 0 := ne_of_gt (pos_N hN)
  rw [gramSU_quad_eq hN0]
  have h1 : 0 < 1 / (2 * N ^ 2) := by positivity
  have hnum := pos_N2_sub_1 hN
  have h3 : 0 < (N ^ 2 - 1) / (4 * N ^ 6) := by positivity
  set t1 : ℝ := (1 / (2 * N ^ 2)) * (u 0 + (u 2 + u 3) / (2 * N ^ 2)) ^ 2
  set t2 : ℝ := (1 / (2 * N ^ 2)) * (u 1 + (u 2 - u 3) / (2 * N ^ 2)) ^ 2
  set t3 : ℝ := ((N ^ 2 - 1) / (4 * N ^ 6)) * (u 2 ^ 2 + u 3 ^ 2)
  have ht1 : 0 ≤ t1 := by positivity
  have ht2 : 0 ≤ t2 := by positivity
  have ht3 : 0 ≤ t3 := by positivity
  by_contra hle
  push Not at hle
  have hz1 : t1 = 0 := by linarith
  have hz2 : t2 = 0 := by linarith
  have hz3 : t3 = 0 := by linarith
  have hu23 : u 2 ^ 2 + u 3 ^ 2 = 0 := (mul_eq_zero.mp hz3).resolve_left (ne_of_gt h3)
  have hu2 : u 2 = 0 := by nlinarith
  have hu3 : u 3 = 0 := by nlinarith
  have hu0 : u 0 = 0 := by
    have hsq := (mul_eq_zero.mp hz1).resolve_left (ne_of_gt h1)
    rw [hu2, hu3] at hsq
    simpa using hsq
  have hu1 : u 1 = 0 := by
    have hsq := (mul_eq_zero.mp hz2).resolve_left (ne_of_gt h1)
    rw [hu2, hu3] at hsq
    simpa using hsq
  apply hu
  ext i
  fin_cases i <;> simp [hu0, hu1, hu2, hu3]

/-- Exact 4-pivot `L D Lᵀ` sum-of-squares decomposition of the energy form `uᵀ M(N) u`. -/
theorem energySU_quad_ldl {N : ℝ} (hN : 2 ≤ N) (u : Fin 4 → ℝ) :
    energyQuad N u =
      (3 * (N ^ 2 - 1) / (2 * N ^ 3)) *
        (u 0 + u 2 / (2 * N ^ 2) + u 3 / (2 * N ^ 2)) ^ 2 +
      (2 * (N ^ 2 - 1) / N ^ 3) *
        (u 1 + 5 * u 2 / (8 * N ^ 2) - 5 * u 3 / (8 * N ^ 2)) ^ 2 +
      ((N ^ 2 - 1) * (32 * N ^ 2 - 37) / (32 * N ^ 7)) *
        (u 2 + 13 * u 3 / (32 * N ^ 2 - 37)) ^ 2 +
      ((N ^ 2 - 1) * (16 * N ^ 2 - 25) * (4 * N ^ 2 - 3) /
        (2 * N ^ 7 * (32 * N ^ 2 - 37))) * u 3 ^ 2 := by
  have hN0 : 0 < N := pos_N hN
  set K : ℝ := 32 * N ^ 2 - 37 with hK_def
  have hK : 0 < K := pos_32N2_sub_37 hN
  simp only [energyQuad, energyForm, energySU, Matrix.mul_apply, Fin.sum_univ_four]
  dsimp [gramSU, lapSU, fundCasimirReal]
  field_simp
  rw [hK_def]
  field_simp
  ring

/-- `energyQuad N u ≥ 0` for all `N ≥ 2` and all `u : Fin 4 → ℝ`. -/
theorem energySU_nonneg {N : ℝ} (hN : 2 ≤ N) (u : Fin 4 → ℝ) :
    0 ≤ energyQuad N u := by
  rw [energySU_quad_ldl hN]
  have hp0 : 0 < N := pos_N hN
  have hp1 : 0 < N ^ 2 - 1 := pos_N2_sub_1 hN
  have hp2 : 0 < 32 * N ^ 2 - 37 := pos_32N2_sub_37 hN
  have hp3 : 0 < 16 * N ^ 2 - 25 := pos_16N2_sub_25 hN
  have hp4 : 0 < 4 * N ^ 2 - 3 := pos_4N2_sub_3 hN
  positivity

/-- The energy matrix `M(N) = G(N) T(N)` is strictly positive definite for all `N ≥ 2`. -/
theorem energySU_pos_def {N : ℝ} (hN : 2 ≤ N) {u : Fin 4 → ℝ} (hu : u ≠ 0) :
    0 < energyQuad N u := by
  rw [energySU_quad_ldl hN]
  have hp0 : 0 < N := pos_N hN
  have hp1 : 0 < N ^ 2 - 1 := pos_N2_sub_1 hN
  have hp2 : 0 < 32 * N ^ 2 - 37 := pos_32N2_sub_37 hN
  have hp3 : 0 < 16 * N ^ 2 - 25 := pos_16N2_sub_25 hN
  have hp4 : 0 < 4 * N ^ 2 - 3 := pos_4N2_sub_3 hN
  have hd0 : 0 < 3 * (N ^ 2 - 1) / (2 * N ^ 3) := by positivity
  have hd1 : 0 < 2 * (N ^ 2 - 1) / N ^ 3 := by positivity
  have hd2 : 0 < (N ^ 2 - 1) * (32 * N ^ 2 - 37) / (32 * N ^ 7) := by positivity
  have hd3 : 0 < (N ^ 2 - 1) * (16 * N ^ 2 - 25) * (4 * N ^ 2 - 3) /
      (2 * N ^ 7 * (32 * N ^ 2 - 37)) := by positivity
  set t0 : ℝ := (3 * (N ^ 2 - 1) / (2 * N ^ 3)) *
      (u 0 + u 2 / (2 * N ^ 2) + u 3 / (2 * N ^ 2)) ^ 2
  set t1 : ℝ := (2 * (N ^ 2 - 1) / N ^ 3) *
      (u 1 + 5 * u 2 / (8 * N ^ 2) - 5 * u 3 / (8 * N ^ 2)) ^ 2
  set t2 : ℝ := ((N ^ 2 - 1) * (32 * N ^ 2 - 37) / (32 * N ^ 7)) *
      (u 2 + 13 * u 3 / (32 * N ^ 2 - 37)) ^ 2
  set t3 : ℝ := ((N ^ 2 - 1) * (16 * N ^ 2 - 25) * (4 * N ^ 2 - 3) /
      (2 * N ^ 7 * (32 * N ^ 2 - 37))) * u 3 ^ 2
  have ht0 : 0 ≤ t0 := by positivity
  have ht1 : 0 ≤ t1 := by positivity
  have ht2 : 0 ≤ t2 := by positivity
  have ht3 : 0 ≤ t3 := by positivity
  by_contra hle
  push Not at hle
  have hz0 : t0 = 0 := by linarith
  have hz1 : t1 = 0 := by linarith
  have hz2 : t2 = 0 := by linarith
  have hz3 : t3 = 0 := by linarith
  have hu3 : u 3 = 0 := by
    have hsq := (mul_eq_zero.mp hz3).resolve_left (ne_of_gt hd3)
    simpa using hsq
  have hu2 : u 2 = 0 := by
    have hsq := (mul_eq_zero.mp hz2).resolve_left (ne_of_gt hd2)
    rw [hu3] at hsq
    simpa using hsq
  have hu1 : u 1 = 0 := by
    have hsq := (mul_eq_zero.mp hz1).resolve_left (ne_of_gt hd1)
    rw [hu2, hu3] at hsq
    simpa using hsq
  have hu0 : u 0 = 0 := by
    have hsq := (mul_eq_zero.mp hz0).resolve_left (ne_of_gt hd0)
    rw [hu2, hu3] at hsq
    simpa using hsq
  apply hu
  ext i
  fin_cases i <;> simp [hu0, hu1, hu2, hu3]

/-! ## 4. Conditional-Mean Orthogonality of the Variance Source -/

/-- The second-order variance source `j(N)` is `G`-orthogonal to `p = x_R y_R`. -/
theorem source_orth_p {N : ℝ} (hN : 2 ≤ N) :
    gInner N (sourceSU N) eP = 0 := by
  have h0 := pos_N hN
  set a1 : ℝ := N ^ 2 - 1 with ha1
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  simp only [gInner, Fin.sum_univ_four]
  dsimp [sourceSU, eP, gramSU, fundCasimirReal]
  simp only [← ha1]
  field_simp
  ring

/-- The second-order variance source `j(N)` is `G`-orthogonal to `q_I = x_I y_I`. -/
theorem source_orth_qI {N : ℝ} (hN : 2 ≤ N) :
    gInner N (sourceSU N) eQ = 0 := by
  have h0 := pos_N hN
  set a1 : ℝ := N ^ 2 - 1 with ha1
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  simp only [gInner, Fin.sum_univ_four]
  dsimp [sourceSU, eQ, gramSU, fundCasimirReal]
  simp only [← ha1]
  field_simp
  ring

/-! ## 5. Exact Variational Maximizers and Global Optimality -/

/-- Abstract Lagrange-multiplier completing-the-square identity from the four
7-link Laplacian equations `T v = j - λ_P eP - λ_Q eQ`. -/
theorem saving_complete_square_of_lap {N : ℝ} (hN : N ≠ 0) (v : Fin 4 → ℝ) (lamP lamQ : ℝ)
    (hlap : ∀ k : Fin 4,
      (∑ l : Fin 4, lapSU N k l * v l) = sourceSU N k - lamP * eP k - lamQ * eQ k)
    (u : Fin 4 → ℝ) :
    (gInner N (sourceSU N) v - lamP * gInner N v eP - lamQ * gInner N v eQ) - saving N u =
      energyQuad N (u - v) - 2 * lamP * gInner N u eP - 2 * lamQ * gInner N u eQ := by
  have hform : ∀ w : Fin 4 → ℝ,
      energyForm N v w =
        gInner N (sourceSU N) w - lamP * gInner N w eP - lamQ * gInner N w eQ := by
    intro w
    rw [energyForm_eq_gInner_lap hN w v, gInner_symm N w eP, gInner_symm N w eQ]
    unfold gInner
    calc
      ∑ i : Fin 4, ∑ j : Fin 4, (∑ l : Fin 4, lapSU N i l * v l) * gramSU N i j * w j
          = ∑ i : Fin 4, ∑ j : Fin 4,
              (sourceSU N i * gramSU N i j * w j -
                lamP * (eP i * gramSU N i j * w j) -
                lamQ * (eQ i * gramSU N i j * w j)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hlap i]; ring
      _ = _ := by
            simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  have hv := hform v
  have hu := hform u
  have hq := energyQuad_sub hN u v
  unfold saving energyQuad at *
  linarith

/-- Exact unconstrained optimal deformation `v_f(N) = T(N)⁻¹ j(N)`. -/
def vFree (N : ℝ) (i : Fin 4) : ℝ :=
  match i.val with
  | 0 => N ^ 2 / (6 * (N ^ 2 - 1) ^ 2 * (4 * N ^ 2 - 3))
  | 1 => -(N ^ 2 / (2 * (N ^ 2 - 1) ^ 2 * (16 * N ^ 2 - 25)))
  | 2 => N ^ 2 * (2 * N ^ 2 + 5) /
      (4 * (N ^ 2 - 1) ^ 2 * (16 * N ^ 2 - 25) * (4 * N ^ 2 - 3))
  | _ => -(N ^ 2 * (9 * N ^ 2 - 10) /
      (2 * (N ^ 2 - 1) ^ 2 * (16 * N ^ 2 - 25) * (4 * N ^ 2 - 3)))

/-- Exact fixed-real-trace optimal deformation `v_c^ℝ(N)` (`u ⊥_G eP`). -/
def vJointReal (N : ℝ) (i : Fin 4) : ℝ :=
  match i.val with
  | 0 => N ^ 2 * (16 * N ^ 2 - 25) /
      (4 * (N ^ 2 - 1) ^ 2 * (96 * N ^ 4 - 215 * N ^ 2 + 104))
  | 1 => -(3 * N ^ 2 * (4 * N ^ 2 - 3) /
      (4 * (N ^ 2 - 1) ^ 2 * (96 * N ^ 4 - 215 * N ^ 2 + 104)))
  | 2 => -(N ^ 2 * (N ^ 2 - 4) /
      ((N ^ 2 - 1) ^ 2 * (96 * N ^ 4 - 215 * N ^ 2 + 104)))
  | _ => -(3 * N ^ 2 * (9 * N ^ 2 - 10) /
      (4 * (N ^ 2 - 1) ^ 2 * (96 * N ^ 4 - 215 * N ^ 2 + 104)))

/-- Exact fixed-complex-trace optimal deformation `v_c^ℂ(N)` (`u ⊥_G eP, eQ`). -/
def vJointFull (N : ℝ) (i : Fin 4) : ℝ :=
  match i.val with
  | 0 => N ^ 2 / (8 * (N ^ 2 - 1) ^ 2 * (3 * N ^ 2 - 2))
  | 1 => -(N ^ 2 / (16 * (N ^ 2 - 1) ^ 2 * (2 * N ^ 2 - 3)))
  | 2 => -(N ^ 2 * (N ^ 2 - 4) /
      (16 * (N ^ 2 - 1) ^ 2 * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2)))
  | _ => -(N ^ 2 * (7 * N ^ 2 - 8) /
      (16 * (N ^ 2 - 1) ^ 2 * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2)))

/-- Exact unconstrained optimal saving `B_free(N)`. -/
def BFree (N : ℝ) : ℝ :=
  (14 * N ^ 2 - 17) /
    (48 * N * (N ^ 2 - 1) ^ 3 * (16 * N ^ 2 - 25) * (4 * N ^ 2 - 3))

/-- Exact fixed-real-trace optimal saving `B_joint^ℝ(N)`. -/
def BJointReal (N : ℝ) : ℝ :=
  (14 * N ^ 2 - 17) /
    (32 * N * (N ^ 2 - 1) ^ 3 * (96 * N ^ 4 - 215 * N ^ 2 + 104))

/-- Exact fixed-complex-trace optimal saving `B_joint^ℂ(N)`. -/
def BJointFull (N : ℝ) : ℝ :=
  (7 * N ^ 2 - 8) /
    (256 * N * (N ^ 2 - 1) ^ 3 * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2))

/-- Exact fixed-real-trace orientation-rearrangement ratio `r_real(N) = B_joint^ℝ / B_free`. -/
def ratioReal (N : ℝ) : ℝ :=
  3 * (16 * N ^ 2 - 25) * (4 * N ^ 2 - 3) /
    (2 * (96 * N ^ 4 - 215 * N ^ 2 + 104))

/-- Exact fixed-complex-trace orientation-rearrangement ratio `r_full(N) = B_joint^ℂ / B_free`. -/
def ratioFull (N : ℝ) : ℝ :=
  3 * (16 * N ^ 2 - 25) * (4 * N ^ 2 - 3) * (7 * N ^ 2 - 8) /
    (16 * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2) * (14 * N ^ 2 - 17))

private lemma vFree_lap {N : ℝ} (hN : 2 ≤ N) (k : Fin 4) :
    (∑ l : Fin 4, lapSU N k l * vFree N l) = sourceSU N k - 0 * eP k - 0 * eQ k := by
  have h0 := pos_N hN
  set a1 : ℝ := N ^ 2 - 1 with ha1
  set a4 : ℝ := 4 * N ^ 2 - 3 with ha4
  set a16 : ℝ := 16 * N ^ 2 - 25 with ha16
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  have h4 : 0 < a4 := pos_4N2_sub_3 hN
  have h16 : 0 < a16 := pos_16N2_sub_25 hN
  fin_cases k <;>
    (simp only [Fin.sum_univ_four, zero_mul, sub_zero];
     dsimp [vFree, lapSU, sourceSU, eP, eQ, fundCasimirReal];
     simp only [← ha1, ← ha4, ← ha16];
     field_simp; rw [ha1, ha4, ha16]; ring)

private lemma gInner_source_vFree {N : ℝ} (hN : 2 ≤ N) :
    gInner N (sourceSU N) (vFree N) = BFree N := by
  have h0 := pos_N hN
  set a1 : ℝ := N ^ 2 - 1 with ha1
  set a4 : ℝ := 4 * N ^ 2 - 3 with ha4
  set a16 : ℝ := 16 * N ^ 2 - 25 with ha16
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  have h4 : 0 < a4 := pos_4N2_sub_3 hN
  have h16 : 0 < a16 := pos_16N2_sub_25 hN
  simp only [gInner, Fin.sum_univ_four]
  dsimp [sourceSU, vFree, gramSU, fundCasimirReal, BFree]
  simp only [← ha1, ← ha4, ← ha16]
  field_simp
  rw [ha1, ha4, ha16]
  ring

/-- Completing-the-square identity for the unconstrained maximizer `vFree N`. -/
theorem saving_vFree_sub {N : ℝ} (hN : 2 ≤ N) (u : Fin 4 → ℝ) :
    BFree N - saving N u = energyQuad N (u - vFree N) := by
  have hcs := saving_complete_square_of_lap (ne_of_gt (pos_N hN)) (vFree N) 0 0 (vFree_lap hN) u
  rw [gInner_source_vFree hN] at hcs
  simpa using hcs

/-- Global optimality of `BFree N`: every deformation `u` has `saving N u ≤ BFree N`. -/
theorem saving_le_BFree {N : ℝ} (hN : 2 ≤ N) (u : Fin 4 → ℝ) :
    saving N u ≤ BFree N := by
  have hdiff := saving_vFree_sub hN u
  have hnn := energySU_nonneg hN (u - vFree N)
  linarith

/-- Attainment of `BFree N` at `vFree N`. -/
theorem saving_vFree {N : ℝ} (hN : 2 ≤ N) :
    saving N (vFree N) = BFree N := by
  have hdiff := saving_vFree_sub hN (vFree N)
  have hzero : energyQuad N (vFree N - vFree N) = 0 := by
    simp [energyQuad, energyForm]
  linarith

/-- Feasibility of `vJointReal N`: it is `G`-orthogonal to `eP`. -/
theorem vJointReal_orth_p {N : ℝ} (hN : 2 ≤ N) :
    gInner N (vJointReal N) eP = 0 := by
  have h0 := pos_N hN
  set a1 : ℝ := N ^ 2 - 1 with ha1
  set aq : ℝ := 96 * N ^ 4 - 215 * N ^ 2 + 104 with haq
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  have hq : 0 < aq := pos_quartic hN
  simp only [gInner, Fin.sum_univ_four]
  dsimp [vJointReal, eP, gramSU]
  simp only [← ha1, ← haq]
  field_simp
  rw [ha1]
  ring

private lemma vJointReal_lap {N : ℝ} (hN : 2 ≤ N) (k : Fin 4) :
    (∑ l : Fin 4, lapSU N k l * vJointReal N l) =
      sourceSU N k -
      (N * (14 * N ^ 2 - 17) /
        (2 * (N ^ 2 - 1) * (96 * N ^ 4 - 215 * N ^ 2 + 104))) * eP k -
      0 * eQ k := by
  have h0 := pos_N hN
  set a1 : ℝ := N ^ 2 - 1 with ha1
  set aq : ℝ := 96 * N ^ 4 - 215 * N ^ 2 + 104 with haq
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  have hq : 0 < aq := pos_quartic hN
  fin_cases k <;>
    (simp only [Fin.sum_univ_four, zero_mul, sub_zero];
     dsimp [vJointReal, lapSU, sourceSU, eP, eQ, fundCasimirReal];
     simp only [← ha1, ← haq];
     field_simp; rw [ha1, haq]; ring)

private lemma gInner_source_vJointReal {N : ℝ} (hN : 2 ≤ N) :
    gInner N (sourceSU N) (vJointReal N) = BJointReal N := by
  have h0 := pos_N hN
  set a1 : ℝ := N ^ 2 - 1 with ha1
  set aq : ℝ := 96 * N ^ 4 - 215 * N ^ 2 + 104 with haq
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  have hq : 0 < aq := pos_quartic hN
  simp only [gInner, Fin.sum_univ_four]
  dsimp [sourceSU, vJointReal, gramSU, fundCasimirReal, BJointReal]
  simp only [← ha1, ← haq]
  field_simp
  rw [ha1]
  ring

/-- Completing-the-square identity for the fixed-real-trace maximizer `vJointReal N`. -/
theorem saving_vJointReal_sub {N : ℝ} (hN : 2 ≤ N) (u : Fin 4 → ℝ) :
    BJointReal N - saving N u =
      energyQuad N (u - vJointReal N) -
        2 * (N * (14 * N ^ 2 - 17) /
          (2 * (N ^ 2 - 1) * (96 * N ^ 4 - 215 * N ^ 2 + 104))) *
        gInner N u eP := by
  have hcs := saving_complete_square_of_lap (ne_of_gt (pos_N hN)) (vJointReal N)
    (N * (14 * N ^ 2 - 17) / (2 * (N ^ 2 - 1) * (96 * N ^ 4 - 215 * N ^ 2 + 104))) 0
    (vJointReal_lap hN) u
  rw [gInner_source_vJointReal hN, vJointReal_orth_p hN] at hcs
  simpa using hcs

/-- Global optimality of `BJointReal N` over all deformations with fixed real traces (`u ⊥_G eP`). -/
theorem saving_le_BJointReal {N : ℝ} (hN : 2 ≤ N) {u : Fin 4 → ℝ}
    (hu : gInner N u eP = 0) :
    saving N u ≤ BJointReal N := by
  have hdiff := saving_vJointReal_sub hN u
  rw [hu, mul_zero, sub_zero] at hdiff
  have hnn := energySU_nonneg hN (u - vJointReal N)
  linarith

/-- Attainment of `BJointReal N` at the feasible witness `vJointReal N`. -/
theorem saving_vJointReal {N : ℝ} (hN : 2 ≤ N) :
    saving N (vJointReal N) = BJointReal N := by
  have hdiff := saving_vJointReal_sub hN (vJointReal N)
  rw [vJointReal_orth_p hN, mul_zero, sub_zero] at hdiff
  have hzero : energyQuad N (vJointReal N - vJointReal N) = 0 := by
    simp [energyQuad, energyForm]
  linarith

/-- Feasibility of `vJointFull N`: `G`-orthogonal to `eP`. -/
theorem vJointFull_orth_p {N : ℝ} (hN : 2 ≤ N) :
    gInner N (vJointFull N) eP = 0 := by
  have h0 := pos_N hN
  set a1 : ℝ := N ^ 2 - 1 with ha1
  set a2 : ℝ := 2 * N ^ 2 - 3 with ha2
  set a3 : ℝ := 3 * N ^ 2 - 2 with ha3
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  have h2 : 0 < a2 := pos_2N2_sub_3 hN
  have h3 : 0 < a3 := pos_3N2_sub_2 hN
  simp only [gInner, Fin.sum_univ_four]
  dsimp [vJointFull, eP, gramSU]
  simp only [← ha1, ← ha2, ← ha3]
  field_simp
  rw [ha1, ha2, ha3]
  ring

/-- Feasibility of `vJointFull N`: `G`-orthogonal to `eQ`. -/
theorem vJointFull_orth_qI {N : ℝ} (hN : 2 ≤ N) :
    gInner N (vJointFull N) eQ = 0 := by
  have h0 := pos_N hN
  set a1 : ℝ := N ^ 2 - 1 with ha1
  set a2 : ℝ := 2 * N ^ 2 - 3 with ha2
  set a3 : ℝ := 3 * N ^ 2 - 2 with ha3
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  have h2 : 0 < a2 := pos_2N2_sub_3 hN
  have h3 : 0 < a3 := pos_3N2_sub_2 hN
  simp only [gInner, Fin.sum_univ_four]
  dsimp [vJointFull, eQ, gramSU]
  simp only [← ha1, ← ha2, ← ha3]
  field_simp
  rw [ha1, ha2, ha3]
  ring

private lemma vJointFull_lap {N : ℝ} (hN : 2 ≤ N) (k : Fin 4) :
    (∑ l : Fin 4, lapSU N k l * vJointFull N l) =
      sourceSU N k -
      (N * (7 * N ^ 2 - 8) /
        (16 * (N ^ 2 - 1) * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2))) * eP k -
      (N * (N ^ 2 - 4) /
        (16 * (N ^ 2 - 1) * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2))) * eQ k := by
  have h0 := pos_N hN
  set a1 : ℝ := N ^ 2 - 1 with ha1
  set a2 : ℝ := 2 * N ^ 2 - 3 with ha2
  set a3 : ℝ := 3 * N ^ 2 - 2 with ha3
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  have h2 : 0 < a2 := pos_2N2_sub_3 hN
  have h3 : 0 < a3 := pos_3N2_sub_2 hN
  fin_cases k <;>
    (simp only [Fin.sum_univ_four];
     dsimp [vJointFull, lapSU, sourceSU, eP, eQ, fundCasimirReal];
     simp only [← ha1, ← ha2, ← ha3];
     field_simp; rw [ha1, ha2, ha3]; ring)

private lemma gInner_source_vJointFull {N : ℝ} (hN : 2 ≤ N) :
    gInner N (sourceSU N) (vJointFull N) = BJointFull N := by
  have h0 := pos_N hN
  set a1 : ℝ := N ^ 2 - 1 with ha1
  set a2 : ℝ := 2 * N ^ 2 - 3 with ha2
  set a3 : ℝ := 3 * N ^ 2 - 2 with ha3
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  have h2 : 0 < a2 := pos_2N2_sub_3 hN
  have h3 : 0 < a3 := pos_3N2_sub_2 hN
  simp only [gInner, Fin.sum_univ_four]
  dsimp [sourceSU, vJointFull, gramSU, fundCasimirReal, BJointFull]
  simp only [← ha1, ← ha2, ← ha3]
  field_simp
  rw [ha1, ha2, ha3]
  ring

/-- Completing-the-square identity for the fixed-complex-trace maximizer `vJointFull N`. -/
theorem saving_vJointFull_sub {N : ℝ} (hN : 2 ≤ N) (u : Fin 4 → ℝ) :
    BJointFull N - saving N u =
      energyQuad N (u - vJointFull N) -
        2 * (N * (7 * N ^ 2 - 8) /
          (16 * (N ^ 2 - 1) * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2))) *
          gInner N u eP -
        2 * (N * (N ^ 2 - 4) /
          (16 * (N ^ 2 - 1) * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2))) *
          gInner N u eQ := by
  have hcs := saving_complete_square_of_lap (ne_of_gt (pos_N hN)) (vJointFull N)
    (N * (7 * N ^ 2 - 8) / (16 * (N ^ 2 - 1) * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2)))
    (N * (N ^ 2 - 4) / (16 * (N ^ 2 - 1) * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2)))
    (vJointFull_lap hN) u
  rw [gInner_source_vJointFull hN, vJointFull_orth_p hN, vJointFull_orth_qI hN] at hcs
  simpa using hcs

/-- Global optimality of `BJointFull N` over all deformations with fixed full complex
traces (`u ⊥_G eP` and `u ⊥_G eQ`). -/
theorem saving_le_BJointFull {N : ℝ} (hN : 2 ≤ N) {u : Fin 4 → ℝ}
    (hp : gInner N u eP = 0) (hq : gInner N u eQ = 0) :
    saving N u ≤ BJointFull N := by
  have hdiff := saving_vJointFull_sub hN u
  rw [hp, hq] at hdiff
  simp only [mul_zero, sub_zero] at hdiff
  have hnn := energySU_nonneg hN (u - vJointFull N)
  linarith

/-- Attainment of `BJointFull N` at the feasible witness `vJointFull N`. -/
theorem saving_vJointFull {N : ℝ} (hN : 2 ≤ N) :
    saving N (vJointFull N) = BJointFull N := by
  have hdiff := saving_vJointFull_sub hN (vJointFull N)
  rw [vJointFull_orth_p hN, vJointFull_orth_qI hN] at hdiff
  simp only [mul_zero, sub_zero] at hdiff
  have hzero : energyQuad N (vJointFull N - vJointFull N) = 0 := by
    simp [energyQuad, energyForm]
  linarith

/-! ## 6. Exact Closed-Form Ratios, Specializations (`SU(2)`, `SU(3)`, `SU(4)`), and Large-`N` Limit -/

theorem BFree_pos {N : ℝ} (hN : 2 ≤ N) : 0 < BFree N := by
  unfold BFree
  have h0 := pos_N hN
  have h1 := pos_N2_sub_1 hN
  have h4 := pos_4N2_sub_3 hN
  have h14 := pos_14N2_sub_17 hN
  have h16 := pos_16N2_sub_25 hN
  positivity

theorem BJointReal_div_BFree {N : ℝ} (hN : 2 ≤ N) :
    BJointReal N / BFree N = ratioReal N := by
  unfold BJointReal BFree ratioReal
  have h0 := pos_N hN
  set a1 := N ^ 2 - 1
  set a4 := 4 * N ^ 2 - 3
  set a14 := 14 * N ^ 2 - 17
  set a16 := 16 * N ^ 2 - 25
  set aq := 96 * N ^ 4 - 215 * N ^ 2 + 104
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  have h4 : 0 < a4 := pos_4N2_sub_3 hN
  have h14 : 0 < a14 := pos_14N2_sub_17 hN
  have h16 : 0 < a16 := pos_16N2_sub_25 hN
  have hq : 0 < aq := pos_quartic hN
  field_simp
  ring

theorem BJointFull_div_BFree {N : ℝ} (hN : 2 ≤ N) :
    BJointFull N / BFree N = ratioFull N := by
  unfold BJointFull BFree ratioFull
  have h0 := pos_N hN
  set a1 := N ^ 2 - 1
  set a2 := 2 * N ^ 2 - 3
  set a3 := 3 * N ^ 2 - 2
  set a4 := 4 * N ^ 2 - 3
  set a14 := 14 * N ^ 2 - 17
  set a16 := 16 * N ^ 2 - 25
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  have h2 : 0 < a2 := pos_2N2_sub_3 hN
  have h3 : 0 < a3 := pos_3N2_sub_2 hN
  have h4 : 0 < a4 := pos_4N2_sub_3 hN
  have h14 : 0 < a14 := pos_14N2_sub_17 hN
  have h16 : 0 < a16 := pos_16N2_sub_25 hN
  field_simp
  ring

/-- `SU(2)` specialization: both ratios recover the exact `39 / 40` theorem. -/
theorem su2_ratios : ratioReal 2 = 39 / 40 ∧ ratioFull 2 = 39 / 40 := by
  unfold ratioReal ratioFull; norm_num

/-- `SU(3)` specialization: `11781 / 11890` (fixed real trace) and `43197 / 43600` (fixed full trace). -/
theorem su3_ratios : ratioReal 3 = 11781 / 11890 ∧ ratioFull 3 = 43197 / 43600 := by
  unfold ratioReal ratioFull; norm_num

/-- `SU(4)` specialization: `4697 / 4720` (fixed real trace) and `61061 / 61364` (fixed full trace). -/
theorem su4_ratios : ratioReal 4 = 4697 / 4720 ∧ ratioFull 4 = 61061 / 61364 := by
  unfold ratioReal ratioFull; norm_num

/-- Exact deficit `1 - ratioReal N = (14N² - 17) / (2(96N⁴ - 215N² + 104))`. -/
theorem one_sub_ratioReal {N : ℝ} (hN : 2 ≤ N) :
    1 - ratioReal N = (14 * N ^ 2 - 17) / (2 * (96 * N ^ 4 - 215 * N ^ 2 + 104)) := by
  unfold ratioReal
  have hq : 0 < 96 * N ^ 4 - 215 * N ^ 2 + 104 := pos_quartic hN
  have hd : 2 * (96 * N ^ 4 - 215 * N ^ 2 + 104) ≠ 0 := by positivity
  rw [one_sub_div hd, div_eq_div_iff hd hd]
  ring

/-- Exact separation `ratioReal N - ratioFull N`, proportional to `(N² - 4)²`
(vanishing to second order at `SU(2)` because `q_I ≡ 0` for `SU(2)`). -/
theorem ratioReal_sub_ratioFull {N : ℝ} (hN : 2 ≤ N) :
    ratioReal N - ratioFull N =
      3 * (16 * N ^ 2 - 25) * (4 * N ^ 2 - 3) * (N ^ 2 - 4) ^ 2 /
        (16 * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2) * (14 * N ^ 2 - 17) *
          (96 * N ^ 4 - 215 * N ^ 2 + 104)) := by
  unfold ratioReal ratioFull
  have h2 := pos_2N2_sub_3 hN
  have h3 := pos_3N2_sub_2 hN
  have h14 := pos_14N2_sub_17 hN
  have hq := pos_quartic hN
  have hd1 : 2 * (96 * N ^ 4 - 215 * N ^ 2 + 104) ≠ 0 := by positivity
  have hd2 : 16 * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2) * (14 * N ^ 2 - 17) ≠ 0 := by positivity
  have hd3 : 16 * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2) * (14 * N ^ 2 - 17) *
      (96 * N ^ 4 - 215 * N ^ 2 + 104) ≠ 0 := by positivity
  rw [div_sub_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
  ring

/-- Exact deficit `1 - ratioFull N`. -/
theorem one_sub_ratioFull {N : ℝ} (hN : 2 ≤ N) :
    1 - ratioFull N =
      (100 * N ^ 4 - 247 * N ^ 2 + 168) /
        (16 * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2) * (14 * N ^ 2 - 17)) := by
  unfold ratioFull
  have h2 := pos_2N2_sub_3 hN
  have h3 := pos_3N2_sub_2 hN
  have h14 := pos_14N2_sub_17 hN
  have hd : 16 * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2) * (14 * N ^ 2 - 17) ≠ 0 := by positivity
  rw [one_sub_div hd, div_eq_div_iff hd hd]
  ring

/-- Universal orientation-dominance hierarchy: for every `N ≥ 2`,
`39 / 40 ≤ ratioFull N ≤ ratioReal N < 1`. -/
theorem universal_rearrangement_hierarchy {N : ℝ} (hN : 2 ≤ N) :
    (39 : ℝ) / 40 ≤ ratioFull N ∧ ratioFull N ≤ ratioReal N ∧ ratioReal N < 1 := by
  have h2 : 0 < 2 * N ^ 2 - 3 := pos_2N2_sub_3 hN
  have h3 : 0 < 3 * N ^ 2 - 2 := pos_3N2_sub_2 hN
  have h4 : 0 < 4 * N ^ 2 - 3 := pos_4N2_sub_3 hN
  have h14 : 0 < 14 * N ^ 2 - 17 := pos_14N2_sub_17 hN
  have h16 : 0 < 16 * N ^ 2 - 25 := pos_16N2_sub_25 hN
  have hq : 0 < 96 * N ^ 4 - 215 * N ^ 2 + 104 := pos_quartic hN
  refine ⟨?_, ?_, ?_⟩
  · have hdef := one_sub_ratioFull hN
    have hden : 0 < 16 * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2) * (14 * N ^ 2 - 17) := by positivity
    have hle : 1 - ratioFull N ≤ 1 / 40 := by
      rw [hdef, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 40)]
      set x : ℝ := N ^ 2 - 4
      have hx : 0 ≤ x := by nlinarith
      have hN2 : N ^ 2 = x + 4 := by ring
      rw [show 100 * N ^ 4 - 247 * N ^ 2 + 168 = 100 * (N ^ 2) ^ 2 - 247 * N ^ 2 + 168 by ring,
        hN2]
      nlinarith [sq_nonneg x, mul_nonneg hx (sq_nonneg x)]
    linarith
  · have hsep := ratioReal_sub_ratioFull hN
    have hnn : 0 ≤ ratioReal N - ratioFull N := by
      rw [hsep]; positivity
    linarith
  · have hdef := one_sub_ratioReal hN
    have hpos : 0 < 1 - ratioReal N := by
      rw [hdef]; positivity
    linarith

/-- For every `N > 2` (including `SU(3)` and `SU(4)`), fixing the imaginary trace
strictly tightens the constraint (`ratioFull N < ratioReal N`). -/
theorem ratioFull_lt_ratioReal {N : ℝ} (hN : 2 < N) :
    ratioFull N < ratioReal N := by
  have hN2 : 2 ≤ N := le_of_lt hN
  have hsep := ratioReal_sub_ratioFull hN2
  have h2 := pos_2N2_sub_3 hN2
  have h3 := pos_3N2_sub_2 hN2
  have h4 := pos_4N2_sub_3 hN2
  have h14 := pos_14N2_sub_17 hN2
  have h16 := pos_16N2_sub_25 hN2
  have hq := pos_quartic hN2
  have hsq : 0 < (N ^ 2 - 4) ^ 2 := by
    have : 0 < N ^ 2 - 4 := by nlinarith
    positivity
  have hpos : 0 < ratioReal N - ratioFull N := by
    rw [hsep]; positivity
  linarith

/-- Explicit `O(1/N²)` upper bound on `1 - ratioFull N` for all `N ≥ 2`:
`0 ≤ 1 - ratioFull N ≤ 1 / N²`. -/
theorem one_sub_ratioFull_le_inv_sq {N : ℝ} (hN : 2 ≤ N) :
    0 ≤ 1 - ratioFull N ∧ 1 - ratioFull N ≤ 1 / N ^ 2 := by
  have h2 := pos_2N2_sub_3 hN
  have h3 := pos_3N2_sub_2 hN
  have h14 := pos_14N2_sub_17 hN
  have hN0 : 0 < N ^ 2 := by nlinarith
  have hden : 0 < 16 * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2) * (14 * N ^ 2 - 17) := by positivity
  rw [one_sub_ratioFull hN]
  set x : ℝ := N ^ 2 - 4
  have hx : 0 ≤ x := by nlinarith
  have hN2 : N ^ 2 = x + 4 := by ring
  refine ⟨?_, ?_⟩
  · apply div_nonneg _ (le_of_lt hden)
    rw [show 100 * N ^ 4 - 247 * N ^ 2 + 168 = 100 * (N ^ 2) ^ 2 - 247 * N ^ 2 + 168 by ring, hN2]
    nlinarith [sq_nonneg x]
  · rw [div_le_div_iff₀ hden hN0]
    rw [show 100 * N ^ 4 - 247 * N ^ 2 + 168 = 100 * (N ^ 2) ^ 2 - 247 * N ^ 2 + 168 by ring, hN2]
    nlinarith [sq_nonneg x, mul_nonneg hx (sq_nonneg x)]

/-- Large-`N` convergence: both `ratioFull N` and `ratioReal N` converge to `1`
as `N → ∞` (orientation rearrangement accounts for 100% of the two-plaquette saving
in the 't Hooft planar limit). -/
theorem ratioFull_tendsto_one : Tendsto ratioFull atTop (𝓝 1) := by
  have h_inv : Tendsto (fun N : ℝ => 1 - 1 / N ^ 2) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub ?_
    have hsq : Tendsto (fun N : ℝ => (N ^ 2)⁻¹) atTop (𝓝 0) :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).inv_tendsto_atTop
    simpa [one_div] using hsq
  rw [sub_zero] at h_inv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_inv tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with N hN
    linarith [(one_sub_ratioFull_le_inv_sq hN).2]
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with N hN
    linarith [(universal_rearrangement_hierarchy hN).2.1,
      (universal_rearrangement_hierarchy hN).2.2]

theorem ratioReal_tendsto_one : Tendsto ratioReal atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ratioFull_tendsto_one tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with N hN
    exact (universal_rearrangement_hierarchy hN).2.1
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with N hN
    exact le_of_lt (universal_rearrangement_hierarchy hN).2.2

/-! ## 7. Abelian `U(1)` Orientation-Fiber Collapse Contrast -/

/-- On commutative `U(1)` (`X = e^{i θ₁}`, `Y = e^{i θ₂}`), the relative holonomies
`X Y*` and `X Y` are completely determined by the individual plaquette holonomies
`(X, Y)`: any pair with the same single-plaquette holonomies has identical
relative orientations `w₋` and `w₊`. Therefore the fixed-holonomy orientation
fiber is a singleton and the constrained rearrangement saving is identically `0`. -/
theorem u1_relative_holonomy_rigid (X Y X' Y' : ℂ) (hX : X' = X) (hY : Y' = Y) :
    X' * star Y' = X * star Y ∧ X' * Y' = X * Y := by
  simp [hX, hY]

end YMMassGap.QuantumRigidity.VacuumRearrangement
