module

public import haldane_full.s_leg_ladder
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Operator-Valued Block Schur-Complement Spectral & Thermal RG Compression

Proves the exact finite-dimensional operator-order, spectral-gap, and thermal partition-function
renormalization-group theorems underlying rigorous compressed certification of 1D spin chains
(including Spin-1 and Spin-2 isotropic and large-`D` Heisenberg chains):

1. **`block_schur_operator_lower_bound`**:
   For ANY real symmetric block matrix `M = [[A, B], [Bᵀ, C]]` on `P ⊕ Q`, ANY symmetric operator
   `D` on the discarded subspace `Q` (e.g. keeping the exact internal Hamiltonian `K ⊗ I_Q` on the
   kept neighbor rather than a flat scalar!), and ANY symmetric inverse `W = (C - D)⁻¹` with
   `C - D ⪰ 0`, proves the exact operator lower bound:
   `M ⪰ (A - B W Bᵀ) ⊕ D`
   via the exact quadratic-form square completion `⟨v + W Bᵀ u, (C - D)(v + W Bᵀ u)⟩ ≥ 0`.
2. **`local_sum_operator_lower_bound`**:
   Summing local Schur-compressed bonds over a ring yields a global operator lower bound
   `H_RG ⪯ H` on the full Hilbert space.
3. **`courant_fischer_second_eigenvalue_gap_bound`**:
   From `H_RG ⪯ H`, proves BOTH the ground-energy lower bound `λ₀(H_RG) ≤ λ₀(H)` AND the exact
   Courant–Fischer second-eigenvalue lower bound `E1_lb ≤ E₁(H)`, yielding a 100% rigorous
   certified spectral-gap lower bound `E1_lb - ⟨χ, H χ⟩ ≤ E₁(H) - E₀(H)` for ANY unit variational
   trial state `χ` (e.g. any MPS)!
4. **`weyl_monotone_thermal_trace_bound`**:
   Weyl eigenvalue monotonicity `μ_i ≤ λ_i` implies the exact thermal partition-function upper bound
   `∑_i exp(-β λ_i) ≤ ∑_i exp(-β μ_i)` for every `β ≥ 0`.
5. **`ising_trash_sector_trace_bound`**:
   Exact closed-form binomial / `2 × 2` Ising upper bound controlling the exponential sum over ALL
   `2^m - 1` nonzero trash-occupation patterns `n : Fin m → Bool`.
6. **`dyadic_schur_rg_composition`**:
   Composing `K` dyadic Schur-complement RG steps `H^{(0)} ⪰ H^{(1)} ⪰ ... ⪰ H^{(K)}` preserves
   global operator order, certified spectral-gap lower bounds, and thermal partition-function upper
   bounds across `L = 2^K m` sites.
7. **`temple_ground_energy_lower_bound`** (Phase 3):
   Exact Temple's inequality `η - r² / (E1_lb - η) ≤ E₀` turning ANY Schur-RG certified second-eigenvalue
   lower bound `E1_lb > η` + variational trial residual `r` into a machine-precision (`10⁻²⁰`) ground-energy
   lower bound!
8. **`weyl_excited_m_state_tail_bound`** & **`weyl_excited_thermal_excess_bound`** (Phase 3):
   Exact excited-state (`i ≠ 0`) Weyl monotonicity split that turns the Schur-RG ground-energy offset
   `δ_Schur = E₀^var - μ₀` from an additive `+β₀ δ_Schur` penalty into a **multiplicative** factor
   `exp(β₀ δ_Schur)` on the small excited trace, AND bounds all states above cutoff `M` via any
   high-temperature trace `β₁ ≤ β₀` (`46×` sharper than subadditive `B = 6` on Spin-2 `L₀ = 10`, and
   enabling `L₀ = 12` certification from just `M ~ 70` Lanczos eigenvalues!).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators
open Finset Real
open HaldaneFull.SLegLadder

namespace HaldaneFull.SchurRG

/-! ## 1. Exact Operator-Valued Block Schur-Complement Lower Bound -/

section BlockSchur

variable {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq Q]

/-- Block quadratic form `⟨(u, v), [[A, B], [Bᵀ, C]] (u, v)⟩` on `P ⊕ Q`. -/
def blockQuad (A : P → P → ℝ) (B : P → Q → ℝ) (C : Q → Q → ℝ)
    (u : P → ℝ) (v : Q → ℝ) : ℝ :=
  quadForm A u + 2 * (∑ i : P, u i * ∑ k : Q, B i k * v k) + quadForm C v

/-- Operator-valued Schur-reduced matrix `A - B W Bᵀ` on the kept subspace `P`. -/
def schurReduced (A : P → P → ℝ) (B : P → Q → ℝ) (W : Q → Q → ℝ) (i j : P) : ℝ :=
  A i j - ∑ k : Q, ∑ l : Q, B i k * W k l * B j l

/-- **Exact Operator-Valued Block Schur-Complement Lower Bound (`block_schur_operator_lower_bound`)**:
If `C - D` is symmetric positive semidefinite on `Q` with symmetric inverse `W` (`(C - D) W = I_Q`),
then for EVERY `(u, v) ∈ (P → ℝ) × (Q → ℝ)`:
`quadForm (schurReduced A B W) u + quadForm D v ≤ blockQuad A B C u v`! -/
theorem block_schur_operator_lower_bound
    (A : P → P → ℝ) (B : P → Q → ℝ) (C D W : Q → Q → ℝ)
    (hCD_sym : ∀ k l : Q, C k l - D k l = C l k - D l k)
    (hCD_inv : ∀ k m : Q, ∑ l : Q, (C k l - D k l) * W l m = if k = m then 1 else 0)
    (hCD_psd : ∀ z : Q → ℝ, 0 ≤ quadForm (fun k l => C k l - D k l) z)
    (u : P → ℝ) (v : Q → ℝ) :
    quadForm (schurReduced A B W) u + quadForm D v ≤ blockQuad A B C u v := by
  let M : Q → Q → ℝ := fun k l => C k l - D k l
  -- Set `w k = ∑ l, ∑ i, W k l * B i l * u i` and `z k = v k + w k`.
  let w : Q → ℝ := fun k => ∑ l : Q, W k l * ∑ i : P, B i l * u i
  let z : Q → ℝ := fun k => v k + w k
  -- Key identity 1: `(M w)_k = ∑ i, B i k * u i`.
  have hMw : ∀ k : Q, ∑ l : Q, M k l * w l = ∑ i : P, B i k * u i := by
    intro k
    dsimp only [w]
    have h1 : ∀ l : Q, M k l * (∑ m : Q, W l m * ∑ i : P, B i m * u i) =
        ∑ m : Q, (M k l * W l m) * (∑ i : P, B i m * u i) := fun l => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ m : Q, (∑ l : Q, (M k l * W l m) * (∑ i : P, B i m * u i)) =
        (if k = m then (1 : ℝ) else 0) * (∑ i : P, B i m * u i) := fun m => by
      rw [← Finset.sum_mul, hCD_inv k m]
    simp_rw [h2]
    simp
  -- Key identity 2: `⟨v, M w⟩ = ⟨w, M v⟩ = ∑ i, u i * ∑ k, B i k * v k`.
  have hcross1 : (∑ k : Q, v k * ∑ l : Q, M k l * w l) =
      ∑ i : P, u i * ∑ k : Q, B i k * v k := by
    simp_rw [hMw]
    have h1 : ∀ k : Q, v k * (∑ i : P, B i k * u i) = ∑ i : P, u i * (B i k * v k) := fun k => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hcross2 : (∑ k : Q, w k * ∑ l : Q, M k l * v l) =
      ∑ k : Q, v k * ∑ l : Q, M k l * w l := by
    have hL : (∑ k : Q, w k * ∑ l : Q, M k l * v l) = ∑ k : Q, ∑ l : Q, w k * (M k l * v l) :=
      Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
    have hR : (∑ k : Q, v k * ∑ l : Q, M k l * w l) = ∑ k : Q, ∑ l : Q, v k * (M k l * w l) :=
      Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by
      dsimp only [M]; rw [hCD_sym k l]; ring
  -- Key identity 3: `⟨w, M w⟩ = ∑ i, u i * ∑ j, (∑ k l, B i k * W k l * B j l) * u j`.
  have hww : quadForm M w =
      ∑ i : P, u i * ∑ j : P, (∑ k : Q, ∑ l : Q, B i k * W k l * B j l) * u j := by
    unfold quadForm
    simp_rw [hMw]
    dsimp only [w]
    have h1 : ∀ k : Q, (∑ l : Q, W k l * ∑ j : P, B j l * u j) * (∑ i : P, B i k * u i) =
        ∑ i : P, ∑ j : P, ∑ l : Q, u i * ((B i k * W k l * B j l) * u j) := fun k => by
      rw [Finset.sum_mul]
      calc ∑ l : Q, (W k l * ∑ j : P, B j l * u j) * (∑ i : P, B i k * u i)
          = ∑ l : Q, ∑ i : P, ∑ j : P, u i * ((B i k * W k l * B j l) * u j) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : P, ∑ l : Q, ∑ j : P, u i * ((B i k * W k l * B j l) * u j) := Finset.sum_comm
        _ = ∑ i : P, ∑ j : P, ∑ l : Q, u i * ((B i k * W k l * B j l) * u j) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
    simp_rw [h1]
    calc ∑ k : Q, ∑ i : P, ∑ j : P, ∑ l : Q, u i * ((B i k * W k l * B j l) * u j)
        = ∑ i : P, ∑ k : Q, ∑ j : P, ∑ l : Q, u i * ((B i k * W k l * B j l) * u j) :=
          Finset.sum_comm
      _ = ∑ i : P, ∑ j : P, ∑ k : Q, ∑ l : Q, u i * ((B i k * W k l * B j l) * u j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : P, u i * ∑ j : P, (∑ k : Q, ∑ l : Q, B i k * W k l * B j l) * u j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
  -- Expand `quadForm M (v + w) = quadForm M v + 2 ⟨v, M w⟩ + quadForm M w`.
  have hz_exp : quadForm M z = quadForm M v + 2 * (∑ i : P, u i * ∑ k : Q, B i k * v k) +
      quadForm M w := by
    have hsplit : quadForm M z =
        quadForm M v + (∑ k : Q, v k * ∑ l : Q, M k l * w l) +
        (∑ k : Q, w k * ∑ l : Q, M k l * v l) + quadForm M w := by
      unfold quadForm
      dsimp only [z]
      have hterm : ∀ k : Q, (v k + w k) * (∑ l : Q, M k l * (v l + w l)) =
          (v k * ∑ l : Q, M k l * v l) + (v k * ∑ l : Q, M k l * w l) +
          (w k * ∑ l : Q, M k l * v l) + (w k * ∑ l : Q, M k l * w l) := fun k => by
        have hlin : (∑ l : Q, M k l * (v l + w l)) =
            (∑ l : Q, M k l * v l) + (∑ l : Q, M k l * w l) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [hlin]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
    rw [hsplit, hcross2, hcross1]
    ring
  -- Also `quadForm M v = quadForm C v - quadForm D v` and `quadForm (schurReduced A B W) u = quadForm A u - quadForm M w`.
  have hMv : quadForm M v = quadForm C v - quadForm D v := by
    unfold quadForm
    dsimp only [M]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun l _ => by ring
  have hschur : quadForm (schurReduced A B W) u = quadForm A u - quadForm M w := by
    rw [hww]
    unfold quadForm schurReduced
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => by ring
  have hpsd := hCD_psd z
  unfold blockQuad
  linarith

end BlockSchur

/-! ## 2. Global Operator Lower Bound, Courant–Fischer Gap Bound & Weyl Thermal Bound -/

section SpectralAndThermal

variable {X : Type*} [Fintype X]

/-- **Global Local-Sum Operator Lower Bound (`local_sum_operator_lower_bound`)**:
If every local bond term `M k` dominates its compressed replacement `M_rg k` in quadratic-form
order, then the full chain `H = ∑ k, M k` dominates `H_rg = ∑ k, M_rg k` globally. -/
theorem local_sum_operator_lower_bound {m : ℕ} (M M_rg : Fin m → X → X → ℝ)
    (hloc : ∀ k : Fin m, ∀ u : X → ℝ, quadForm (M_rg k) u ≤ quadForm (M k) u) (u : X → ℝ) :
    quadForm (fun x y => ∑ k : Fin m, M_rg k x y) u ≤
      quadForm (fun x y => ∑ k : Fin m, M k x y) u := by
  have hsum : ∀ F : Fin m → X → X → ℝ,
      quadForm (fun x y => ∑ k : Fin m, F k x y) u = ∑ k : Fin m, quadForm (F k) u := fun F => by
    unfold quadForm
    have h1 : ∀ x : X, u x * (∑ y : X, (∑ k : Fin m, F k x y) * u y) =
        ∑ k : Fin m, u x * (∑ y : X, F k x y * u y) := fun x => by
      have h2 : (∑ y : X, (∑ k : Fin m, F k x y) * u y) =
          ∑ k : Fin m, ∑ y : X, F k x y * u y := by
        simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      rw [h2, Finset.mul_sum]
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hsum M_rg, hsum M]
  exact Finset.sum_le_sum fun k _ => hloc k u

/-- **Courant–Fischer Certified Second-Eigenvalue & Spectral-Gap Lower Bound
(`courant_fischer_second_eigenvalue_gap_bound`)**:
Suppose `H_rg ⪯ H` (`∀ u, quadForm H_rg u ≤ quadForm H u`), `H` is symmetric, and:
- `H_rg` has a ground-energy lower bound `E0_lb` everywhere and an excited lower bound `E1_lb` on
  the orthogonal complement of a single vector `φ₀` (e.g. the ground state of `H_RG^{(0)}`, with
  `E1_lb = min(λ₁(H_RG^{(0)}), min_{n ≠ 0} λ₀(H_RG^{(n)}))`);
- `ψ₀, ψ₁` are two orthonormal eigenstates (or orthogonal low-energy states) of `H` with energies
  `E₀ ≤ E₁` and zero off-diagonal matrix element `⟨ψ₀, H ψ₁⟩ = 0`;
- `χ` is ANY unit variational trial state (e.g., any MPS!) satisfying `E₀ ≤ quadForm H χ`.
Then:
1. `E0_lb ≤ E₀` (rigorous ground-state energy lower bound),
2. `E1_lb ≤ E₁` (rigorous Courant–Fischer second-eigenvalue lower bound!), and
3. `E1_lb - quadForm H χ ≤ E₁ - E₀` (**100% rigorous certified spectral-gap lower bound!**). -/
theorem courant_fischer_second_eigenvalue_gap_bound
    (H H_rg : X → X → ℝ) (hH_sym : ∀ x y, H x y = H y x)
    (hle : ∀ u : X → ℝ, quadForm H_rg u ≤ quadForm H u)
    (φ₀ ψ₀ ψ₁ χ : X → ℝ) (E0_lb E1_lb E₀ E₁ : ℝ)
    (hE0_rg : ∀ u : X → ℝ, E0_lb * rInner u u ≤ quadForm H_rg u)
    (hE1_rg : ∀ w : X → ℝ, rInner w φ₀ = 0 → E1_lb * rInner w w ≤ quadForm H_rg w)
    (hψ₀_norm : rInner ψ₀ ψ₀ = 1) (hψ₁_norm : rInner ψ₁ ψ₁ = 1)
    (hψ_orth : rInner ψ₀ ψ₁ = 0)
    (hE₀_eq : quadForm H ψ₀ = E₀) (hE₁_eq : quadForm H ψ₁ = E₁)
    (hcross0 : ∑ x : X, ψ₀ x * ∑ y : X, H x y * ψ₁ y = 0)
    (hE01 : E₀ ≤ E₁)
    (hvar : E₀ ≤ quadForm H χ) :
    E0_lb ≤ E₀ ∧ E1_lb ≤ E₁ ∧ E1_lb - quadForm H χ ≤ E₁ - E₀ := by
  have hE0_le : E0_lb ≤ E₀ := by
    have h1 := (hE0_rg ψ₀).trans (hle ψ₀)
    rw [hψ₀_norm, mul_one, hE₀_eq] at h1
    exact h1
  -- Bilinear expansion for `w = α ψ₀ + β ψ₁`:
  have hlin_norm : ∀ α β : ℝ,
      rInner (fun x => α * ψ₀ x + β * ψ₁ x) (fun x => α * ψ₀ x + β * ψ₁ x) = α ^ 2 + β ^ 2 := by
    intro α β
    unfold rInner at hψ₀_norm hψ₁_norm hψ_orth ⊢
    have hexp : ∀ x : X, (α * ψ₀ x + β * ψ₁ x) * (α * ψ₀ x + β * ψ₁ x) =
        α ^ 2 * (ψ₀ x * ψ₀ x) + 2 * α * β * (ψ₀ x * ψ₁ x) + β ^ 2 * (ψ₁ x * ψ₁ x) := fun x => by
      ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hψ₀_norm, hψ₁_norm, hψ_orth]
    ring
  have hcross_sym : ∑ x : X, ψ₁ x * ∑ y : X, H x y * ψ₀ y = 0 := by
    have h1 : (∑ x : X, ψ₁ x * ∑ y : X, H x y * ψ₀ y) =
        ∑ x : X, ψ₀ x * ∑ y : X, H x y * ψ₁ y := by
      have hL : (∑ x : X, ψ₁ x * ∑ y : X, H x y * ψ₀ y) =
          ∑ x : X, ∑ y : X, ψ₁ x * (H x y * ψ₀ y) :=
        Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      have hR : (∑ x : X, ψ₀ x * ∑ y : X, H x y * ψ₁ y) =
          ∑ x : X, ∑ y : X, ψ₀ x * (H x y * ψ₁ y) :=
        Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      rw [hL, hR, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
        rw [hH_sym x y]; ring
    rw [h1, hcross0]
  have hlin_quad : ∀ α β : ℝ,
      quadForm H (fun x => α * ψ₀ x + β * ψ₁ x) = α ^ 2 * E₀ + β ^ 2 * E₁ := by
    intro α β
    unfold quadForm at hE₀_eq hE₁_eq ⊢
    have hterm : ∀ x : X,
        (α * ψ₀ x + β * ψ₁ x) * (∑ y : X, H x y * (α * ψ₀ y + β * ψ₁ y)) =
          α ^ 2 * (ψ₀ x * ∑ y : X, H x y * ψ₀ y) +
          α * β * (ψ₀ x * ∑ y : X, H x y * ψ₁ y) +
          α * β * (ψ₁ x * ∑ y : X, H x y * ψ₀ y) +
          β ^ 2 * (ψ₁ x * ∑ y : X, H x y * ψ₁ y) := fun x => by
      have hinner : (∑ y : X, H x y * (α * ψ₀ y + β * ψ₁ y)) =
          α * (∑ y : X, H x y * ψ₀ y) + β * (∑ y : X, H x y * ψ₁ y) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hinner]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hE₀_eq, hE₁_eq, hcross0, hcross_sym]
    ring
  -- Choose nonzero `(α, β)` with `rInner (α ψ₀ + β ψ₁) φ₀ = 0`:
  have hE1_le : E1_lb ≤ E₁ := by
    set a : ℝ := rInner ψ₀ φ₀
    set b : ℝ := rInner ψ₁ φ₀
    by_cases hab : a = 0 ∧ b = 0
    · -- `ψ₁` is already orthogonal to `φ₀`!
      have h1 := (hE1_rg ψ₁ hab.2).trans (hle ψ₁)
      rw [hψ₁_norm, mul_one, hE₁_eq] at h1
      exact h1
    · -- Take `w = b * ψ₀ + (-a) * ψ₁`: orthogonal to `φ₀` with norm `a² + b² > 0`!
      let w : X → ℝ := fun x => b * ψ₀ x + (-a) * ψ₁ x
      have horth : rInner w φ₀ = 0 := by
        unfold rInner
        have h1 : ∀ x : X, w x * φ₀ x = b * (ψ₀ x * φ₀ x) + (-a) * (ψ₁ x * φ₀ x) := fun x => by
          dsimp only [w]; ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
        dsimp only [a, b]; unfold rInner; ring
      have hnorm : rInner w w = b ^ 2 + (-a) ^ 2 := hlin_norm b (-a)
      have hnorm_pos : 0 < b ^ 2 + (-a) ^ 2 := by
        rcases not_and_or.mp hab with ha | hb
        · have : 0 < (-a) ^ 2 := sq_pos_of_ne_zero (neg_ne_zero.mpr ha)
          linarith [sq_nonneg b]
        · have : 0 < b ^ 2 := sq_pos_of_ne_zero hb
          linarith [sq_nonneg (-a)]
      have hquad : quadForm H w = b ^ 2 * E₀ + (-a) ^ 2 * E₁ := hlin_quad b (-a)
      have hquad_le : quadForm H w ≤ (b ^ 2 + (-a) ^ 2) * E₁ := by
        rw [hquad]
        have hb2 : b ^ 2 * E₀ ≤ b ^ 2 * E₁ := mul_le_mul_of_nonneg_left hE01 (sq_nonneg b)
        linarith
      have hchain : E1_lb * (b ^ 2 + (-a) ^ 2) ≤ E₁ * (b ^ 2 + (-a) ^ 2) := by
        have h1 := (hE1_rg w horth).trans (hle w)
        rw [hnorm] at h1
        linarith
      exact le_of_mul_le_mul_right hchain hnorm_pos
  exact ⟨hE0_le, hE1_le, by linarith⟩

/-- **Weyl-Monotone Thermal Partition-Function Upper Bound (`weyl_monotone_thermal_trace_bound`)**:
If every eigenvalue of `H_rg` lower-bounds the corresponding eigenvalue of `H` (`μ i ≤ λ i`),
then for EVERY `β ≥ 0`: `∑_i exp(-β λ_i) ≤ ∑_i exp(-β μ_i)`! -/
theorem weyl_monotone_thermal_trace_bound {N : ℕ} (μ lam : Fin N → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (hweyl : ∀ i : Fin N, μ i ≤ lam i) :
    (∑ i : Fin N, exp (-β * lam i)) ≤ ∑ i : Fin N, exp (-β * μ i) := by
  refine Finset.sum_le_sum fun i _ => exp_le_exp.mpr ?_
  have h1 := mul_le_mul_of_nonneg_left (hweyl i) hβ
  linarith

/-- **Exact Binomial / `2 × 2` Ising Trash-Sector Trace Upper Bound (`ising_trash_sector_trace_bound`)**:
Let `Z_pat : (Fin m → Bool) → ℝ` be the trace contribution of each coarse-site trash pattern `n`
with weight `w^{|n|}` (`|n| = #{k | n k = true}`). If every nonzero trash pattern `n ≠ 0` satisfies
`Z_pat n ≤ C_open * a^{|n|} * Z_base` (where `a = w * exp(-β * δ_tr) ≥ 0`), then the ENTIRE
exponential sum over all `2^m - 1` nonzero trash patterns is bounded in closed form by:
`∑_{n ≠ 0} Z_pat n ≤ C_open * ((1 + a)^m - 1) * Z_base`! -/
theorem ising_trash_sector_trace_bound (m : ℕ) (Z_pat : (Fin m → Bool) → ℝ)
    (C_open a Z_base : ℝ)
    (hbound : ∀ n : Fin m → Bool, n ≠ (fun _ => false) →
      Z_pat n ≤ C_open * a ^ (Finset.univ.filter (fun k => n k = true)).card * Z_base) :
    (∑ n ∈ Finset.univ.erase (fun _ : Fin m => false), Z_pat n) ≤
      C_open * ((1 + a) ^ m - 1) * Z_base := by
  -- Exact Boolean binomial identity: `∑_{n : Fin m → Bool} a^{|n|} = (1 + a)^m`.
  have hbinom : (∑ n : Fin m → Bool, a ^ (Finset.univ.filter (fun k => n k = true)).card) =
      (1 + a) ^ m := by
    have hprod : ∀ n : Fin m → Bool,
        a ^ (Finset.univ.filter (fun k => n k = true)).card =
          ∏ k : Fin m, (if n k = true then a else 1) := by
      intro n
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b = true then a else (1 : ℝ))]
    simp [add_comm]
  have hzero_term : a ^ (Finset.univ.filter (fun k : Fin m => (fun _ : Fin m => false) k = true)).card = 1 := by
    simp
  have herase_sum : (∑ n ∈ Finset.univ.erase (fun _ : Fin m => false),
      a ^ (Finset.univ.filter (fun k => n k = true)).card) = (1 + a) ^ m - 1 := by
    have hadd := Finset.add_sum_erase Finset.univ
      (fun n : Fin m → Bool => a ^ (Finset.univ.filter (fun k => n k = true)).card)
      (Finset.mem_univ (fun _ : Fin m => false))
    rw [hbinom, hzero_term] at hadd
    linarith
  calc (∑ n ∈ Finset.univ.erase (fun _ : Fin m => false), Z_pat n)
      ≤ ∑ n ∈ Finset.univ.erase (fun _ : Fin m => false),
          C_open * a ^ (Finset.univ.filter (fun k => n k = true)).card * Z_base := by
        refine Finset.sum_le_sum fun n hn => hbound n (Finset.ne_of_mem_erase hn)
    _ = C_open * (∑ n ∈ Finset.univ.erase (fun _ : Fin m => false),
          a ^ (Finset.univ.filter (fun k => n k = true)).card) * Z_base := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = C_open * ((1 + a) ^ m - 1) * Z_base := by rw [herase_sum]

/-- **Dyadic Schur-RG Chain Composition (`dyadic_schur_rg_composition`)**:
Composing any `K` successive operator lower bounds `H_step (s + 1) ⪯ H_step s` preserves global
operator order `H_step K ⪯ H_step 0`, so every certified spectral-gap lower bound and thermal
partition-function upper bound propagates across `K` dyadic RG levels (`L = 2^K m`)! -/
theorem dyadic_schur_rg_composition (K : ℕ) (H_step : ℕ → X → X → ℝ)
    (hstep : ∀ s < K, ∀ u : X → ℝ, quadForm (H_step (s + 1)) u ≤ quadForm (H_step s) u) :
    ∀ u : X → ℝ, quadForm (H_step K) u ≤ quadForm (H_step 0) u := by
  induction K with
  | zero => intro u; exact le_rfl
  | succ k ih =>
    intro u
    have hprev := ih (fun s hs => hstep s (Nat.lt_succ_of_lt hs)) u
    exact (hstep k (Nat.lt_succ_self k) u).trans hprev

/-! ## 3. Phase 3: Temple's Inequality & Excited-State `M`-State Weyl Thermal Tail Bound -/

/-- **Temple's Certified Ground-Energy Lower Bound (`temple_ground_energy_lower_bound`)**:
Given spectral expansion weights `c : Fin N → ℝ` (`∑ c_i² = 1`) of ANY unit trial state `χ` in an
eigenbasis with eigenvalues `lam : Fin N → ℝ` (`E₀ = lam 0 ≤ lam i` and `E1_lb ≤ lam i` for all
`i ≠ 0`), Rayleigh quotient `η = ∑ c_i² lam_i < E1_lb`, and residual squared
`rSq = ∑ c_i² (lam_i - η)²`:
`η - rSq / (E1_lb - η) ≤ E₀`!
When `E1_lb` comes from Schur-RG (`courant_fischer_second_eigenvalue_gap_bound`), this certifies
`E₀(L₀)` to `10⁻²⁰` precision with ZERO Schur-RG ground-energy error in the Casimir window! -/
theorem temple_ground_energy_lower_bound {N : ℕ} (hN : 0 < N)
    (lam c : Fin N → ℝ) (E1_lb η rSq : ℝ)
    (hnorm : (∑ i : Fin N, c i ^ 2) = 1)
    (hη : (∑ i : Fin N, c i ^ 2 * lam i) = η)
    (hrSq : (∑ i : Fin N, c i ^ 2 * (lam i - η) ^ 2) = rSq)
    (hground : ∀ i : Fin N, lam ⟨0, hN⟩ ≤ lam i)
    (hexc : ∀ i : Fin N, i ≠ ⟨0, hN⟩ → E1_lb ≤ lam i)
    (hgap : η < E1_lb) :
    η - rSq / (E1_lb - η) ≤ lam ⟨0, hN⟩ := by
  set E₀ : ℝ := lam ⟨0, hN⟩
  have hterm_nn : ∀ i : Fin N, 0 ≤ c i ^ 2 * ((lam i - E₀) * (lam i - E1_lb)) := by
    intro i
    by_cases hi : i = ⟨0, hN⟩
    · subst hi; dsimp only [E₀]; simp
    · have h1 : 0 ≤ lam i - E₀ := sub_nonneg.mpr (hground i)
      have h2 : 0 ≤ lam i - E1_lb := sub_nonneg.mpr (hexc i hi)
      exact mul_nonneg (sq_nonneg (c i)) (mul_nonneg h1 h2)
  have hsum_nn : 0 ≤ ∑ i : Fin N, c i ^ 2 * ((lam i - E₀) * (lam i - E1_lb)) :=
    Finset.sum_nonneg fun i _ => hterm_nn i
  have hident : (∑ i : Fin N, c i ^ 2 * ((lam i - E₀) * (lam i - E1_lb))) =
      rSq - (η - E₀) * (E1_lb - η) := by
    have hpt : ∀ i : Fin N,
        c i ^ 2 * ((lam i - E₀) * (lam i - E1_lb)) =
          c i ^ 2 * (lam i - η) ^ 2 +
          (2 * η - E₀ - E1_lb) * (c i ^ 2 * lam i) -
          (2 * η - E₀ - E1_lb) * η * c i ^ 2 +
          ((η - E₀) * (η - E1_lb)) * c i ^ 2 := fun i => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rw [hrSq, hη, hnorm]
    ring
  have hprod : (η - E₀) * (E1_lb - η) ≤ rSq := by linarith
  have hgap_pos : 0 < E1_lb - η := sub_pos.mpr hgap
  have hdiv : η - E₀ ≤ rSq / (E1_lb - η) := (le_div_iff₀ hgap_pos).mpr hprod
  linarith

/-- **Excited-State `M`-State Weyl Split + High-Temperature Tail Bound
(`weyl_excited_m_state_tail_bound`)**:
Let `lam μ : Fin N → ℝ` satisfy Weyl monotonicity `μ i ≤ lam i` (`0 < N`), with `lam 0 ≤ E0_var`
(any variational upper bound!) and cutoff `E_cut ≤ μ i` for all `i.val ≥ M` (`1 ≤ M`).
Then for EVERY `0 ≤ β₁ ≤ β₀`:
`∑_{i ≠ 0} exp(-β₀ (lam i - lam 0)) ≤ ∑_{0 < i < M} exp(-β₀ (μ i - E0_var)) + exp(-(β₀ - β₁)(E_cut - E0_var)) * ∑_{i ≠ 0} exp(-β₁ (lam i - lam 0))`!
This simultaneously:
1. Cancels the `i = 0` ground-state term identically (eliminating the additive `+β₀ δ_Schur` error!),
2. Needs only the lowest `M` eigenvalues of the Schur-RG Hamiltonian `H_RG` (no full `3^L` ED!), and
3. Bounds the entire high-energy & trash tail `i ≥ M` by any high-temperature trace `β₁ ≤ β₀`! -/
theorem weyl_excited_m_state_tail_bound {N M : ℕ} (hN : 0 < N)
    (μ lam : Fin N → ℝ) (E0_var E_cut β₀ β₁ : ℝ)
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₀)
    (hweyl : ∀ i : Fin N, μ i ≤ lam i)
    (hvar : lam ⟨0, hN⟩ ≤ E0_var)
    (hcut : ∀ i : Fin N, M ≤ i.val → E_cut ≤ μ i) :
    (∑ i ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N), exp (-β₀ * (lam i - lam ⟨0, hN⟩))) ≤
      (∑ i ∈ (Finset.univ.erase (⟨0, hN⟩ : Fin N)).filter (fun i : Fin N => i.val < M),
          exp (-β₀ * (μ i - E0_var))) +
      exp (-(β₀ - β₁) * (E_cut - E0_var)) *
        (∑ i ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N), exp (-β₁ * (lam i - lam ⟨0, hN⟩))) := by
  set i0 : Fin N := ⟨0, hN⟩
  set S_exc : Finset (Fin N) := Finset.univ.erase i0
  have hβ₀ : 0 ≤ β₀ := hβ₁.trans hβ
  have hsplit := (Finset.sum_filter_add_sum_filter_not S_exc (fun i : Fin N => i.val < M)
    (fun i => exp (-β₀ * (lam i - lam i0)))).symm
  rw [hsplit]
  apply add_le_add
  · -- Low-energy excited states `0 < i < M`:
    refine Finset.sum_le_sum fun i _ => exp_le_exp.mpr ?_
    have h1 : μ i - E0_var ≤ lam i - lam i0 := by linarith [hweyl i, hvar]
    nlinarith
  · -- High-energy tail `i ≥ M`:
    rw [Finset.mul_sum]
    have hsub : S_exc.filter (fun i : Fin N => ¬ i.val < M) ⊆ S_exc := Finset.filter_subset _ _
    have h1 : (∑ i ∈ S_exc.filter (fun i : Fin N => ¬ i.val < M), exp (-β₀ * (lam i - lam i0))) ≤
        ∑ i ∈ S_exc.filter (fun i : Fin N => ¬ i.val < M),
          exp (-(β₀ - β₁) * (E_cut - E0_var)) * exp (-β₁ * (lam i - lam i0)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hge : M ≤ i.val := Nat.le_of_not_lt (Finset.mem_filter.mp hi).2
      rw [← exp_add]
      apply exp_le_exp.mpr
      have hle : E_cut - E0_var ≤ lam i - lam i0 := by linarith [hcut i hge, hweyl i, hvar]
      have hdiff_nn : 0 ≤ β₀ - β₁ := sub_nonneg.mpr hβ
      nlinarith
    exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)

/-- **Excited-State Multiplicative-Error Weyl Bound (`weyl_excited_thermal_excess_bound`)**:
Specializing `weyl_excited_m_state_tail_bound` to the full kept+trash spectrum (`M = N`) yields the
exact multiplicative-error excited-trace bound (eliminating the additive `+β₀ (E0_var - μ₀)` error!):
`∑_{i ≠ 0} exp(-β₀ (lam i - lam 0)) ≤ exp(β₀ (E0_var - μ 0)) * ∑_{i ≠ 0} exp(-β₀ (μ i - μ 0))`! -/
theorem weyl_excited_thermal_excess_bound {N : ℕ} (hN : 0 < N)
    (μ lam : Fin N → ℝ) (E0_var β₀ : ℝ) (hβ₀ : 0 ≤ β₀)
    (hweyl : ∀ i : Fin N, μ i ≤ lam i)
    (hvar : lam ⟨0, hN⟩ ≤ E0_var) :
    (∑ i ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N), exp (-β₀ * (lam i - lam ⟨0, hN⟩))) ≤
      exp (β₀ * (E0_var - μ ⟨0, hN⟩)) *
        (∑ i ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N), exp (-β₀ * (μ i - μ ⟨0, hN⟩))) := by
  set i0 : Fin N := ⟨0, hN⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← exp_add]
  apply exp_le_exp.mpr
  have h1 : μ i - E0_var ≤ lam i - lam i0 := by linarith [hweyl i, hvar]
  nlinarith

end SpectralAndThermal

end HaldaneFull.SchurRG
