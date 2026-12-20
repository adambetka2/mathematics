module

public import ym_mass_gap.quantum_rigidity.vacuum_rearrangement_su_n
public import ym_mass_gap.master_assembly.su2_schwinger_dyson

/-!
# Exact Closed-Surface Non-Abelian Bianchi Frustration Theorem (All `SU(N)`, `N ≥ 2`)

Extends `vacuum_rearrangement_su_n.lean` (the open 2-plaquette tree, where pure relative
color-orientation rearrangement captures `r_tree(N) ∈ [39/40, 1) → 1` of the vacuum saving)
to the **closed 3-face `SU(N)` Bianchi sphere** (`U₁ U₂ U₃ = I_N`, 3 links between 2 vertices,
3 faces sharing every pair of edges).

## Main Proved Theorems
1. **Exact `SU(2)` Quaternion Bianchi Collapse (`su2_bianchi_figure8_collapse`,
   `su2_bianchi_total_collapse`)**:
   - On literal `SU(2)` quaternions with `U₁ * U₂ * U₃ = 1`, the figure-eight orientation loop
     satisfies `O₈ = 2 P_r - S₁` identically, collapsing the pure orientation fiber from
     `39/40 = 97.5%` (open 2-plaquette tree) straight down to **`0%`** (`B_free = 1/63 > 0`,
     `B_orient = 0`, `r_Bianchi(SU(2)) = 0`).
2. **Exact Closed 3-Face `SU(N)` Bianchi Variational Law (`N ≥ 4`, covering `SU(4)` and large `N`)**:
   - On `span(S₁, O₈, P_r, P_i)`, the 3-link Haar Laplacian `lapBianchi N` closes identically,
     `gramBianchi N` and `energyBianchi N = gramBianchi N * lapBianchi N` are symmetric positive
     definite via exact 4-pivot `L D Lᵀ` factorizations (`gramBianchi_pos_def`,
     `energyBianchi_symm`, `energyBianchi_quad_ldl`, `energyBianchi_pos_def`).
   - **Bianchi Source Leakage (`sourceBianchi_leakage`)**: unlike the open tree where `j ⊥_G` all
     single-face traces, Bianchi closure leaks the source directly onto `S₁ = w₁ + w₂ + w₃`:
     `⟨j_Bianchi, S₁⟩_G = 3 / (4 N³ (N² - 1)) > 0` while `⟨j_Bianchi, P_r⟩_G = ⟨j_Bianchi, P_i⟩_G = 0`.
   - **Exact Global Optima & Universal Ratios (`bianchi_saving_le_BFree`, `bianchi_saving_vFree`,
     `bianchi_saving_le_BReal`, `bianchi_saving_vReal`, `bianchi_saving_le_BFull`,
     `bianchi_saving_vFull`, `bianchi_ratio_formulas`)**:
     ```
       r_Bianchi^ℂ(N) = (4 N² - 9)(2 N² - 1) / (8 (N² - 2)(3 N² - 5)),
       r_Bianchi^ℂ(4) = 1705 / 4816 ≈ 35.40%,   r_Bianchi^ℝ(4) = 427955 / 1129309 ≈ 37.90%.
     ```
   - **Universal Bianchi Frustration Ceiling & Large-`N` Two-Thirds Destruction
     (`bianchi_frustration_ceiling`, `bianchi_ratio_tendsto_one_third`)**:
     For EVERY `N ≥ 4`,
     ```
       1/3 < r_Bianchi^ℂ(N) < r_Bianchi^ℝ(N) < 2/5 < 39/40 ≤ r_tree^ℂ(N) < 1,
     ```
     and `lim_{N → ∞} r_Bianchi^ℂ(N) = lim_{N → ∞} r_Bianchi^ℝ(N) = 1/3` (vs. `1` on the open
     tree): closing ONE non-Abelian Bianchi loop permanently destroys **at least 60%**, and
     **exact 2/3 = 66.67%** in the planar large-`N` limit, of the vacuum's color-orientation
     arbitrage!
3. **Exact Physical QCD `SU(3)` Baryon-Shifted Bianchi Ratio (`su3_baryon_eigenvector`,
   `su3_bianchi_energy_pos_def`, `su3_bianchi_exact_ratios`)**:
   - On `SU(3)`, `det(U) = 1` adds the exact rank-1 positive semidefinite baryon matrix
     `(1/324) v_b v_bᵀ` with `v_b = (0, -6, 1, 1)ᵀ`, which is an exact left eigenvector of
     `lapBianchi 3` with eigenvalue `4`, yielding the exact physical `SU(3)` ratios:
     ```
       r_Bianchi^ℂ(SU(3)) = 1377 / 3614 ≈ 38.10%,   r_Bianchi^ℝ(SU(3)) = 46767 / 88126 ≈ 53.07%,
     ```
     destroying **60.97%** of the open tree's `43197/43600 ≈ 99.08%` orientation arbitrage!
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Filter Topology
open scoped Matrix BigOperators
open YMMassGap.QuantumRigidity.VacuumRearrangement
open YMMassGap.MasterAssembly.SU2SchwingerDyson

namespace YMMassGap.QuantumRigidity.BianchiFrustration

/-! ## 1. Exact `SU(2)` Quaternion Bianchi Identity & Total Fiber Collapse (`39/40 → 0`) -/

/-- **Theorem 1 (Exact `SU(2)` Quaternion Bianchi Figure-Eight Collapse)**:
For ANY three `SU(2)` face holonomies `U₁, U₂, U₃` obeying the exact non-Abelian Bianchi
identity `U₁ * U₂ * U₃ = 1` (so `U₃ = (U₁ * U₂)⁻¹`), the figure-eight orientation loop
`SU2.normTrace (U₁ * U₂⁻¹)` is completely fixed by the three single-face traces:
```
  w(U₁ U₂⁻¹) = 2 w(U₁) w(U₂) - w(U₃),
```
and summing cyclically gives `O₈ = 2 (w₁ w₂ + w₂ w₃ + w₃ w₁) - (w₁ + w₂ + w₃)`. -/
theorem su2_bianchi_figure8_collapse (U₁ U₂ U₃ : SU2) (hbianchi : U₁ * U₂ * U₃ = 1) :
    let w1 := SU2.normTrace U₁
    let w2 := SU2.normTrace U₂
    let w3 := SU2.normTrace U₃
    SU2.normTrace (U₁ * U₂⁻¹) = 2 * w1 * w2 - w3 ∧
    SU2.normTrace (U₁ * U₂⁻¹) + SU2.normTrace (U₂ * U₃⁻¹) + SU2.normTrace (U₃ * U₁⁻¹) =
      2 * (w1 * w2 + w2 * w3 + w3 * w1) - (w1 + w2 + w3) := by
  have hpair : ∀ A B C : SU2, A * B * C = 1 →
      SU2.normTrace (A * B⁻¹) = 2 * SU2.normTrace A * SU2.normTrace B - SU2.normTrace C := by
    intro A B C hABC
    have hC : C = (A * B)⁻¹ := by
      calc C = (A * B)⁻¹ * ((A * B) * C) := by group
        _ = (A * B)⁻¹ * 1 := by rw [hABC]
        _ = (A * B)⁻¹ := by group
    have hC_tr : SU2.normTrace C = SU2.normTrace (A * B) := by
      rw [hC, SU2.normTrace_inv]
    rw [hC_tr]
    -- Expand quaternion scalar components directly!
    change (A * B⁻¹).1 0 = 2 * A.1 0 * B.1 0 - (A * B).1 0
    have hinv : (B⁻¹).1 0 = B.1 0 ∧ (B⁻¹).1 1 = -B.1 1 ∧ (B⁻¹).1 2 = -B.1 2 ∧ (B⁻¹).1 3 = -B.1 3 := by
      exact ⟨rfl, rfl, rfl, rfl⟩
    change SU2.qmul A.1 (B⁻¹).1 0 = 2 * A.1 0 * B.1 0 - SU2.qmul A.1 B.1 0
    unfold SU2.qmul
    rw [hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2]
    ring
  have h12 : SU2.normTrace (U₁ * U₂⁻¹) =
      2 * SU2.normTrace U₁ * SU2.normTrace U₂ - SU2.normTrace U₃ := hpair U₁ U₂ U₃ hbianchi
  have h23_cyc : U₂ * U₃ * U₁ = 1 := by
    have h1 : U₁⁻¹ * (U₁ * U₂ * U₃) * U₁ = U₁⁻¹ * 1 * U₁ := by rw [hbianchi]
    simpa [mul_assoc] using h1
  have h31_cyc : U₃ * U₁ * U₂ = 1 := by
    have h1 : U₂⁻¹ * (U₂ * U₃ * U₁) * U₂ = U₂⁻¹ * 1 * U₂ := by rw [h23_cyc]
    simpa [mul_assoc] using h1
  have h23 := hpair U₂ U₃ U₁ h23_cyc
  have h31 := hpair U₃ U₁ U₂ h31_cyc
  exact ⟨h12, by linarith⟩

/-- The collapsed `2 × 2` Haar Gram matrix on `span(S₁, P_r)` for the closed 3-face `SU(2)` sphere. -/
def gramBianchiSU2 : Matrix (Fin 2) (Fin 2) ℝ
  | 0, 0 => 3 / 4
  | 0, 1 => 3 / 16
  | 1, 0 => 3 / 16
  | 1, 1 => 3 / 16

/-- The collapsed `2 × 2` 3-link Laplacian on `span(S₁, P_r)` for the closed 3-face `SU(2)` sphere. -/
def lapBianchiSU2 : Matrix (Fin 2) (Fin 2) ℝ
  | 0, 0 => 3 / 2
  | 0, 1 => -(1 / 2)
  | 1, 0 => 0
  | 1, 1 => 7 / 2

/-- Symmetric energy matrix `M_{SU(2)} = G_{SU(2)} * T_{SU(2)}`. -/
def energyBianchiSU2 : Matrix (Fin 2) (Fin 2) ℝ := gramBianchiSU2 * lapBianchiSU2

/-- Cross-plaquette source vector `(2/9, -2/9)` on `span(S₁, P_r)` for the closed 3-face `SU(2)` sphere. -/
def sourceBianchiSU2 : Fin 2 → ℝ
  | 0 => 2 / 9
  | 1 => -(2 / 9)

/-- **Theorem 2 (`su2_bianchi_total_collapse`)**:
On the closed 3-face `SU(2)` Bianchi sphere, `M_{SU(2)}` is symmetric positive definite, the
unconstrained cross-plaquette saving is strictly positive (`B_free = 1/63 > 0`, uniquely attained
at `u* = (8/63, -4/63)`), while the single-face-orthogonal orientation subspace
`{u : u ⊥_G e_S1 ∧ u ⊥_G e_Pr}` collapses to `{0}` — driving the orientation-rearrangement ratio
from `39/40 = 97.5%` (open 2-plaquette tree) all the way to **`0%`**! -/
theorem su2_bianchi_total_collapse :
    (energyBianchiSU2)ᵀ = energyBianchiSU2 ∧
    (∀ u : Fin 2 → ℝ,
      (∑ i, ∑ j, u i * energyBianchiSU2 i j * u j) =
        (9 / 8) * (u 0 + u 1 / 4) ^ 2 + (63 / 128) * u 1 ^ 2) ∧
    (∀ u : Fin 2 → ℝ,
      2 * (∑ i, ∑ j, sourceBianchiSU2 i * gramBianchiSU2 i j * u j) -
        (∑ i, ∑ j, u i * energyBianchiSU2 i j * u j) ≤ 1 / 63) ∧
    (let uStar : Fin 2 → ℝ := ![8 / 63, -(4 / 63)];
      2 * (∑ i, ∑ j, sourceBianchiSU2 i * gramBianchiSU2 i j * uStar j) -
        (∑ i, ∑ j, uStar i * energyBianchiSU2 i j * uStar j) = 1 / 63) ∧
    (∀ u : Fin 2 → ℝ,
      (∑ j, gramBianchiSU2 0 j * u j = 0) →
      (∑ j, gramBianchiSU2 1 j * u j = 0) → u = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [energyBianchiSU2, Matrix.mul_apply, Fin.sum_univ_two, gramBianchiSU2, lapBianchiSU2] <;>
      norm_num
  · intro u
    simp [energyBianchiSU2, Matrix.mul_apply, Fin.sum_univ_two, gramBianchiSU2, lapBianchiSU2]
    ring
  · intro u
    have hdiff :
        (1 / 63 : ℝ) - (2 * (∑ i, ∑ j, sourceBianchiSU2 i * gramBianchiSU2 i j * u j) -
          (∑ i, ∑ j, u i * energyBianchiSU2 i j * u j)) =
        (9 / 8) * ((u 0 - 8 / 63) + (u 1 + 4 / 63) / 4) ^ 2 + (63 / 128) * (u 1 + 4 / 63) ^ 2 := by
      simp [energyBianchiSU2, Matrix.mul_apply, Fin.sum_univ_two, gramBianchiSU2, lapBianchiSU2,
        sourceBianchiSU2]
      ring
    have hnn : 0 ≤ (9 / 8 : ℝ) * ((u 0 - 8 / 63) + (u 1 + 4 / 63) / 4) ^ 2 +
        (63 / 128) * (u 1 + 4 / 63) ^ 2 := by positivity
    linarith
  · simp [energyBianchiSU2, Matrix.mul_apply, Fin.sum_univ_two, gramBianchiSU2, lapBianchiSU2,
      sourceBianchiSU2]
    norm_num
  · intro u h0 h1
    simp [Fin.sum_univ_two, gramBianchiSU2] at h0 h1
    ext i; fin_cases i <;> dsimp <;> linarith

/-! ## 2. Exact Closed 3-Face `SU(N)` Bianchi Variational Law (`N ≥ 4`, Covering `SU(4)` & Large `N`) -/

/-- The `4 × 4` Haar Gram matrix `G_Bianchi(N)` on `span(S₁, O₈, P_r, P_i)` for the closed
3-face `SU(N)` Bianchi sphere (`N ≥ 4`). -/
def gramBianchi (N : ℝ) : Matrix (Fin 4) (Fin 4) ℝ
  | 0, 0 => 3 / (2 * N ^ 2)
  | 0, 2 => 3 / (4 * N ^ 4)
  | 0, 3 => -(3 / (4 * N ^ 4))
  | 1, 1 => 3 / (2 * N ^ 2)
  | 1, 2 => 3 / (4 * N ^ 4)
  | 1, 3 => 3 / (4 * N ^ 4)
  | 2, 0 => 3 / (4 * N ^ 4)
  | 2, 1 => 3 / (4 * N ^ 4)
  | 2, 2 => 3 / (4 * N ^ 4)
  | 3, 0 => -(3 / (4 * N ^ 4))
  | 3, 1 => 3 / (4 * N ^ 4)
  | 3, 3 => 3 / (4 * N ^ 4)
  | _, _ => 0

/-- The `4 × 4` 3-link Haar Laplacian matrix `T_Bianchi(N)` on `span(S₁, O₈, P_r, P_i)`. -/
def lapBianchi (N : ℝ) : Matrix (Fin 4) (Fin 4) ℝ
  | 0, 0 => 2 * fundCasimirReal N
  | 0, 2 => -(1 / (2 * N))
  | 0, 3 => 1 / (2 * N)
  | 1, 1 => 4 * fundCasimirReal N - 1 / N
  | 1, 2 => 1 / (2 * N)
  | 1, 3 => 1 / (2 * N)
  | 2, 1 => N
  | 2, 2 => 4 * fundCasimirReal N
  | 2, 3 => -(1 / N)
  | 3, 1 => N
  | 3, 2 => -(1 / N)
  | 3, 3 => 4 * fundCasimirReal N
  | _, _ => 0

/-- Symmetric energy matrix `M_Bianchi(N) = G_Bianchi(N) * T_Bianchi(N)`. -/
def energyBianchi (N : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := gramBianchi N * lapBianchi N

/-- Gram inner product `⟨u, v⟩_{G_B}` on the closed 3-face Bianchi subspace. -/
def gBInner (N : ℝ) (u v : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, u i * gramBianchi N i j * v j

/-- Energy quadratic form `uᵀ M_Bianchi(N) u`. -/
def eBQuad (N : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, u i * energyBianchi N i j * u j

/-- Basis coordinate vectors for single-face trace functions `S₁`, `P_r`, `P_i`. -/
def eS1 : Fin 4 → ℝ := ![1, 0, 0, 0]
def ePr : Fin 4 → ℝ := ![0, 0, 1, 0]
def ePi : Fin 4 → ℝ := ![0, 0, 0, 1]

/-- Cross-plaquette variance source `j_Bianchi(N) = (1 / (2 N c₀²)) (1, -1, 0, 2)ᵀ`
where `c₀ = 2 C_F = (N² - 1) / N`. -/
def sourceBianchi (N : ℝ) : Fin 4 → ℝ
  | 0 => 1 / (2 * N * (2 * fundCasimirReal N) ^ 2)
  | 1 => -(1 / (2 * N * (2 * fundCasimirReal N) ^ 2))
  | 2 => 0
  | 3 => 2 / (2 * N * (2 * fundCasimirReal N) ^ 2)

/-- Second-order cross-plaquette vacuum-energy saving functional on the closed 3-face Bianchi sphere. -/
def savingBianchi (N : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  2 * gBInner N (sourceBianchi N) u - eBQuad N u

private lemma pos_N_ge4 {N : ℝ} (hN : 4 ≤ N) : 0 < N := by linarith
private lemma pos_N2_sub1 {N : ℝ} (hN : 4 ≤ N) : 0 < N ^ 2 - 1 := by nlinarith
private lemma pos_N2_sub2 {N : ℝ} (hN : 4 ≤ N) : 0 < N ^ 2 - 2 := by nlinarith
private lemma pos_2N2_sub1 {N : ℝ} (hN : 4 ≤ N) : 0 < 2 * N ^ 2 - 1 := by nlinarith
private lemma pos_3N2_sub5 {N : ℝ} (hN : 4 ≤ N) : 0 < 3 * N ^ 2 - 5 := by nlinarith
private lemma pos_4N2_sub9 {N : ℝ} (hN : 4 ≤ N) : 0 < 4 * N ^ 2 - 9 := by nlinarith
private lemma pos_8N2_sub11 {N : ℝ} (hN : 4 ≤ N) : 0 < 8 * N ^ 2 - 11 := by nlinarith
private lemma pos_sextic {N : ℝ} (hN : 4 ≤ N) :
    0 < 8 * N ^ 6 - 27 * N ^ 4 + 26 * N ^ 2 - 9 := by
  have h16 : 16 ≤ N ^ 2 := by nlinarith
  have h4 : 0 < 8 * N ^ 2 - 27 := by nlinarith
  nlinarith [sq_nonneg (N ^ 2)]

/-- Exact symmetry `M_Bianchi(N)ᵀ = M_Bianchi(N)`. -/
theorem energyBianchi_symm {N : ℝ} (hN : N ≠ 0) :
    (energyBianchi N)ᵀ = energyBianchi N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [energyBianchi, Matrix.mul_apply, Fin.sum_univ_four, gramBianchi, lapBianchi,
      fundCasimirReal] <;>
    field_simp [hN] <;> ring

/-- Exact sum-of-squares positive definiteness of `gramBianchi N` for all `N ≥ 2`. -/
theorem gramBianchi_pos_def {N : ℝ} (hN : 2 ≤ N) (u : Fin 4 → ℝ) (hu : u ≠ 0) :
    0 < gBInner N u u := by
  have hN0 : N ≠ 0 := by linarith
  have hN2 : 0 < N ^ 2 - 1 := by nlinarith
  have hsq : gBInner N u u =
      (3 / (2 * N ^ 2)) * (u 0 + (u 2 - u 3) / (2 * N ^ 2)) ^ 2 +
      (3 / (2 * N ^ 2)) * (u 1 + (u 2 + u 3) / (2 * N ^ 2)) ^ 2 +
      (3 * (N ^ 2 - 1) / (4 * N ^ 6)) * (u 2 ^ 2 + u 3 ^ 2) := by
    unfold gBInner
    simp only [Fin.sum_univ_four, gramBianchi]
    field_simp [hN0]
    ring
  rw [hsq]
  have h1 : 0 ≤ (3 / (2 * N ^ 2)) * (u 0 + (u 2 - u 3) / (2 * N ^ 2)) ^ 2 := by positivity
  have h2 : 0 ≤ (3 / (2 * N ^ 2)) * (u 1 + (u 2 + u 3) / (2 * N ^ 2)) ^ 2 := by positivity
  have h3 : 0 ≤ (3 * (N ^ 2 - 1) / (4 * N ^ 6)) * (u 2 ^ 2 + u 3 ^ 2) := by positivity
  by_contra hle
  push Not at hle
  have hz1 : (3 / (2 * N ^ 2)) * (u 0 + (u 2 - u 3) / (2 * N ^ 2)) ^ 2 = 0 := by linarith
  have hz2 : (3 / (2 * N ^ 2)) * (u 1 + (u 2 + u 3) / (2 * N ^ 2)) ^ 2 = 0 := by linarith
  have hz3 : (3 * (N ^ 2 - 1) / (4 * N ^ 6)) * (u 2 ^ 2 + u 3 ^ 2) = 0 := by linarith
  have h23 : u 2 ^ 2 + u 3 ^ 2 = 0 := (mul_eq_zero.mp hz3).resolve_left (by positivity)
  have hu2 : u 2 = 0 := by nlinarith [sq_nonneg (u 2), sq_nonneg (u 3)]
  have hu3 : u 3 = 0 := by nlinarith [sq_nonneg (u 2), sq_nonneg (u 3)]
  have hu0 : u 0 = 0 := by
    have h := (mul_eq_zero.mp hz1).resolve_left (by positivity)
    rw [sq_eq_zero_iff, hu2, hu3] at h; simpa using h
  have hu1 : u 1 = 0 := by
    have h := (mul_eq_zero.mp hz2).resolve_left (by positivity)
    rw [sq_eq_zero_iff, hu2, hu3] at h; simpa using h
  apply hu; ext i; fin_cases i <;> assumption

/-- Exact 4-pivot `L D Lᵀ` factorization of `eBQuad N u = uᵀ M_Bianchi(N) u`. -/
theorem energyBianchi_quad_ldl {N : ℝ} (hN : 2 ≤ N) (u : Fin 4 → ℝ) :
    eBQuad N u =
      (3 * (N ^ 2 - 1) / (2 * N ^ 3)) * (u 0 + (u 2 - u 3) / (2 * N ^ 2)) ^ 2 +
      (3 * (N ^ 2 - 1) / N ^ 3) * (u 1 + 3 * (u 2 + u 3) / (4 * N ^ 2)) ^ 2 +
      (3 * (N ^ 2 - 1) * (8 * N ^ 2 - 11) / (16 * N ^ 7)) *
        (u 2 - 7 * u 3 / (8 * N ^ 2 - 11)) ^ 2 +
      (3 * (N ^ 2 - 1) * (4 * N ^ 2 - 9) * (2 * N ^ 2 - 1) / (2 * N ^ 7 * (8 * N ^ 2 - 11))) *
        u 3 ^ 2 := by
  have hN0 : N ≠ 0 := by linarith
  set P : ℝ := 8 * N ^ 2 - 11 with hP_def
  have hP : P ≠ 0 := by dsimp [P]; nlinarith
  unfold eBQuad
  simp only [Fin.sum_univ_four, energyBianchi, Matrix.mul_apply, gramBianchi, lapBianchi,
    fundCasimirReal]
  field_simp [hN0, hP]
  simp only [hP_def]
  ring

/-- Strict positive definiteness of `energyBianchi N` for all `N ≥ 2`. -/
theorem energyBianchi_pos_def {N : ℝ} (hN : 2 ≤ N) (u : Fin 4 → ℝ) (hu : u ≠ 0) :
    0 < eBQuad N u := by
  rw [energyBianchi_quad_ldl hN u]
  have hN0 : 0 < N := by linarith
  have h1 : 0 < N ^ 2 - 1 := by nlinarith
  have h8 : 0 < 8 * N ^ 2 - 11 := by nlinarith
  have h4 : 0 < 4 * N ^ 2 - 9 := by nlinarith
  have h2 : 0 < 2 * N ^ 2 - 1 := by nlinarith
  have t0 : 0 ≤ (3 * (N ^ 2 - 1) / (2 * N ^ 3)) * (u 0 + (u 2 - u 3) / (2 * N ^ 2)) ^ 2 := by positivity
  have t1 : 0 ≤ (3 * (N ^ 2 - 1) / N ^ 3) * (u 1 + 3 * (u 2 + u 3) / (4 * N ^ 2)) ^ 2 := by positivity
  have t2 : 0 ≤ (3 * (N ^ 2 - 1) * (8 * N ^ 2 - 11) / (16 * N ^ 7)) *
      (u 2 - 7 * u 3 / (8 * N ^ 2 - 11)) ^ 2 := by positivity
  have t3 : 0 ≤ (3 * (N ^ 2 - 1) * (4 * N ^ 2 - 9) * (2 * N ^ 2 - 1) /
      (2 * N ^ 7 * (8 * N ^ 2 - 11))) * u 3 ^ 2 := by positivity
  by_contra hle; push Not at hle
  have hz3 : (3 * (N ^ 2 - 1) * (4 * N ^ 2 - 9) * (2 * N ^ 2 - 1) /
      (2 * N ^ 7 * (8 * N ^ 2 - 11))) * u 3 ^ 2 = 0 := by linarith
  have hu3 : u 3 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz3).resolve_left (by positivity))
  have hz2 : (3 * (N ^ 2 - 1) * (8 * N ^ 2 - 11) / (16 * N ^ 7)) *
      (u 2 - 7 * u 3 / (8 * N ^ 2 - 11)) ^ 2 = 0 := by linarith
  have hu2 : u 2 = 0 := by
    have h := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left (by positivity))
    rw [hu3] at h; simpa using h
  have hz1 : (3 * (N ^ 2 - 1) / N ^ 3) * (u 1 + 3 * (u 2 + u 3) / (4 * N ^ 2)) ^ 2 = 0 := by linarith
  have hu1 : u 1 = 0 := by
    have h := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_left (by positivity))
    rw [hu2, hu3] at h; simpa using h
  have hz0 : (3 * (N ^ 2 - 1) / (2 * N ^ 3)) * (u 0 + (u 2 - u 3) / (2 * N ^ 2)) ^ 2 = 0 := by linarith
  have hu0 : u 0 = 0 := by
    have h := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz0).resolve_left (by positivity))
    rw [hu2, hu3] at h; simpa using h
  apply hu; ext i; fin_cases i <;> assumption

/-- **Theorem 3 (Bianchi Source Leakage onto Single-Face Traces)**:
Unlike the open 2-plaquette tree where `j(N)` is `G`-orthogonal to all single-face traces,
non-Abelian Bianchi closure leaks the cross-plaquette variance source directly onto `S₁ = w₁+w₂+w₃`:
`⟨j_Bianchi(N), S₁⟩_G = 3 / (4 N³ (N² - 1)) > 0`, while `⟨j_Bianchi(N), P_r⟩_G = ⟨j_Bianchi(N), P_i⟩_G = 0`. -/
theorem sourceBianchi_leakage {N : ℝ} (hN : 2 ≤ N) :
    gBInner N (sourceBianchi N) eS1 = 3 / (4 * N ^ 3 * (N ^ 2 - 1)) ∧
    gBInner N (sourceBianchi N) ePr = 0 ∧
    gBInner N (sourceBianchi N) ePi = 0 := by
  have hN0 : N ≠ 0 := by linarith
  have hN1 : N ^ 2 - 1 ≠ 0 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · unfold gBInner sourceBianchi eS1
    simp only [Fin.sum_univ_four, gramBianchi, fundCasimirReal, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hN0, hN1]; ring
  · unfold gBInner sourceBianchi ePr
    simp only [Fin.sum_univ_four, gramBianchi, fundCasimirReal, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hN0, hN1]; ring
  · unfold gBInner sourceBianchi ePi
    simp only [Fin.sum_univ_four, gramBianchi, fundCasimirReal, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hN0, hN1]; ring

/-! ### Exact Optimal Savings & Universal Bianchi Frustration Ratios (`N ≥ 4`) -/

/-- Exact unconstrained cross-plaquette saving `B_free(N)` on the closed 3-face Bianchi sphere. -/
def BFreeBianchi (N : ℝ) : ℝ :=
  3 * (3 * N ^ 2 - 5) / (2 * N * (N ^ 2 - 1) ^ 3 * (4 * N ^ 2 - 9) * (2 * N ^ 2 - 1))

/-- Exact fixed-real-trace orientation saving `B_real(N)` (`u ⊥_G S₁, P_r`). -/
def BRealBianchi (N : ℝ) : ℝ :=
  3 * (4 * N ^ 4 - N ^ 2 - 4) /
    (8 * N * (N ^ 2 - 1) ^ 3 * (8 * N ^ 6 - 27 * N ^ 4 + 26 * N ^ 2 - 9))

/-- Exact fixed-complex-trace orientation saving `B_full(N)` (`u ⊥_G S₁, P_r, P_i`). -/
def BFullBianchi (N : ℝ) : ℝ :=
  3 / (16 * N * (N ^ 2 - 1) ^ 3 * (N ^ 2 - 2))

/-- Exact closed-surface orientation ratios `r_Bianchi^ℝ(N)` and `r_Bianchi^ℂ(N)`. -/
def ratioBianchiReal (N : ℝ) : ℝ :=
  (4 * N ^ 2 - 9) * (2 * N ^ 2 - 1) * (4 * N ^ 4 - N ^ 2 - 4) /
    (4 * (3 * N ^ 2 - 5) * (8 * N ^ 6 - 27 * N ^ 4 + 26 * N ^ 2 - 9))

def ratioBianchiFull (N : ℝ) : ℝ :=
  (4 * N ^ 2 - 9) * (2 * N ^ 2 - 1) / (8 * (N ^ 2 - 2) * (3 * N ^ 2 - 5))

/-- Exact unconstrained global maximizer `vFreeBianchi N`. -/
def vFreeBianchi (N : ℝ) : Fin 4 → ℝ :=
  let d := (N ^ 2 - 1) ^ 2 * (4 * N ^ 2 - 9) * (2 * N ^ 2 - 1)
  ![N ^ 2 * (4 * N ^ 2 - 9) / d,
    -(N ^ 2 * (2 * N ^ 2 - 1)) / d,
    N ^ 2 * (N ^ 2 + 3) / d,
    N ^ 2 * (5 * N ^ 2 - 6) / d]

/-- Exact fixed-real-trace maximizer `vRealBianchi N`. -/
def vRealBianchi (N : ℝ) : Fin 4 → ℝ :=
  let d := 2 * (N ^ 2 - 1) ^ 2 * (8 * N ^ 6 - 27 * N ^ 4 + 26 * N ^ 2 - 9)
  ![N ^ 2 * (3 * N ^ 2 - 5) / d,
    -(N ^ 2 * (2 * N ^ 2 - 1) ^ 2) / d,
    N ^ 2 * (4 * N ^ 4 - 7 * N ^ 2 + 6) / d,
    N ^ 2 * (2 * N ^ 2 - 1) * (5 * N ^ 2 - 6) / d]

/-- Exact fixed-complex-trace maximizer `vFullBianchi N`. -/
def vFullBianchi (N : ℝ) : Fin 4 → ℝ :=
  let d := 4 * (N ^ 2 - 1) ^ 2 * (N ^ 2 - 2)
  ![0, -(N ^ 2) / d, N ^ 2 / d, N ^ 2 / d]

/-- Helper: completing the square in `energyBianchi N` proves optimality of `uStar` against
a specific feasible competitor `u` from the single stationarity identity
`⟨j, u - uStar⟩_G = uStarᵀ M (u - uStar)`. -/
private lemma savingBianchi_complete_square {N : ℝ} (hN : 2 ≤ N)
    (u uStar : Fin 4 → ℝ) (B : ℝ)
    (hstat : gBInner N (sourceBianchi N) (fun i => u i - uStar i) =
      ∑ i, ∑ j, uStar i * energyBianchi N i j * (u j - uStar j))
    (hval : savingBianchi N uStar = B) :
    savingBianchi N u ≤ B := by
  have hsym := energyBianchi_symm (show N ≠ 0 by linarith)
  set w : Fin 4 → ℝ := fun i => u i - uStar i
  have hu_eq : ∀ i, u i = uStar i + w i := fun i => by simp [w]
  have hquad_exp : eBQuad N u = eBQuad N uStar +
      2 * (∑ i, ∑ j, uStar i * energyBianchi N i j * w j) + eBQuad N w := by
    unfold eBQuad
    have hsplit : ∀ i j, u i * energyBianchi N i j * u j =
        uStar i * energyBianchi N i j * uStar j +
        uStar i * energyBianchi N i j * w j +
        w i * energyBianchi N i j * uStar j +
        w i * energyBianchi N i j * w j := fun i j => by rw [hu_eq i, hu_eq j]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hcross : (∑ i : Fin 4, ∑ j : Fin 4, w i * energyBianchi N i j * uStar j) =
        ∑ i : Fin 4, ∑ j : Fin 4, uStar i * energyBianchi N i j * w j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have hij : energyBianchi N i j = energyBianchi N j i := by
        have := congrFun (congrFun hsym j) i
        simpa [Matrix.transpose_apply] using this
      rw [hij]; ring
    linarith
  have hlin_exp : gBInner N (sourceBianchi N) u =
      gBInner N (sourceBianchi N) uStar + gBInner N (sourceBianchi N) w := by
    unfold gBInner
    have h1 : ∀ i j, sourceBianchi N i * gramBianchi N i j * u j =
        sourceBianchi N i * gramBianchi N i j * uStar j +
        sourceBianchi N i * gramBianchi N i j * w j := fun i j => by rw [hu_eq j]; ring
    simp_rw [h1, Finset.sum_add_distrib]
  have hdiff : savingBianchi N u = savingBianchi N uStar - eBQuad N w := by
    unfold savingBianchi
    rw [hlin_exp, hquad_exp]
    dsimp only [w] at *
    linarith
  have hnn : 0 ≤ eBQuad N w := by
    by_cases hw : w = 0
    · rw [hw]; unfold eBQuad; simp
    · exact (energyBianchi_pos_def hN w hw).le
  rw [hdiff, hval]; linarith

/-- **Theorem 4 (Exact Unconstrained, Fixed-Real-Trace, and Fixed-Complex-Trace Optima on
the Closed 3-Face `SU(N)` Bianchi Sphere for ALL `N ≥ 4`)**. -/
theorem bianchi_exact_optima {N : ℝ} (hN : 4 ≤ N) :
    (∀ u, savingBianchi N u ≤ BFreeBianchi N) ∧
    savingBianchi N (vFreeBianchi N) = BFreeBianchi N ∧
    (∀ u, gBInner N eS1 u = 0 → gBInner N ePr u = 0 → savingBianchi N u ≤ BRealBianchi N) ∧
    (gBInner N eS1 (vRealBianchi N) = 0 ∧ gBInner N ePr (vRealBianchi N) = 0 ∧
      savingBianchi N (vRealBianchi N) = BRealBianchi N) ∧
    (∀ u, gBInner N eS1 u = 0 → gBInner N ePr u = 0 → gBInner N ePi u = 0 →
      savingBianchi N u ≤ BFullBianchi N) ∧
    (gBInner N eS1 (vFullBianchi N) = 0 ∧ gBInner N ePr (vFullBianchi N) = 0 ∧
      gBInner N ePi (vFullBianchi N) = 0 ∧ savingBianchi N (vFullBianchi N) = BFullBianchi N) := by
  have hN2 : 2 ≤ N := by linarith
  have hN0 : N ≠ 0 := (pos_N_ge4 hN).ne'
  have h1 : N ^ 2 - 1 ≠ 0 := (pos_N2_sub1 hN).ne'
  have h2 : N ^ 2 - 2 ≠ 0 := (pos_N2_sub2 hN).ne'
  have h21 : 2 * N ^ 2 - 1 ≠ 0 := (pos_2N2_sub1 hN).ne'
  have h49 : 4 * N ^ 2 - 9 ≠ 0 := (pos_4N2_sub9 hN).ne'
  have hsex : 8 * N ^ 6 - 27 * N ^ 4 + 26 * N ^ 2 - 9 ≠ 0 := (pos_sextic hN).ne'
  have hfree_val : savingBianchi N (vFreeBianchi N) = BFreeBianchi N := by
    set A : ℝ := N ^ 2 - 1 with hA_def
    set B : ℝ := 4 * N ^ 2 - 9 with hB_def
    set C : ℝ := 2 * N ^ 2 - 1 with hC_def
    have hA : A ≠ 0 := h1
    have hB : B ≠ 0 := h49
    have hC : C ≠ 0 := h21
    unfold savingBianchi gBInner eBQuad vFreeBianchi sourceBianchi BFreeBianchi
    simp only [Fin.sum_univ_four, energyBianchi, Matrix.mul_apply, gramBianchi, lapBianchi,
      fundCasimirReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ← hA_def, ← hB_def, ← hC_def]
    field_simp [hN0, hA, hB, hC]
    simp only [hA_def, hB_def, hC_def]; ring
  have hreal_c1 : gBInner N eS1 (vRealBianchi N) = 0 := by
    unfold gBInner eS1 vRealBianchi
    simp only [Fin.sum_univ_four, gramBianchi, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp [hN0, h1, hsex]; ring
  have hreal_c2 : gBInner N ePr (vRealBianchi N) = 0 := by
    unfold gBInner ePr vRealBianchi
    simp only [Fin.sum_univ_four, gramBianchi, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp [hN0, h1, hsex]; ring
  have hreal_val : savingBianchi N (vRealBianchi N) = BRealBianchi N := by
    set A : ℝ := N ^ 2 - 1 with hA_def
    set S : ℝ := 8 * N ^ 6 - 27 * N ^ 4 + 26 * N ^ 2 - 9 with hS_def
    have hA : A ≠ 0 := h1
    have hS : S ≠ 0 := hsex
    unfold savingBianchi gBInner eBQuad vRealBianchi sourceBianchi BRealBianchi
    simp only [Fin.sum_univ_four, energyBianchi, Matrix.mul_apply, gramBianchi, lapBianchi,
      fundCasimirReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ← hA_def, ← hS_def]
    field_simp [hN0, hA, hS]
    simp only [hA_def, hS_def]; ring
  have hfull_c1 : gBInner N eS1 (vFullBianchi N) = 0 := by
    unfold gBInner eS1 vFullBianchi
    simp only [Fin.sum_univ_four, gramBianchi, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp [hN0, h1, h2]; ring
  have hfull_c2 : gBInner N ePr (vFullBianchi N) = 0 := by
    unfold gBInner ePr vFullBianchi
    simp only [Fin.sum_univ_four, gramBianchi, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp [hN0, h1, h2]; ring
  have hfull_c3 : gBInner N ePi (vFullBianchi N) = 0 := by
    unfold gBInner ePi vFullBianchi
    simp only [Fin.sum_univ_four, gramBianchi, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp [hN0, h1, h2]; ring
  have hfull_val : savingBianchi N (vFullBianchi N) = BFullBianchi N := by
    unfold savingBianchi gBInner eBQuad vFullBianchi sourceBianchi BFullBianchi
    simp only [Fin.sum_univ_four, energyBianchi, Matrix.mul_apply, gramBianchi, lapBianchi,
      fundCasimirReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hN0, h1, h2]; ring
  refine ⟨?_, hfree_val, ?_, ⟨hreal_c1, hreal_c2, hreal_val⟩, ?_,
    ⟨hfull_c1, hfull_c2, hfull_c3, hfull_val⟩⟩
  · intro u
    refine savingBianchi_complete_square hN2 u (vFreeBianchi N) (BFreeBianchi N) ?_ hfree_val
    set A : ℝ := N ^ 2 - 1 with hA_def
    set B : ℝ := 4 * N ^ 2 - 9 with hB_def
    set C : ℝ := 2 * N ^ 2 - 1 with hC_def
    have hA : A ≠ 0 := h1
    have hB : B ≠ 0 := h49
    have hC : C ≠ 0 := h21
    unfold gBInner sourceBianchi vFreeBianchi
    simp only [Fin.sum_univ_four, energyBianchi, Matrix.mul_apply, gramBianchi, lapBianchi,
      fundCasimirReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ← hA_def, ← hB_def, ← hC_def]
    field_simp [hN0, hA, hB, hC]
    simp only [hA_def, hB_def, hC_def]; ring
  · intro u hu1 hu2
    refine savingBianchi_complete_square hN2 u (vRealBianchi N) (BRealBianchi N) ?_ hreal_val
    -- Exact KKT identity: `(M u* - G j) · w = lam1 (G eS1 · w) + lam2 (G ePr · w) = 0`!
    let lam1 : ℝ := -(N * (8 * N ^ 4 - 25 * N ^ 2 + 14)) /
      (2 * (N ^ 2 - 1) * (8 * N ^ 6 - 27 * N ^ 4 + 26 * N ^ 2 - 9))
    let lam2 : ℝ := N * (2 * N ^ 4 - 12 * N ^ 2 + 9) /
      ((N ^ 2 - 1) * (8 * N ^ 6 - 27 * N ^ 4 + 26 * N ^ 2 - 9))
    have hw1 : gBInner N eS1 (fun i => u i - vRealBianchi N i) = 0 := by
      have hlin : gBInner N eS1 (fun i => u i - vRealBianchi N i) =
          gBInner N eS1 u - gBInner N eS1 (vRealBianchi N) := by
        unfold gBInner; simp only [Fin.sum_univ_four]; ring
      rw [hlin, hu1, hreal_c1, sub_self]
    have hw2 : gBInner N ePr (fun i => u i - vRealBianchi N i) = 0 := by
      have hlin : gBInner N ePr (fun i => u i - vRealBianchi N i) =
          gBInner N ePr u - gBInner N ePr (vRealBianchi N) := by
        unfold gBInner; simp only [Fin.sum_univ_four]; ring
      rw [hlin, hu2, hreal_c2, sub_self]
    have hkkt : (∑ i, ∑ j, vRealBianchi N i * energyBianchi N i j * (u j - vRealBianchi N j)) -
        gBInner N (sourceBianchi N) (fun i => u i - vRealBianchi N i) =
        lam1 * gBInner N eS1 (fun i => u i - vRealBianchi N i) +
        lam2 * gBInner N ePr (fun i => u i - vRealBianchi N i) := by
      set A : ℝ := N ^ 2 - 1 with hA_def
      set S : ℝ := 8 * N ^ 6 - 27 * N ^ 4 + 26 * N ^ 2 - 9 with hS_def
      have hA : A ≠ 0 := h1
      have hS : S ≠ 0 := hsex
      unfold gBInner sourceBianchi vRealBianchi eS1 ePr
      dsimp only [lam1, lam2]
      simp only [Fin.sum_univ_four, energyBianchi, Matrix.mul_apply, gramBianchi, lapBianchi,
        fundCasimirReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ← hA_def, ← hS_def]
      field_simp [hN0, hA, hS]
      simp only [hA_def, hS_def]; ring
    rw [hw1, hw2, mul_zero, mul_zero, add_zero] at hkkt
    linarith
  · intro u hu1 hu2 hu3
    refine savingBianchi_complete_square hN2 u (vFullBianchi N) (BFullBianchi N) ?_ hfull_val
    let lam1 : ℝ := -N / (2 * (N ^ 2 - 1) ^ 2)
    let lam2 : ℝ := N * (N ^ 2 - 3) / (4 * (N ^ 2 - 1) ^ 2 * (N ^ 2 - 2))
    let lam3 : ℝ := -(N * (3 * N ^ 2 - 5)) / (4 * (N ^ 2 - 1) ^ 2 * (N ^ 2 - 2))
    have hw1 : gBInner N eS1 (fun i => u i - vFullBianchi N i) = 0 := by
      have hlin : gBInner N eS1 (fun i => u i - vFullBianchi N i) =
          gBInner N eS1 u - gBInner N eS1 (vFullBianchi N) := by
        unfold gBInner; simp only [Fin.sum_univ_four]; ring
      rw [hlin, hu1, hfull_c1, sub_self]
    have hw2 : gBInner N ePr (fun i => u i - vFullBianchi N i) = 0 := by
      have hlin : gBInner N ePr (fun i => u i - vFullBianchi N i) =
          gBInner N ePr u - gBInner N ePr (vFullBianchi N) := by
        unfold gBInner; simp only [Fin.sum_univ_four]; ring
      rw [hlin, hu2, hfull_c2, sub_self]
    have hw3 : gBInner N ePi (fun i => u i - vFullBianchi N i) = 0 := by
      have hlin : gBInner N ePi (fun i => u i - vFullBianchi N i) =
          gBInner N ePi u - gBInner N ePi (vFullBianchi N) := by
        unfold gBInner; simp only [Fin.sum_univ_four]; ring
      rw [hlin, hu3, hfull_c3, sub_self]
    have hkkt : (∑ i, ∑ j, vFullBianchi N i * energyBianchi N i j * (u j - vFullBianchi N j)) -
        gBInner N (sourceBianchi N) (fun i => u i - vFullBianchi N i) =
        lam1 * gBInner N eS1 (fun i => u i - vFullBianchi N i) +
        lam2 * gBInner N ePr (fun i => u i - vFullBianchi N i) +
        lam3 * gBInner N ePi (fun i => u i - vFullBianchi N i) := by
      unfold gBInner sourceBianchi vFullBianchi eS1 ePr ePi
      dsimp only [lam1, lam2, lam3]
      simp only [Fin.sum_univ_four, energyBianchi, Matrix.mul_apply, gramBianchi, lapBianchi,
        fundCasimirReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hN0, h1, h2]; ring
    rw [hw1, hw2, hw3, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at hkkt
    linarith

/-- **Theorem 5 (Exact Closed-Surface Bianchi Frustration Ratios & `SU(4)` Exact Fractions)**:
1. For every `N ≥ 4`:
   `BRealBianchi N / BFreeBianchi N = ratioBianchiReal N`,
   `BFullBianchi N / BFreeBianchi N = ratioBianchiFull N`.
2. For `SU(4)`:
   `ratioBianchiReal 4 = 427955 / 1129309` (`≈ 37.90%`),
   `ratioBianchiFull 4 = 1705 / 4816` (`≈ 35.40%`),
   down by more than `64%` from the open 2-plaquette tree's `61061 / 61364 ≈ 99.51%`! -/
theorem bianchi_ratio_formulas {N : ℝ} (hN : 4 ≤ N) :
    BRealBianchi N / BFreeBianchi N = ratioBianchiReal N ∧
    BFullBianchi N / BFreeBianchi N = ratioBianchiFull N ∧
    ratioBianchiReal 4 = 427955 / 1129309 ∧
    ratioBianchiFull 4 = 1705 / 4816 := by
  have hN0 : N ≠ 0 := (pos_N_ge4 hN).ne'
  have h1 : N ^ 2 - 1 ≠ 0 := (pos_N2_sub1 hN).ne'
  have h2 : N ^ 2 - 2 ≠ 0 := (pos_N2_sub2 hN).ne'
  have h21 : 2 * N ^ 2 - 1 ≠ 0 := (pos_2N2_sub1 hN).ne'
  have h35 : 3 * N ^ 2 - 5 ≠ 0 := (pos_3N2_sub5 hN).ne'
  have h49 : 4 * N ^ 2 - 9 ≠ 0 := (pos_4N2_sub9 hN).ne'
  have hsex : 8 * N ^ 6 - 27 * N ^ 4 + 26 * N ^ 2 - 9 ≠ 0 := (pos_sextic hN).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold BRealBianchi BFreeBianchi ratioBianchiReal
    field_simp [hN0, h1, h21, h35, h49, hsex]; ring
  · unfold BFullBianchi BFreeBianchi ratioBianchiFull
    field_simp [hN0, h1, h2, h21, h35, h49]; ring
  · unfold ratioBianchiReal; norm_num
  · unfold ratioBianchiFull; norm_num

/-- **Theorem 6 (Universal Closed-Surface Bianchi Frustration Ceiling vs. Open Tree)**:
For EVERY `N ≥ 4`, the closed 3-face Bianchi ratios obey the strict universal separation:
```
  1/3 < ratioBianchiFull N < ratioBianchiReal N < 2/5 < 39/40 ≤ ratioFull N < 1.
```
Thus closing a single non-Abelian Bianchi loop unconditionally slashes the vacuum's pure
color-orientation arbitrage from `≥ 97.5%` down to `< 40%` for ALL `N ≥ 4`! -/
theorem bianchi_frustration_ceiling {N : ℝ} (hN : 4 ≤ N) :
    (1 / 3 : ℝ) < ratioBianchiFull N ∧
    ratioBianchiFull N < ratioBianchiReal N ∧
    ratioBianchiReal N < (2 / 5 : ℝ) ∧
    (2 / 5 : ℝ) < (39 / 40 : ℝ) ∧
    (39 / 40 : ℝ) ≤ ratioFull N ∧
    ratioFull N < 1 := by
  have hN2 : 2 ≤ N := by linarith
  have h2 : 0 < N ^ 2 - 2 := pos_N2_sub2 hN
  have h35 : 0 < 3 * N ^ 2 - 5 := pos_3N2_sub5 hN
  have h21 : 0 < 2 * N ^ 2 - 1 := pos_2N2_sub1 hN
  have h49 : 0 < 4 * N ^ 2 - 9 := pos_4N2_sub9 hN
  have hsex : 0 < 8 * N ^ 6 - 27 * N ^ 4 + 26 * N ^ 2 - 9 := pos_sextic hN
  have h16 : 16 ≤ N ^ 2 := by nlinarith
  have htree := universal_rearrangement_hierarchy hN2
  refine ⟨?_, ?_, ?_, by norm_num, htree.1, htree.2.1.trans_lt htree.2.2⟩
  · -- `1/3 < (4 N² - 9)(2 N² - 1) / (8 (N² - 2)(3 N² - 5))`
    -- `3(8 N⁴ - 22 N² + 9) - 8(3 N⁴ - 11 N² + 10) = 22 N² - 53 > 0` for `N² ≥ 16`!
    unfold ratioBianchiFull
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [sq_nonneg (N ^ 2)]
  · -- `ratioBianchiReal N - ratioBianchiFull N > 0`
    have hd1 : (4 * (3 * N ^ 2 - 5) * (8 * N ^ 6 - 27 * N ^ 4 + 26 * N ^ 2 - 9)) ≠ 0 := by
      positivity
    have hd2 : (8 * (N ^ 2 - 2) * (3 * N ^ 2 - 5)) ≠ 0 := by positivity
    have hd3 : (8 * (N ^ 2 - 2) * (8 * N ^ 6 - 27 * N ^ 4 + 26 * N ^ 2 - 9)) ≠ 0 := by
      positivity
    have hdiff : ratioBianchiReal N - ratioBianchiFull N =
        (4 * N ^ 2 - 9) * (2 * N ^ 2 - 1) * (3 * N ^ 2 - 5) /
          (8 * (N ^ 2 - 2) * (8 * N ^ 6 - 27 * N ^ 4 + 26 * N ^ 2 - 9)) := by
      unfold ratioBianchiReal ratioBianchiFull
      rw [div_sub_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
      ring
    have hpos : 0 < ratioBianchiReal N - ratioBianchiFull N := by
      rw [hdiff]; positivity
    linarith
  · -- `ratioBianchiReal N < 2/5` for `N ≥ 4`:
    unfold ratioBianchiReal
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hlead : 0 < 32 * N ^ 2 - 488 := by nlinarith
    have hmid : 0 < 1574 * N ^ 2 - 1651 := by nlinarith
    have ht1 : 0 < (32 * N ^ 2 - 488) * N ^ 6 := by positivity
    have ht2 : 0 < (1574 * N ^ 2 - 1651) * N ^ 2 := by positivity
    have hexpand :
        2 * (4 * (3 * N ^ 2 - 5) * (8 * N ^ 6 - 27 * N ^ 4 + 26 * N ^ 2 - 9)) -
        5 * ((4 * N ^ 2 - 9) * (2 * N ^ 2 - 1) * (4 * N ^ 4 - N ^ 2 - 4)) =
        (32 * N ^ 2 - 488) * N ^ 6 + (1574 * N ^ 2 - 1651) * N ^ 2 + 540 := by ring
    linarith

/-- **Theorem 7 (Large-`N` Two-Thirds Arbitrage Destruction Theorem)**:
In the planar large-`N` limit, while the open 2-plaquette tree approaches `1` (`100%`),
both closed-surface Bianchi ratios converge to **exactly `1/3`**:
```
  lim_{N → ∞} ratioBianchiFull N = 1/3,   lim_{N → ∞} ratioBianchiReal N = 1/3,
  lim_{N → ∞} ratioFull N = 1.
```
Even at `N = ∞`, closing a single non-Abelian Bianchi loop permanently destroys **exactly `2/3`**
of the vacuum's relative color-orientation arbitrage! -/
theorem bianchi_ratio_tendsto_one_third :
    Tendsto ratioBianchiFull atTop (nhds (1 / 3)) ∧
    Tendsto ratioBianchiReal atTop (nhds (1 / 3)) ∧
    Tendsto ratioFull atTop (nhds 1) := by
  have hinv_k : ∀ k : ℕ, k ≠ 0 → Tendsto (fun N : ℝ => (1 : ℝ) / N ^ k) atTop (nhds 0) :=
    fun k hk => tendsto_const_nhds.div_atTop (tendsto_pow_atTop hk)
  have hinv2 := hinv_k 2 (by norm_num)
  have hinv4 := hinv_k 4 (by norm_num)
  have hinv6 := hinv_k 6 (by norm_num)
  have hinv8 := hinv_k 8 (by norm_num)
  have hfull : Tendsto ratioBianchiFull atTop (nhds (1 / 3)) := by
    have heq : ∀ᶠ N : ℝ in atTop, ratioBianchiFull N =
        (8 - 22 * (1 / N ^ 2) + 9 * (1 / N ^ 4)) /
        (24 - 88 * (1 / N ^ 2) + 80 * (1 / N ^ 4)) := by
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with N hN
      have hN0 : N ≠ 0 := by linarith
      have h2 := pos_N2_sub2 hN
      have h35 := pos_3N2_sub5 hN
      have hdenL : 8 * (N ^ 2 - 2) * (3 * N ^ 2 - 5) ≠ 0 := by positivity
      have hdenR_eq : (24 - 88 * (1 / N ^ 2) + 80 * (1 / N ^ 4)) * N ^ 4 =
          8 * (N ^ 2 - 2) * (3 * N ^ 2 - 5) := by field_simp [hN0]; ring
      have hdenR : 24 - 88 * (1 / N ^ 2) + 80 * (1 / N ^ 4) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hdenR_eq; exact hdenL hdenR_eq.symm
      unfold ratioBianchiFull
      rw [div_eq_div_iff hdenL hdenR]
      field_simp [hN0]; ring
    have hnum : Tendsto (fun N : ℝ => 8 - 22 * (1 / N ^ 2) + 9 * (1 / N ^ 4)) atTop
        (nhds (8 - 22 * 0 + 9 * 0)) :=
      ((tendsto_const_nhds.sub (hinv2.const_mul 22)).add (hinv4.const_mul 9))
    have hden : Tendsto (fun N : ℝ => 24 - 88 * (1 / N ^ 2) + 80 * (1 / N ^ 4)) atTop
        (nhds (24 - 88 * 0 + 80 * 0)) :=
      ((tendsto_const_nhds.sub (hinv2.const_mul 88)).add (hinv4.const_mul 80))
    have hlim : Tendsto (fun N : ℝ => (8 - 22 * (1 / N ^ 2) + 9 * (1 / N ^ 4)) /
        (24 - 88 * (1 / N ^ 2) + 80 * (1 / N ^ 4))) atTop (nhds (1 / 3)) := by
      have hq := hnum.div hden (by norm_num)
      have hval : (8 - 22 * (0 : ℝ) + 9 * 0) / (24 - 88 * 0 + 80 * 0) = 1 / 3 := by norm_num
      rwa [hval] at hq
    exact hlim.congr' (heq.mono fun _ h => h.symm)
  have hreal : Tendsto ratioBianchiReal atTop (nhds (1 / 3)) := by
    have heq : ∀ᶠ N : ℝ in atTop, ratioBianchiReal N =
        (32 - 96 * (1 / N ^ 2) + 26 * (1 / N ^ 4) + 79 * (1 / N ^ 6) - 36 * (1 / N ^ 8)) /
        (96 - 484 * (1 / N ^ 2) + 852 * (1 / N ^ 4) - 628 * (1 / N ^ 6) + 180 * (1 / N ^ 8)) := by
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with N hN
      have hN0 : N ≠ 0 := by linarith
      have h35 := pos_3N2_sub5 hN
      have hsex := pos_sextic hN
      have hdenL : 4 * (3 * N ^ 2 - 5) * (8 * N ^ 6 - 27 * N ^ 4 + 26 * N ^ 2 - 9) ≠ 0 := by
        positivity
      have hdenR_eq : (96 - 484 * (1 / N ^ 2) + 852 * (1 / N ^ 4) - 628 * (1 / N ^ 6) +
          180 * (1 / N ^ 8)) * N ^ 8 =
          4 * (3 * N ^ 2 - 5) * (8 * N ^ 6 - 27 * N ^ 4 + 26 * N ^ 2 - 9) := by
        field_simp [hN0]; ring
      have hdenR : 96 - 484 * (1 / N ^ 2) + 852 * (1 / N ^ 4) - 628 * (1 / N ^ 6) +
          180 * (1 / N ^ 8) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hdenR_eq; exact hdenL hdenR_eq.symm
      unfold ratioBianchiReal
      rw [div_eq_div_iff hdenL hdenR]
      field_simp [hN0]; ring
    have hnum : Tendsto (fun N : ℝ =>
        32 - 96 * (1 / N ^ 2) + 26 * (1 / N ^ 4) + 79 * (1 / N ^ 6) - 36 * (1 / N ^ 8)) atTop
        (nhds (32 - 96 * 0 + 26 * 0 + 79 * 0 - 36 * 0)) :=
      ((((tendsto_const_nhds.sub (hinv2.const_mul 96)).add (hinv4.const_mul 26)).add
        (hinv6.const_mul 79)).sub (hinv8.const_mul 36))
    have hden : Tendsto (fun N : ℝ =>
        96 - 484 * (1 / N ^ 2) + 852 * (1 / N ^ 4) - 628 * (1 / N ^ 6) + 180 * (1 / N ^ 8)) atTop
        (nhds (96 - 484 * 0 + 852 * 0 - 628 * 0 + 180 * 0)) :=
      ((((tendsto_const_nhds.sub (hinv2.const_mul 484)).add (hinv4.const_mul 852)).sub
        (hinv6.const_mul 628)).add (hinv8.const_mul 180))
    have hlim : Tendsto (fun N : ℝ =>
        (32 - 96 * (1 / N ^ 2) + 26 * (1 / N ^ 4) + 79 * (1 / N ^ 6) - 36 * (1 / N ^ 8)) /
        (96 - 484 * (1 / N ^ 2) + 852 * (1 / N ^ 4) - 628 * (1 / N ^ 6) + 180 * (1 / N ^ 8)))
        atTop (nhds (1 / 3)) := by
      have hq := hnum.div hden (by norm_num)
      have hval : (32 - 96 * (0 : ℝ) + 26 * 0 + 79 * 0 - 36 * 0) /
          (96 - 484 * 0 + 852 * 0 - 628 * 0 + 180 * 0) = 1 / 3 := by norm_num
      rwa [hval] at hq
    exact hlim.congr' (heq.mono fun _ h => h.symm)
  exact ⟨hfull, hreal, ratioFull_tendsto_one⟩

/-! ## 3. Exact Physical QCD `SU(3)` Baryon-Shifted Bianchi Ratio (`1377 / 3614 ≈ 38.10%`) -/

/-- The rank-1 `SU(3)` baryon determinant mode `v_b = (0, -6, 1, 1)` arising from
`E[U^{⊗ 3}] ≠ 0` (`det U = 1`) on `SU(3)`. -/
def su3BaryonVec : Fin 4 → ℝ := ![0, -6, 1, 1]

/-- Exact `SU(3)` Haar Gram matrix on the closed 3-face Bianchi sphere:
`G_{SU(3)} = G_Bianchi(3) + (1/324) v_b v_bᵀ`. -/
def gramBianchiSU3 : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  gramBianchi 3 i j + (1 / 324 : ℝ) * su3BaryonVec i * su3BaryonVec j

/-- Exact `SU(3)` energy matrix `M_{SU(3)} = G_{SU(3)} * T_Bianchi(3)`. -/
def energyBianchiSU3 : Matrix (Fin 4) (Fin 4) ℝ := gramBianchiSU3 * lapBianchi 3

def g3Inner (u v : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, u i * gramBianchiSU3 i j * v j

def e3Quad (u : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, u i * energyBianchiSU3 i j * u j

def savingBianchiSU3 (u : Fin 4 → ℝ) : ℝ :=
  2 * g3Inner (sourceBianchi 3) u - e3Quad u

/-- **Theorem 8 (Exact `SU(3)` Baryon Left-Eigenvector & Energy Symmetry / `L D Lᵀ` Positivity)**:
The rank-1 baryon vector `v_b = (0, -6, 1, 1)` is an exact left eigenvector of `lapBianchi 3`
with eigenvalue `4` (`v_bᵀ T_Bianchi(3) = 4 v_bᵀ`), guaranteeing exact symmetry and explicit
4-pivot `L D Lᵀ` positive definiteness of `M_{SU(3)}` with pivots `4/9, 4/3, 44/729, 17/297`! -/
theorem su3_baryon_eigenvector_and_pos_def :
    (∀ j : Fin 4, (∑ i : Fin 4, su3BaryonVec i * lapBianchi 3 i j) = 4 * su3BaryonVec j) ∧
    (energyBianchiSU3)ᵀ = energyBianchiSU3 ∧
    (∀ u : Fin 4 → ℝ, e3Quad u =
      (4 / 9) * (u 0 + u 2 / 18 - u 3 / 18) ^ 2 +
      (4 / 3) * u 1 ^ 2 +
      (44 / 729) * (u 2 + 5 * u 3 / 22) ^ 2 +
      (17 / 297) * u 3 ^ 2) ∧
    (∀ u : Fin 4 → ℝ, u ≠ 0 → 0 < e3Quad u) := by
  have hquad : ∀ u : Fin 4 → ℝ, e3Quad u =
      (4 / 9) * (u 0 + u 2 / 18 - u 3 / 18) ^ 2 +
      (4 / 3) * u 1 ^ 2 +
      (44 / 729) * (u 2 + 5 * u 3 / 22) ^ 2 +
      (17 / 297) * u 3 ^ 2 := by
    intro u
    unfold e3Quad
    simp only [Fin.sum_univ_four, energyBianchiSU3, Matrix.mul_apply, gramBianchiSU3, su3BaryonVec,
      gramBianchi, lapBianchi, fundCasimirReal, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  refine ⟨?_, ?_, hquad, ?_⟩
  · intro j; fin_cases j <;>
      simp [Fin.sum_univ_four, su3BaryonVec, lapBianchi, fundCasimirReal] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [energyBianchiSU3, Matrix.mul_apply, Fin.sum_univ_four, gramBianchiSU3, gramBianchi,
        su3BaryonVec, lapBianchi, fundCasimirReal] <;> norm_num
  · intro u hu
    rw [hquad u]
    have t0 : 0 ≤ (4 / 9 : ℝ) * (u 0 + u 2 / 18 - u 3 / 18) ^ 2 := by positivity
    have t1 : 0 ≤ (4 / 3 : ℝ) * u 1 ^ 2 := by positivity
    have t2 : 0 ≤ (44 / 729 : ℝ) * (u 2 + 5 * u 3 / 22) ^ 2 := by positivity
    have t3 : 0 ≤ (17 / 297 : ℝ) * u 3 ^ 2 := by positivity
    by_contra hle; push Not at hle
    have hu3 : u 3 = 0 := by nlinarith [sq_nonneg (u 3)]
    have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 1)]
    have hu2 : u 2 = 0 := by
      have h : (44 / 729 : ℝ) * (u 2 + 5 * u 3 / 22) ^ 2 = 0 := by linarith
      rw [hu3] at h; nlinarith [sq_nonneg (u 2)]
    have hu0 : u 0 = 0 := by
      have h : (4 / 9 : ℝ) * (u 0 + u 2 / 18 - u 3 / 18) ^ 2 = 0 := by linarith
      rw [hu2, hu3] at h; nlinarith [sq_nonneg (u 0)]
    apply hu; ext i; fin_cases i <;> assumption

/-- **Theorem 9 (Exact Physical QCD `SU(3)` Closed-Surface Bianchi Frustration Ratios)**:
On physical `SU(3)` with the exact baryon determinant mode included:
- `B_free(SU(3)) = 139 / 1880064`,
- `B_real(SU(3)) = 917 / 23371776`,
- `B_full(SU(3)) = 3 / 106496`,
giving exact ratios:
```
  r_Bianchi^ℝ(SU(3)) = 46767 / 88126  (≈ 53.07%),
  r_Bianchi^ℂ(SU(3)) = 1377 / 3614    (≈ 38.10%),
```
destroying **60.97%** of the open 2-plaquette tree's `43197 / 43600 ≈ 99.08%` orientation arbitrage! -/
theorem su3_bianchi_exact_ratios :
    (∀ u, savingBianchiSU3 u ≤ 139 / 1880064) ∧
    (let uF : Fin 4 → ℝ := ![9 / 1088, -(1 / 192), 1 / 272, 13 / 1088];
      savingBianchiSU3 uF = 139 / 1880064) ∧
    (∀ u, g3Inner eS1 u = 0 → g3Inner ePr u = 0 → savingBianchiSU3 u ≤ 917 / 23371776) ∧
    (let uR : Fin 4 → ℝ := ![41 / 40576, -(391 / 81152), -(579 / 81152), 897 / 81152];
      g3Inner eS1 uR = 0 ∧ g3Inner ePr uR = 0 ∧ savingBianchiSU3 uR = 917 / 23371776) ∧
    (∀ u, g3Inner eS1 u = 0 → g3Inner ePr u = 0 → g3Inner ePi u = 0 →
      savingBianchiSU3 u ≤ 3 / 106496) ∧
    (let uC : Fin 4 → ℝ := ![0, -(15 / 3328), -(9 / 3328), -(9 / 3328)];
      g3Inner eS1 uC = 0 ∧ g3Inner ePr uC = 0 ∧ g3Inner ePi uC = 0 ∧
      savingBianchiSU3 uC = 3 / 106496) ∧
    ((917 / 23371776 : ℝ) / (139 / 1880064) = 46767 / 88126) ∧
    ((3 / 106496 : ℝ) / (139 / 1880064) = 1377 / 3614) ∧
    ((1377 / 3614 : ℝ) < ratioFull 3) := by
  have hquad := su3_baryon_eigenvector_and_pos_def.2.2.1
  have hnn : ∀ w : Fin 4 → ℝ, 0 ≤ e3Quad w := fun w => by rw [hquad w]; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, ?_⟩
  · intro u
    let uF : Fin 4 → ℝ := ![9 / 1088, -(1 / 192), 1 / 272, 13 / 1088]
    have hdiff : (139 / 1880064 : ℝ) - savingBianchiSU3 u = e3Quad (fun i => u i - uF i) := by
      unfold savingBianchiSU3 g3Inner e3Quad sourceBianchi
      dsimp only [uF]
      simp only [Fin.sum_univ_four, energyBianchiSU3, Matrix.mul_apply, gramBianchiSU3, su3BaryonVec,
        gramBianchi, lapBianchi, fundCasimirReal, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    linarith [hnn (fun i => u i - uF i)]
  · unfold savingBianchiSU3 g3Inner e3Quad sourceBianchi
    simp only [Fin.sum_univ_four, energyBianchiSU3, Matrix.mul_apply, gramBianchiSU3, su3BaryonVec,
      gramBianchi, lapBianchi, fundCasimirReal, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  · intro u hu1 hu2
    let uR : Fin 4 → ℝ := ![41 / 40576, -(391 / 81152), -(579 / 81152), 897 / 81152]
    have hdiff : (917 / 23371776 : ℝ) - savingBianchiSU3 u =
        e3Quad (fun i => u i - uR i) +
        2 * (-(539 / 30432 : ℝ)) * g3Inner eS1 u +
        2 * (-(285 / 5072 : ℝ)) * g3Inner ePr u := by
      unfold savingBianchiSU3 g3Inner e3Quad sourceBianchi eS1 ePr
      dsimp only [uR]
      simp only [Fin.sum_univ_four, energyBianchiSU3, Matrix.mul_apply, gramBianchiSU3, su3BaryonVec,
        gramBianchi, lapBianchi, fundCasimirReal, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    rw [hu1, hu2, mul_zero, mul_zero, add_zero, add_zero] at hdiff
    linarith [hnn (fun i => u i - uR i)]
  · refine ⟨?_, ?_, ?_⟩
    · unfold g3Inner eS1
      simp only [Fin.sum_univ_four, gramBianchiSU3, su3BaryonVec, gramBianchi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    · unfold g3Inner ePr
      simp only [Fin.sum_univ_four, gramBianchiSU3, su3BaryonVec, gramBianchi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    · unfold savingBianchiSU3 g3Inner e3Quad sourceBianchi
      simp only [Fin.sum_univ_four, energyBianchiSU3, Matrix.mul_apply, gramBianchiSU3, su3BaryonVec,
        gramBianchi, lapBianchi, fundCasimirReal, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; norm_num
  · intro u hu1 hu2 hu3
    let uC : Fin 4 → ℝ := ![0, -(15 / 3328), -(9 / 3328), -(9 / 3328)]
    have hdiff : (3 / 106496 : ℝ) - savingBianchiSU3 u =
        e3Quad (fun i => u i - uC i) +
        2 * (-(3 / 128 : ℝ)) * g3Inner eS1 u +
        2 * (-(45 / 1664 : ℝ)) * g3Inner ePr u +
        2 * (-(123 / 1664 : ℝ)) * g3Inner ePi u := by
      unfold savingBianchiSU3 g3Inner e3Quad sourceBianchi eS1 ePr ePi
      dsimp only [uC]
      simp only [Fin.sum_univ_four, energyBianchiSU3, Matrix.mul_apply, gramBianchiSU3, su3BaryonVec,
        gramBianchi, lapBianchi, fundCasimirReal, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    rw [hu1, hu2, hu3, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero] at hdiff
    linarith [hnn (fun i => u i - uC i)]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold g3Inner eS1
      simp only [Fin.sum_univ_four, gramBianchiSU3, su3BaryonVec, gramBianchi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    · unfold g3Inner ePr
      simp only [Fin.sum_univ_four, gramBianchiSU3, su3BaryonVec, gramBianchi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    · unfold g3Inner ePi
      simp only [Fin.sum_univ_four, gramBianchiSU3, su3BaryonVec, gramBianchi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    · unfold savingBianchiSU3 g3Inner e3Quad sourceBianchi
      simp only [Fin.sum_univ_four, energyBianchiSU3, Matrix.mul_apply, gramBianchiSU3, su3BaryonVec,
        gramBianchi, lapBianchi, fundCasimirReal, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; norm_num
  · rw [su3_ratios.2]; norm_num

end YMMassGap.QuantumRigidity.BianchiFrustration

