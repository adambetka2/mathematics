module

public import ym_mass_gap.rotation_shear.geometry
public import ym_mass_gap.rotation_shear.contraction
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi

/-!
# 4D Hypercubic Lattice $B_4$ Geometry, Integer Cell Bracketing & Discrete Shell Contraction

Generalizes the continuous `SO(4)` geometry of `rotation_shear/geometry.lean` and
`ym/notes/rotation.md` §§1–4 to the 4D hypercubic lattice $\mathbb{Z}^4$:

1. **Exact 4D Hypercubic Symmetry Group $B_4$ (`§1`, `|B_4| = 384`)**:
   - `B4 := (Fin 4 → Bool) × Equiv.Perm (Fin 4)` (`card_B4 : Fintype.card B4 = 384`).
   - Exact Euclidean inner-product and squared-norm isometries on $\mathbb{R}^4$ (`B4.actVec_inner`,
     `B4.actVec_normSq`) and $\mathbb{Z}^4$ (`B4.actInt_normSq`).
   - Tensor action `B4.actTensor` and **Exact $B_4$ Orbit Collapse Theorem**:
     on a hypercubic lattice (unlike continuum `SO(4)`, which mixes `T₀₁` and `D₀₁` via `45°`
     rotations), the 10-component symmetric stress tensor splits into two $B_4$-orbits:
     all 6 off-diagonal shears `T_{ij}` (`i ≠ j`) lie in the single $B_4$-orbit of `T₀₁`
     (`B4_offdiag_orbit`), and all diagonal differences `D_{ij} = (T_{ii} - T_{jj})/2` (`i ≠ j`)
     lie in the single $B_4$-orbit of `D₀₁` (`B4_diagDiff_orbit`).
     Consequently (`B4_invariant_seminorm_collapse`), ANY $B_4$-invariant seminorm reduces
     all orthogonal polarizations to `≤ √(13/2) max(O, 2 D)` and all rotation-flux
     components to `≤ rotFluxMajorant O D n`.

2. **Exact Integer-Shift Lattice Cell-Bracketing (`§2`, `s ∈ ℤ`)**:
   - `lattice_cell_bracketing_clearance`: for EVERY integer cell width `L ≥ 1` and ANY
     lattice coordinates `x ≤ y ∈ ℤ` with `y - x ≤ L`, constructs an **INTEGER** shift `s ∈ ℤ`
     keeping BOTH `x` and `y` at distance `≥ L / 4 - 1 / 2` from every integer cell seam
     `s + k * L` (`k ∈ ℤ`). For `L ≥ 14`, this strictly exceeds every finite depth-`j` dyadic
     subtree radius `L * ∑_{r < j} 8^{-(r+1)} < L / 7` by at least `(3 L - 14) / 28 ≥ 1` full
     lattice spacing!
   - `displacement_coord_ge_half`: 4D Euclidean separation `L² ≤ ∑_μ δ_μ²` forces some
     coordinate axis `μ` with `|δ_μ| ≥ L / 2`.

3. **Discrete Reflection Log-Convexity Endpoint Maximum Principle (`§3`, CYM (23.11) / `rotation.md` §3)**:
   - `discrete_logConvex_le_max_endpoints`: for any nonnegative `f : ℕ → ℝ` obeying
     `f(k)² ≤ f(k - 1) f(k + 1)` on `0 < k < N` (allowing zero values!),
     `∀ k ≤ N, f k ≤ max (f 0) (f N)`.
   - `discrete_4d_logConvex_le_corners`: iterating across all 4 axes proves every interior
     site of a 4D lattice cell is bounded by the maximum over the 16 cell corners `Fin 4 → Bool`.

4. **Exact $B_4$-Invariant Lattice Shell Flux Averages & Discrete Dyadic Contraction (`§4`)**:
   - Exact pointwise unit-sphere majorant `rotFluxMajorant_le_two_O_add_D`:
     for EVERY unit vector `n ∈ S³`, `rotFluxMajorant O D n ≤ 2 O + D`.
   - Exact $B_4$ shell averages on $\mathbb{Z}^4$:
     * Face shell (8 sites `±e_μ`): average `= (1 / 2) O` (`faceShell_rotFlux_avg`).
     * Edge-diagonal shell (24 sites `(±1, ±1, 0, 0)/√2` and permutations):
       average `= (4 O + D) / 6` (`edgeShell_rotFlux_avg`).
     * Body-corner shell (16 sites `(±1, ±1, ±1, ±1)/2`):
       average `= O + (1 / 2) D` (`cornerShell_rotFlux_avg`).
   - General weighted unit-shell bound (`discrete_shell_rotFlux_bound`) and integer-scale
     discrete dyadic tree contraction (`discrete_lattice_dyadic_decay`) discharging `Axis.SmallMean`.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Real Filter Topology

namespace YMMassGap.RotationShear

/-! ## 1. Exact 4D hypercubic symmetry group $B_4$ (`|B_4| = 384`) & orbit collapse -/

/-- The 4D hypercubic symmetry group $B_4 = (\mathbb{Z}/2\mathbb{Z})^4 \rtimes S_4$ of
signed coordinate permutations (`384` elements). -/
abbrev B4 : Type := (Fin 4 → Bool) × Equiv.Perm (Fin 4)

/-- Exact order of the 4D hypercubic group: `|B_4| = 2^4 · 4! = 384`. -/
theorem card_B4 : Fintype.card B4 = 384 := by
  simp [B4, Fintype.card_prod, Fintype.card_perm]
  decide

/-- Real sign `±1` associated to a boolean flip (`true ↦ -1`, `false ↦ +1`). -/
def boolSign (b : Bool) : ℝ := if b then -1 else 1

/-- Integer sign `±1` associated to a boolean flip. -/
def boolSignInt (b : Bool) : ℤ := if b then -1 else 1

lemma boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> simp [boolSign]

lemma boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> simp [boolSign]

lemma abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> simp [boolSign]

lemma boolSignInt_sq (b : Bool) : boolSignInt b ^ 2 = 1 := by
  cases b <;> simp [boolSignInt]

namespace B4

/-- Action of `g ∈ B_4` on real 4-vectors `ℝ⁴`. -/
def actVec (g : B4) (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => boolSign (g.1 i) * v (g.2 i)

/-- Action of `g ∈ B_4` on integer lattice sites `ℤ⁴`. -/
def actInt (g : B4) (v : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun i => boolSignInt (g.1 i) * v (g.2 i)

/-- Action of `g ∈ B_4` on 4×4 tensors `T : Fin 4 → Fin 4 → V` in any real vector space `V`. -/
def actTensor {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : B4) (T : Fin 4 → Fin 4 → V) (i j : Fin 4) : V :=
  (boolSign (g.1 i) * boolSign (g.1 j)) • T (g.2 i) (g.2 j)

/-- Every `g ∈ B_4` preserves the 4D Euclidean inner product on `ℝ⁴`. -/
theorem actVec_inner (g : B4) (u v : Fin 4 → ℝ) :
    ∑ i : Fin 4, g.actVec u i * g.actVec v i = ∑ i : Fin 4, u i * v i := by
  unfold actVec
  have hterm : ∀ i : Fin 4,
      boolSign (g.1 i) * u (g.2 i) * (boolSign (g.1 i) * v (g.2 i)) = u (g.2 i) * v (g.2 i) := by
    intro i
    calc
      boolSign (g.1 i) * u (g.2 i) * (boolSign (g.1 i) * v (g.2 i))
          = (boolSign (g.1 i) * boolSign (g.1 i)) * (u (g.2 i) * v (g.2 i)) := by ring
      _ = u (g.2 i) * v (g.2 i) := by rw [boolSign_mul_self, one_mul]
  simp_rw [hterm]
  exact Equiv.sum_comp g.2 (fun i => u i * v i)

/-- Every `g ∈ B_4` preserves the Euclidean squared norm on `ℝ⁴`. -/
theorem actVec_normSq (g : B4) (v : Fin 4 → ℝ) :
    ∑ i : Fin 4, (g.actVec v i) ^ 2 = ∑ i : Fin 4, (v i) ^ 2 := by
  simpa only [sq] using actVec_inner g v v

/-- Every `g ∈ B_4` preserves the integer Euclidean squared norm on `ℤ⁴`. -/
theorem actInt_normSq (g : B4) (v : Fin 4 → ℤ) :
    ∑ i : Fin 4, (g.actInt v i) ^ 2 = ∑ i : Fin 4, (v i) ^ 2 := by
  unfold actInt
  have hterm : ∀ i : Fin 4, (boolSignInt (g.1 i) * v (g.2 i)) ^ 2 = (v (g.2 i)) ^ 2 := by
    intro i
    rw [mul_pow, boolSignInt_sq, one_mul]
  simp_rw [hterm]
  exact Equiv.sum_comp g.2 (fun i => (v i) ^ 2)

/-- `B_4` preserves symmetry of 4×4 tensors. -/
theorem actTensor_symm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : B4) {T : Fin 4 → Fin 4 → V} (hsymm : ∀ i j, T i j = T j i) :
    ∀ i j, g.actTensor T i j = g.actTensor T j i := by
  intro i j
  unfold actTensor
  rw [mul_comm, hsymm]

end B4

/-- Every ordered pair of distinct axes `(i, j)` in `Fin 4` is the image of `(0, 1)` under
some coordinate permutation `σ ∈ S_4`. -/
theorem exists_perm_01 {i j : Fin 4} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  let j' : Fin 4 := τ.symm j
  have hj'0 : j' ≠ 0 := by
    intro h0
    apply hij
    have : τ j' = τ 0 := congrArg τ h0
    simpa [j', τ] using this.symm
  refine ⟨(Equiv.swap 1 j').trans τ, ?_, ?_⟩
  · simp [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hj'0.symm, τ]
  · simp [Equiv.trans_apply, j']

/-- **Exact $B_4$ Off-Diagonal Shear Orbit**: every off-diagonal component `T_{ij}` (`i ≠ j`)
is obtained from `T_{01}` by a pure coordinate permutation in `B_4`. -/
theorem B4_offdiag_orbit {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : Fin 4 → Fin 4 → V) {i j : Fin 4} (hij : i ≠ j) :
    ∃ g : B4, g.actTensor T 0 1 = T i j := by
  obtain ⟨σ, h0, h1⟩ := exists_perm_01 hij
  refine ⟨(fun _ => false, σ), ?_⟩
  simp [B4.actTensor, boolSign, h0, h1]

/-- **Exact $B_4$ Diagonal-Difference Orbit**: every diagonal difference
`D_{ij} = (1/2) (T_{ii} - T_{jj})` (`i ≠ j`) is obtained from `D_{01}` by a pure coordinate
permutation in `B_4`. -/
theorem B4_diagDiff_orbit {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : Fin 4 → Fin 4 → V) {i j : Fin 4} (hij : i ≠ j) :
    ∃ g : B4, tensorDiff (g.actTensor T) 0 1 = tensorDiff T i j := by
  obtain ⟨σ, h0, h1⟩ := exists_perm_01 hij
  refine ⟨(fun _ => false, σ), ?_⟩
  simp [tensorDiff, B4.actTensor, boolSign, h0, h1]

/-- **Exact $B_4$ Orbit Collapse & Seminorm Reduction Theorem**:
on a 4D hypercubic lattice, ANY subadditive homogeneous seminorm `z : V → ℝ` that is
$B_4$-invariant on a symmetric 4×4 tensor `T` collapses all 10 tensor components to the TWO
$B_4$-orbit numbers `O = z(T₀₁)` and `D = z(D₀₁)`:
1. Every off-diagonal shear obeys `z(T_{ij}) = O` (`i ≠ j`);
2. Every diagonal difference obeys `z(D_{ij}) = D` (`i ≠ j`) and `z(T_{ii} - T_{jj}) ≤ 2 D`;
3. Every orthonormal polarization obeys `z(T(p, q)) ≤ √(13/2) · max(O, 2 D)`;
4. Every coordinate-plane rotation flux obeys `z(T(n, ω₁₂ n)) ≤ rotFluxMajorant O D n`. -/
theorem B4_invariant_seminorm_collapse {V : Type*} [AddCommGroup V] [Module ℝ V]
    {T : Fin 4 → Fin 4 → V} (hsymm : ∀ i j, T i j = T j i)
    {z : V → ℝ} (hz0 : z 0 = 0) (hzadd : ∀ x y, z (x + y) ≤ z x + z y)
    (hzsmul : ∀ (a : ℝ) (x : V), z (a • x) ≤ |a| * z x)
    (hB4_off : ∀ g : B4, z (g.actTensor T 0 1) = z (T 0 1))
    (hB4_diag : ∀ g : B4, z (tensorDiff (g.actTensor T) 0 1) = z (tensorDiff T 0 1)) :
    let O := z (T 0 1)
    let D := z (tensorDiff T 0 1)
    (∀ i j : Fin 4, i ≠ j → z (T i j) = O) ∧
    (∀ i j : Fin 4, i ≠ j → z (tensorDiff T i j) = D) ∧
    (∀ i j : Fin 4, 0 ≤ D → z (T i i - T j j) ≤ 2 * D) ∧
    (∀ {p q : Fin 4 → ℝ},
      0 ≤ O → 0 ≤ D →
      (∑ i : Fin 4, p i ^ 2 = 1) → (∑ i : Fin 4, q i ^ 2 = 1) → (∑ i : Fin 4, p i * q i = 0) →
      z (tensorBilin T p q) ≤ Real.sqrt (13 / 2) * max O (2 * D)) ∧
    (∀ n : Fin 4 → ℝ, z (tensorBilin T n (rotVec12 n)) ≤ rotFluxMajorant O D n) := by
  dsimp only
  have hoff : ∀ i j : Fin 4, i ≠ j → z (T i j) = z (T 0 1) := by
    intro i j hij
    obtain ⟨g, hg⟩ := B4_offdiag_orbit T hij
    rw [← hg, hB4_off g]
  have hdiag : ∀ i j : Fin 4, i ≠ j → z (tensorDiff T i j) = z (tensorDiff T 0 1) := by
    intro i j hij
    obtain ⟨g, hg⟩ := B4_diagDiff_orbit T hij
    rw [← hg, hB4_diag g]
  have hdiff2 : ∀ i j : Fin 4, 0 ≤ z (tensorDiff T 0 1) → z (T i i - T j j) ≤ 2 * z (tensorDiff T 0 1) := by
    intro i j hDnn
    by_cases hij : i = j
    · subst hij
      rw [sub_self, hz0]
      linarith
    · have h2eq : T i i - T j j = (2 : ℝ) • tensorDiff T i j := by
        unfold tensorDiff
        rw [smul_smul]
        norm_num
      rw [h2eq]
      have hle := hzsmul 2 (tensorDiff T i j)
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hdiag i j hij] at hle
      exact hle
  refine ⟨hoff, hdiag, hdiff2, ?_, ?_⟩
  · intro p q hOnn hDnn hp hq horth
    refine tensorBilin_orthonormal_seminorm_bound hsymm hz0 hzadd hzsmul
      (le_max_of_le_left hOnn)
      (fun i k hik => ?_)
      (fun i k => (hdiff2 i k hDnn).trans (le_max_right _ _))
      hp hq horth
    have hne : i ≠ k := fun h => by subst h; exact Nat.lt_irrefl _ hik
    rw [hoff i k hne]
    exact le_max_left _ _
  · intro n
    refine tensorBilin_rotFlux_seminorm_le hsymm hzadd hzsmul
      le_rfl
      (hoff 1 2 (by decide)).le
      (hoff 0 2 (by decide)).le
      (hoff 1 3 (by decide)).le
      (hoff 0 3 (by decide)).le
      le_rfl n

/-! ## 2. Exact integer-shift lattice cell bracketing (`s ∈ ℤ`) & 4D separation -/

/-- **Exact Integer-Shift Lattice Cell-Bracketing Theorem (`s ∈ ℤ`)**:
for EVERY integer lattice cell width `L ≥ 1` and ANY two integer lattice coordinates `x ≤ y`
within one cell width (`y - x ≤ L`), there exists an **INTEGER** lattice shift `s : ℤ` such
that BOTH `x` and `y` stay at distance at least `L / 4 - 1 / 2` from EVERY integer cell seam
`s + k * L` (`k ∈ ℤ`).
Moreover, for every cell width `L ≥ 14`, the lattice seam clearance strictly exceeds every
finite depth-`j` dyadic subtree radius `L * ∑_{r < j} 8^{-(r+1)} < L / 7` by at least
`(3 * L - 14) / 28 ≥ 1` full lattice spacing! -/
theorem lattice_cell_bracketing_clearance {L : ℕ} (hL : 1 ≤ L) {x y : ℤ}
    (hxy : x ≤ y) (hδ : y - x ≤ L) :
    ∃ s : ℤ,
      (∀ k : ℤ,
        (L : ℝ) / 4 - 1 / 2 ≤ |(x : ℝ) - ((s + k * (L : ℤ) : ℤ) : ℝ)| ∧
        (L : ℝ) / 4 - 1 / 2 ≤ |(y : ℝ) - ((s + k * (L : ℤ) : ℤ) : ℝ)|) ∧
      ((2 * (y - x) < (L : ℤ) → s < x ∧ y ≤ s + (L : ℤ)) ∧
       ((L : ℤ) ≤ 2 * (y - x) → s - (L : ℤ) ≤ x ∧ x ≤ s ∧ s ≤ y ∧ y ≤ s + (L : ℤ))) ∧
      (14 ≤ L → ∀ j : ℕ,
        (L : ℝ) * (∑ r ∈ Finset.range j, (1 / 8 : ℝ) ^ (r + 1)) +
          ((3 * (L : ℝ) - 14) / 28) < (L : ℝ) / 4 - 1 / 2 ∧
        1 ≤ (3 * (L : ℝ) - 14) / 28) := by
  have hclear : 14 ≤ L → ∀ j : ℕ,
      (L : ℝ) * (∑ r ∈ Finset.range j, (1 / 8 : ℝ) ^ (r + 1)) +
        ((3 * (L : ℝ) - 14) / 28) < (L : ℝ) / 4 - 1 / 2 ∧
      1 ≤ (3 * (L : ℝ) - 14) / 28 := by
    intro hL14 j
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hL14r : (14 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL14
    have hsub := mul_lt_mul_of_pos_left (subtree_radius_lt j) hLpos
    constructor <;> linarith
  by_cases hlt : 2 * (y - x) < (L : ℤ)
  · let s : ℤ := (x + y - (L : ℤ)) / 2
    have hs_lo : 2 * s ≤ x + y - (L : ℤ) := by omega
    have hs_hi : x + y - (L : ℤ) ≤ 2 * s + 1 := by omega
    refine ⟨s, ?_, ⟨?_, ?_⟩, hclear⟩
    · intro k
      have hxs : (L : ℤ) + 1 ≤ 4 * (x - s) := by omega
      have hsy : (L : ℤ) - 1 ≤ 4 * (s + (L : ℤ) - y) := by omega
      have hxs_r : (L : ℝ) + 1 ≤ 4 * ((x : ℝ) - (s : ℝ)) := by exact_mod_cast hxs
      have hsy_r : (L : ℝ) - 1 ≤ 4 * ((s : ℝ) + (L : ℝ) - (y : ℝ)) := by exact_mod_cast hsy
      have hxy_r : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hxy
      have hL_r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      push_cast
      rcases le_or_gt k 0 with hk | hk
      · have hk_r : (k : ℝ) ≤ 0 := by exact_mod_cast hk
        have hkL : (k : ℝ) * (L : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk_r (by linarith)
        constructor
        · exact le_trans (by linarith) (le_abs_self _)
        · exact le_trans (by linarith) (le_abs_self _)
      · have hk1 : (1 : ℤ) ≤ k := by omega
        have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hkL : (L : ℝ) ≤ (k : ℝ) * (L : ℝ) := by nlinarith
        constructor
        · exact le_trans (by linarith) (neg_le_abs _)
        · exact le_trans (by linarith) (neg_le_abs _)
    · intro _
      constructor <;> omega
    · intro hge
      omega
  · push Not at hlt
    let s : ℤ := (x + y) / 2
    have hs_lo : 2 * s ≤ x + y := by omega
    have hs_hi : x + y ≤ 2 * s + 1 := by omega
    refine ⟨s, ?_, ⟨?_, ?_⟩, hclear⟩
    · intro k
      have hsx : (L : ℤ) - 2 ≤ 4 * (s - x) := by omega
      have hxsL : (L : ℤ) ≤ 2 * (x - (s - (L : ℤ))) := by omega
      have hys : (L : ℤ) ≤ 4 * (y - s) := by omega
      have hsLy : (L : ℤ) - 1 ≤ 2 * (s + (L : ℤ) - y) := by omega
      have hsx_r : (L : ℝ) - 2 ≤ 4 * ((s : ℝ) - (x : ℝ)) := by exact_mod_cast hsx
      have hxsL_r : (L : ℝ) ≤ 2 * ((x : ℝ) - ((s : ℝ) - (L : ℝ))) := by exact_mod_cast hxsL
      have hys_r : (L : ℝ) ≤ 4 * ((y : ℝ) - (s : ℝ)) := by exact_mod_cast hys
      have hsLy_r : (L : ℝ) - 1 ≤ 2 * ((s : ℝ) + (L : ℝ) - (y : ℝ)) := by exact_mod_cast hsLy
      have hL_r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      push_cast
      constructor
      · rcases le_or_gt k (-1) with hk | hk
        · have hk_r : (k : ℝ) ≤ -1 := by exact_mod_cast hk
          have hkL : (k : ℝ) * (L : ℝ) ≤ -(L : ℝ) := by nlinarith
          exact le_trans (by linarith) (le_abs_self _)
        · have hk0 : (0 : ℤ) ≤ k := by omega
          have hk_r : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
          have hkL : 0 ≤ (k : ℝ) * (L : ℝ) := mul_nonneg hk_r (by linarith)
          exact le_trans (by linarith) (neg_le_abs _)
      · rcases le_or_gt k 0 with hk | hk
        · have hk_r : (k : ℝ) ≤ 0 := by exact_mod_cast hk
          have hkL : (k : ℝ) * (L : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk_r (by linarith)
          exact le_trans (by linarith) (le_abs_self _)
        · have hk1 : (1 : ℤ) ≤ k := by omega
          have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have hkL : (L : ℝ) ≤ (k : ℝ) * (L : ℝ) := by nlinarith
          exact le_trans (by linarith) (neg_le_abs _)
    · intro hlt'
      omega
    · intro _
      refine ⟨by omega, by omega, by omega, by omega⟩

/-- **4D Euclidean Coordinate-Separation Lemma**:
if two lattice sites have Euclidean displacement `δ : Fin 4 → ℝ` with `‖δ‖₂ ≥ L` (`L ≥ 0`),
then at least one coordinate axis `μ : Fin 4` separates them by `|δ μ| ≥ L / 2`. -/
theorem displacement_coord_ge_half {δ : Fin 4 → ℝ} {L : ℝ} (_hL : 0 ≤ L)
    (hnorm : L ^ 2 ≤ ∑ μ : Fin 4, (δ μ) ^ 2) :
    ∃ μ : Fin 4, L / 2 ≤ |δ μ| := by
  by_contra! h
  have hsq : ∀ μ : Fin 4, (δ μ) ^ 2 < (L / 2) ^ 2 := fun μ => by
    have hlt := h μ
    have h1 : |δ μ| ^ 2 < (L / 2) ^ 2 := by nlinarith [abs_nonneg (δ μ)]
    rwa [sq_abs] at h1
  have hsum : ∑ μ : Fin 4, (δ μ) ^ 2 < ∑ _μ : Fin 4, (L / 2) ^ 2 :=
    Finset.sum_lt_sum_of_nonempty (s := Finset.univ) ⟨0, Finset.mem_univ 0⟩ fun μ _ => hsq μ
  have hrhs : ∑ _μ : Fin 4, (L / 2) ^ 2 = L ^ 2 := by
    simp; ring
  linarith

/-! ## 3. Discrete reflection log-convexity endpoint maximum principle (`rotation.md` §3) -/

/-- **1D Discrete Reflection Log-Convexity Maximum Principle (CYM (23.11) / `rotation.md` §3)**:
for ANY `N : ℕ` and ANY nonnegative sequence `f : ℕ → ℝ` obeying midpoint log-convexity
`f(k)² ≤ f(k - 1) * f(k + 1)` for `1 ≤ k < N` (with NO positivity requirement — zero values
are handled seamlessly!), every interior value is bounded by the endpoints:
`∀ k ≤ N, f k ≤ max (f 0) (f N)`. -/
theorem discrete_logConvex_le_max_endpoints {N : ℕ} {f : ℕ → ℝ}
    (hnn : ∀ k ≤ N, 0 ≤ f k)
    (hconv : ∀ k, 1 ≤ k → k < N → f k ^ 2 ≤ f (k - 1) * f (k + 1)) :
    ∀ k ≤ N, f k ≤ max (f 0) (f N) := by
  classical
  let I : Finset ℕ := Finset.range (N + 1)
  have hI_ne : I.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  let M : ℝ := I.sup' hI_ne f
  have hM_ge : ∀ k ≤ N, f k ≤ M := fun k hk =>
    Finset.le_sup' f (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  suffices hM_le : M ≤ max (f 0) (f N) from fun k hk => (hM_ge k hk).trans hM_le
  by_contra! hgt
  have hmax_att : ∃ k ∈ I, M = f k := Finset.exists_mem_eq_sup' hI_ne f
  let S : Finset ℕ := I.filter (fun k => f k = M)
  have hS_ne : S.Nonempty := by
    obtain ⟨k, hkI, hfk⟩ := hmax_att
    exact ⟨k, Finset.mem_filter.mpr ⟨hkI, hfk.symm⟩⟩
  let k₀ : ℕ := S.min' hS_ne
  have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hS_ne
  have hk₀_leN : k₀ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1)
  have hfk₀ : f k₀ = M := (Finset.mem_filter.mp hk₀_mem).2
  have hM_pos : 0 < M := lt_of_le_of_lt ((hnn 0 (Nat.zero_le N)).trans (le_max_left _ _)) hgt
  have hk₀_ne0 : k₀ ≠ 0 := by
    intro h0
    rw [h0] at hfk₀
    have : M ≤ max (f 0) (f N) := hfk₀ ▸ le_max_left _ _
    linarith
  have hk₀_neN : k₀ ≠ N := by
    intro hN
    rw [hN] at hfk₀
    have : M ≤ max (f 0) (f N) := hfk₀ ▸ le_max_right _ _
    linarith
  have hk₀_ge1 : 1 ≤ k₀ := by omega
  have hk₀_ltN : k₀ < N := by omega
  have hprev_lt : f (k₀ - 1) < M := by
    have hle := hM_ge (k₀ - 1) (by omega)
    rcases hle.eq_or_lt with heq | hlt
    · exfalso
      have hmem : k₀ - 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩
      have hmin : k₀ ≤ k₀ - 1 := Finset.min'_le S (k₀ - 1) hmem
      omega
    · exact hlt
  have hnext_le : f (k₀ + 1) ≤ M := hM_ge (k₀ + 1) (by omega)
  have hprev_nn : 0 ≤ f (k₀ - 1) := hnn (k₀ - 1) (by omega)
  have hnext_nn : 0 ≤ f (k₀ + 1) := hnn (k₀ + 1) (by omega)
  have hprod_lt : f (k₀ - 1) * f (k₀ + 1) < M ^ 2 := by
    calc
      f (k₀ - 1) * f (k₀ + 1) ≤ f (k₀ - 1) * M := mul_le_mul_of_nonneg_left hnext_le hprev_nn
      _ < M * M := mul_lt_mul_of_pos_right hprev_lt hM_pos
      _ = M ^ 2 := (sq M).symm
  have hc := hconv k₀ hk₀_ge1 hk₀_ltN
  rw [hfk₀] at hc
  linarith

/-- **4D Lattice Hypercube Corner Maximum Principle**:
if `F : (Fin 4 → ℕ) → ℝ` is nonnegative and log-convex along each of the 4 lattice axes on
`∏_{μ} {0, ..., N μ}`, then every interior lattice site `x` (`∀ μ, x μ ≤ N μ`) is bounded
by the maximum of `F` over the 16 corners `{0, N 0} × {0, N 1} × {0, N 2} × {0, N 3}`. -/
theorem discrete_4d_logConvex_le_corners {N : Fin 4 → ℕ} {F : (Fin 4 → ℕ) → ℝ}
    (hnn : ∀ x : Fin 4 → ℕ, (∀ μ, x μ ≤ N μ) → 0 ≤ F x)
    (hconv : ∀ (μ : Fin 4) (x : Fin 4 → ℕ), (∀ ν, x ν ≤ N ν) → 1 ≤ x μ → x μ < N μ →
      F x ^ 2 ≤ F (Function.update x μ (x μ - 1)) * F (Function.update x μ (x μ + 1))) :
    ∀ x : Fin 4 → ℕ, (∀ μ, x μ ≤ N μ) →
      ∃ c : Fin 4 → Bool, F x ≤ F (fun μ => if c μ then N μ else 0) := by
  have hstep : ∀ (μ : Fin 4) (y : Fin 4 → ℕ), (∀ ν, y ν ≤ N ν) →
      ∃ b : Bool, F y ≤ F (Function.update y μ (if b then N μ else 0)) := by
    intro μ y hy
    have h1d := discrete_logConvex_le_max_endpoints (N := N μ)
      (f := fun k => F (Function.update y μ k))
      (fun k hk => hnn _ fun ν => by
        by_cases hν : ν = μ
        · subst hν; simpa using hk
        · simpa [Function.update_of_ne hν] using hy ν)
      (fun k hk1 hkN => by
        have hupd : ∀ ν, Function.update y μ k ν ≤ N ν := fun ν => by
          by_cases hν : ν = μ
          · subst hν; simpa using hkN.le
          · simpa [Function.update_of_ne hν] using hy ν
        have hc := hconv μ (Function.update y μ k) hupd (by simpa using hk1) (by simpa using hkN)
        simpa [Function.update_idem] using hc)
      (y μ) (hy μ)
    rw [Function.update_eq_self] at h1d
    rcases le_total (F (Function.update y μ 0)) (F (Function.update y μ (N μ))) with hle | hle
    · rw [max_eq_right hle] at h1d
      exact ⟨true, by simpa using h1d⟩
    · rw [max_eq_left hle] at h1d
      exact ⟨false, by simpa using h1d⟩
  intro x hx
  obtain ⟨b0, hb0⟩ := hstep 0 x hx
  let x1 := Function.update x 0 (if b0 then N 0 else 0)
  have hx1 : ∀ ν, x1 ν ≤ N ν := fun ν => by
    by_cases h : ν = 0
    · subst h; cases b0 <;> simp [x1]
    · simpa [x1, Function.update_of_ne h] using hx ν
  obtain ⟨b1, hb1⟩ := hstep 1 x1 hx1
  let x2 := Function.update x1 1 (if b1 then N 1 else 0)
  have hx2 : ∀ ν, x2 ν ≤ N ν := fun ν => by
    by_cases h : ν = 1
    · subst h; cases b1 <;> simp [x2]
    · simpa [x2, Function.update_of_ne h] using hx1 ν
  obtain ⟨b2, hb2⟩ := hstep 2 x2 hx2
  let x3 := Function.update x2 2 (if b2 then N 2 else 0)
  have hx3 : ∀ ν, x3 ν ≤ N ν := fun ν => by
    by_cases h : ν = 2
    · subst h; cases b2 <;> simp [x3]
    · simpa [x3, Function.update_of_ne h] using hx2 ν
  obtain ⟨b3, hb3⟩ := hstep 3 x3 hx3
  let c : Fin 4 → Bool := ![b0, b1, b2, b3]
  have heq : Function.update x3 3 (if b3 then N 3 else 0) = fun μ => if c μ then N μ else 0 := by
    funext μ
    fin_cases μ <;> simp [x3, x2, x1, c] <;> rfl
  refine ⟨c, ?_⟩
  rw [← heq]
  exact hb0.trans (hb1.trans (hb2.trans hb3))

/-! ## 4. Exact $B_4$-invariant lattice shell flux averages & discrete dyadic contraction -/

/-- **Sharp Pointwise Unit-Sphere Majorant (`rotFluxMajorant O D n ≤ 2 O + D`)**:
for EVERY unit vector `n ∈ S³` (in particular, EVERY normalized lattice shell site on `ℤ⁴`),
and all `O, D ≥ 0`, `rotFluxMajorant O D n ≤ 2 * O + D`. -/
theorem rotFluxMajorant_le_two_O_add_D {O D : ℝ} (hO : 0 ≤ O) (hD : 0 ≤ D)
    {n : Fin 4 → ℝ} (hn : ∑ i : Fin 4, n i ^ 2 = 1) :
    rotFluxMajorant O D n ≤ 2 * O + D := by
  simp only [Fin.sum_univ_four] at hn
  have h1 : |n 0 ^ 2 - n 1 ^ 2| ≤ n 0 ^ 2 + n 1 ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
  have h2 : |2 * n 0 * n 1| ≤ n 0 ^ 2 + n 1 ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (n 0 - n 1), sq_nonneg (n 0 + n 1)]
  have h3 : |n 0 * n 2| + |n 1 * n 2| + |n 0 * n 3| + |n 1 * n 3| ≤ 1 := by
    have a02 : 2 * |n 0 * n 2| ≤ n 0 ^ 2 + n 2 ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|n 0| - |n 2|), sq_abs (n 0), sq_abs (n 2)]
    have a12 : 2 * |n 1 * n 2| ≤ n 1 ^ 2 + n 2 ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|n 1| - |n 2|), sq_abs (n 1), sq_abs (n 2)]
    have a03 : 2 * |n 0 * n 3| ≤ n 0 ^ 2 + n 3 ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|n 0| - |n 3|), sq_abs (n 0), sq_abs (n 3)]
    have a13 : 2 * |n 1 * n 3| ≤ n 1 ^ 2 + n 3 ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|n 1| - |n 3|), sq_abs (n 1), sq_abs (n 3)]
    linarith
  have ht1 : n 0 ^ 2 + n 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (n 2), sq_nonneg (n 3)]
  unfold rotFluxMajorant
  nlinarith [mul_le_mul_of_nonneg_right (h1.trans ht1) hO,
    mul_le_mul_of_nonneg_right (h2.trans ht1) hD,
    mul_le_mul_of_nonneg_right h3 hO]

/-- The 8-site $B_4$-invariant nearest-neighbor **face shell** `{±e_μ}` on `ℤ⁴`, indexed by
`Fin 4 × Bool`. -/
def faceShellVec (idx : Fin 4 × Bool) : Fin 4 → ℝ :=
  fun i => if i = idx.1 then boolSign idx.2 else 0

lemma faceShellVec_unit (idx : Fin 4 × Bool) :
    ∑ i : Fin 4, (faceShellVec idx i) ^ 2 = 1 := by
  rcases idx with ⟨μ, b⟩
  fin_cases μ <;> cases b <;> simp [faceShellVec, boolSign]

/-- **Exact $B_4$ Face-Shell Flux Average (`8` sites)**:
`(1 / 8) * ∑_{v ∈ faceShell} rotFluxMajorant O D v = (1 / 2) * O`. -/
theorem faceShell_rotFlux_avg (O D : ℝ) :
    (1 / 8 : ℝ) * ∑ idx : Fin 4 × Bool, rotFluxMajorant O D (faceShellVec idx) =
      (1 / 2 : ℝ) * O := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, Fintype.sum_bool, rotFluxMajorant, faceShellVec, boolSign]
  norm_num
  ring

/-- The 16-site $B_4$-invariant **body-corner shell** `{(±1, ±1, ±1, ±1) / 2}` on `ℤ⁴`,
indexed by `Fin 4 → Bool`. -/
def cornerShellVec (s : Fin 4 → Bool) : Fin 4 → ℝ :=
  fun i => boolSign (s i) / 2

lemma cornerShellVec_unit (s : Fin 4 → Bool) :
    ∑ i : Fin 4, (cornerShellVec s i) ^ 2 = 1 := by
  simp only [cornerShellVec, Fin.sum_univ_four, div_pow, boolSign_sq]
  norm_num

/-- **Exact $B_4$ Corner-Shell Flux Average (`16` sites)**:
EVERY corner vector has `rotFluxMajorant O D v = O + (1 / 2) * D`, so the average over
all 16 body-corner lattice directions equals `O + (1 / 2) * D`. -/
theorem cornerShell_rotFlux_avg (O D : ℝ) :
    (1 / 16 : ℝ) * ∑ s : Fin 4 → Bool, rotFluxMajorant O D (cornerShellVec s) =
      O + (1 / 2 : ℝ) * D := by
  have hpt : ∀ s : Fin 4 → Bool, rotFluxMajorant O D (cornerShellVec s) = O + (1 / 2 : ℝ) * D := by
    intro s
    unfold rotFluxMajorant cornerShellVec
    have h01 : (boolSign (s 0) / 2) ^ 2 - (boolSign (s 1) / 2) ^ 2 = 0 := by
      rw [div_pow, div_pow, boolSign_sq, boolSign_sq, sub_self]
    have hprod : ∀ i j : Fin 4, |boolSign (s i) / 2 * (boolSign (s j) / 2)| = 1 / 4 := by
      intro i j
      rw [abs_mul, abs_div, abs_div, abs_boolSign, abs_boolSign]
      norm_num
    have h201 : |2 * (boolSign (s 0) / 2) * (boolSign (s 1) / 2)| = 1 / 2 := by
      rw [show 2 * (boolSign (s 0) / 2) * (boolSign (s 1) / 2) =
        2 * ((boolSign (s 0) / 2) * (boolSign (s 1) / 2)) by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hprod 0 1]
      norm_num
    rw [h01, abs_zero, zero_mul, zero_add, h201, hprod 0 2, hprod 1 2, hprod 0 3, hprod 1 3]
    ring
  simp_rw [hpt]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

/-- The 24-site $B_4$-invariant **edge-diagonal shell** `{(±1, ±1, 0, 0) / √2}` and its 6
coordinate-plane permutations on `ℤ⁴`, indexed by `Fin 6 × Bool × Bool`. -/
def edgeShellPair : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

def edgeShellVec (idx : Fin 6 × Bool × Bool) : Fin 4 → ℝ :=
  let p := edgeShellPair idx.1
  fun i =>
    if i = p.1 then boolSign idx.2.1 / Real.sqrt 2
    else if i = p.2 then boolSign idx.2.2 / Real.sqrt 2
    else 0

lemma edgeShellVec_unit (idx : Fin 6 × Bool × Bool) :
    ∑ i : Fin 4, (edgeShellVec idx i) ^ 2 = 1 := by
  rcases idx with ⟨k, b1, b2⟩
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases k <;> cases b1 <;> cases b2 <;>
    simp [edgeShellVec, edgeShellPair, boolSign, Fin.sum_univ_four, div_pow, hsq2] <;>
    norm_num

/-- **Exact $B_4$ Edge-Diagonal Shell Flux Average (`24` sites)**:
`(1 / 24) * ∑_{v ∈ edgeShell} rotFluxMajorant O D v = (4 * O + D) / 6`. -/
theorem edgeShell_rotFlux_avg (O D : ℝ) :
    (1 / 24 : ℝ) * ∑ idx : Fin 6 × Bool × Bool, rotFluxMajorant O D (edgeShellVec idx) =
      (4 * O + D) / 6 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq_p : ∀ a : Bool, (boolSign a / Real.sqrt 2) ^ 2 = 1 / 2 := fun a => by
    rw [div_pow, boolSign_sq, hsq2]
  have habs_p : ∀ a b : Bool, |boolSign a / Real.sqrt 2 * (boolSign b / Real.sqrt 2)| = 1 / 2 := by
    intro a b
    rw [abs_mul, abs_div, abs_div, abs_boolSign, abs_boolSign,
      abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    calc (1 / Real.sqrt 2) * (1 / Real.sqrt 2)
        = 1 / (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = 1 / 2 := by rw [hmul2]
  have h2_p : ∀ a b : Bool, |2 * (boolSign a / Real.sqrt 2) * (boolSign b / Real.sqrt 2)| = 1 := by
    intro a b
    rw [show 2 * (boolSign a / Real.sqrt 2) * (boolSign b / Real.sqrt 2) =
      2 * (boolSign a / Real.sqrt 2 * (boolSign b / Real.sqrt 2)) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), habs_p]
    norm_num
  have hpair_val : ∀ (k : Fin 6) (b1 b2 : Bool),
      rotFluxMajorant O D (edgeShellVec (k, b1, b2)) =
        match k with
        | 0 => D
        | 1 => O
        | 2 => O
        | 3 => O
        | 4 => O
        | 5 => 0 := by
    intro k b1 b2
    fin_cases k
    · change rotFluxMajorant O D (edgeShellVec (0, b1, b2)) = D
      unfold rotFluxMajorant edgeShellVec edgeShellPair
      simp only [↓reduceIte,
        show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
        show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 0 by decide,
        show (3 : Fin 4) ≠ 1 by decide,
        hsq_p, h2_p, sub_self, abs_zero, mul_zero, zero_mul, add_zero, zero_add, one_mul]
    · change rotFluxMajorant O D (edgeShellVec (1, b1, b2)) = O
      unfold rotFluxMajorant edgeShellVec edgeShellPair
      simp only [↓reduceIte,
        show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide,
        show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide,
        show (3 : Fin 4) ≠ 2 by decide,
        hsq_p, habs_p, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_zero, zero_mul,
        abs_zero, add_zero]
      norm_num; ring
    · change rotFluxMajorant O D (edgeShellVec (2, b1, b2)) = O
      unfold rotFluxMajorant edgeShellVec edgeShellPair
      simp only [↓reduceIte,
        show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 3 by decide,
        show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 3 by decide,
        show (3 : Fin 4) ≠ 0 by decide,
        hsq_p, habs_p, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_zero, zero_mul,
        abs_zero, add_zero, zero_add]
      norm_num; ring
    · change rotFluxMajorant O D (edgeShellVec (3, b1, b2)) = O
      unfold rotFluxMajorant edgeShellVec edgeShellPair
      simp only [↓reduceIte,
        show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide,
        show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide,
        show (3 : Fin 4) ≠ 2 by decide,
        hsq_p, habs_p, zero_pow (by decide : 2 ≠ 0), zero_sub, abs_neg, mul_zero, zero_mul,
        abs_zero, add_zero, zero_add]
      norm_num; ring
    · change rotFluxMajorant O D (edgeShellVec (4, b1, b2)) = O
      unfold rotFluxMajorant edgeShellVec edgeShellPair
      simp only [↓reduceIte,
        show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 3 by decide,
        show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
        show (3 : Fin 4) ≠ 1 by decide,
        hsq_p, habs_p, zero_pow (by decide : 2 ≠ 0), zero_sub, abs_neg, mul_zero, zero_mul,
        abs_zero, add_zero, zero_add]
      norm_num; ring
    · change rotFluxMajorant O D (edgeShellVec (5, b1, b2)) = 0
      unfold rotFluxMajorant edgeShellVec edgeShellPair
      simp only [↓reduceIte,
        show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
        show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
        show (3 : Fin 4) ≠ 2 by decide,
        zero_pow (by decide : 2 ≠ 0), sub_self, mul_zero, zero_mul, abs_zero, add_zero]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, hpair_val]
  simp only [Fin.sum_univ_six, Fintype.sum_bool]
  ring

/-- **General Weighted Discrete Unit-Shell Rotation-Flux Bound**:
for ANY finite weighted shell `(ι, v, w)` of unit vectors `v i ∈ S³` with nonnegative weights
`w i ≥ 0`, and ANY symmetric 4×4 tensor `T` in a real vector space `V` with a $B_4$-invariant
seminorm `z` bounded by `O = z(T₀₁) ≥ 0` and `D = z(D₀₁) ≥ 0`:
`∑ i, w i * z(T(v i, ω₁₂ (v i))) ≤ (∑ i, w i) * (2 * O + D)`. -/
theorem discrete_shell_rotFlux_bound {V : Type*} [AddCommGroup V] [Module ℝ V]
    {T : Fin 4 → Fin 4 → V} (hsymm : ∀ i j, T i j = T j i)
    {z : V → ℝ} (hz0 : z 0 = 0) (hzadd : ∀ x y, z (x + y) ≤ z x + z y)
    (hzsmul : ∀ (a : ℝ) (x : V), z (a • x) ≤ |a| * z x)
    (hB4_off : ∀ g : B4, z (g.actTensor T 0 1) = z (T 0 1))
    (hB4_diag : ∀ g : B4, z (tensorDiff (g.actTensor T) 0 1) = z (tensorDiff T 0 1))
    (hO : 0 ≤ z (T 0 1)) (hD : 0 ≤ z (tensorDiff T 0 1))
    {ι : Type*} [Fintype ι] (v : ι → Fin 4 → ℝ) (w : ι → ℝ)
    (hv : ∀ i, ∑ μ : Fin 4, (v i μ) ^ 2 = 1) (hw : ∀ i, 0 ≤ w i) :
    ∑ i : ι, w i * z (tensorBilin T (v i) (rotVec12 (v i))) ≤
      (∑ i : ι, w i) * (2 * z (T 0 1) + z (tensorDiff T 0 1)) := by
  have hcol := (B4_invariant_seminorm_collapse hsymm hz0 hzadd hzsmul hB4_off hB4_diag).2.2.2.2
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_left
    ((hcol (v i)).trans (rotFluxMajorant_le_two_O_add_D hO hD (hv i))) (hw i)

/-- **Discrete Integer-Scale Lattice Dyadic Tree Contraction (`Axis.SmallMean`)**:
generalizes `dyadic_tree_decay` and `tendsto_zero_of_contraction_lt_one` to integer lattice
scales `L_j = 2 * ℓ_lat * 8^j ∈ ℕ` with arbitrary discrete shell-splitting constant `K_lat > 0`.
Whenever the lattice base scale satisfies `u(2 * ℓ_lat) ≤ K_lat⁻¹ * b` (`0 ≤ b < 1`), the
discrete binary split obeys `u(2 * ℓ_lat * 8^{j+1}) ≤ K_lat * u(2 * ℓ_lat * 8^j)²`, and
discrete heat-padding obeys `u(L₂) ≤ (L₂ / L₁)^4 * u(L₁)` for `1 ≤ L₁ ≤ L₂`, the dyadic
sequence `k ↦ u(L₀ * 2^k)` decays super-exponentially to `0` and discharges `Axis.SmallMean`! -/
theorem discrete_lattice_dyadic_decay {u : ℕ → ℝ} {ℓ_lat L₀ : ℕ} {K_lat b : ℝ}
    (hℓ : 14 ≤ ℓ_lat) (hL₀ : 1 ≤ L₀) (hK : 0 < K_lat) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hnn : ∀ L : ℕ, 1 ≤ L → 0 ≤ u L)
    (hbase : u (2 * ℓ_lat) ≤ K_lat⁻¹ * b)
    (hstep : ∀ j : ℕ, u (2 * ℓ_lat * 8 ^ (j + 1)) ≤ K_lat * (u (2 * ℓ_lat * 8 ^ j)) ^ 2)
    (hpad : ∀ {L₁ L₂ : ℕ}, 1 ≤ L₁ → L₁ ≤ L₂ → u L₂ ≤ ((L₂ : ℝ) / (L₁ : ℝ)) ^ 4 * u L₁) :
    (∀ j : ℕ, u (2 * ℓ_lat * 8 ^ j) ≤ K_lat⁻¹ * b ^ (2 ^ j)) ∧
    Tendsto (fun k : ℕ => u (L₀ * 2 ^ k)) atTop (𝓝 0) ∧
    Axis.SmallMean (fun k : ℕ => u (L₀ * 2 ^ k)) := by
  have htree : ∀ j : ℕ, u (2 * ℓ_lat * 8 ^ j) ≤ K_lat⁻¹ * b ^ (2 ^ j) := by
    intro j
    induction j with
    | zero => simpa using hbase
    | succ j ih =>
      have hpos : 1 ≤ 2 * ℓ_lat * 8 ^ j := by
        have h8 : 1 ≤ 8 ^ j := Nat.one_le_pow j 8 (by decide)
        nlinarith
      have hu_nn : 0 ≤ u (2 * ℓ_lat * 8 ^ j) := hnn _ hpos
      have hsq := pow_le_pow_left₀ hu_nn ih 2
      have hmul := mul_le_mul_of_nonneg_left hsq hK.le
      have hpow : (b ^ (2 ^ j)) ^ 2 = b ^ (2 ^ (j + 1)) := by
        rw [← pow_mul, ← pow_succ]
      have hrew : K_lat * (K_lat⁻¹ * b ^ (2 ^ j)) ^ 2 = K_lat⁻¹ * b ^ (2 ^ (j + 1)) := by
        rw [mul_pow, hpow]
        field_simp [hK.ne']
      exact (hstep j).trans (hmul.trans hrew.le)
  have htend : Tendsto (fun k : ℕ => u (L₀ * 2 ^ k)) atTop (𝓝 0) := by
    have hpow_top : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    obtain ⟨k₀, hk₀⟩ := (hpow_top.eventually (eventually_ge_atTop (2 * (ℓ_lat : ℝ)))).exists
    have hbase_k₀ : 2 * ℓ_lat ≤ L₀ * 2 ^ k₀ := by
      have h2k : 2 * ℓ_lat ≤ 2 ^ k₀ := by exact_mod_cast hk₀
      calc 2 * ℓ_lat ≤ 2 ^ k₀ := h2k
        _ = 1 * 2 ^ k₀ := (one_mul _).symm
        _ ≤ L₀ * 2 ^ k₀ := Nat.mul_le_mul_right _ hL₀
    let C₀ : ℝ := 4 * ((L₀ * 2 ^ k₀ : ℕ) : ℝ) / ((2 * ℓ_lat : ℕ) : ℝ)
    let bound : ℕ → ℝ := fun k => C₀ ^ 4 * K_lat⁻¹ * b ^ (2 ^ ((k - k₀) / 3))
    have hexp_top : Tendsto (fun k : ℕ => 2 ^ ((k - k₀) / 3)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro N
      refine ⟨k₀ + 3 * N, fun k hk => ?_⟩
      exact le_trans (by omega : N ≤ (k - k₀) / 3) Nat.lt_two_pow_self.le
    have hbound_zero : Tendsto bound atTop (𝓝 0) := by
      have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1).comp hexp_top
      simpa [bound] using hp.const_mul (C₀ ^ 4 * K_lat⁻¹)
    refine squeeze_zero' (Eventually.of_forall fun k => hnn _ (by
      have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      nlinarith)) ?_ hbound_zero
    filter_upwards [eventually_ge_atTop k₀] with k hk
    let j : ℕ := (k - k₀) / 3
    have hj_le : 3 * j ≤ k - k₀ := Nat.mul_div_le (k - k₀) 3
    have hk_le : k - k₀ ≤ 3 * j + 2 := by omega
    have h8_nat : 8 ^ j = 2 ^ (3 * j) := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul]
    have hLj_le : 2 * ℓ_lat * 8 ^ j ≤ L₀ * 2 ^ k := by
      rw [h8_nat]
      have h2mono : 2 ^ (3 * j) ≤ 2 ^ (k - k₀) := Nat.pow_le_pow_right (by decide) hj_le
      have hsplit : 2 ^ k = 2 ^ k₀ * 2 ^ (k - k₀) := by
        rw [← pow_add, Nat.add_sub_of_le hk]
      rw [hsplit]
      calc
        2 * ℓ_lat * 2 ^ (3 * j)
            ≤ (L₀ * 2 ^ k₀) * 2 ^ (3 * j) := Nat.mul_le_mul_right _ hbase_k₀
        _ ≤ (L₀ * 2 ^ k₀) * 2 ^ (k - k₀) := Nat.mul_le_mul_left _ h2mono
        _ = L₀ * (2 ^ k₀ * 2 ^ (k - k₀)) := by ring
    have hLj_ge1 : 1 ≤ 2 * ℓ_lat * 8 ^ j := by
      have h8 : 1 ≤ 8 ^ j := Nat.one_le_pow j 8 (by decide)
      nlinarith
    have hLj_pos : (0 : ℝ) < ((2 * ℓ_lat * 8 ^ j : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 * ℓ_lat * 8 ^ j by omega)
    have hratio_le : ((L₀ * 2 ^ k : ℕ) : ℝ) / ((2 * ℓ_lat * 8 ^ j : ℕ) : ℝ) ≤ C₀ := by
      rw [div_le_iff₀ hLj_pos]
      have h2rem : 2 ^ (k - k₀) ≤ 4 * 2 ^ (3 * j) := by
        have h1 : 2 ^ (k - k₀) ≤ 2 ^ (3 * j + 2) := Nat.pow_le_pow_right (by decide) hk_le
        rw [pow_add] at h1
        linarith
      have hnat_le : L₀ * 2 ^ k ≤ 4 * (L₀ * 2 ^ k₀) * 8 ^ j := by
        have hsplit : 2 ^ k = 2 ^ k₀ * 2 ^ (k - k₀) := by
          rw [← pow_add, Nat.add_sub_of_le hk]
        rw [hsplit, h8_nat]
        calc
          L₀ * (2 ^ k₀ * 2 ^ (k - k₀)) = (L₀ * 2 ^ k₀) * 2 ^ (k - k₀) := by ring
          _ ≤ (L₀ * 2 ^ k₀) * (4 * 2 ^ (3 * j)) := Nat.mul_le_mul_left _ h2rem
          _ = 4 * (L₀ * 2 ^ k₀) * 2 ^ (3 * j) := by ring
      have hreal_le : ((L₀ * 2 ^ k : ℕ) : ℝ) ≤ 4 * ((L₀ * 2 ^ k₀ : ℕ) : ℝ) * (8 : ℝ) ^ j := by
        exact_mod_cast hnat_le
      have h2ℓ_ne : ((2 * ℓ_lat : ℕ) : ℝ) ≠ 0 := by positivity
      have hcast_prod : ((2 * ℓ_lat * 8 ^ j : ℕ) : ℝ) = ((2 * ℓ_lat : ℕ) : ℝ) * (8 : ℝ) ^ j := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hC0_eq : C₀ * ((2 * ℓ_lat * 8 ^ j : ℕ) : ℝ) =
          4 * ((L₀ * 2 ^ k₀ : ℕ) : ℝ) * (8 : ℝ) ^ j := by
        dsimp only [C₀]
        rw [hcast_prod]
        field_simp [h2ℓ_ne]
      linarith
    have hpow4 : (((L₀ * 2 ^ k : ℕ) : ℝ) / ((2 * ℓ_lat * 8 ^ j : ℕ) : ℝ)) ^ 4 ≤ C₀ ^ 4 :=
      pow_le_pow_left₀ (by positivity) hratio_le 4
    have hu_nn : 0 ≤ u (2 * ℓ_lat * 8 ^ j) := hnn _ hLj_ge1
    calc
      u (L₀ * 2 ^ k)
          ≤ (((L₀ * 2 ^ k : ℕ) : ℝ) / ((2 * ℓ_lat * 8 ^ j : ℕ) : ℝ)) ^ 4 * u (2 * ℓ_lat * 8 ^ j) :=
            hpad hLj_ge1 hLj_le
      _ ≤ C₀ ^ 4 * u (2 * ℓ_lat * 8 ^ j) := mul_le_mul_of_nonneg_right hpow4 hu_nn
      _ ≤ C₀ ^ 4 * (K_lat⁻¹ * b ^ (2 ^ j)) := mul_le_mul_of_nonneg_left (htree j) (by positivity)
      _ = bound k := by dsimp [bound, j]; ring
  have hsm : Axis.SmallMean (fun k : ℕ => u (L₀ * 2 ^ k)) :=
    smallMean_of_tendsto_zero (fun k => hnn _ (by
      have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      nlinarith)) htend
  exact ⟨htree, htend, hsm⟩

end YMMassGap.RotationShear
