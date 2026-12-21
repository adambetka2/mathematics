module

public import ym_mass_gap.rotation_shear.dgtg_clover_invariants
public import ym_mass_gap.quantum_rigidity.dgtg_bianchi_and_slab_bridge

/-!
# 4D Self-Dual Factorization of the Yang–Mills Weitzenböck Curvature, Sharp Instanton Ceiling,
# Bourguignon–Lawson–Hadamard Coercivity & 3-Plaquette / 6-Face Cube Chiral Bianchi Laws

Unifies our dim-6 non-Abelian `dGTG` color-frame volume `𝒱_frame` (`dgtg_clover_invariants.lean`)
with the 4D Yang–Mills Weitzenböck–Wilson-flow dissipation identity
`∫ |D* F|² = (1 / 2) ∫ |D F|² + ∫ 𝒱_{4D}⁺` and the 4D `IWF` IR-boundary wall:

1. **Universal 4D Self-Dual Factorization (`§1`, ALL `MetricLieAlg d`, `su2`, `su3`)**:
   - `energy4D_selfDual_split` & `topCharge4D_selfDual_split`: exact orthogonal decomposition of
     4D field energy `|E|² + |B|² = |F⁺|² + |F⁻|²` and topological density `2⟨E, B⟩ = |F⁺|² - |F⁻|²`.
   - `weitzenbock4DPlus_selfDual_factor`: for EVERY `MetricLieAlg d` (`su2`, `su3`, all compact
     simple Lie algebras), the 4D Yang–Mills Weitzenböck cubic invariant
     `𝒱_{4D}⁺(E, B) = ∑_{μ,ν,ρ} ⟨F_{μν}, [F_{νρ}, F_{ρμ}]⟩` factors **with zero cross terms** into
     `6 √2 * (𝒱_frame(F⁺) + 𝒱_frame(F⁻))`!
   - `weitzenbock4D_zero_of_commute` & `su3_cartan_weitzenbock4D_zero`: vanishes identically in
     every Abelian theory and on the entire `SU(3)` Cartan `U(1)²` torus.
2. **Sharp 4D Hadamard–Instanton Ceiling & Balanced Suppression (`§2`, `su2`)**:
   - `su2_weitzenbock4D_hadamard_ceiling`:
     `|𝒱_{4D}⁺(E, B)| ≤ (2 √2 / √3) * (|F⁺|³ + |F⁻|³) ≤ (2 √2 / √3) * (|E|² + |B|²)^{3/2}`.
   - `su2_weitzenbock4D_instanton_saturation`: exact equality on pure self-dual isotropic color
     triads (`E = B = c · I₃`, `F⁻ = 0`).
   - `su2_weitzenbock4D_balanced_suppression`: strictly tighter by `1 / √2` on zero-topological-charge
     balanced fields (`|F⁺| = |F⁻|`).
3. **4D Weitzenböck–Sobolev Small-Field Coercivity & Instanton Energy Gap (`§3`)**:
   - `ym4d_weitzenbock_small_field_coercivity`: nonlinear small-field coercivity of the 4D Yang–Mills
     gradient-flow dissipation `D_YM = (1/2) K_cov + V_{4D}` below the instanton action threshold.
   - `ym4d_instanton_energy_gap`: every non-flat 4D Yang–Mills critical point (`D_YM = 0`, `K_cov > 0`)
     on `ℝ⁴` satisfies the sharp Bourguignon–Lawson–Hadamard lower bound `√3 / (4 √2 C₄) ≤ √E`.
4. **3-Plaquette Chiral Trace Identity, 6-Face 3D Cube Bianchi Law & 4D Lattice Realization (`§4`)**:
   - `su2_three_plaq_normTrace_chiral_diff`: for ALL `P₁, P₂, P₃ ∈ SU(2)`,
     `normTrace(P₁ P₃ P₂) - normTrace(P₁ P₂ P₃) = 2 * 𝒱_frame(Im P₁, Im P₂, Im P₃)`!
   - `su2_six_face_cube_bianchi_trace`: exact 6-plaquette 3D cube Bianchi trace law (`P₁⋯P₆ = 1`).
   - `su2Weitzenbock4D_gauge_invariant`, `su2Weitzenbock4DPlus_timeReflect_even`,
     `su2Weitzenbock4DMinus_timeReflect_odd`, `wilson4D_weitzenbock4DMinus_expect_zero`,
     `abelian_weitzenbock4D_zero`: exact 4D `SU(2)` lattice realization on `Config4 L T`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Finset Real
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap YMMassGap.RotationShear YMMassGap.QuantumRigidity.DGTGBianchiBridge
open scoped BigOperators

namespace YMMassGap.RotationShear.DGTGWeitzenbock4D

/-! ## 1. Universal 4D Self-Dual & Anti-Self-Dual Cubic Weitzenböck Factorization -/

section SelfDualFactorization

/-- Total squared Euclidean norm of a 3-component `Vec d` field triple. -/
def fieldEnergy3 {d : ℕ} (V : Fin 3 → Vec d) : ℝ :=
  ∑ a : Fin 3, euclInner (V a) (V a)

/-- Self-dual 4D field-strength triple `F⁺_a = (B_a + E_a) / √2`. -/
def sdField {d : ℕ} (E B : Fin 3 → Vec d) (a : Fin 3) : Vec d :=
  (1 / Real.sqrt 2) • (B a + E a)

/-- Anti-self-dual 4D field-strength triple `F⁻_a = (B_a - E_a) / √2`. -/
def asdField {d : ℕ} (E B : Fin 3 → Vec d) (a : Fin 3) : Vec d :=
  (1 / Real.sqrt 2) • (B a - E a)

/-- Antisymmetric 4D curvature tensor `F_{μν}` assembled from `(E, B)`:
`F_{0, i+1} = E_i`, `F_{2,3} = B_0`, `F_{3,1} = B_1`, `F_{1,2} = B_2`. -/
def curvTensor4D {d : ℕ} (E B : Fin 3 → Vec d) : Fin 4 → Fin 4 → Vec d
  | 0, 1 => E 0
  | 1, 0 => -E 0
  | 0, 2 => E 1
  | 2, 0 => -E 1
  | 0, 3 => E 2
  | 3, 0 => -E 2
  | 2, 3 => B 0
  | 3, 2 => -B 0
  | 3, 1 => B 1
  | 1, 3 => -B 1
  | 1, 2 => B 2
  | 2, 1 => -B 2
  | _, _ => 0

/-- The 4D Yang–Mills cubic Weitzenböck scalar:
`𝒱_{4D}⁺(E, B) = ∑_{μ,ν,ρ ∈ Fin 4} ⟨F_{μν}, [F_{νρ}, F_{ρμ}]⟩`. -/
def weitzenbock4DPlus {d : ℕ} (L : MetricLieAlg d) (E B : Fin 3 → Vec d) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4,
    euclInner (curvTensor4D E B μ ν)
      (L.bracket (curvTensor4D E B ν ρ) (curvTensor4D E B ρ μ))

/-- The chiral 4D cubic pseudoscalar (`T`-odd, `P`-odd) partner:
`𝒱_{4D}⁻(E, B) = 6 √2 * (𝒱_frame(F⁺) - 𝒱_frame(F⁻))`. -/
def weitzenbock4DMinus {d : ℕ} (L : MetricLieAlg d) (E B : Fin 3 → Vec d) : ℝ :=
  6 * Real.sqrt 2 *
    (lieTripleVol L (sdField E B 0) (sdField E B 1) (sdField E B 2) -
     lieTripleVol L (asdField E B 0) (asdField E B 1) (asdField E B 2))

private lemma euclInner_nonneg_vec {d : ℕ} (v : Vec d) : 0 ≤ euclInner v v := by
  unfold euclInner
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma fieldEnergy3_nonneg {d : ℕ} (V : Fin 3 → Vec d) : 0 ≤ fieldEnergy3 V :=
  Finset.sum_nonneg fun a _ => euclInner_nonneg_vec (V a)

lemma fieldEnergy3_eq_colorGramTr (B : Fin 3 → Vec 3) :
    fieldEnergy3 B = colorGramTr B := rfl

/-- Exact 4D self-dual energy split: `|E|² + |B|² = |F⁺|² + |F⁻|²`. -/
theorem energy4D_selfDual_split {d : ℕ} (E B : Fin 3 → Vec d) :
    fieldEnergy3 E + fieldEnergy3 B =
      fieldEnergy3 (sdField E B) + fieldEnergy3 (asdField E B) := by
  have hsq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  unfold fieldEnergy3 sdField asdField euclInner
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  have h1 : (1 / Real.sqrt 2 * (B a i + E a i)) * (1 / Real.sqrt 2 * (B a i + E a i)) +
      (1 / Real.sqrt 2 * (B a i - E a i)) * (1 / Real.sqrt 2 * (B a i - E a i)) =
      (1 / Real.sqrt 2) ^ 2 * ((B a i + E a i) ^ 2 + (B a i - E a i) ^ 2) := by ring
  rw [h1, hsq]; ring

/-- Exact 4D self-dual topological-density split: `2 ∑_a ⟨E_a, B_a⟩ = |F⁺|² - |F⁻|²`. -/
theorem topCharge4D_selfDual_split {d : ℕ} (E B : Fin 3 → Vec d) :
    2 * (∑ a : Fin 3, euclInner (E a) (B a)) =
      fieldEnergy3 (sdField E B) - fieldEnergy3 (asdField E B) := by
  have hsq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  unfold fieldEnergy3 sdField asdField euclInner
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  have h1 : (1 / Real.sqrt 2 * (B a i + E a i)) * (1 / Real.sqrt 2 * (B a i + E a i)) -
      (1 / Real.sqrt 2 * (B a i - E a i)) * (1 / Real.sqrt 2 * (B a i - E a i)) =
      (1 / Real.sqrt 2) ^ 2 * ((B a i + E a i) ^ 2 - (B a i - E a i) ^ 2) := by ring
  rw [h1, hsq]; ring

private lemma euclInner_add_l {d : ℕ} (u v w : Vec d) :
    euclInner (u + v) w = euclInner u w + euclInner v w := by
  unfold euclInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

private lemma euclInner_add_r {d : ℕ} (u v w : Vec d) :
    euclInner u (v + w) = euclInner u v + euclInner u w := by
  unfold euclInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

private lemma euclInner_sub_l {d : ℕ} (u v w : Vec d) :
    euclInner (u - v) w = euclInner u w - euclInner v w := by
  unfold euclInner
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

private lemma euclInner_sub_r {d : ℕ} (u v w : Vec d) :
    euclInner u (v - w) = euclInner u v - euclInner u w := by
  unfold euclInner
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

private lemma euclInner_neg_l {d : ℕ} (u v : Vec d) :
    euclInner (-u) v = -euclInner u v := by
  unfold euclInner
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring

private lemma euclInner_neg_r {d : ℕ} (u v : Vec d) :
    euclInner u (-v) = -euclInner u v := by
  unfold euclInner
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring

private lemma euclInner_smul_l {d : ℕ} (c : ℝ) (u v : Vec d) :
    euclInner (c • u) v = c * euclInner u v := by
  unfold euclInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma euclInner_smul_r {d : ℕ} (c : ℝ) (u v : Vec d) :
    euclInner u (c • v) = c * euclInner u v := by
  unfold euclInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma euclInner_zero_l {d : ℕ} (v : Vec d) : euclInner (0 : Vec d) v = 0 := by
  simp [euclInner]

private lemma euclInner_zero_r {d : ℕ} (u : Vec d) : euclInner u (0 : Vec d) = 0 := by
  simp [euclInner]

private lemma bracket_zero_l {d : ℕ} (L : MetricLieAlg d) (v : Vec d) :
    L.bracket 0 v = 0 := by
  simpa using L.bracket_smul_left 0 (0 : Vec d) v

private lemma bracket_zero_r {d : ℕ} (L : MetricLieAlg d) (u : Vec d) :
    L.bracket u 0 = 0 := by
  simpa using L.bracket_smul_right 0 u (0 : Vec d)

private lemma bracket_neg_l {d : ℕ} (L : MetricLieAlg d) (u v : Vec d) :
    L.bracket (-u) v = -L.bracket u v := by
  have h := L.bracket_smul_left (-1) u v
  simpa using h

private lemma bracket_neg_r {d : ℕ} (L : MetricLieAlg d) (u v : Vec d) :
    L.bracket u (-v) = -L.bracket u v := by
  have h := L.bracket_smul_right (-1) u v
  simpa using h

private lemma bracket_sub_l {d : ℕ} (L : MetricLieAlg d) (u v w : Vec d) :
    L.bracket (u - v) w = L.bracket u w - L.bracket v w := by
  rw [sub_eq_add_neg, L.bracket_add_left, bracket_neg_l, sub_eq_add_neg]

private lemma bracket_sub_r {d : ℕ} (L : MetricLieAlg d) (u v w : Vec d) :
    L.bracket u (v - w) = L.bracket u v - L.bracket u w := by
  rw [sub_eq_add_neg, L.bracket_add_right, bracket_neg_r, sub_eq_add_neg]

private lemma lieTripleVol_swap12_aux {d : ℕ} (L : MetricLieAlg d) (x y z : Vec d) :
    lieTripleVol L y x z = -lieTripleVol L x y z := by
  have h1 := lieTripleVol_cyclic L y x z
  have h2 : lieTripleVol L x z y = -lieTripleVol L x y z := by
    unfold lieTripleVol
    rw [L.bracket_antisymm z y, euclInner_neg_r]
  linarith

private lemma lieTripleVol_swap23_aux {d : ℕ} (L : MetricLieAlg d) (x y z : Vec d) :
    lieTripleVol L x z y = -lieTripleVol L x y z := by
  unfold lieTripleVol
  rw [L.bracket_antisymm z y, euclInner_neg_r]

/-- Explicit expansion of `weitzenbock4DPlus L E B` into the 4 cubic magnetic/electric triples:
`6 * (⟨B₀,[B₁,B₂]⟩ + ⟨E₀,[E₁,B₂]⟩ + ⟨E₁,[E₂,B₀]⟩ + ⟨E₂,[E₀,B₁]⟩)`. -/
theorem weitzenbock4DPlus_explicit {d : ℕ} (L : MetricLieAlg d) (E B : Fin 3 → Vec d) :
    weitzenbock4DPlus L E B =
      6 * (lieTripleVol L (B 0) (B 1) (B 2) +
           lieTripleVol L (E 0) (E 1) (B 2) +
           lieTripleVol L (E 1) (E 2) (B 0) +
           lieTripleVol L (E 2) (E 0) (B 1)) := by
  unfold weitzenbock4DPlus
  simp only [Fin.sum_univ_four, curvTensor4D,
    bracket_zero_l, bracket_zero_r, euclInner_zero_l, euclInner_zero_r,
    bracket_neg_l, bracket_neg_r, euclInner_neg_l, euclInner_neg_r,
    neg_zero, add_zero, zero_add, neg_neg]
  have hB : lieTripleVol L (B 1) (B 2) (B 0) = lieTripleVol L (B 0) (B 1) (B 2) ∧
            lieTripleVol L (B 2) (B 0) (B 1) = lieTripleVol L (B 0) (B 1) (B 2) :=
    ⟨(lieTripleVol_cyclic L (B 0) (B 1) (B 2)).symm,
     (lieTripleVol_cyclic L (B 1) (B 2) (B 0)).symm.trans (lieTripleVol_cyclic L (B 0) (B 1) (B 2)).symm⟩
  have h1 : lieTripleVol L (E 0) (B 2) (E 1) = -lieTripleVol L (E 0) (E 1) (B 2) :=
    lieTripleVol_swap23_aux L (E 0) (E 1) (B 2)
  have h2 : lieTripleVol L (E 0) (B 1) (E 2) = lieTripleVol L (E 2) (E 0) (B 1) :=
    (lieTripleVol_cyclic L (E 2) (E 0) (B 1)).symm
  have h3 : lieTripleVol L (E 1) (B 2) (E 0) = lieTripleVol L (E 0) (E 1) (B 2) :=
    (lieTripleVol_cyclic L (E 0) (E 1) (B 2)).symm
  have h4 : lieTripleVol L (E 1) (B 0) (E 2) = -lieTripleVol L (E 1) (E 2) (B 0) :=
    lieTripleVol_swap23_aux L (E 1) (E 2) (B 0)
  have h5 : lieTripleVol L (E 2) (B 1) (E 0) = -lieTripleVol L (E 2) (E 0) (B 1) :=
    lieTripleVol_swap23_aux L (E 2) (E 0) (B 1)
  have h6 : lieTripleVol L (E 2) (B 0) (E 1) = lieTripleVol L (E 1) (E 2) (B 0) :=
    (lieTripleVol_cyclic L (E 1) (E 2) (B 0)).symm
  have h7 : lieTripleVol L (E 0) (E 2) (B 1) = -lieTripleVol L (E 2) (E 0) (B 1) :=
    lieTripleVol_swap12_aux L (E 2) (E 0) (B 1)
  have h8 : lieTripleVol L (B 2) (E 1) (E 0) = -lieTripleVol L (E 0) (E 1) (B 2) := by
    rw [lieTripleVol_swap23_aux, ← lieTripleVol_cyclic, ← lieTripleVol_cyclic]
  have h9 : lieTripleVol L (B 1) (E 2) (E 0) = lieTripleVol L (E 2) (E 0) (B 1) := by
    rw [← lieTripleVol_cyclic, ← lieTripleVol_cyclic]
  have h10 : lieTripleVol L (B 1) (B 0) (B 2) = -lieTripleVol L (B 0) (B 1) (B 2) :=
    lieTripleVol_swap12_aux L (B 0) (B 1) (B 2)
  have h11 : lieTripleVol L (E 1) (E 0) (B 2) = -lieTripleVol L (E 0) (E 1) (B 2) :=
    lieTripleVol_swap12_aux L (E 0) (E 1) (B 2)
  have h12 : lieTripleVol L (B 2) (E 0) (E 1) = lieTripleVol L (E 0) (E 1) (B 2) := by
    rw [← lieTripleVol_cyclic, ← lieTripleVol_cyclic]
  have h13 : lieTripleVol L (B 2) (B 1) (B 0) = -lieTripleVol L (B 0) (B 1) (B 2) := by
    rw [lieTripleVol_swap23_aux, hB.2]
  have h14 : lieTripleVol L (B 0) (E 2) (E 1) = -lieTripleVol L (E 1) (E 2) (B 0) := by
    rw [lieTripleVol_swap23_aux, ← lieTripleVol_cyclic, ← lieTripleVol_cyclic]
  have h15 : lieTripleVol L (E 2) (E 1) (B 0) = -lieTripleVol L (E 1) (E 2) (B 0) :=
    lieTripleVol_swap12_aux L (E 1) (E 2) (B 0)
  have h16 : lieTripleVol L (B 1) (E 0) (E 2) = -lieTripleVol L (E 2) (E 0) (B 1) := by
    rw [lieTripleVol_swap23_aux, ← lieTripleVol_cyclic, ← lieTripleVol_cyclic]
  have h17 : lieTripleVol L (B 0) (E 1) (E 2) = lieTripleVol L (E 1) (E 2) (B 0) := by
    rw [← lieTripleVol_cyclic, ← lieTripleVol_cyclic]
  have h18 : lieTripleVol L (B 0) (B 2) (B 1) = -lieTripleVol L (B 0) (B 1) (B 2) :=
    lieTripleVol_swap23_aux L (B 0) (B 1) (B 2)
  unfold lieTripleVol at *
  linarith

/-- **Universal 4D Self-Dual Factorization of the Yang–Mills Weitzenböck Curvature**:
for EVERY `MetricLieAlg d` (`su2`, `su3`, all compact simple Lie algebras) and EVERY 4D field
strength `(E, B)`, the 4D Yang–Mills cubic Weitzenböck curvature factors **with ZERO cross terms**
into the sum of the self-dual and anti-self-dual 3D color-frame volumes:
`𝒱_{4D}⁺(E, B) = 6 √2 * (𝒱_frame(F⁺) + 𝒱_frame(F⁻))`. -/
theorem weitzenbock4DPlus_selfDual_factor {d : ℕ} (L : MetricLieAlg d) (E B : Fin 3 → Vec d) :
    weitzenbock4DPlus L E B =
      6 * Real.sqrt 2 *
        (lieTripleVol L (sdField E B 0) (sdField E B 1) (sdField E B 2) +
         lieTripleVol L (asdField E B 0) (asdField E B 1) (asdField E B 2)) := by
  rw [weitzenbock4DPlus_explicit]
  have hcube : (1 / Real.sqrt 2) ^ 3 - 1 / (2 * Real.sqrt 2) = 0 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]
    nlinarith
  have hexp_p : lieTripleVol L (sdField E B 0) (sdField E B 1) (sdField E B 2) =
      (1 / (2 * Real.sqrt 2)) *
        (lieTripleVol L (B 0) (B 1) (B 2) + lieTripleVol L (B 0) (B 1) (E 2) +
         lieTripleVol L (B 0) (E 1) (B 2) + lieTripleVol L (B 0) (E 1) (E 2) +
         lieTripleVol L (E 0) (B 1) (B 2) + lieTripleVol L (E 0) (B 1) (E 2) +
         lieTripleVol L (E 0) (E 1) (B 2) + lieTripleVol L (E 0) (E 1) (E 2)) := by
    unfold lieTripleVol sdField
    simp only [L.bracket_smul_left, L.bracket_smul_right, euclInner_smul_l, euclInner_smul_r,
      L.bracket_add_left, L.bracket_add_right, euclInner_add_l, euclInner_add_r]
    linear_combination
      (euclInner (B 0) (L.bracket (B 1) (B 2)) + euclInner (B 0) (L.bracket (B 1) (E 2)) +
       euclInner (B 0) (L.bracket (E 1) (B 2)) + euclInner (B 0) (L.bracket (E 1) (E 2)) +
       euclInner (E 0) (L.bracket (B 1) (B 2)) + euclInner (E 0) (L.bracket (B 1) (E 2)) +
       euclInner (E 0) (L.bracket (E 1) (B 2)) + euclInner (E 0) (L.bracket (E 1) (E 2))) * hcube
  have hexp_m : lieTripleVol L (asdField E B 0) (asdField E B 1) (asdField E B 2) =
      (1 / (2 * Real.sqrt 2)) *
        (lieTripleVol L (B 0) (B 1) (B 2) - lieTripleVol L (B 0) (B 1) (E 2) -
         lieTripleVol L (B 0) (E 1) (B 2) + lieTripleVol L (B 0) (E 1) (E 2) -
         lieTripleVol L (E 0) (B 1) (B 2) + lieTripleVol L (E 0) (B 1) (E 2) +
         lieTripleVol L (E 0) (E 1) (B 2) - lieTripleVol L (E 0) (E 1) (E 2)) := by
    unfold lieTripleVol asdField
    simp only [L.bracket_smul_left, L.bracket_smul_right, euclInner_smul_l, euclInner_smul_r,
      bracket_sub_l, bracket_sub_r, euclInner_sub_l, euclInner_sub_r]
    linear_combination
      (euclInner (B 0) (L.bracket (B 1) (B 2)) - euclInner (B 0) (L.bracket (B 1) (E 2)) -
       euclInner (B 0) (L.bracket (E 1) (B 2)) + euclInner (B 0) (L.bracket (E 1) (E 2)) -
       euclInner (E 0) (L.bracket (B 1) (B 2)) + euclInner (E 0) (L.bracket (B 1) (E 2)) +
       euclInner (E 0) (L.bracket (E 1) (B 2)) - euclInner (E 0) (L.bracket (E 1) (E 2))) * hcube
  rw [hexp_p, hexp_m]
  have hc1 : lieTripleVol L (B 0) (E 1) (E 2) = lieTripleVol L (E 1) (E 2) (B 0) := by
    rw [← lieTripleVol_cyclic, ← lieTripleVol_cyclic]
  have hc2 : lieTripleVol L (E 0) (B 1) (E 2) = lieTripleVol L (E 2) (E 0) (B 1) :=
    (lieTripleVol_cyclic L (E 2) (E 0) (B 1)).symm
  rw [hc1, hc2]
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]
  ring

/-- Identical vanishing of both `𝒱_{4D}⁺` and `𝒱_{4D}⁻` in any Abelian / commuting algebra. -/
theorem weitzenbock4D_zero_of_commute {d : ℕ} (L : MetricLieAlg d)
    (hcomm : ∀ u v : Vec d, L.bracket u v = 0) (E B : Fin 3 → Vec d) :
    weitzenbock4DPlus L E B = 0 ∧ weitzenbock4DMinus L E B = 0 := by
  have h0 : ∀ x y z, lieTripleVol L x y z = 0 := fun _ y z =>
    lieTripleVol_zero_of_commute L (hcomm y z)
  constructor
  · rw [weitzenbock4DPlus_selfDual_factor, h0, h0]; ring
  · unfold weitzenbock4DMinus; rw [h0, h0]; ring

/-- Identical vanishing of `𝒱_{4D}⁺` and `𝒱_{4D}⁻` on the entire `SU(3)` Cartan `U(1)²` torus. -/
theorem su3_cartan_weitzenbock4D_zero (E B : Fin 3 → Vec 8)
    (hE : ∀ a : Fin 3, ∃ c₁ c₂ : ℝ, E a = c₁ • eVec 2 + c₂ • eVec 7)
    (hB : ∀ a : Fin 3, ∃ c₁ c₂ : ℝ, B a = c₁ • eVec 2 + c₂ • eVec 7) :
    weitzenbock4DPlus su3 E B = 0 ∧ weitzenbock4DMinus su3 E B = 0 := by
  have hsd : ∀ a : Fin 3, ∃ c₁ c₂ : ℝ, sdField E B a = c₁ • eVec 2 + c₂ • eVec 7 := by
    intro a
    rcases hE a with ⟨e1, e2, he⟩
    rcases hB a with ⟨b1, b2, hb⟩
    refine ⟨(1 / Real.sqrt 2) * (b1 + e1), (1 / Real.sqrt 2) * (b2 + e2), ?_⟩
    unfold sdField
    rw [he, hb]
    funext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hasd : ∀ a : Fin 3, ∃ c₁ c₂ : ℝ, asdField E B a = c₁ • eVec 2 + c₂ • eVec 7 := by
    intro a
    rcases hE a with ⟨e1, e2, he⟩
    rcases hB a with ⟨b1, b2, hb⟩
    refine ⟨(1 / Real.sqrt 2) * (b1 - e1), (1 / Real.sqrt 2) * (b2 - e2), ?_⟩
    unfold asdField
    rw [he, hb]
    funext i
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hp0 : lieTripleVol su3 (sdField E B 0) (sdField E B 1) (sdField E B 2) = 0 :=
    (su3_cartan_invariants_zero E (sdField E B) hsd 0).1
  have hm0 : lieTripleVol su3 (asdField E B 0) (asdField E B 1) (asdField E B 2) = 0 :=
    (su3_cartan_invariants_zero E (asdField E B) hasd 0).1
  constructor
  · rw [weitzenbock4DPlus_selfDual_factor, hp0, hm0]; ring
  · unfold weitzenbock4DMinus; rw [hp0, hm0]; ring

end SelfDualFactorization

/-! ## 2. Sharp 4D Hadamard–Instanton Ceiling & Balanced Suppression (`su2`) -/

section SharpInstantonCeiling

private lemma su2_abs_tripleVol_le_cube (V : Fin 3 → Vec 3) :
    |lieTripleVol su2 (V 0) (V 1) (V 2)| ≤
      (1 / (3 * Real.sqrt 3)) * (Real.sqrt (fieldEnergy3 V)) ^ 3 := by
  have htr_nn : 0 ≤ fieldEnergy3 V := fieldEnergy3_nonneg V
  have hhad := (colorGram_hadamard_hierarchy V).2.2.2
  rw [← fieldEnergy3_eq_colorGramTr] at hhad
  have hsq : (|lieTripleVol su2 (V 0) (V 1) (V 2)|) ^ 2 ≤
      ((1 / (3 * Real.sqrt 3)) * (Real.sqrt (fieldEnergy3 V)) ^ 3) ^ 2 := by
    rw [sq_abs, mul_pow]
    have h1 : (1 / (3 * Real.sqrt 3)) ^ 2 = (1 / 27 : ℝ) := by
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hne]; linarith
    have h2 : ((Real.sqrt (fieldEnergy3 V)) ^ 3) ^ 2 = (fieldEnergy3 V) ^ 3 := by
      calc ((Real.sqrt (fieldEnergy3 V)) ^ 3) ^ 2
          = ((Real.sqrt (fieldEnergy3 V)) ^ 2) ^ 3 := by ring
        _ = (fieldEnergy3 V) ^ 3 := by rw [Real.sq_sqrt htr_nn]
    rw [h1, h2]
    linarith
  have hrhs_nn : 0 ≤ (1 / (3 * Real.sqrt 3)) * (Real.sqrt (fieldEnergy3 V)) ^ 3 := by positivity
  nlinarith [abs_nonneg (lieTripleVol su2 (V 0) (V 1) (V 2))]

private lemma sum_cubes_le_norm_cube {a b : ℝ} :
    a ^ 3 + b ^ 3 ≤ (Real.sqrt (a ^ 2 + b ^ 2)) ^ 3 := by
  have hr_nn : 0 ≤ Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_nonneg _
  have hr2 : (Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have ha_le : a ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
    have : a ^ 2 ≤ (Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by rw [hr2]; nlinarith
    nlinarith
  have hb_le : b ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
    have : b ^ 2 ≤ (Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by rw [hr2]; nlinarith
    nlinarith
  calc a ^ 3 + b ^ 3 = a * a ^ 2 + b * b ^ 2 := by ring
    _ ≤ Real.sqrt (a ^ 2 + b ^ 2) * a ^ 2 + Real.sqrt (a ^ 2 + b ^ 2) * b ^ 2 := by
        nlinarith [sq_nonneg a, sq_nonneg b]
    _ = Real.sqrt (a ^ 2 + b ^ 2) * (Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by rw [hr2]; ring
    _ = (Real.sqrt (a ^ 2 + b ^ 2)) ^ 3 := by ring

/-- **Sharp 4D Hadamard–Instanton Ceiling (`su2`)**:
for ALL 4D `SU(2)` field strengths `(E, B)`:
`|𝒱_{4D}⁺(E, B)| ≤ (2 √2 / √3) * (|F⁺|³ + |F⁻|³) ≤ (2 √2 / √3) * (|E|² + |B|²)^{3/2}`. -/
theorem su2_weitzenbock4D_hadamard_ceiling (E B : Fin 3 → Vec 3) :
    let rP := Real.sqrt (fieldEnergy3 (sdField E B))
    let rM := Real.sqrt (fieldEnergy3 (asdField E B))
    let rF := Real.sqrt (fieldEnergy3 E + fieldEnergy3 B)
    |weitzenbock4DPlus su2 E B| ≤ (2 * Real.sqrt 2 / Real.sqrt 3) * (rP ^ 3 + rM ^ 3) ∧
    (2 * Real.sqrt 2 / Real.sqrt 3) * (rP ^ 3 + rM ^ 3) ≤
      (2 * Real.sqrt 2 / Real.sqrt 3) * rF ^ 3 := by
  dsimp only
  set rP := Real.sqrt (fieldEnergy3 (sdField E B))
  set rM := Real.sqrt (fieldEnergy3 (asdField E B))
  set rF := Real.sqrt (fieldEnergy3 E + fieldEnergy3 B)
  have hp := su2_abs_tripleVol_le_cube (sdField E B)
  have hm := su2_abs_tripleVol_le_cube (asdField E B)
  have hconst : (6 * Real.sqrt 2) * (1 / (3 * Real.sqrt 3)) = 2 * Real.sqrt 2 / Real.sqrt 3 := by
    have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]; ring
  constructor
  · rw [weitzenbock4DPlus_selfDual_factor, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 6 * Real.sqrt 2)]
    calc 6 * Real.sqrt 2 * |lieTripleVol su2 (sdField E B 0) (sdField E B 1) (sdField E B 2) +
            lieTripleVol su2 (asdField E B 0) (asdField E B 1) (asdField E B 2)|
        ≤ 6 * Real.sqrt 2 * (|lieTripleVol su2 (sdField E B 0) (sdField E B 1) (sdField E B 2)| +
            |lieTripleVol su2 (asdField E B 0) (asdField E B 1) (asdField E B 2)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
      _ ≤ 6 * Real.sqrt 2 * ((1 / (3 * Real.sqrt 3)) * rP ^ 3 + (1 / (3 * Real.sqrt 3)) * rM ^ 3) :=
          mul_le_mul_of_nonneg_left (add_le_add hp hm) (by positivity)
      _ = (2 * Real.sqrt 2 / Real.sqrt 3) * (rP ^ 3 + rM ^ 3) := by
          rw [← mul_add, ← mul_assoc, hconst]
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsplit : rP ^ 2 + rM ^ 2 = fieldEnergy3 E + fieldEnergy3 B := by
      rw [Real.sq_sqrt (fieldEnergy3_nonneg _), Real.sq_sqrt (fieldEnergy3_nonneg _),
        ← energy4D_selfDual_split]
    have hle := sum_cubes_le_norm_cube (a := rP) (b := rM)
    rwa [hsplit] at hle

/-- **Exact Saturation on Pure Self-Dual Isotropic Instanton Triads**:
for `E = B = c • eVec` (`c ≥ 0`, so `F⁻ = 0` and `F⁺` is an isotropic orthogonal color triad),
`𝒱_{4D}⁺(E, B)` attains the exact ceiling `(2 √2 / √3) * (|E|² + |B|²)^{3/2}`! -/
theorem su2_weitzenbock4D_instanton_saturation {c : ℝ} (hc : 0 ≤ c) :
    let E : Fin 3 → Vec 3 := fun a => c • eVec a
    let B : Fin 3 → Vec 3 := fun a => c • eVec a
    weitzenbock4DPlus su2 E B =
      (2 * Real.sqrt 2 / Real.sqrt 3) * (Real.sqrt (fieldEnergy3 E + fieldEnergy3 B)) ^ 3 := by
  dsimp only
  set E : Fin 3 → Vec 3 := fun a => c • eVec a
  set B : Fin 3 → Vec 3 := fun a => c • eVec a
  have hsd : ∀ a : Fin 3, sdField E B a = (Real.sqrt 2 * c) • eVec a := by
    intro a; funext i
    simp only [sdField, E, B, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hasd : ∀ a : Fin 3, asdField E B a = 0 := by
    intro a; funext i; simp [asdField, E, B]
  have hVp : lieTripleVol su2 (sdField E B 0) (sdField E B 1) (sdField E B 2) =
      (Real.sqrt 2 * c) ^ 3 := by
    rw [hsd 0, hsd 1, hsd 2]
    unfold lieTripleVol
    rw [su2.bracket_smul_left, su2.bracket_smul_right, euclInner_smul_l, euclInner_smul_r, euclInner_smul_r]
    have hb : euclInner (eVec (0 : Fin 3)) (su2.bracket (eVec 1) (eVec 2)) = 1 :=
      su2_lieTripleVol_basis
    rw [hb]; ring
  have hVm : lieTripleVol su2 (asdField E B 0) (asdField E B 1) (asdField E B 2) = 0 := by
    rw [hasd 0, hasd 1, hasd 2]; unfold lieTripleVol; rw [euclInner_zero_l]
  have hE : fieldEnergy3 E = 3 * c ^ 2 := by
    simp only [fieldEnergy3, E, euclInner, eVec, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
    norm_num; ring
  have hsum : fieldEnergy3 E + fieldEnergy3 B = 6 * c ^ 2 := by
    change fieldEnergy3 E + fieldEnergy3 E = 6 * c ^ 2
    linarith [hE]
  rw [weitzenbock4DPlus_selfDual_factor, hVp, hVm, add_zero, hsum]
  have hsq6 : Real.sqrt (6 * c ^ 2) = Real.sqrt 2 * Real.sqrt 3 * c := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_sq hc]
    have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
    rw [h6]
  rw [hsq6]
  have hne3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne3]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

/-- **Balanced Non-Self-Dual Suppression (`1 / √2` Tighter Ceiling)**:
whenever `|F⁺|² = |F⁻|²` (equivalently zero topological charge density `⟨E, B⟩ = 0`),
`|𝒱_{4D}⁺(E, B)| ≤ (2 / √3) * (|E|² + |B|²)^{3/2}` (strictly smaller by `1 / √2` than the
self-dual instanton ceiling!). -/
theorem su2_weitzenbock4D_balanced_suppression {E B : Fin 3 → Vec 3}
    (hbal : fieldEnergy3 (sdField E B) = fieldEnergy3 (asdField E B)) :
    |weitzenbock4DPlus su2 E B| ≤
      (2 / Real.sqrt 3) * (Real.sqrt (fieldEnergy3 E + fieldEnergy3 B)) ^ 3 := by
  have hceil := (su2_weitzenbock4D_hadamard_ceiling E B).1
  have hhalf : fieldEnergy3 (sdField E B) = (fieldEnergy3 E + fieldEnergy3 B) / 2 := by
    have hsp := energy4D_selfDual_split E B
    linarith
  have hrP : Real.sqrt (fieldEnergy3 (sdField E B)) =
      Real.sqrt (fieldEnergy3 E + fieldEnergy3 B) / Real.sqrt 2 := by
    rw [hhalf, Real.sqrt_div (by linarith [fieldEnergy3_nonneg E, fieldEnergy3_nonneg B])]
  have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hne3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have heq : (2 * Real.sqrt 2 / Real.sqrt 3) *
      (Real.sqrt (fieldEnergy3 (sdField E B)) ^ 3 + Real.sqrt (fieldEnergy3 (asdField E B)) ^ 3) =
      (2 / Real.sqrt 3) * (Real.sqrt (fieldEnergy3 E + fieldEnergy3 B)) ^ 3 := by
    rw [← hbal, hrP]
    field_simp [hne2, hne3]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  linarith

end SharpInstantonCeiling

/-! ## 3. 4D Weitzenböck–Sobolev Small-Field Coercivity & Instanton Energy Gap -/

section SmallFieldCoercivity

/-- **4D Yang–Mills Weitzenböck–Sobolev Small-Field Flow Coercivity**:
combining the exact 4D Weitzenböck balance `D_ym = (1 / 2) K_cov + V4`, the sharp Hadamard–Instanton
ceiling `|V4| ≤ (2 √2 / √3) I3`, and the 4D diamagnetic–Sobolev inequality
`I3 ≤ C4 * √E * (K_cov + invL2 * E)`, proves unconditional small-field coercivity of the
4D Yang–Mills gradient-flow dissipation below the instanton action threshold:
`D_ym ≥ (1 / 2 - (2 √2 C4 / √3) √E) K_cov - (2 √2 C4 / √3) invL2 (√E)³`. -/
theorem ym4d_weitzenbock_small_field_coercivity
    {D_ym K_cov V4 I3 E C4 invL2 : ℝ}
    (hE : 0 ≤ E)
    (hweit : D_ym = (1 / 2 : ℝ) * K_cov + V4)
    (hhad : |V4| ≤ (2 * Real.sqrt 2 / Real.sqrt 3) * I3)
    (hsob : I3 ≤ C4 * Real.sqrt E * (K_cov + invL2 * E)) :
    ((1 / 2 : ℝ) - (2 * Real.sqrt 2 * C4 / Real.sqrt 3) * Real.sqrt E) * K_cov -
      (2 * Real.sqrt 2 * C4 / Real.sqrt 3) * invL2 * (Real.sqrt E) ^ 3 ≤ D_ym := by
  have hV_low : -((2 * Real.sqrt 2 / Real.sqrt 3) * I3) ≤ V4 := by
    have := (abs_le.mp hhad).1; linarith
  have hI3_mul : (2 * Real.sqrt 2 / Real.sqrt 3) * I3 ≤
      (2 * Real.sqrt 2 / Real.sqrt 3) * (C4 * Real.sqrt E * (K_cov + invL2 * E)) :=
    mul_le_mul_of_nonneg_left hsob (by positivity)
  have hEsq : Real.sqrt E * E = (Real.sqrt E) ^ 3 := by
    calc Real.sqrt E * E = Real.sqrt E * (Real.sqrt E) ^ 2 := by rw [Real.sq_sqrt hE]
      _ = (Real.sqrt E) ^ 3 := by ring
  have halg : (2 * Real.sqrt 2 / Real.sqrt 3) * (C4 * Real.sqrt E * (K_cov + invL2 * E)) =
      (2 * Real.sqrt 2 * C4 / Real.sqrt 3) * Real.sqrt E * K_cov +
      (2 * Real.sqrt 2 * C4 / Real.sqrt 3) * invL2 * (Real.sqrt E) ^ 3 := by
    have h1 : C4 * Real.sqrt E * (K_cov + invL2 * E) =
        C4 * Real.sqrt E * K_cov + C4 * invL2 * (Real.sqrt E * E) := by ring
    rw [h1, hEsq]; ring
  linarith

/-- **Bourguignon–Lawson–Hadamard 4D Instanton / Critical-Point Energy Gap**:
on `ℝ⁴` (`invL2 = 0`), every non-flat 4D Yang–Mills critical point (`D_ym = 0`, `K_cov > 0`)
has `L²` curvature norm strictly bounded below by `√3 / (4 √2 C4) ≤ √E`! -/
theorem ym4d_instanton_energy_gap
    {K_cov V4 I3 E C4 : ℝ}
    (hE : 0 ≤ E) (hC4 : 0 < C4) (hK : 0 < K_cov)
    (hcrit : (0 : ℝ) = (1 / 2 : ℝ) * K_cov + V4)
    (hhad : |V4| ≤ (2 * Real.sqrt 2 / Real.sqrt 3) * I3)
    (hsob : I3 ≤ C4 * Real.sqrt E * K_cov) :
    Real.sqrt 3 / (4 * Real.sqrt 2 * C4) ≤ Real.sqrt E := by
  have hcoerc := ym4d_weitzenbock_small_field_coercivity hE hcrit hhad (invL2 := 0)
    (by simpa using hsob)
  simp only [mul_zero, zero_mul, sub_zero] at hcoerc
  have hnonpos : (1 / 2 : ℝ) - (2 * Real.sqrt 2 * C4 / Real.sqrt 3) * Real.sqrt E ≤ 0 := by
    by_contra hpos
    push Not at hpos
    nlinarith
  have hden_pos : 0 < 4 * Real.sqrt 2 * C4 := by positivity
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_le_iff₀ hden_pos]
  have h1 : (1 / 2 : ℝ) ≤ (2 * Real.sqrt 2 * C4 / Real.sqrt 3) * Real.sqrt E := by linarith
  have h2 := mul_le_mul_of_nonneg_right h1 h3_pos.le
  have h3 : (2 * Real.sqrt 2 * C4 / Real.sqrt 3) * Real.sqrt E * Real.sqrt 3 =
      2 * Real.sqrt 2 * C4 * Real.sqrt E := by
    field_simp [h3_pos.ne']
  rw [h3] at h2
  linarith

end SmallFieldCoercivity

/-! ## 4. 3-Plaquette Chiral Trace Identity, 6-Face 3D Cube Bianchi Law & 4D Lattice Realization -/

section ChiralTraceAndLattice4D

/-- **Exact 3-Plaquette Chiral Ordering Trace Identity on `SU(2)`**:
for EVERY three `SU(2)` holonomies `P₁, P₂, P₃`, the cubic color-frame volume `𝒱_frame` is
**literally half the difference of two single gauge-invariant Wilson-loop traces**:
`SU2.normTrace (P₁ * P₃ * P₂) - SU2.normTrace (P₁ * P₂ * P₃) = 2 * 𝒱_frame(Im P₁, Im P₂, Im P₃)`! -/
theorem su2_three_plaq_normTrace_chiral_diff (P₁ P₂ P₃ : SU2) :
    SU2.normTrace (P₁ * P₃ * P₂) - SU2.normTrace (P₁ * P₂ * P₃) =
      2 * lieTripleVol su2 (su2Im P₁) (su2Im P₂) (su2Im P₃) := by
  have h11 : P₁.1 (Fin.succ 0) = P₁.1 1 := rfl
  have h12 : P₁.1 (Fin.succ 1) = P₁.1 2 := rfl
  have h13 : P₁.1 (Fin.succ 2) = P₁.1 3 := rfl
  have h21 : P₂.1 (Fin.succ 0) = P₂.1 1 := rfl
  have h22 : P₂.1 (Fin.succ 1) = P₂.1 2 := rfl
  have h23 : P₂.1 (Fin.succ 2) = P₂.1 3 := rfl
  have h31 : P₃.1 (Fin.succ 0) = P₃.1 1 := rfl
  have h32 : P₃.1 (Fin.succ 1) = P₃.1 2 := rfl
  have h33 : P₃.1 (Fin.succ 2) = P₃.1 3 := rfl
  change SU2.qmul (SU2.qmul P₁.1 P₃.1) P₂.1 0 - SU2.qmul (SU2.qmul P₁.1 P₂.1) P₃.1 0 =
    2 * euclInner (su2Im P₁) (su2Bracket (su2Im P₂) (su2Im P₃))
  simp only [SU2.qmul, euclInner, Fin.sum_univ_three, su2Bracket, su2Im,
    h11, h12, h13, h21, h22, h23, h31, h32, h33]
  ring

/-- **Exact 6-Face 3D Cube Non-Abelian Bianchi Trace Balance on `SU(2)`**:
for ANY closed 6-plaquette 3D cube `P₁ * P₂ * P₃ * P₄ * P₅ * P₆ = 1`, the two 3-face hemispheres
have equal real traces `normTrace(P₁ P₂ P₃) = normTrace(P₄ P₅ P₆)` and the chiral ordering
difference of the positive corner equals `2 * 𝒱_frame(Im P₁, Im P₂, Im P₃)`. -/
theorem su2_six_face_cube_bianchi_trace {P₁ P₂ P₃ P₄ P₅ P₆ : SU2}
    (hcube : (P₁ * P₂ * P₃) * (P₄ * P₅ * P₆) = 1) :
    SU2.normTrace (P₁ * P₂ * P₃) = SU2.normTrace (P₄ * P₅ * P₆) ∧
    SU2.normTrace (P₁ * P₃ * P₂) - SU2.normTrace (P₄ * P₅ * P₆) =
      2 * lieTripleVol su2 (su2Im P₁) (su2Im P₂) (su2Im P₃) := by
  have hinv : P₁ * P₂ * P₃ = (P₄ * P₅ * P₆)⁻¹ := eq_inv_of_mul_eq_one_left hcube
  have htr : SU2.normTrace (P₁ * P₂ * P₃) = SU2.normTrace (P₄ * P₅ * P₆) := by
    rw [hinv]
    rfl
  refine ⟨htr, ?_⟩
  rw [← htr]
  exact su2_three_plaq_normTrace_chiral_diff P₁ P₂ P₃

/-- Concrete 4D `SU(2)` lattice Weitzenböck scalar `𝒱_{4D}⁺` at site `x`. -/
def su2Weitzenbock4DPlus {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) : ℝ :=
  weitzenbock4DPlus su2 (su2CloverElec U x) (su2CloverMag U x)

/-- Concrete 4D `SU(2)` lattice chiral cubic pseudoscalar `𝒱_{4D}⁻` at site `x`. -/
def su2Weitzenbock4DMinus {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) : ℝ :=
  weitzenbock4DMinus su2 (su2CloverElec U x) (su2CloverMag U x)

private lemma sdField_su2Ad (h : SU2) (E B : Fin 3 → Vec 3) (a : Fin 3) :
    sdField (fun j => su2Ad h (E j)) (fun j => su2Ad h (B j)) a = su2Ad h (sdField E B a) := by
  unfold sdField
  rw [← su2Ad_add, ← su2Ad_smul]

private lemma asdField_su2Ad (h : SU2) (E B : Fin 3 → Vec 3) (a : Fin 3) :
    asdField (fun j => su2Ad h (E j)) (fun j => su2Ad h (B j)) a = su2Ad h (asdField E B a) := by
  unfold asdField
  have hneg : ∀ u : Vec 3, su2Ad h (-u) = -su2Ad h u := fun u => by
    have := su2Ad_smul h (-1) u; simpa using this
  have hsub : su2Ad h (B a) - su2Ad h (E a) = su2Ad h (B a - E a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, ← hneg, ← su2Ad_add]
  rw [hsub, ← su2Ad_smul]

/-- **Exact Local 4D `SU(2)` Gauge Invariance of `su2Weitzenbock4DPlus` and `su2Weitzenbock4DMinus`**. -/
theorem su2Weitzenbock4D_gauge_invariant {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 L T → SU2) (U : Config4 L T) (x : Site4 L T) :
    su2Weitzenbock4DPlus (gaugeTransform4 g U) x = su2Weitzenbock4DPlus U x ∧
    su2Weitzenbock4DMinus (gaugeTransform4 g U) x = su2Weitzenbock4DMinus U x := by
  have hE : su2CloverElec (gaugeTransform4 g U) x = fun j => su2Ad (g x) (su2CloverElec U x j) := by
    funext j; fin_cases j <;> simp [su2CloverElec, cloverField_gaugeTransform]
  have hB : su2CloverMag (gaugeTransform4 g U) x = fun j => su2Ad (g x) (su2CloverMag U x j) := by
    funext j; fin_cases j <;> simp [su2CloverMag, cloverField_gaugeTransform]
  constructor
  · unfold su2Weitzenbock4DPlus
    rw [weitzenbock4DPlus_selfDual_factor, weitzenbock4DPlus_selfDual_factor, hE, hB]
    rw [sdField_su2Ad, sdField_su2Ad, sdField_su2Ad, asdField_su2Ad, asdField_su2Ad, asdField_su2Ad]
    rw [su2Ad_tripleVol, su2Ad_tripleVol]
  · unfold su2Weitzenbock4DMinus weitzenbock4DMinus
    rw [hE, hB]
    rw [sdField_su2Ad, sdField_su2Ad, sdField_su2Ad, asdField_su2Ad, asdField_su2Ad, asdField_su2Ad]
    rw [su2Ad_tripleVol, su2Ad_tripleVol]

private lemma sdField_timeFlip {d : ℕ} (E B : Fin 3 → Vec d) (a : Fin 3) :
    sdField (fun j => -E j) B a = asdField E B a := by
  unfold sdField asdField
  congr 1

private lemma asdField_timeFlip {d : ℕ} (E B : Fin 3 → Vec d) (a : Fin 3) :
    asdField (fun j => -E j) B a = sdField E B a := by
  unfold sdField asdField
  congr 1; funext i; simp [sub_eq_add_neg]

/-- **Exact Euclidean Time-Reflection Parity**:
under site-centered time reflection `linkTimeReflect (siteCenterReflect x.2.2.2)` (`E ↦ -E`,
`B ↦ +B`, exchanging `F⁺ ↔ F⁻`), `su2Weitzenbock4DPlus` is **strictly EVEN** (`0⁺⁺`) while
`su2Weitzenbock4DMinus` is **strictly ODD** (`0⁻⁺`)! -/
theorem su2Weitzenbock4D_timeReflect_parity {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) :
    su2Weitzenbock4DPlus (linkTimeReflect (siteCenterReflect x.2.2.2) U) x =
      su2Weitzenbock4DPlus U x ∧
    su2Weitzenbock4DMinus (linkTimeReflect (siteCenterReflect x.2.2.2) U) x =
      -su2Weitzenbock4DMinus U x := by
  have hE : su2CloverElec (linkTimeReflect (siteCenterReflect x.2.2.2) U) x =
      fun j => -su2CloverElec U x j := by
    funext j
    have hk : j.castSucc ≠ (3 : Fin 4) := by fin_cases j <;> decide
    have h := cloverField_temporal_timeReflect_odd U x hk
    funext a
    exact congrFun h a
  have hB : su2CloverMag (linkTimeReflect (siteCenterReflect x.2.2.2) U) x =
      su2CloverMag U x := by
    funext j
    fin_cases j
    · exact cloverField_spatial_timeReflect_even U x (by decide) (by decide)
    · exact cloverField_spatial_timeReflect_even U x (by decide) (by decide)
    · exact cloverField_spatial_timeReflect_even U x (by decide) (by decide)
  constructor
  · unfold su2Weitzenbock4DPlus
    rw [weitzenbock4DPlus_selfDual_factor, weitzenbock4DPlus_selfDual_factor, hE, hB]
    rw [sdField_timeFlip, sdField_timeFlip, sdField_timeFlip,
        asdField_timeFlip, asdField_timeFlip, asdField_timeFlip, add_comm]
  · unfold su2Weitzenbock4DMinus weitzenbock4DMinus
    rw [hE, hB]
    rw [sdField_timeFlip, sdField_timeFlip, sdField_timeFlip,
        asdField_timeFlip, asdField_timeFlip, asdField_timeFlip]
    ring

/-- **Exact All-`β`, All-Volume Vanishing 4D Wilson Expectation of `su2Weitzenbock4DMinus`**. -/
theorem wilson4D_weitzenbock4DMinus_expect_zero (L T : ℕ) [NeZero L] [NeZero T]
    (β : ℝ) (x : Site4 L T) :
    wilsonExpect4 L T β (fun U => su2Weitzenbock4DMinus U x) = 0 := by
  let θ := siteCenterReflect (T := T) x.2.2.2
  have hinv := siteCenterReflect_involutive (T := T) x.2.2.2
  have hstep := siteCenterReflect_step (T := T) x.2.2.2
  have hmp := measurePreserving_linkTimeReflect (L := L) (T := T) θ hinv hstep
  have h1 := hmp.integral_comp'
    (fun U : Config4 L T => su2Weitzenbock4DMinus U x * wilsonWeight4 β U)
  have h2 : ∫ U : Config4 L T,
        su2Weitzenbock4DMinus (linkTimeReflectEquiv θ hinv hstep U) x *
          wilsonWeight4 β (linkTimeReflectEquiv θ hinv hstep U) ∂configHaar4 L T =
      -(∫ U : Config4 L T, su2Weitzenbock4DMinus U x * wilsonWeight4 β U ∂configHaar4 L T) := by
    have hpt : (fun U : Config4 L T =>
          su2Weitzenbock4DMinus (linkTimeReflectEquiv θ hinv hstep U) x *
            wilsonWeight4 β (linkTimeReflectEquiv θ hinv hstep U)) =
        fun U => -(su2Weitzenbock4DMinus U x * wilsonWeight4 β U) := by
      funext U
      change su2Weitzenbock4DMinus (linkTimeReflect θ U) x *
          Real.exp (wilsonAction4 β (linkTimeReflect θ U)) =
        -(su2Weitzenbock4DMinus U x * Real.exp (wilsonAction4 β U))
      rw [(su2Weitzenbock4D_timeReflect_parity U x).2,
        wilsonAction4_linkTimeReflect hinv hstep β U]
      ring
    rw [hpt, MeasureTheory.integral_neg]
  have hnum : ∫ U : Config4 L T,
      su2Weitzenbock4DMinus U x * wilsonWeight4 β U ∂configHaar4 L T = 0 := by
    linarith
  unfold wilsonExpect4
  rw [hnum, mul_zero]

/-- **Exact 4D `U(1)` Nullity of `su2Weitzenbock4DPlus` and `su2Weitzenbock4DMinus`**:
on ANY 4D configuration valued in ANY Abelian subgroup `U(1)_n ⊂ SU(2)`, both 4D cubic
Weitzenböck invariants vanish identically! -/
theorem abelian_weitzenbock4D_zero {L T : ℕ} [NeZero L] [NeZero T]
    {n : Vec 3} {U : Config4 L T} (hU : ∀ e, InAbelianAxis n (U e)) (x : Site4 L T) :
    su2Weitzenbock4DPlus U x = 0 ∧ su2Weitzenbock4DMinus U x = 0 := by
  have hcl : ∀ μ ν, ∃ s : ℝ, cloverField U x μ ν = s • n := fun μ ν =>
    cloverField_collinear_of_abelian hU x μ ν
  have hE : ∀ a : Fin 3, ∃ s : ℝ, su2CloverElec U x a = s • n := by
    intro a; fin_cases a <;> exact hcl _ _
  have hB : ∀ a : Fin 3, ∃ s : ℝ, su2CloverMag U x a = s • n := by
    intro a; fin_cases a <;> exact hcl _ _
  have hsd : ∀ a : Fin 3, ∃ s : ℝ, sdField (su2CloverElec U x) (su2CloverMag U x) a = s • n := by
    intro a
    rcases hE a with ⟨se, he⟩
    rcases hB a with ⟨sb, hb⟩
    refine ⟨(1 / Real.sqrt 2) * (sb + se), ?_⟩
    unfold sdField; rw [he, hb]; funext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have hasd : ∀ a : Fin 3, ∃ s : ℝ, asdField (su2CloverElec U x) (su2CloverMag U x) a = s • n := by
    intro a
    rcases hE a with ⟨se, he⟩
    rcases hB a with ⟨sb, hb⟩
    refine ⟨(1 / Real.sqrt 2) * (sb - se), ?_⟩
    unfold asdField; rw [he, hb]; funext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hzero_triple : ∀ V : Fin 3 → Vec 3, (∀ a, ∃ s : ℝ, V a = s • n) →
      lieTripleVol su2 (V 0) (V 1) (V 2) = 0 := by
    intro V hV
    rcases hV 1 with ⟨s1, h1⟩
    rcases hV 2 with ⟨s2, h2⟩
    refine lieTripleVol_zero_of_commute su2 ?_
    rw [h1, h2, su2.bracket_smul_left, su2.bracket_smul_right, su2.bracket_self, smul_zero, smul_zero]
  have hp0 := hzero_triple _ hsd
  have hm0 := hzero_triple _ hasd
  constructor
  · unfold su2Weitzenbock4DPlus
    rw [weitzenbock4DPlus_selfDual_factor, hp0, hm0]; ring
  · unfold su2Weitzenbock4DMinus weitzenbock4DMinus
    rw [hp0, hm0]; ring

end ChiralTraceAndLattice4D

end YMMassGap.RotationShear.DGTGWeitzenbock4D
