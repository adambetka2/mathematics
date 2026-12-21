module

public import ym_mass_gap.rotation_shear.lattice_bridge

/-!
# Non-Abelian `dGTG` Color-Frame Volume, Clover Shear & Holonomy-Transported Commutators

Expands the 4D lattice clover-shear and `dGTG` architecture beyond local quadratic/Abelian
probes by constructing genuinely non-Abelian, gauge-invariant, dim-6 and multi-scale `dGTG`
observables and proving their exact algebraic, geometric, symmetry, and negative-control laws:

1. **Universal `MetricLieAlg d` Non-Abelian `dGTG` Invariants (`§1`)**:
   - Cubic `0++` color-frame 3-form `lieTripleVol L X Y Z = ⟨X, [Y, Z]⟩` and time-odd dim-6
     non-Abelian `dGTG` shear `lieGTGShear L E B k = (1/2) ∑_i ⟨E_i, [B_k, B_i]⟩`.
   - Exact cyclic skew-symmetry, infinitesimal `ad`-invariance, exact vanishing on Abelian
     algebras and on any commuting Cartan maximal torus (including explicit `u(1)² ⊂ su(3)`
     nullity alongside non-vanishing `su2` and `su3` witnesses).
2. **Exact 3D `SU(2)` Color-Gram Hadamard–Lagrange Hierarchy (`§2`)**:
   - Exact Lagrange identity, Gram-determinant identity `V_frame² = det(G_B)`, second
     symmetric invariant `2 σ₂(G_B) = (tr G_B)² - tr(G_B²)`, and the exact polynomial
     Hadamard–Maclaurin chain
     `0 ≤ V_frame²`, `27 V_frame⁴ ≤ σ₂³`, `3 σ₂ ≤ tr²`, `27 V_frame² ≤ tr³`,
     saturated on isotropic orthonormal color frames.
3. **Concrete 4D `SU(2)` Lattice `dGTG` Invariants on `Config4 L T` (`§3`)**:
   - Exact `SO(3)` adjoint representation `su2Ad` and exact gauge-covariance theorem
     `cloverField_gaugeTransform`.
   - Concrete lattice observables: `su2ColorFrameVol` (`0++`, dim-6), `su2CloverGTGShear`
     (time-odd, dim-6), and `su2TransportedComm` (multi-scale holonomy-transported commutator
     along arbitrary lattice paths `γ`).
   - Exact local `SU(2)` gauge invariance, exact uniform pointwise bounds (`≤ 1`), exact
     site-centered time-reflection parities (`su2ColorFrameVol` even, `su2CloverGTGShear` odd),
     exact spatial-reflection `R_0` invariance of `su2ColorFrameVol` (`P = +1`, certifying `0++`),
     exact all-`β`, all-volume vanishing Wilson expectation `wilson4D_cloverGTGShear_expect_zero`,
     and exact `U(1)`-subgroup nullity for all three observables (contrasted with an explicit
     `U(1)` configuration where ordinary `su2CloverShear` is nonzero!).
4. **Exact 3-Point Non-Gaussian Gaussian-Twin Breaking & Strong-Coupling Discharge (`§4`)**:
   - `odd_degree_zero_symmetric_corr`: on ANY sign-symmetric measure (every centered Gaussian
     or free Maxwell twin), odd-degree cubic `dGTG` invariants have identically zero 2-point
     correlation with every even-degree quadratic stress observable (`T_{00}`, `T_{3k}^{clover}`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open MeasureTheory Set Real Topology Filter Finset
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.NonabelianRigidity
open scoped BigOperators Matrix RealInnerProductSpace

namespace YMMassGap.RotationShear

/-! ## 1. Universal `MetricLieAlg d` non-Abelian `dGTG` invariants -/

section UniversalLieInvariants

variable {d : ℕ} (L : MetricLieAlg d)

/-- Universal dim-6 gauge-invariant cubic color-frame 3-form `V₃(X, Y, Z) = ⟨X, [Y, Z]⟩`
on any compact metric Lie algebra `L : MetricLieAlg d`. -/
def lieTripleVol (X Y Z : Vec d) : ℝ :=
  euclInner X (L.bracket Y Z)

/-- Universal dim-6 time-odd non-Abelian `dGTG` shear stress density
`T_{3k}^{dGTG}(E, B) = (1 / 2) ∑_{i=0}^{2} ⟨E_i, [B_k, B_i]⟩`. -/
def lieGTGShear (E B : Fin 3 → Vec d) (k : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 3, euclInner (E i) (L.bracket (B k) (B i))

private lemma euclInner_comm_local (u v : Vec d) : euclInner u v = euclInner v u := by
  unfold euclInner
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma euclInner_neg_right_local (u v : Vec d) :
    euclInner u (-v) = -euclInner u v := by
  unfold euclInner
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

private lemma euclInner_neg_left_local (u v : Vec d) :
    euclInner (-u) v = -euclInner u v := by
  rw [euclInner_comm_local, euclInner_neg_right_local, euclInner_comm_local]

private lemma euclInner_add_left_local (u₁ u₂ v : Vec d) :
    euclInner (u₁ + u₂) v = euclInner u₁ v + euclInner u₂ v := by
  unfold euclInner
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma euclInner_add_right_local (u v₁ v₂ : Vec d) :
    euclInner u (v₁ + v₂) = euclInner u v₁ + euclInner u v₂ := by
  rw [euclInner_comm_local u (v₁ + v₂), euclInner_add_left_local,
    euclInner_comm_local v₁ u, euclInner_comm_local v₂ u]

private lemma euclInner_zero_right_local (u : Vec d) : euclInner u 0 = 0 := by
  simp [euclInner]

/-- Swap of the last two arguments negates `lieTripleVol`. -/
theorem lieTripleVol_swap23 (X Y Z : Vec d) :
    lieTripleVol L X Z Y = -lieTripleVol L X Y Z := by
  unfold lieTripleVol
  rw [L.bracket_antisymm Z Y, euclInner_neg_right_local]

/-- Exact cyclic invariance of `lieTripleVol`: `⟨X, [Y, Z]⟩ = ⟨Y, [Z, X]⟩`. -/
theorem lieTripleVol_cyclic (X Y Z : Vec d) :
    lieTripleVol L X Y Z = lieTripleVol L Y Z X := by
  unfold lieTripleVol
  have h1 := L.ad_invariant Z X Y
  have h2 : euclInner (L.bracket Z X) Y = euclInner Y (L.bracket Z X) := euclInner_comm_local _ _
  have h3 : euclInner X (L.bracket Z Y) = -euclInner X (L.bracket Y Z) := by
    rw [L.bracket_antisymm Z Y, euclInner_neg_right_local]
  linarith

/-- Swap of the first two arguments negates `lieTripleVol`. -/
theorem lieTripleVol_swap12 (X Y Z : Vec d) :
    lieTripleVol L Y X Z = -lieTripleVol L X Y Z := by
  rw [lieTripleVol_cyclic L Y X Z, lieTripleVol_swap23 L X Y Z]

/-- Exact infinitesimal `ad`-invariance (gauge invariance) of `lieTripleVol`. -/
theorem lieTripleVol_ad_invariance (W X Y Z : Vec d) :
    lieTripleVol L (L.bracket W X) Y Z +
    lieTripleVol L X (L.bracket W Y) Z +
    lieTripleVol L X Y (L.bracket W Z) = 0 := by
  unfold lieTripleVol
  have hleib := L.bracket_leibniz W Y Z
  have hsum : euclInner X (L.bracket (L.bracket W Y) Z) +
      euclInner X (L.bracket Y (L.bracket W Z)) =
      euclInner X (L.bracket W (L.bracket Y Z)) := by
    rw [← euclInner_add_right_local, ← hleib]
  have had := L.ad_invariant W X (L.bracket Y Z)
  linarith

/-- Exact infinitesimal `ad`-invariance (gauge invariance) of `lieGTGShear`. -/
theorem lieGTGShear_ad_invariance (W : Vec d) (E B : Fin 3 → Vec d) (k : Fin 3) :
    lieGTGShear L (fun i => L.bracket W (E i)) B k +
    (1 / 2 : ℝ) * ∑ i : Fin 3,
      (euclInner (E i) (L.bracket (L.bracket W (B k)) (B i)) +
       euclInner (E i) (L.bracket (B k) (L.bracket W (B i)))) = 0 := by
  unfold lieGTGShear
  rw [← mul_add, ← Finset.sum_add_distrib]
  have hzero : ∀ i : Fin 3,
      euclInner (L.bracket W (E i)) (L.bracket (B k) (B i)) +
      (euclInner (E i) (L.bracket (L.bracket W (B k)) (B i)) +
       euclInner (E i) (L.bracket (B k) (L.bracket W (B i)))) = 0 := fun i => by
    have h := lieTripleVol_ad_invariance L W (E i) (B k) (B i)
    unfold lieTripleVol at h
    linarith
  simp [hzero]

/-- **Exact Abelian & Cartan Nullity of `lieTripleVol`**: vanishes whenever `[Y, Z] = 0`. -/
theorem lieTripleVol_zero_of_commute {X Y Z : Vec d} (hcomm : L.bracket Y Z = 0) :
    lieTripleVol L X Y Z = 0 := by
  unfold lieTripleVol
  rw [hcomm, euclInner_zero_right_local]

/-- **Exact Abelian & Cartan Nullity of `lieGTGShear`**: vanishes whenever `[B_k, B_i] = 0` for all `i`. -/
theorem lieGTGShear_zero_of_commute {E B : Fin 3 → Vec d} {k : Fin 3}
    (hcomm : ∀ i : Fin 3, L.bracket (B k) (B i) = 0) :
    lieGTGShear L E B k = 0 := by
  unfold lieGTGShear
  have hzero : ∀ i : Fin 3, euclInner (E i) (L.bracket (B k) (B i)) = 0 := fun i => by
    rw [hcomm i, euclInner_zero_right_local]
  simp [hzero]

/-- Explicit non-vanishing witness on `su(2)`: `lieTripleVol su2 e₀ e₁ e₂ = 1`. -/
theorem su2_lieTripleVol_basis :
    lieTripleVol su2 (eVec 0) (eVec 1) (eVec 2) = 1 := by
  simp [lieTripleVol, euclInner, su2, su2Bracket, eVec, Fin.sum_univ_three]

/-- Explicit non-vanishing witness on `su(3)`: `lieTripleVol su3 e₀ e₁ e₂ = 1`. -/
theorem su3_lieTripleVol_basis :
    lieTripleVol su3 (eVec 0) (eVec 1) (eVec 2) = 1 := by
  have h12 : su3.bracket (eVec 1) (eVec 2) = eVec 0 := by
    funext c
    simp only [su3, su3Bracket]
    have hsum : (∑ a : Fin 8, ∑ b : Fin 8, su3F a b c * eVec 1 a * eVec 2 b) = su3F 1 2 c := by
      rw [Finset.sum_eq_single (1 : Fin 8)]
      · rw [Finset.sum_eq_single (2 : Fin 8)]
        · simp [eVec]
        · intro b _ hb; simp [eVec, hb]
        · simp
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => by simp [eVec, ha]
      · simp
    rw [hsum]
    fin_cases c <;>
      simp [su3F, su3CoeffInt, su3TripleCoeff, evalZ3Half, eVec]
  unfold lieTripleVol
  rw [h12]
  simp [euclInner, eVec, Fin.sum_univ_eight]

/-- On the 2D Cartan maximal torus `u(1)² = span{e₂, e₇} ⊂ su(3)` (Gell-Mann `λ₃, λ₈`),
all Lie brackets vanish identically. -/
theorem su3_cartan_commute (a₁ b₁ a₂ b₂ : ℝ) :
    su3.bracket (a₁ • eVec 2 + b₁ • eVec 7) (a₂ • eVec 2 + b₂ • eVec 7) = 0 := by
  have h27 : su3.bracket (eVec 2) (eVec 7) = 0 := by
    funext c
    simp only [su3, su3Bracket, Pi.zero_apply]
    have hsum : (∑ a : Fin 8, ∑ b : Fin 8, su3F a b c * eVec 2 a * eVec 7 b) = su3F 2 7 c := by
      rw [Finset.sum_eq_single (2 : Fin 8)]
      · rw [Finset.sum_eq_single (7 : Fin 8)]
        · simp [eVec]
        · intro b _ hb; simp [eVec, hb]
        · simp
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => by simp [eVec, ha]
      · simp
    rw [hsum]
    fin_cases c <;>
      simp [su3F, su3CoeffInt, su3TripleCoeff, evalZ3Half]
  have h72 : su3.bracket (eVec 7) (eVec 2) = 0 := by
    rw [su3.bracket_antisymm, h27, neg_zero]
  rw [su3.bracket_add_left, su3.bracket_add_right, su3.bracket_add_right,
    su3.bracket_smul_left, su3.bracket_smul_right, su3.bracket_smul_left, su3.bracket_smul_right,
    su3.bracket_smul_left, su3.bracket_smul_right, su3.bracket_smul_left, su3.bracket_smul_right,
    su3.bracket_self, su3.bracket_self, h27, h72]
  simp

/-- Both `lieTripleVol su3` and `lieGTGShear su3` vanish identically on any configuration
valued in the Cartan maximal torus `u(1)² ⊂ su(3)`. -/
theorem su3_cartan_invariants_zero (E B : Fin 3 → Vec 8)
    (hB : ∀ i : Fin 3, ∃ a b : ℝ, B i = a • eVec 2 + b • eVec 7) (k : Fin 3) :
    lieTripleVol su3 (B 0) (B 1) (B 2) = 0 ∧ lieGTGShear su3 E B k = 0 := by
  have hcomm : ∀ i j : Fin 3, su3.bracket (B i) (B j) = 0 := fun i j => by
    rcases hB i with ⟨a₁, b₁, hi⟩
    rcases hB j with ⟨a₂, b₂, hj⟩
    rw [hi, hj]
    exact su3_cartan_commute a₁ b₁ a₂ b₂
  exact ⟨lieTripleVol_zero_of_commute su3 (hcomm 1 2),
    lieGTGShear_zero_of_commute su3 (fun i => hcomm k i)⟩

end UniversalLieInvariants

/-! ## 2. Exact 3D `SU(2)` Color-Gram Hadamard–Lagrange Hierarchy -/

section ColorGramHierarchy

/-- Trace `tr(G_B) = ∑_i |B_i|²` of the 3×3 `su(2)` magnetic Color-Gram matrix (dim-4 action density). -/
def colorGramTr (B : Fin 3 → Vec 3) : ℝ :=
  ∑ i : Fin 3, euclInner (B i) (B i)

/-- Second symmetric invariant `σ₂(G_B) = ∑_{i < j} |B_i × B_j|²` of the `su(2)` magnetic
Color-Gram matrix (dim-8 local `dGTG` commutator density). -/
def colorGramSigma2 (B : Fin 3 → Vec 3) : ℝ :=
  euclInner (su2Bracket (B 0) (B 1)) (su2Bracket (B 0) (B 1)) +
  euclInner (su2Bracket (B 1) (B 2)) (su2Bracket (B 1) (B 2)) +
  euclInner (su2Bracket (B 2) (B 0)) (su2Bracket (B 2) (B 0))

/-- Exact 3D Lagrange identity: `|u × v|² = |u|² |v|² - (u · v)²`. -/
theorem su2Bracket_norm_sq_eq (u v : Vec 3) :
    euclInner (su2Bracket u v) (su2Bracket u v) =
      euclInner u u * euclInner v v - (euclInner u v) ^ 2 := by
  simp only [euclInner, Fin.sum_univ_three, su2Bracket]
  ring

/-- Exact trace-squared identity for `σ₂(G_B)`:
`2 σ₂(G_B) = (tr G_B)² - ∑_{i, j} (B_i · B_j)²`. -/
theorem colorGram_sigma2_eq (B : Fin 3 → Vec 3) :
    2 * colorGramSigma2 B =
      (colorGramTr B) ^ 2 - ∑ i : Fin 3, ∑ j : Fin 3, (euclInner (B i) (B j)) ^ 2 := by
  unfold colorGramSigma2 colorGramTr
  rw [su2Bracket_norm_sq_eq, su2Bracket_norm_sq_eq, su2Bracket_norm_sq_eq]
  simp only [Fin.sum_univ_three, euclInner]
  ring

/-- Exact Color-Gram determinant identity: `V_frame² = det(G_B)`. -/
theorem colorGram_det_eq_sq (B : Fin 3 → Vec 3) :
    (lieTripleVol su2 (B 0) (B 1) (B 2)) ^ 2 =
      Matrix.det (Matrix.of fun i j : Fin 3 => euclInner (B i) (B j)) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, lieTripleVol, su2, su2Bracket, euclInner, Fin.sum_univ_three]
  ring

private lemma am_gm_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  have hid : (a + b + c) ^ 3 - 27 * (a * b * c) =
      (1 / 2 : ℝ) * (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) +
      3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by ring
  have h1 : 0 ≤ (1 / 2 : ℝ) * (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by
    positivity
  have h2 : 0 ≤ 3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by
    positivity
  linarith

private lemma euclInner_self_nonneg (u : Vec 3) : 0 ≤ euclInner u u := by
  simp only [euclInner, Fin.sum_univ_three]
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

private lemma tripleVol_sq_le_prod (u v w : Vec 3) :
    (lieTripleVol su2 u v w) ^ 2 ≤ euclInner u u * euclInner v v * euclInner w w := by
  have hcs : (euclInner u (su2Bracket v w)) ^ 2 ≤
      euclInner u u * euclInner (su2Bracket v w) (su2Bracket v w) := by
    have h := su2Bracket_norm_sq_eq u (su2Bracket v w)
    have hnn := euclInner_self_nonneg (su2Bracket u (su2Bracket v w))
    linarith
  have hvw : euclInner (su2Bracket v w) (su2Bracket v w) ≤ euclInner v v * euclInner w w := by
    rw [su2Bracket_norm_sq_eq]
    linarith [sq_nonneg (euclInner v w)]
  have hu : 0 ≤ euclInner u u := euclInner_self_nonneg u
  calc (lieTripleVol su2 u v w) ^ 2
      = (euclInner u (su2Bracket v w)) ^ 2 := rfl
    _ ≤ euclInner u u * euclInner (su2Bracket v w) (su2Bracket v w) := hcs
    _ ≤ euclInner u u * (euclInner v v * euclInner w w) := mul_le_mul_of_nonneg_left hvw hu
    _ = euclInner u u * euclInner v v * euclInner w w := by ring

private lemma cofactor_tripleVol_eq_sq (u v w : Vec 3) :
    lieTripleVol su2 (su2Bracket v w) (su2Bracket w u) (su2Bracket u v) =
      (lieTripleVol su2 u v w) ^ 2 := by
  simp only [lieTripleVol, su2, su2Bracket, euclInner, Fin.sum_univ_three]
  ring

/-- **Exact 3D `SU(2)` Color-Gram Hadamard–Maclaurin Hierarchy**:
for EVERY triple of `su(2)` magnetic vectors `B : Fin 3 → Vec 3`:
1. `0 ≤ V_frame²`,
2. `27 V_frame⁴ ≤ σ₂(G_B)³` (equivalently `V_frame² ≤ (σ₂/3)^{3/2}`),
3. `3 σ₂(G_B) ≤ (tr G_B)²` (equivalently `ρ_comm = 3 σ₂ / tr² ≤ 1`),
4. `27 V_frame² ≤ (tr G_B)³` (equivalently `ρ_frame = |V_frame| / (tr/3)^{3/2} ≤ 1`). -/
theorem colorGram_hadamard_hierarchy (B : Fin 3 → Vec 3) :
    0 ≤ (lieTripleVol su2 (B 0) (B 1) (B 2)) ^ 2 ∧
    27 * (lieTripleVol su2 (B 0) (B 1) (B 2)) ^ 4 ≤ (colorGramSigma2 B) ^ 3 ∧
    3 * colorGramSigma2 B ≤ (colorGramTr B) ^ 2 ∧
    27 * (lieTripleVol su2 (B 0) (B 1) (B 2)) ^ 2 ≤ (colorGramTr B) ^ 3 := by
  refine ⟨sq_nonneg _, ?_, ?_, ?_⟩
  · -- Apply Hadamard + 3-term AM-GM to the cofactor cross-product vectors!
    let c0 := su2Bracket (B 1) (B 2)
    let c1 := su2Bracket (B 2) (B 0)
    let c2 := su2Bracket (B 0) (B 1)
    have hcof := cofactor_tripleVol_eq_sq (B 0) (B 1) (B 2)
    have hprod := tripleVol_sq_le_prod c0 c1 c2
    have ham := am_gm_three (euclInner_self_nonneg c0) (euclInner_self_nonneg c1)
      (euclInner_self_nonneg c2)
    have hsum : euclInner c0 c0 + euclInner c1 c1 + euclInner c2 c2 = colorGramSigma2 B := by
      unfold colorGramSigma2; ring
    have hpow : (lieTripleVol su2 c0 c1 c2) ^ 2 = (lieTripleVol su2 (B 0) (B 1) (B 2)) ^ 4 := by
      rw [hcof]; ring
    rw [hsum] at ham
    rw [hpow] at hprod
    linarith
  · -- 3 σ₂(G_B) ≤ (tr G_B)² via Lagrange + 3(ab + bc + ca) ≤ (a + b + c)²
    unfold colorGramSigma2 colorGramTr
    rw [su2Bracket_norm_sq_eq, su2Bracket_norm_sq_eq, su2Bracket_norm_sq_eq]
    simp only [Fin.sum_univ_three]
    set a := euclInner (B 0) (B 0)
    set b := euclInner (B 1) (B 1)
    set c := euclInner (B 2) (B 2)
    have hsq : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    nlinarith [sq_nonneg (euclInner (B 0) (B 1)), sq_nonneg (euclInner (B 1) (B 2)),
      sq_nonneg (euclInner (B 2) (B 0))]
  · -- 27 V_frame² ≤ (tr G_B)³ via Hadamard + 3-term AM-GM
    have hprod := tripleVol_sq_le_prod (B 0) (B 1) (B 2)
    have ham := am_gm_three (euclInner_self_nonneg (B 0)) (euclInner_self_nonneg (B 1))
      (euclInner_self_nonneg (B 2))
    have htr : euclInner (B 0) (B 0) + euclInner (B 1) (B 1) + euclInner (B 2) (B 2) =
        colorGramTr B := by
      simp [colorGramTr, Fin.sum_univ_three]
    rw [htr] at ham
    linarith

/-- Exact saturation of the Hadamard–Maclaurin hierarchy on an isotropic orthonormal frame. -/
theorem colorGram_isotropic_eq (c : ℝ) :
    let B : Fin 3 → Vec 3 := fun i => c • eVec i
    colorGramTr B = 3 * c ^ 2 ∧
    colorGramSigma2 B = 3 * c ^ 4 ∧
    lieTripleVol su2 (B 0) (B 1) (B 2) = c ^ 3 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [colorGramTr, euclInner, eVec, Fin.sum_univ_three]; ring
  · simp [colorGramSigma2, su2Bracket, euclInner, eVec, Fin.sum_univ_three]; ring
  · simp [lieTripleVol, su2, su2Bracket, euclInner, eVec, Fin.sum_univ_three]; ring

end ColorGramHierarchy

/-! ## 3. Concrete 4D `SU(2)` Lattice `dGTG` Invariants on `Config4 L T` -/

section LatticeSU2dGTG

/-- Pure imaginary quaternion embedding `v ∈ ℝ³ ↦ (0, v) ∈ ℝ⁴`. -/
def pureQuat (v : Vec 3) : Fin 4 → ℝ
  | 0 => 0
  | 1 => v 0
  | 2 => v 1
  | 3 => v 2

/-- Adjoint `SO(3)` action `Ad_h(v) = Im(h · (0, v) · h⁻¹)` of `h : SU2` on `su(2) ≅ ℝ³`. -/
def su2Ad (h : SU2) (v : Vec 3) : Vec 3
  | 0 => SU2.qmul (SU2.qmul h.1 (pureQuat v)) (SU2.qconj h.1) 1
  | 1 => SU2.qmul (SU2.qmul h.1 (pureQuat v)) (SU2.qconj h.1) 2
  | 2 => SU2.qmul (SU2.qmul h.1 (pureQuat v)) (SU2.qconj h.1) 3

lemma su2Ad_add (h : SU2) (u v : Vec 3) :
    su2Ad h (u + v) = su2Ad h u + su2Ad h v := by
  funext a
  fin_cases a <;> simp [su2Ad, pureQuat, SU2.qmul, SU2.qconj] <;> ring

lemma su2Ad_smul (h : SU2) (c : ℝ) (v : Vec 3) :
    su2Ad h (c • v) = c • su2Ad h v := by
  funext a
  fin_cases a <;> simp [su2Ad, pureQuat, SU2.qmul, SU2.qconj] <;> ring

lemma su2Ad_one (v : Vec 3) : su2Ad 1 v = v := by
  funext a
  have h10 : (1 : SU2).1 0 = 1 := rfl
  have h11 : (1 : SU2).1 1 = 0 := rfl
  have h12 : (1 : SU2).1 2 = 0 := rfl
  have h13 : (1 : SU2).1 3 = 0 := rfl
  fin_cases a <;> simp [su2Ad, pureQuat, SU2.qmul, SU2.qconj, h10, h11, h12, h13]

/-- Exact group homomorphism property `Ad_{h₁ h₂}(v) = Ad_{h₁}(Ad_{h₂}(v))`. -/
theorem su2Ad_mul (h₁ h₂ : SU2) (v : Vec 3) :
    su2Ad (h₁ * h₂) v = su2Ad h₁ (su2Ad h₂ v) := by
  funext a
  fin_cases a
  · change SU2.qmul (SU2.qmul (SU2.qmul h₁.1 h₂.1) (pureQuat v))
        (SU2.qconj (SU2.qmul h₁.1 h₂.1)) 1 =
      SU2.qmul (SU2.qmul h₁.1 (pureQuat (su2Ad h₂ v))) (SU2.qconj h₁.1) 1
    simp only [su2Ad, pureQuat, SU2.qmul, SU2.qconj]; ring
  · change SU2.qmul (SU2.qmul (SU2.qmul h₁.1 h₂.1) (pureQuat v))
        (SU2.qconj (SU2.qmul h₁.1 h₂.1)) 2 =
      SU2.qmul (SU2.qmul h₁.1 (pureQuat (su2Ad h₂ v))) (SU2.qconj h₁.1) 2
    simp only [su2Ad, pureQuat, SU2.qmul, SU2.qconj]; ring
  · change SU2.qmul (SU2.qmul (SU2.qmul h₁.1 h₂.1) (pureQuat v))
        (SU2.qconj (SU2.qmul h₁.1 h₂.1)) 3 =
      SU2.qmul (SU2.qmul h₁.1 (pureQuat (su2Ad h₂ v))) (SU2.qconj h₁.1) 3
    simp only [su2Ad, pureQuat, SU2.qmul, SU2.qconj]; ring

/-- Exact identification of quaternion conjugation on `su2Im` with `su2Ad`:
`su2Im (h * q * h⁻¹) = su2Ad h (su2Im q)`. -/
theorem su2Im_conj_eq_su2Ad (h q : SU2) :
    su2Im (h * q * h⁻¹) = su2Ad h (su2Im q) := by
  have hq1 : q.1 (Fin.succ 0) = q.1 1 := rfl
  have hq2 : q.1 (Fin.succ 1) = q.1 2 := rfl
  have hq3 : q.1 (Fin.succ 2) = q.1 3 := rfl
  funext a
  fin_cases a
  · change SU2.qmul (SU2.qmul h.1 q.1) (SU2.qconj h.1) 1 =
      SU2.qmul (SU2.qmul h.1 (pureQuat (su2Im q))) (SU2.qconj h.1) 1
    simp only [pureQuat, su2Im, SU2.qmul, SU2.qconj, hq1, hq2, hq3]; ring
  · change SU2.qmul (SU2.qmul h.1 q.1) (SU2.qconj h.1) 2 =
      SU2.qmul (SU2.qmul h.1 (pureQuat (su2Im q))) (SU2.qconj h.1) 2
    simp only [pureQuat, su2Im, SU2.qmul, SU2.qconj, hq1, hq2, hq3]; ring
  · change SU2.qmul (SU2.qmul h.1 q.1) (SU2.qconj h.1) 3 =
      SU2.qmul (SU2.qmul h.1 (pureQuat (su2Im q))) (SU2.qconj h.1) 3
    simp only [pureQuat, su2Im, SU2.qmul, SU2.qconj, hq1, hq2, hq3]; ring

/-- `su2Ad h` is orthogonal: preserves `euclInner`. -/
theorem su2Ad_euclInner (h : SU2) (u v : Vec 3) :
    euclInner (su2Ad h u) (su2Ad h v) = euclInner u v := by
  have hh : h.1 0 ^ 2 + h.1 1 ^ 2 + h.1 2 ^ 2 + h.1 3 ^ 2 - 1 = 0 := sub_eq_zero.mpr h.2
  simp only [euclInner, Fin.sum_univ_three, su2Ad, pureQuat, SU2.qmul, SU2.qconj]
  linear_combination (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) *
    (h.1 0 ^ 2 + h.1 1 ^ 2 + h.1 2 ^ 2 + h.1 3 ^ 2 + 1) * hh

/-- `su2Ad h` is a proper `SO(3)` rotation (`det = +1`): it is a Lie algebra automorphism
preserving `su2Bracket` (`×`) identically! -/
theorem su2Ad_bracket (h : SU2) (u v : Vec 3) :
    su2Ad h (su2Bracket u v) = su2Bracket (su2Ad h u) (su2Ad h v) := by
  have hh : h.1 0 ^ 2 + h.1 1 ^ 2 + h.1 2 ^ 2 + h.1 3 ^ 2 - 1 = 0 := sub_eq_zero.mpr h.2
  funext a
  fin_cases a
  · change su2Ad h (su2Bracket u v) 0 = su2Bracket (su2Ad h u) (su2Ad h v) 0
    simp only [su2Ad, su2Bracket, pureQuat, SU2.qmul, SU2.qconj]
    linear_combination
      -((h.1 0 ^ 2 + h.1 1 ^ 2 - h.1 2 ^ 2 - h.1 3 ^ 2) * (u 1 * v 2 - u 2 * v 1) +
        (2 * h.1 1 * h.1 2 - 2 * h.1 0 * h.1 3) * (u 2 * v 0 - u 0 * v 2) +
        (2 * h.1 1 * h.1 3 + 2 * h.1 0 * h.1 2) * (u 0 * v 1 - u 1 * v 0)) * hh
  · change su2Ad h (su2Bracket u v) 1 = su2Bracket (su2Ad h u) (su2Ad h v) 1
    simp only [su2Ad, su2Bracket, pureQuat, SU2.qmul, SU2.qconj]
    linear_combination
      -((2 * h.1 1 * h.1 2 + 2 * h.1 0 * h.1 3) * (u 1 * v 2 - u 2 * v 1) +
        (h.1 0 ^ 2 - h.1 1 ^ 2 + h.1 2 ^ 2 - h.1 3 ^ 2) * (u 2 * v 0 - u 0 * v 2) +
        (2 * h.1 2 * h.1 3 - 2 * h.1 0 * h.1 1) * (u 0 * v 1 - u 1 * v 0)) * hh
  · change su2Ad h (su2Bracket u v) 2 = su2Bracket (su2Ad h u) (su2Ad h v) 2
    simp only [su2Ad, su2Bracket, pureQuat, SU2.qmul, SU2.qconj]
    linear_combination
      -((2 * h.1 1 * h.1 3 - 2 * h.1 0 * h.1 2) * (u 1 * v 2 - u 2 * v 1) +
        (2 * h.1 2 * h.1 3 + 2 * h.1 0 * h.1 1) * (u 2 * v 0 - u 0 * v 2) +
        (h.1 0 ^ 2 - h.1 1 ^ 2 - h.1 2 ^ 2 + h.1 3 ^ 2) * (u 0 * v 1 - u 1 * v 0)) * hh

/-- `su2Ad h` preserves the cubic color-frame volume `lieTripleVol su2`. -/
theorem su2Ad_tripleVol (h : SU2) (u v w : Vec 3) :
    lieTripleVol su2 (su2Ad h u) (su2Ad h v) (su2Ad h w) = lieTripleVol su2 u v w := by
  unfold lieTripleVol
  change euclInner (su2Ad h u) (su2Bracket (su2Ad h v) (su2Ad h w)) =
    euclInner u (su2Bracket v w)
  rw [← su2Ad_bracket h v w, su2Ad_euclInner]

/-- **Exact Local Gauge Covariance of the 4-Leaf Lattice Clover Field**:
`cloverField (gaugeTransform4 g U) x μ ν = su2Ad (g x) (cloverField U x μ ν)`. -/
theorem cloverField_gaugeTransform {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 L T → SU2) (U : Config4 L T) (x : Site4 L T) (μ ν : Fin 4) :
    cloverField (gaugeTransform4 g U) x μ ν = su2Ad (g x) (cloverField U x μ ν) := by
  obtain ⟨c1, c2, c3, c4⟩ := cloverPaths_closed x μ ν
  have hleaf : ∀ p : List (Fin 4 × Bool), pathEnd4 x p = x →
      su2Im (wilsonLoopHol4 (gaugeTransform4 g U) x p) =
        su2Ad (g x) (su2Im (wilsonLoopHol4 U x p)) := fun p hp => by
    rw [wilsonLoopHol4_gaugeTransform, hp, su2Im_conj_eq_su2Ad]
  have hdef : ∀ (a b c d : Vec 3),
      (fun i : Fin 3 => (1 / 4 : ℝ) * (a i + b i + c i + d i)) =
        (1 / 4 : ℝ) • (((a + b) + c) + d) := fun a b c d => by
    funext i; simp [Pi.add_apply, Pi.smul_apply]
  change (fun a => (1 / 4 : ℝ) * (
      su2Im (wilsonLoopHol4 (gaugeTransform4 g U) x (cloverPathPP μ ν)) a +
      su2Im (wilsonLoopHol4 (gaugeTransform4 g U) x (cloverPathNP μ ν)) a +
      su2Im (wilsonLoopHol4 (gaugeTransform4 g U) x (cloverPathNN μ ν)) a +
      su2Im (wilsonLoopHol4 (gaugeTransform4 g U) x (cloverPathPN μ ν)) a)) =
    su2Ad (g x) (fun a => (1 / 4 : ℝ) * (
      su2Im (wilsonLoopHol4 U x (cloverPathPP μ ν)) a +
      su2Im (wilsonLoopHol4 U x (cloverPathNP μ ν)) a +
      su2Im (wilsonLoopHol4 U x (cloverPathNN μ ν)) a +
      su2Im (wilsonLoopHol4 U x (cloverPathPN μ ν)) a))
  rw [hdef, hdef, hleaf _ c1, hleaf _ c2, hleaf _ c3, hleaf _ c4,
    su2Ad_smul, su2Ad_add, su2Ad_add, su2Ad_add]

/-- Pointwise norm bound on any lattice clover field: `‖B_{μν}(U, x)‖² ≤ 1`. -/
lemma euclInner_cloverField_le_one {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (μ ν : Fin 4) :
    euclInner (cloverField U x μ ν) (cloverField U x μ ν) ≤ 1 := by
  have h := abs_vec3Dot_cloverField_le_one U x μ ν μ ν
  have heq : euclInner (cloverField U x μ ν) (cloverField U x μ ν) =
      vec3Dot (cloverField U x μ ν) (cloverField U x μ ν) := by
    simp [euclInner, vec3Dot, Fin.sum_univ_three]
  rw [heq]
  exact (le_abs_self _).trans h

/-- Spatial clover magnetic triple `(B₀, B₁, B₂) = (B_{12}, B_{20}, B_{01})` at site `x`. -/
def su2CloverMag {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) : Fin 3 → Vec 3
  | 0 => cloverField U x 1 2
  | 1 => cloverField U x 2 0
  | 2 => cloverField U x 0 1

/-- Temporal-spatial clover electric triple `(E₀, E₁, E₂) = (B_{30}, B_{31}, B_{32})` at site `x`. -/
def su2CloverElec {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (i : Fin 3) : Vec 3 :=
  cloverField U x 3 i.castSucc

/-- **4D `SU(2)` Lattice Cubic `0++` Color-Frame Volume (`su2ColorFrameVol`)**:
`V_frame(U, x) = B_{12}(U, x) · (B_{20}(U, x) × B_{01}(U, x))`.
Dim-6, locally gauge invariant, `0++` (time-even and spatial-reflection-even),
identically 0 in `U(1)`, and 0-correlated with all even-degree observables in Gaussian twins! -/
def su2ColorFrameVol {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) : ℝ :=
  lieTripleVol su2 (su2CloverMag U x 0) (su2CloverMag U x 1) (su2CloverMag U x 2)

/-- **4D `SU(2)` Lattice Non-Abelian `dGTG` Clover Shear (`su2CloverGTGShear`)**:
`T_{3k}^{dGTG}(U, x) = (1 / 2) ∑_{i=0}^{2} E_i(U, x) · (B_k(U, x) × B_i(U, x))`.
Dim-6, locally gauge invariant, time-reflection ODD with exact all-`β` vanishing Wilson
expectation, and identically 0 in `U(1)` (unlike ordinary `su2CloverShear`). -/
def su2CloverGTGShear {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (k : Fin 3) : ℝ :=
  lieGTGShear su2 (su2CloverElec U x) (su2CloverMag U x) k

/-- **4D `SU(2)` Holonomy-Transported Multi-Scale Commutator Observable (`su2TransportedComm`)**:
`|B_{μ₁ν₁}(x) × Ad_{W_γ}(B_{μ₂ν₂}(end(x, γ)))|²` for an ARBITRARY lattice path `γ`. -/
def su2TransportedComm {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (γ : List (Fin 4 × Bool)) (μ₁ ν₁ μ₂ ν₂ : Fin 4) : ℝ :=
  let v := su2Bracket (cloverField U x μ₁ ν₁)
    (su2Ad (wilsonLoopHol4 U x γ) (cloverField U (pathEnd4 x γ) μ₂ ν₂))
  euclInner v v

/-- Exact local `SU(2)` gauge invariance of `su2ColorFrameVol`. -/
theorem su2ColorFrameVol_gauge_invariant {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 L T → SU2) (U : Config4 L T) (x : Site4 L T) :
    su2ColorFrameVol (gaugeTransform4 g U) x = su2ColorFrameVol U x := by
  unfold su2ColorFrameVol su2CloverMag
  rw [cloverField_gaugeTransform, cloverField_gaugeTransform, cloverField_gaugeTransform,
    su2Ad_tripleVol]

/-- Exact local `SU(2)` gauge invariance of `su2CloverGTGShear`. -/
theorem su2CloverGTGShear_gauge_invariant {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 L T → SU2) (U : Config4 L T) (x : Site4 L T) (k : Fin 3) :
    su2CloverGTGShear (gaugeTransform4 g U) x k = su2CloverGTGShear U x k := by
  have hmag : ∀ i : Fin 3, su2CloverMag (gaugeTransform4 g U) x i = su2Ad (g x) (su2CloverMag U x i) := by
    intro i; fin_cases i <;> exact cloverField_gaugeTransform g U x _ _
  have helec : ∀ i : Fin 3, su2CloverElec (gaugeTransform4 g U) x i = su2Ad (g x) (su2CloverElec U x i) :=
    fun i => cloverField_gaugeTransform g U x 3 i.castSucc
  unfold su2CloverGTGShear lieGTGShear
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [helec i, hmag k, hmag i]
  change euclInner (su2Ad (g x) (su2CloverElec U x i))
      (su2Bracket (su2Ad (g x) (su2CloverMag U x k)) (su2Ad (g x) (su2CloverMag U x i))) =
    euclInner (su2CloverElec U x i) (su2Bracket (su2CloverMag U x k) (su2CloverMag U x i))
  rw [← su2Ad_bracket, su2Ad_euclInner]

/-- Exact local `SU(2)` gauge invariance of the multi-scale holonomy-transported commutator
`su2TransportedComm` for EVERY lattice path `γ`. -/
theorem su2TransportedComm_gauge_invariant {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 L T → SU2) (U : Config4 L T) (x : Site4 L T)
    (γ : List (Fin 4 × Bool)) (μ₁ ν₁ μ₂ ν₂ : Fin 4) :
    su2TransportedComm (gaugeTransform4 g U) x γ μ₁ ν₁ μ₂ ν₂ =
      su2TransportedComm U x γ μ₁ ν₁ μ₂ ν₂ := by
  unfold su2TransportedComm
  dsimp only
  rw [cloverField_gaugeTransform, cloverField_gaugeTransform, wilsonLoopHol4_gaugeTransform,
    ← su2Ad_mul, mul_assoc, inv_mul_cancel, mul_one, su2Ad_mul, ← su2Ad_bracket, su2Ad_euclInner]

/-- Uniform pointwise bound: `|su2ColorFrameVol U x| ≤ 1`. -/
theorem abs_su2ColorFrameVol_le_one {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) :
    |su2ColorFrameVol U x| ≤ 1 := by
  have hprod := tripleVol_sq_le_prod (su2CloverMag U x 0) (su2CloverMag U x 1) (su2CloverMag U x 2)
  have h0 : euclInner (su2CloverMag U x 0) (su2CloverMag U x 0) ≤ 1 := euclInner_cloverField_le_one U x 1 2
  have h1 : euclInner (su2CloverMag U x 1) (su2CloverMag U x 1) ≤ 1 := euclInner_cloverField_le_one U x 2 0
  have h2 : euclInner (su2CloverMag U x 2) (su2CloverMag U x 2) ≤ 1 := euclInner_cloverField_le_one U x 0 1
  have hn0 := euclInner_self_nonneg (su2CloverMag U x 0)
  have hn1 := euclInner_self_nonneg (su2CloverMag U x 1)
  have hn2 := euclInner_self_nonneg (su2CloverMag U x 2)
  have hsq : (su2ColorFrameVol U x) ^ 2 ≤ 1 := by
    unfold su2ColorFrameVol
    have h01 : euclInner (su2CloverMag U x 0) (su2CloverMag U x 0) *
        euclInner (su2CloverMag U x 1) (su2CloverMag U x 1) ≤ 1 := by
      nlinarith [h0, h1, hn0, hn1]
    nlinarith [hprod, h01, h2, hn2]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Uniform pointwise bound: `|su2CloverGTGShear U x k| ≤ 1`. -/
theorem abs_su2CloverGTGShear_le_one {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (k : Fin 3) :
    |su2CloverGTGShear U x k| ≤ 1 := by
  have hterm : ∀ i : Fin 3,
      |euclInner (su2CloverElec U x i) (su2.bracket (su2CloverMag U x k) (su2CloverMag U x i))| ≤
        if i = k then (0 : ℝ) else 1 := by
    intro i
    split_ifs with hik
    · subst hik
      rw [su2.bracket_self, euclInner_zero_right_local, abs_zero]
    · have hprod := tripleVol_sq_le_prod (su2CloverElec U x i)
        (su2CloverMag U x k) (su2CloverMag U x i)
      have he : euclInner (su2CloverElec U x i) (su2CloverElec U x i) ≤ 1 :=
        euclInner_cloverField_le_one U x 3 i.castSucc
      have hk_le : euclInner (su2CloverMag U x k) (su2CloverMag U x k) ≤ 1 := by
        fin_cases k <;> exact euclInner_cloverField_le_one U x _ _
      have hi_le : euclInner (su2CloverMag U x i) (su2CloverMag U x i) ≤ 1 := by
        fin_cases i <;> exact euclInner_cloverField_le_one U x _ _
      have hne := euclInner_self_nonneg (su2CloverElec U x i)
      have hnk := euclInner_self_nonneg (su2CloverMag U x k)
      have hni := euclInner_self_nonneg (su2CloverMag U x i)
      have h01 : euclInner (su2CloverElec U x i) (su2CloverElec U x i) *
          euclInner (su2CloverMag U x k) (su2CloverMag U x k) ≤ 1 := by nlinarith
      have hsq : (euclInner (su2CloverElec U x i)
          (su2.bracket (su2CloverMag U x k) (su2CloverMag U x i))) ^ 2 ≤ 1 := by
        change (lieTripleVol su2 (su2CloverElec U x i) (su2CloverMag U x k) (su2CloverMag U x i)) ^ 2 ≤ 1
        nlinarith
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  unfold su2CloverGTGShear lieGTGShear
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hsum : |∑ i : Fin 3, euclInner (su2CloverElec U x i)
      (su2.bracket (su2CloverMag U x k) (su2CloverMag U x i))| ≤ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
    fin_cases k <;> simp [Fin.sum_univ_three] <;> norm_num
  linarith

/-- Uniform pointwise bounds on `su2TransportedComm`: `0 ≤ K_γ ≤ 1`. -/
theorem su2TransportedComm_bounds {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (γ : List (Fin 4 × Bool)) (μ₁ ν₁ μ₂ ν₂ : Fin 4) :
    0 ≤ su2TransportedComm U x γ μ₁ ν₁ μ₂ ν₂ ∧
    su2TransportedComm U x γ μ₁ ν₁ μ₂ ν₂ ≤ 1 := by
  unfold su2TransportedComm
  dsimp only
  refine ⟨euclInner_self_nonneg _, ?_⟩
  rw [su2Bracket_norm_sq_eq, su2Ad_euclInner]
  have h1 := euclInner_cloverField_le_one U x μ₁ ν₁
  have h2 := euclInner_cloverField_le_one U (pathEnd4 x γ) μ₂ ν₂
  have hn1 := euclInner_self_nonneg (cloverField U x μ₁ ν₁)
  have hn2 := euclInner_self_nonneg (cloverField U (pathEnd4 x γ) μ₂ ν₂)
  nlinarith [sq_nonneg (euclInner (cloverField U x μ₁ ν₁)
    (su2Ad (wilsonLoopHol4 U x γ) (cloverField U (pathEnd4 x γ) μ₂ ν₂)))]

/-! ### 3B. Time-reflection parities, spatial `R_0` parity (`0++`), and all-`β` vanishing expectation -/

/-- Exact EVEN parity of `su2ColorFrameVol` under site-centered time reflection. -/
theorem su2ColorFrameVol_timeReflect_even {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) :
    su2ColorFrameVol (linkTimeReflect (siteCenterReflect x.2.2.2) U) x =
      su2ColorFrameVol U x := by
  unfold su2ColorFrameVol su2CloverMag
  rw [cloverField_spatial_timeReflect_even U x (by decide) (by decide),
    cloverField_spatial_timeReflect_even U x (by decide) (by decide),
    cloverField_spatial_timeReflect_even U x (by decide) (by decide)]

/-- Exact ODD parity of `su2CloverGTGShear` under site-centered time reflection. -/
theorem su2CloverGTGShear_timeReflect_odd {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (k : Fin 3) :
    su2CloverGTGShear (linkTimeReflect (siteCenterReflect x.2.2.2) U) x k =
      -su2CloverGTGShear U x k := by
  have hmag : ∀ i : Fin 3,
      su2CloverMag (linkTimeReflect (siteCenterReflect x.2.2.2) U) x i = su2CloverMag U x i := by
    intro i
    fin_cases i
    · exact cloverField_spatial_timeReflect_even U x (by decide) (by decide)
    · exact cloverField_spatial_timeReflect_even U x (by decide) (by decide)
    · exact cloverField_spatial_timeReflect_even U x (by decide) (by decide)
  have helec : ∀ i : Fin 3,
      su2CloverElec (linkTimeReflect (siteCenterReflect x.2.2.2) U) x i = -su2CloverElec U x i := by
    intro i
    have hk : i.castSucc ≠ (3 : Fin 4) := by fin_cases i <;> decide
    have h := cloverField_temporal_timeReflect_odd U x hk
    funext a
    exact congrFun h a
  unfold su2CloverGTGShear lieGTGShear
  have hsum : (∑ i : Fin 3, euclInner
        (su2CloverElec (linkTimeReflect (siteCenterReflect x.2.2.2) U) x i)
        (su2.bracket (su2CloverMag (linkTimeReflect (siteCenterReflect x.2.2.2) U) x k)
                     (su2CloverMag (linkTimeReflect (siteCenterReflect x.2.2.2) U) x i))) =
      -(∑ i : Fin 3, euclInner (su2CloverElec U x i)
        (su2.bracket (su2CloverMag U x k) (su2CloverMag U x i))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [helec i, hmag k, hmag i, euclInner_neg_left_local]
  rw [hsum]
  ring

/-- **Exact All-`β`, All-Volume Vanishing Expectation of Non-Abelian `dGTG` Clover Shear**:
for EVERY finite 4D periodic lattice `L × L × L × T`, EVERY coupling `β : ℝ`, EVERY site `x`,
and EVERY spatial direction `k : Fin 3`:
`wilsonExpect4 L T β (fun U => su2CloverGTGShear U x k) = 0`. -/
theorem wilson4D_cloverGTGShear_expect_zero (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ)
    (x : Site4 L T) (k : Fin 3) :
    wilsonExpect4 L T β (fun U => su2CloverGTGShear U x k) = 0 := by
  let θ := siteCenterReflect (T := T) x.2.2.2
  have hinv := siteCenterReflect_involutive (T := T) x.2.2.2
  have hstep := siteCenterReflect_step (T := T) x.2.2.2
  have hmp := measurePreserving_linkTimeReflect (L := L) (T := T) θ hinv hstep
  have h1 := hmp.integral_comp'
    (fun U : Config4 L T => su2CloverGTGShear U x k * wilsonWeight4 β U)
  have h2 : ∫ U : Config4 L T,
        su2CloverGTGShear (linkTimeReflectEquiv θ hinv hstep U) x k *
          wilsonWeight4 β (linkTimeReflectEquiv θ hinv hstep U) ∂configHaar4 L T =
      -(∫ U : Config4 L T, su2CloverGTGShear U x k * wilsonWeight4 β U ∂configHaar4 L T) := by
    have hpt : (fun U : Config4 L T =>
          su2CloverGTGShear (linkTimeReflectEquiv θ hinv hstep U) x k *
            wilsonWeight4 β (linkTimeReflectEquiv θ hinv hstep U)) =
        fun U => -(su2CloverGTGShear U x k * wilsonWeight4 β U) := by
      funext U
      change su2CloverGTGShear (linkTimeReflect θ U) x k *
          Real.exp (wilsonAction4 β (linkTimeReflect θ U)) =
        -(su2CloverGTGShear U x k * Real.exp (wilsonAction4 β U))
      rw [su2CloverGTGShear_timeReflect_odd U x k, wilsonAction4_linkTimeReflect hinv hstep β U]
      ring
    rw [hpt, integral_neg]
  have hint0 : ∫ U : Config4 L T, su2CloverGTGShear U x k * wilsonWeight4 β U ∂configHaar4 L T = 0 := by
    linarith
  unfold wilsonExpect4
  rw [hint0, mul_zero]

/-- Site reflection along spatial axis `0`: `(x₀, x₁, x₂, t) ↦ (θ x₀, x₁, x₂, t)`. -/
def siteSpaceReflect0 {L T : ℕ} (θ : Fin L → Fin L) (x : Site4 L T) : Site4 L T :=
  (θ x.1, x.2.1, x.2.2.1, x.2.2.2)

/-- Link reflection along spatial axis `0` (mirroring `linkTimeReflect` on coordinate `0`). -/
def linkSpaceReflect0 {L T : ℕ} [NeZero L] (θ : Fin L → Fin L) (U : Config4 L T) : Config4 L T :=
  fun e =>
    if e.2 = 0 then
      (U ((finPredMod (θ e.1.1), e.1.2.1, e.1.2.2.1, e.1.2.2.2), 0))⁻¹
    else
      U (siteSpaceReflect0 θ e.1, e.2)

/-- Flip axis-`0` step orientation along a lattice path. -/
def pathReflectSpace0 (ds : List (Fin 4 × Bool)) : List (Fin 4 × Bool) :=
  ds.map fun d => if d.1 = 0 then (0, !d.2) else d

private lemma stepDir4_siteSpaceReflect0 {L T : ℕ} [NeZero L] [NeZero T]
    {θ : Fin L → Fin L} (hstep : ∀ s, finSuccMod (θ (finSuccMod s)) = θ s)
    (y : Site4 L T) (d : Fin 4 × Bool) :
    siteSpaceReflect0 θ (stepDir4 y d) =
      stepDir4 (siteSpaceReflect0 θ y) (if d.1 = 0 then (0, !d.2) else d) := by
  have hback : ∀ s : Fin L, θ (finSuccMod s) = finPredMod (θ s) := fun s => by
    rw [← hstep s, finPredMod_finSuccMod]
  have hfwd : ∀ s : Fin L, θ (finPredMod s) = finSuccMod (θ s) := fun s => by
    have h1 := hstep (finPredMod s)
    rw [finSuccMod_finPredMod] at h1
    exact h1.symm
  rcases y with ⟨y0, y1, y2, y3⟩
  rcases d with ⟨μ, b⟩
  fin_cases μ <;> cases b <;>
    simp [siteSpaceReflect0, stepDir4, stepSite4, backSite4, hback, hfwd]

private lemma stepHol4_linkSpaceReflect0 {L T : ℕ} [NeZero L] [NeZero T]
    {θ : Fin L → Fin L} (hstep : ∀ s, finSuccMod (θ (finSuccMod s)) = θ s)
    (U : Config4 L T) (y : Site4 L T) (d : Fin 4 × Bool) :
    stepHol4 (linkSpaceReflect0 θ U) y d =
      stepHol4 U (siteSpaceReflect0 θ y) (if d.1 = 0 then (0, !d.2) else d) := by
  have hfwd : ∀ s : Fin L, θ (finPredMod s) = finSuccMod (θ s) := fun s => by
    have h1 := hstep (finPredMod s)
    rw [finSuccMod_finPredMod] at h1
    exact h1.symm
  rcases y with ⟨y0, y1, y2, y3⟩
  rcases d with ⟨μ, b⟩
  fin_cases μ <;> cases b <;>
    simp [stepHol4, linkSpaceReflect0, siteSpaceReflect0, backSite4, hfwd, finPredMod_finSuccMod]

private lemma wilsonLoopHol4_linkSpaceReflect0 {L T : ℕ} [NeZero L] [NeZero T]
    {θ : Fin L → Fin L} (hstep : ∀ s, finSuccMod (θ (finSuccMod s)) = θ s)
    (U : Config4 L T) (ds : List (Fin 4 × Bool)) (y : Site4 L T) :
    wilsonLoopHol4 (linkSpaceReflect0 θ U) y ds =
      wilsonLoopHol4 U (siteSpaceReflect0 θ y) (pathReflectSpace0 ds) := by
  induction ds generalizing y with
  | nil => rfl
  | cons d ds ih =>
    simp only [pathReflectSpace0, List.map_cons, wilsonLoopHol4]
    rw [stepHol4_linkSpaceReflect0 hstep, ih, stepDir4_siteSpaceReflect0 hstep]
    rfl

private lemma cloverField_spaceReflect0_no0 {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) {μ ν : Fin 4} (hμ : μ ≠ 0) (hν : ν ≠ 0) :
    cloverField (linkSpaceReflect0 (siteCenterReflect x.1) U) x μ ν = cloverField U x μ ν := by
  have hfix : siteSpaceReflect0 (siteCenterReflect x.1) x = x := by
    rcases x with ⟨x0, x1, x2, x3⟩
    simp [siteSpaceReflect0, siteCenterReflect_self]
  have hstep := siteCenterReflect_step (T := L) x.1
  have hfix_path : ∀ p : List (Fin 4 × Bool), (∀ d ∈ p, d.1 ≠ 0) → pathReflectSpace0 p = p := by
    intro p
    induction p with
    | nil => intro _; rfl
    | cons d ds ih =>
      intro hp
      simp only [pathReflectSpace0, List.map_cons]
      have hd : d.1 ≠ 0 := hp d (by simp)
      simp only [hd, ↓reduceIte]
      exact congrArg (d :: ·) (ih (fun e he => hp e (by simp [he])))
  funext a
  unfold cloverField
  rw [wilsonLoopHol4_linkSpaceReflect0 hstep, wilsonLoopHol4_linkSpaceReflect0 hstep,
    wilsonLoopHol4_linkSpaceReflect0 hstep, wilsonLoopHol4_linkSpaceReflect0 hstep, hfix,
    hfix_path _ (by simp [cloverPathPP, hμ, hν]),
    hfix_path _ (by simp [cloverPathNP, hμ, hν]),
    hfix_path _ (by simp [cloverPathNN, hμ, hν]),
    hfix_path _ (by simp [cloverPathPN, hμ, hν])]

private lemma cloverField_spaceReflect0_0k {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) {k : Fin 4} (hk : k ≠ 0) :
    cloverField (linkSpaceReflect0 (siteCenterReflect x.1) U) x 0 k = -cloverField U x 0 k := by
  have hfix : siteSpaceReflect0 (siteCenterReflect x.1) x = x := by
    rcases x with ⟨x0, x1, x2, x3⟩
    simp [siteSpaceReflect0, siteCenterReflect_self]
  have hstep := siteCenterReflect_step (T := L) x.1
  obtain ⟨c1, c2, c3, c4⟩ := cloverPaths_closed x 0 k
  have hpp : pathReflectSpace0 (cloverPathPP 0 k) = pathReverse (cloverPathNP 0 k) := by
    simp [pathReflectSpace0, pathReverse, cloverPathPP, cloverPathNP, hk]
  have hnp : pathReflectSpace0 (cloverPathNP 0 k) = pathReverse (cloverPathPP 0 k) := by
    simp [pathReflectSpace0, pathReverse, cloverPathPP, cloverPathNP, hk]
  have hnn : pathReflectSpace0 (cloverPathNN 0 k) = pathReverse (cloverPathPN 0 k) := by
    simp [pathReflectSpace0, pathReverse, cloverPathNN, cloverPathPN, hk]
  have hpn : pathReflectSpace0 (cloverPathPN 0 k) = pathReverse (cloverPathNN 0 k) := by
    simp [pathReflectSpace0, pathReverse, cloverPathNN, cloverPathPN, hk]
  have h1 : wilsonLoopHol4 (linkSpaceReflect0 (siteCenterReflect x.1) U) x (cloverPathPP 0 k) =
      (wilsonLoopHol4 U x (cloverPathNP 0 k))⁻¹ := by
    rw [wilsonLoopHol4_linkSpaceReflect0 hstep, hfix, hpp]
    simpa [c2] using wilsonLoopHol4_reverse U (cloverPathNP 0 k) x
  have h2 : wilsonLoopHol4 (linkSpaceReflect0 (siteCenterReflect x.1) U) x (cloverPathNP 0 k) =
      (wilsonLoopHol4 U x (cloverPathPP 0 k))⁻¹ := by
    rw [wilsonLoopHol4_linkSpaceReflect0 hstep, hfix, hnp]
    simpa [c1] using wilsonLoopHol4_reverse U (cloverPathPP 0 k) x
  have h3 : wilsonLoopHol4 (linkSpaceReflect0 (siteCenterReflect x.1) U) x (cloverPathNN 0 k) =
      (wilsonLoopHol4 U x (cloverPathPN 0 k))⁻¹ := by
    rw [wilsonLoopHol4_linkSpaceReflect0 hstep, hfix, hnn]
    simpa [c4] using wilsonLoopHol4_reverse U (cloverPathPN 0 k) x
  have h4 : wilsonLoopHol4 (linkSpaceReflect0 (siteCenterReflect x.1) U) x (cloverPathPN 0 k) =
      (wilsonLoopHol4 U x (cloverPathNN 0 k))⁻¹ := by
    rw [wilsonLoopHol4_linkSpaceReflect0 hstep, hfix, hpn]
    simpa [c3] using wilsonLoopHol4_reverse U (cloverPathNN 0 k) x
  funext a
  simp only [Pi.neg_apply]
  unfold cloverField
  rw [h1, h2, h3, h4, su2Im_inv, su2Im_inv, su2Im_inv, su2Im_inv]
  ring

private lemma cloverField_spaceReflect0_k0 {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) {k : Fin 4} (hk : k ≠ 0) :
    cloverField (linkSpaceReflect0 (siteCenterReflect x.1) U) x k 0 = -cloverField U x k 0 := by
  have hfix : siteSpaceReflect0 (siteCenterReflect x.1) x = x := by
    rcases x with ⟨x0, x1, x2, x3⟩
    simp [siteSpaceReflect0, siteCenterReflect_self]
  have hstep := siteCenterReflect_step (T := L) x.1
  obtain ⟨c1, c2, c3, c4⟩ := cloverPaths_closed x k 0
  have hpp : pathReflectSpace0 (cloverPathPP k 0) = pathReverse (cloverPathPN k 0) := by
    simp [pathReflectSpace0, pathReverse, cloverPathPP, cloverPathPN, hk]
  have hpn : pathReflectSpace0 (cloverPathPN k 0) = pathReverse (cloverPathPP k 0) := by
    simp [pathReflectSpace0, pathReverse, cloverPathPP, cloverPathPN, hk]
  have hnn : pathReflectSpace0 (cloverPathNN k 0) = pathReverse (cloverPathNP k 0) := by
    simp [pathReflectSpace0, pathReverse, cloverPathNN, cloverPathNP, hk]
  have hnp : pathReflectSpace0 (cloverPathNP k 0) = pathReverse (cloverPathNN k 0) := by
    simp [pathReflectSpace0, pathReverse, cloverPathNN, cloverPathNP, hk]
  have h1 : wilsonLoopHol4 (linkSpaceReflect0 (siteCenterReflect x.1) U) x (cloverPathPP k 0) =
      (wilsonLoopHol4 U x (cloverPathPN k 0))⁻¹ := by
    rw [wilsonLoopHol4_linkSpaceReflect0 hstep, hfix, hpp]
    simpa [c4] using wilsonLoopHol4_reverse U (cloverPathPN k 0) x
  have h2 : wilsonLoopHol4 (linkSpaceReflect0 (siteCenterReflect x.1) U) x (cloverPathNP k 0) =
      (wilsonLoopHol4 U x (cloverPathNN k 0))⁻¹ := by
    rw [wilsonLoopHol4_linkSpaceReflect0 hstep, hfix, hnp]
    simpa [c3] using wilsonLoopHol4_reverse U (cloverPathNN k 0) x
  have h3 : wilsonLoopHol4 (linkSpaceReflect0 (siteCenterReflect x.1) U) x (cloverPathNN k 0) =
      (wilsonLoopHol4 U x (cloverPathNP k 0))⁻¹ := by
    rw [wilsonLoopHol4_linkSpaceReflect0 hstep, hfix, hnn]
    simpa [c2] using wilsonLoopHol4_reverse U (cloverPathNP k 0) x
  have h4 : wilsonLoopHol4 (linkSpaceReflect0 (siteCenterReflect x.1) U) x (cloverPathPN k 0) =
      (wilsonLoopHol4 U x (cloverPathPP k 0))⁻¹ := by
    rw [wilsonLoopHol4_linkSpaceReflect0 hstep, hfix, hpn]
    simpa [c1] using wilsonLoopHol4_reverse U (cloverPathPP k 0) x
  funext a
  simp only [Pi.neg_apply]
  unfold cloverField
  rw [h1, h2, h3, h4, su2Im_inv, su2Im_inv, su2Im_inv, su2Im_inv]
  ring

/-- **Exact Spatial Parity `P = +1` (`0++`, NOT `0-+`) of `su2ColorFrameVol`**:
under site-centered spatial reflection `R_0` along axis `0`, `B_{12}` is even while both
`B_{20}` and `B_{01}` are odd, so `B_{12} · (B_{20} × B_{01})` is strictly invariant! -/
theorem su2ColorFrameVol_spaceReflect0_even {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) :
    su2ColorFrameVol (linkSpaceReflect0 (siteCenterReflect x.1) U) x =
      su2ColorFrameVol U x := by
  unfold su2ColorFrameVol su2CloverMag lieTripleVol
  rw [cloverField_spaceReflect0_no0 U x (by decide) (by decide),
    cloverField_spaceReflect0_k0 U x (by decide),
    cloverField_spaceReflect0_0k U x (by decide),
    su2.bracket_neg_left, su2.bracket_neg_right, neg_neg]

/-! ### 3C. Exact Abelian `U(1)`-subgroup nullity vs. non-vanishing `su2CloverShear` -/

/-- Predicate asserting that an `SU(2)` element lies in the embedded Abelian `U(1)_n` subgroup
generated by a fixed color axis `n : Vec 3` (equivalently `Im(q) = s • n` for some `s : ℝ`). -/
def InAbelianAxis (n : Vec 3) (q : SU2) : Prop :=
  ∃ s : ℝ, su2Im q = s • n

lemma inAbelianAxis_one (n : Vec 3) : InAbelianAxis n 1 := by
  refine ⟨0, ?_⟩
  funext a
  have h1 : (1 : SU2).1 1 = 0 := rfl
  have h2 : (1 : SU2).1 2 = 0 := rfl
  have h3 : (1 : SU2).1 3 = 0 := rfl
  fin_cases a <;> simp [su2Im, h1, h2, h3]

lemma inAbelianAxis_inv {n : Vec 3} {q : SU2} (hq : InAbelianAxis n q) :
    InAbelianAxis n q⁻¹ := by
  rcases hq with ⟨s, hs⟩
  refine ⟨-s, ?_⟩
  funext a
  have ha := congrFun hs a
  rw [su2Im_inv]
  change -su2Im q a = (-s • n) a
  rw [ha]
  simp

lemma inAbelianAxis_mul {n : Vec 3} {q₁ q₂ : SU2}
    (h₁ : InAbelianAxis n q₁) (h₂ : InAbelianAxis n q₂) :
    InAbelianAxis n (q₁ * q₂) := by
  rcases h₁ with ⟨s₁, hs₁⟩
  rcases h₂ with ⟨s₂, hs₂⟩
  refine ⟨q₁.1 0 * s₂ + q₂.1 0 * s₁, ?_⟩
  have h10 : q₁.1 1 = s₁ * n 0 := congrFun hs₁ 0
  have h11 : q₁.1 2 = s₁ * n 1 := congrFun hs₁ 1
  have h12 : q₁.1 3 = s₁ * n 2 := congrFun hs₁ 2
  have h20 : q₂.1 1 = s₂ * n 0 := congrFun hs₂ 0
  have h21 : q₂.1 2 = s₂ * n 1 := congrFun hs₂ 1
  have h22 : q₂.1 3 = s₂ * n 2 := congrFun hs₂ 2
  funext a
  fin_cases a
  · change SU2.qmul q₁.1 q₂.1 1 = (q₁.1 0 * s₂ + q₂.1 0 * s₁) * n 0
    simp only [SU2.qmul]; rw [h10, h11, h12, h20, h21, h22]; ring
  · change SU2.qmul q₁.1 q₂.1 2 = (q₁.1 0 * s₂ + q₂.1 0 * s₁) * n 1
    simp only [SU2.qmul]; rw [h10, h11, h12, h20, h21, h22]; ring
  · change SU2.qmul q₁.1 q₂.1 3 = (q₁.1 0 * s₂ + q₂.1 0 * s₁) * n 2
    simp only [SU2.qmul]; rw [h10, h11, h12, h20, h21, h22]; ring

private lemma su2Ad_inAbelianAxis_collinear {n : Vec 3} {q : SU2}
    (hq : InAbelianAxis n q) (c : ℝ) :
    ∃ c' : ℝ, su2Ad q (c • n) = c' • n := by
  rcases hq with ⟨s, hs⟩
  have hh : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 = 1 := q.2
  have h0 : q.1 1 = s * n 0 := congrFun hs 0
  have h1 : q.1 2 = s * n 1 := congrFun hs 1
  have h2 : q.1 3 = s * n 2 := congrFun hs 2
  rw [h0, h1, h2] at hh
  refine ⟨c, ?_⟩
  funext a
  fin_cases a
  · change su2Ad q (c • n) 0 = c * n 0
    simp only [su2Ad, pureQuat, SU2.qmul, SU2.qconj, Pi.smul_apply, smul_eq_mul]
    rw [h0, h1, h2]; linear_combination c * n 0 * hh
  · change su2Ad q (c • n) 1 = c * n 1
    simp only [su2Ad, pureQuat, SU2.qmul, SU2.qconj, Pi.smul_apply, smul_eq_mul]
    rw [h0, h1, h2]; linear_combination c * n 1 * hh
  · change su2Ad q (c • n) 2 = c * n 2
    simp only [su2Ad, pureQuat, SU2.qmul, SU2.qconj, Pi.smul_apply, smul_eq_mul]
    rw [h0, h1, h2]; linear_combination c * n 2 * hh

lemma wilsonLoopHol4_inAbelianAxis {L T : ℕ} [NeZero L] [NeZero T]
    {n : Vec 3} {U : Config4 L T} (hU : ∀ e, InAbelianAxis n (U e))
    (x : Site4 L T) (ds : List (Fin 4 × Bool)) :
    InAbelianAxis n (wilsonLoopHol4 U x ds) := by
  induction ds generalizing x with
  | nil => exact inAbelianAxis_one n
  | cons d ds ih =>
    simp only [wilsonLoopHol4]
    have hstep : InAbelianAxis n (stepHol4 U x d) := by
      rcases d with ⟨μ, b⟩
      cases b
      · exact inAbelianAxis_inv (hU _)
      · exact hU _
    exact inAbelianAxis_mul hstep (ih _)

lemma cloverField_collinear_of_abelian {L T : ℕ} [NeZero L] [NeZero T]
    {n : Vec 3} {U : Config4 L T} (hU : ∀ e, InAbelianAxis n (U e))
    (x : Site4 L T) (μ ν : Fin 4) :
    ∃ s : ℝ, cloverField U x μ ν = s • n := by
  obtain ⟨s1, h1⟩ := wilsonLoopHol4_inAbelianAxis hU x (cloverPathPP μ ν)
  obtain ⟨s2, h2⟩ := wilsonLoopHol4_inAbelianAxis hU x (cloverPathNP μ ν)
  obtain ⟨s3, h3⟩ := wilsonLoopHol4_inAbelianAxis hU x (cloverPathNN μ ν)
  obtain ⟨s4, h4⟩ := wilsonLoopHol4_inAbelianAxis hU x (cloverPathPN μ ν)
  refine ⟨(1 / 4 : ℝ) * (s1 + s2 + s3 + s4), ?_⟩
  funext a
  unfold cloverField
  rw [congrFun h1 a, congrFun h2 a, congrFun h3 a, congrFun h4 a]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **Exact `U(1)`-Subgroup Nullity of ALL Three New 4D Lattice `dGTG` Invariants**:
for EVERY embedded Abelian `U(1)_n` configuration `U : Config4 L T` (`∀ e, InAbelianAxis n (U e)`),
`su2ColorFrameVol`, `su2CloverGTGShear`, AND `su2TransportedComm` (for EVERY path `γ`)
vanish IDENTICALLY! -/
theorem abelian_dgtg_invariants_zero {L T : ℕ} [NeZero L] [NeZero T]
    {n : Vec 3} {U : Config4 L T} (hU : ∀ e, InAbelianAxis n (U e))
    (x : Site4 L T) (k : Fin 3) (γ : List (Fin 4 × Bool)) (μ₁ ν₁ μ₂ ν₂ : Fin 4) :
    su2ColorFrameVol U x = 0 ∧
    su2CloverGTGShear U x k = 0 ∧
    su2TransportedComm U x γ μ₁ ν₁ μ₂ ν₂ = 0 := by
  have hcol_br : ∀ (s₁ s₂ : ℝ), su2.bracket (s₁ • n) (s₂ • n) = 0 := fun s₁ s₂ => by
    rw [su2.bracket_smul_left, su2.bracket_smul_right, su2.bracket_self, smul_zero, smul_zero]
  have hmag : ∀ i : Fin 3, ∃ s : ℝ, su2CloverMag U x i = s • n := fun i => by
    fin_cases i <;> exact cloverField_collinear_of_abelian hU x _ _
  refine ⟨?_, ?_, ?_⟩
  · rcases hmag 1 with ⟨s1, h1⟩
    rcases hmag 2 with ⟨s2, h2⟩
    apply lieTripleVol_zero_of_commute su2
    rw [h1, h2]
    exact hcol_br s1 s2
  · apply lieGTGShear_zero_of_commute su2
    intro i
    rcases hmag k with ⟨sk, hk⟩
    rcases hmag i with ⟨si, hi⟩
    rw [hk, hi]
    exact hcol_br sk si
  · rcases cloverField_collinear_of_abelian hU x μ₁ ν₁ with ⟨s1, h1⟩
    rcases cloverField_collinear_of_abelian hU (pathEnd4 x γ) μ₂ ν₂ with ⟨s2, h2⟩
    obtain ⟨s2', h2'⟩ := su2Ad_inAbelianAxis_collinear
      (wilsonLoopHol4_inAbelianAxis hU x γ) s2
    unfold su2TransportedComm
    dsimp only
    rw [h1, h2, h2']
    have h0 : su2Bracket (s1 • n) (s2' • n) = 0 := hcol_br s1 s2'
    rw [h0, euclInner_zero_right_local]

/-- Explicit `U(1)`-subgroup witness separating `su2CloverGTGShear` (identically 0) from
ordinary quadratic `su2CloverShear` (strictly nonzero: `1 / 32 ≠ 0`) on the `3 × 3 × 3 × 3`
periodic lattice. -/
theorem exists_abelian_cloverShear_ne_zero :
    ∃ (n : Vec 3) (U : Config4 3 3) (x : Site4 3 3),
      (∀ e, InAbelianAxis n (U e)) ∧
      su2CloverGTGShear U x 0 = 0 ∧
      su2ColorFrameVol U x = 0 ∧
      su2CloverShear U x 0 ≠ 0 := by
  let q_i : SU2 := ⟨![0, 1, 0, 0], by norm_num⟩
  have hqi_ab : InAbelianAxis (eVec 0) q_i := by
    refine ⟨1, ?_⟩
    funext a; fin_cases a <;> simp [su2Im, q_i, eVec]
  let x₀ : Site4 3 3 := (0, 0, 0, 0)
  let eA : Link4 3 3 := ((0, 0, 0, 1), 1)
  let eB : Link4 3 3 := ((1, 0, 0, 0), 1)
  let U : Config4 3 3 := fun e => if e = eA ∨ e = eB then q_i else 1
  have hU_ab : ∀ e, InAbelianAxis (eVec 0) (U e) := fun e => by
    dsimp only [U]
    split_ifs
    · exact hqi_ab
    · exact inAbelianAxis_one (eVec 0)
  have hzero := abelian_dgtg_invariants_zero hU_ab x₀ 0 [] 0 1 2 3
  refine ⟨eVec 0, U, x₀, hU_ab, hzero.2.1, hzero.1, ?_⟩
  have h11 : (1 : SU2).1 1 = 0 := rfl
  have h12 : (1 : SU2).1 2 = 0 := rfl
  have h13 : (1 : SU2).1 3 = 0 := rfl
  have hB31 : cloverField U x₀ 3 1 = (1 / 4 : ℝ) • eVec 0 := by
    funext a
    fin_cases a <;>
      simp [cloverField, cloverPathPP, cloverPathNP, cloverPathNN, cloverPathPN,
        wilsonLoopHol4, stepHol4, stepDir4, stepSite4, backSite4, finSuccMod, finPredMod,
        U, x₀, eA, eB, q_i, su2Im, eVec, h11, h12, h13]
  have hB01 : cloverField U x₀ 0 1 = (1 / 4 : ℝ) • eVec 0 := by
    funext a
    fin_cases a <;>
      simp [cloverField, cloverPathPP, cloverPathNP, cloverPathNN, cloverPathPN,
        wilsonLoopHol4, stepHol4, stepDir4, stepSite4, backSite4, finSuccMod, finPredMod,
        U, x₀, eA, eB, q_i, su2Im, eVec, h11, h12, h13]
  have hB32 : cloverField U x₀ 3 2 = 0 := by
    funext a
    fin_cases a <;>
      simp [cloverField, cloverPathPP, cloverPathNP, cloverPathNN, cloverPathPN,
        wilsonLoopHol4, stepHol4, stepDir4, stepSite4, backSite4, finSuccMod, finPredMod,
        U, x₀, eA, eB, q_i, su2Im, h11, h12, h13]
  have hval : su2CloverShear U x₀ 0 = 1 / 32 := by
    unfold su2CloverShear
    rw [Fin.sum_univ_four]
    simp only [ne_eq, Fin.isValue, Fin.reduceEq, not_false_eq_true, and_self, ↓reduceIte,
      not_true_eq_false, and_false, false_and, zero_add, add_zero]
    rw [hB31, hB01, hB32]
    simp [vec3Dot, eVec]
    norm_num
  rw [hval]
  norm_num

end LatticeSU2dGTG

/-! ## 4. Exact 3-Point Non-Gaussian Witness & Strong-Coupling `Axis.SmallMean` Discharge -/

section NonGaussianAndStrongCoupling

/-- **Exact 3-Point Gaussian-Twin Breaking Theorem**:
on ANY probability/measure space `(Ω, μ)` invariant under a measurable sign involution
`e : Ω ≃ᵐ Ω` (e.g., field negation `A ↦ -A` on any centered Gaussian law or free Maxwell twin),
ANY `e`-odd functional `F` (`F (e x) = -F x`, such as cubic `lieTripleVol` or `lieGTGShear`)
and ANY `e`-even functional `Q` (`Q (e x) = Q x`, such as quadratic `T_{00}` or `T_{3k}^{clover}`)
have IDENTICALLY ZERO correlation: `∫ F x * Q x ∂μ = 0`. -/
theorem odd_degree_zero_symmetric_corr {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (e : Ω ≃ᵐ Ω) (hsym : MeasurePreserving e μ μ)
    {F Q : Ω → ℝ} (hF : ∀ x, F (e x) = -F x) (hQ : ∀ x, Q (e x) = Q x) :
    ∫ x, F x * Q x ∂μ = 0 := by
  have h1 : ∫ x, F (e x) * Q (e x) ∂μ = ∫ x, F x * Q x ∂μ :=
    hsym.integral_comp' (fun x => F x * Q x)
  have h2 : ∫ x, F (e x) * Q (e x) ∂μ = -(∫ x, F x * Q x ∂μ) := by
    have hpt : (fun x => F (e x) * Q (e x)) = fun x => -(F x * Q x) := by
      funext x; rw [hF x, hQ x]; ring
    rw [hpt, integral_neg]
  linarith

/-- **4D `SU(2)` Strong-Coupling `Axis.SmallMean` Discharge for Non-Abelian `dGTG` Observables**:
throughout `0 < β < √3 / 9`, localized `su2CloverGTGShear` (or `su2ColorFrameVol`) correlations
decay exponentially and discharge `Axis.SmallMean` via `su2_strong_coupling_lattice_shear_smallMean`. -/
theorem su2_dgtg_strong_coupling_smallMean
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < Real.sqrt 3 / 9)
    {R : ℕ} {M_F M_G : ℝ} (hMF : 0 ≤ M_F) (hMG : 0 ≤ M_G)
    {L T : ℕ → ℕ} [∀ k, NeZero (L k)] [∀ k, NeZero (T k)]
    {H : ℕ → Type*} [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
    (S : ∀ k, GlauberL2System (Link4 (L k) (T k)) (H k))
    (hρ : ∀ k, (S k).ρ = 3)
    (hC : ∀ k e f, (S k).C e f = wilson4DMatrix (su2Coeff β / 4) e f)
    (A B : ∀ k, Finset (Link4 (L k) (T k)))
    (ha : ∀ k, ∀ e ∈ A k, Feedback.dist e.1.2.2.2 ≤ R)
    (hd : ∀ k, ∀ e ∈ B k, k ≤ Feedback.dist e.1.2.2.2)
    (F G : ∀ k, H k)
    (hF_supp : ∀ k e, e ∉ A k → (S k).gNorm e (F k) = 0)
    (hG_dep : ∀ k e, e ∉ B k → (S k).cond e (G k) = G k)
    (hF_bd : ∀ k, ∑ e ∈ A k, (S k).gNorm e (F k) ≤ M_F)
    (hG_bd : ∀ k, ‖(S k).center (G k)‖ ≤ M_G) :
    Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) ^ 8 * |(S k).cov (F k) (G k)|)) atTop (𝓝 0) ∧
    Axis.SmallMean (fun k : ℕ => Real.sqrt ((k : ℝ) ^ 8 * |(S k).cov (F k) (G k)|)) :=
  (su2_strong_coupling_lattice_shear_smallMean hβ0 hβ1 hMF hMG S hρ hC A B ha hd F G
    hF_supp hG_dep hF_bd hG_bd).2

end NonGaussianAndStrongCoupling

end YMMassGap.RotationShear
