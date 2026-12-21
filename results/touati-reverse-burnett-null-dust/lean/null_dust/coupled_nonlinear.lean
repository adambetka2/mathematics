module
public import null_dust.kid_elimination
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.ContinuousMap.Compact
@[expose] public section
noncomputable section

/-!
# Coupled Oscillating Metric Perturbations & Concrete Einstein Nonlinear Contractions

This module establishes the wavelength-uniform coupled oscillating metric bounds and concrete
nonlinear Einstein contraction estimates closing the remaining analytic gaps in `null_dust`:

1. **Exact `3 × 3` Matrix Perturbation & Oscillating Conformal Metric `γ_λ = I + λ h_λ`**:
   - `posDef_add_pert` & `inv_pert_frob_le`: for any symmetric `3 × 3` perturbation `H` with
     `frobSq H ≤ (1/2)²`, `1 + H` is strictly positive definite, invertible, and satisfies
     `frobSq ((1 + H)⁻¹ - 1) ≤ 4 * frobSq H` and `frobSq ((1 + H)⁻¹ - (1 - H)) ≤ 4 * (frobSq H)²`.
   - `oscMetric_posDef_and_inv_bound`: for any smooth TT null-dust beam family `B`, there exist
     `λ_m > 0` and `M_g ≥ 0` such that the actual oscillating metric `γ_λ = I + λ h_λ` is
     symmetric positive definite on `closedBallE 1` with `|(γ_λ(x))⁻¹_{ij} - δ_{ij}| ≤ λ M_g`.
   - `oscMetric_tt_drift_bound`: exact cancellation of the `O(1)` oscillating harmonic-gauge
     Christoffel drift `∑_k (∂_k (λ h_{ki}) - (1/2) ∂_i (λ h_{kk}))`, leaving a uniform `O(λ)`
     bound on `closedBallE 1`.

2. **Wavelength-Uniform `O(λ)` Sobolev Operator Perturbation `oscLinPert : Patch →L[ℝ] Data`**:
   - `mulL2B`: bounded multiplication by continuous `L^∞(B)` weight fields on `L2B V`.
   - `oscLinPert` & `oscLinPert_norm_le`: explicit coupled linearized Einstein operator
     perturbation `δL_λ : H₀²(B; Sym²) × H₀¹(B; Sym²) →L[ℝ] L²(B; ℝ) × L²(B; ℝ³)` built directly
     from the actual inverse-metric defect `(γ_λ)⁻¹ - I` and `O(λ)` TT Christoffel drift,
     satisfying the wavelength-uniform operator norm bound `‖δL_λ‖ ≤ λ * C_op` for `λ ∈ (0, λ_m]`.

3. **Concrete Einstein Constraint Nonlinearities (`φ⁻⁷` and `(tr k)² - |k|²`)**:
   - `conformalRem u = (1 + u)⁻¹ ^ 7 - 1 + 7 u`: exact local quadratic Lipschitz bound
     `|conformalRem u - conformalRem v| ≤ 7 * 2^18 * (|u| + |v|) * |u - v|` for `|u|, |v| ≤ 1/2`.
   - `extrinsicQuad k = (tr k)² - |k|²` on `Sym2Tensor`: exact local quadratic Lipschitz bound
     `|extrinsicQuad k₁ - extrinsicQuad k₂| ≤ 4 * (‖k₁‖ + ‖k₂‖) * ‖k₁ - k₂‖`.
   - `conformal_extrinsic_contraction`: concrete Banach-space fixed-point contraction on
     `C(closedBallE 1, ℝ × Sym2Tensor)` for the actual `(φ⁻⁷, (tr k)² - |k|²)` Einstein
     nonlinearity with `O(λ²)` forcing for all `λ ∈ (0, λ₀]`.

4. **End-to-End Coupled Oscillating-Metric + Nonlinear + Zero-KID Global Sobolev Repair**:
   - `coupled_osc_nonlinear_repair`: directly instantiates `Wave3.Dust.nonlinear` with
     `Q_λ = oscLinPert B l + Q_nl`, verifying all smallness and Lipschitz contraction hypotheses
     explicitly for `λ ∈ (0, λ₀]`.
   - `coupled_null_dust_global_repair`: unifies `null_dust_source`, `kid_elimination`, and
     `oscLinPert` inside a single `half_fixed` contraction `z ↦ S0 (kidBalanced (d_λ - Q_λ z))`,
     yielding a **GLOBAL** zero-KID-obstruction coupled nonlinear repair on ALL of `ℝ³` and an
     exact full-ball equation on ALL of `unitBall` with uniform `O(λ²)` bounds!
-/

namespace Wave3.Dust

open Wave3.FreeTori
open Gromov.Physics Gromov.Physics.Einstein Gromov.Physics.Einstein.FlatCorrection
open Gromov.Physics.Einstein.SharpCost
open MeasureTheory Filter Topology Set
open scoped ContDiff BigOperators Matrix RealInnerProductSpace

/-! ### 1. Exact `3 × 3` Matrix Perturbation & Oscillating Conformal Metric `γ_λ = I + λ h_λ` -/

/-- Squared Frobenius norm `∑_{i,j} H_{ij}²` of a `3 × 3` matrix. -/
def frobSq (H : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (H i j) ^ 2

lemma frobSq_nonneg (H : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ frobSq H :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma entry_sq_le_frobSq (H : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (H i j) ^ 2 ≤ frobSq H := by
  unfold frobSq
  calc
    (H i j) ^ 2 ≤ ∑ b : Fin 3, (H i b) ^ 2 :=
      Finset.single_le_sum (fun b _ => sq_nonneg (H i b)) (Finset.mem_univ j)
    _ ≤ ∑ a : Fin 3, ∑ b : Fin 3, (H a b) ^ 2 :=
      Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg (H a b)) (Finset.mem_univ i)

lemma abs_entry_le_sqrt_frobSq (H : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    |H i j| ≤ Real.sqrt (frobSq H) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (entry_sq_le_frobSq H i j)

/-- Cauchy–Schwarz bound for the quadratic form of a `3 × 3` matrix:
`|∑_{i,j} v_i H_{ij} v_j| ≤ √(frobSq H) * (∑_i v_i²)`. -/
lemma abs_quadForm_le_frob (H : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    |∑ i : Fin 3, ∑ j : Fin 3, v i * H i j * v j| ≤
      Real.sqrt (frobSq H) * ∑ i : Fin 3, (v i) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun p => H p.1 p.2) (fun p => v p.1 * v p.2)
  have h1 : ∑ p : Fin 3 × Fin 3, H p.1 p.2 * (v p.1 * v p.2) =
      ∑ i : Fin 3, ∑ j : Fin 3, v i * H i j * v j := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ p : Fin 3 × Fin 3, (H p.1 p.2) ^ 2 = frobSq H := by
    rw [Fintype.sum_prod_type]; rfl
  have h3 : ∑ p : Fin 3 × Fin 3, (v p.1 * v p.2) ^ 2 = (∑ i : Fin 3, (v i) ^ 2) ^ 2 := by
    rw [Fintype.sum_prod_type, pow_two (∑ i : Fin 3, (v i) ^ 2), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, h3] at hcs
  have hnn : 0 ≤ Real.sqrt (frobSq H) * ∑ i : Fin 3, (v i) ^ 2 :=
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsq : |∑ i : Fin 3, ∑ j : Fin 3, v i * H i j * v j| ^ 2 ≤
      (Real.sqrt (frobSq H) * ∑ i : Fin 3, (v i) ^ 2) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (frobSq_nonneg H)]
    exact hcs
  nlinarith [abs_nonneg (∑ i : Fin 3, ∑ j : Fin 3, v i * H i j * v j)]

/-- Coercivity, positive definiteness, and invertibility of `1 + H` whenever `frobSq H ≤ (1/2)²`. -/
theorem posDef_add_pert {H : Matrix (Fin 3) (Fin 3) ℝ} (hsmall : frobSq H ≤ (1 / 2 : ℝ) ^ 2) :
    (∀ v : Fin 3 → ℝ, (1 / 2 : ℝ) * (∑ i : Fin 3, (v i) ^ 2) ≤
      ∑ i : Fin 3, ∑ j : Fin 3, v i * ((1 : Matrix (Fin 3) (Fin 3) ℝ) + H) i j * v j) ∧
    (∀ v : Fin 3 → ℝ, v ≠ 0 →
      0 < ∑ i : Fin 3, ∑ j : Fin 3, v i * ((1 : Matrix (Fin 3) (Fin 3) ℝ) + H) i j * v j) ∧
    IsUnit ((1 : Matrix (Fin 3) (Fin 3) ℝ) + H).det := by
  have hrt : Real.sqrt (frobSq H) ≤ 1 / 2 := by
    calc
      Real.sqrt (frobSq H) ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsmall
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  have hcoerc : ∀ v : Fin 3 → ℝ, (1 / 2 : ℝ) * (∑ i : Fin 3, (v i) ^ 2) ≤
      ∑ i : Fin 3, ∑ j : Fin 3, v i * ((1 : Matrix (Fin 3) (Fin 3) ℝ) + H) i j * v j := by
    intro v
    have hsplit : ∑ i : Fin 3, ∑ j : Fin 3, v i * ((1 : Matrix (Fin 3) (Fin 3) ℝ) + H) i j * v j =
        (∑ i : Fin 3, (v i) ^ 2) + ∑ i : Fin 3, ∑ j : Fin 3, v i * H i j * v j := by
      have hid : ∑ i : Fin 3, ∑ j : Fin 3, v i * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * v j =
          ∑ i : Fin 3, (v i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · simp [sq]
        · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [← hid, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp [Matrix.add_apply]; ring
    rw [hsplit]
    have hcs := abs_quadForm_le_frob H v
    have hlow : -(Real.sqrt (frobSq H) * ∑ i : Fin 3, (v i) ^ 2) ≤
        ∑ i : Fin 3, ∑ j : Fin 3, v i * H i j * v j := (abs_le.mp hcs).1
    have hvn : 0 ≤ ∑ i : Fin 3, (v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have hpos : ∀ v : Fin 3 → ℝ, v ≠ 0 →
      0 < ∑ i : Fin 3, ∑ j : Fin 3, v i * ((1 : Matrix (Fin 3) (Fin 3) ℝ) + H) i j * v j := by
    intro v hv
    have hex : ∃ i : Fin 3, v i ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    obtain ⟨i, hi⟩ := hex
    have hvpos : 0 < ∑ j : Fin 3, (v j) ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hi)
        (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i))
    linarith [hcoerc v]
  have hker : ∀ v : Fin 3 → ℝ, ((1 : Matrix (Fin 3) (Fin 3) ℝ) + H) *ᵥ v = 0 → v = 0 := by
    intro v hv
    by_contra hne
    have hgt := hpos v hne
    have hzero : ∑ i : Fin 3, ∑ j : Fin 3, v i * ((1 : Matrix (Fin 3) (Fin 3) ℝ) + H) i j * v j = 0 := by
      have hrew : ∑ i : Fin 3, ∑ j : Fin 3, v i * ((1 : Matrix (Fin 3) (Fin 3) ℝ) + H) i j * v j =
          ∑ i : Fin 3, v i * (((1 : Matrix (Fin 3) (Fin 3) ℝ) + H) *ᵥ v) i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold Matrix.mulVec dotProduct
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hrew, hv]; simp
    linarith
  have hdet_ne : ((1 : Matrix (Fin 3) (Fin 3) ℝ) + H).det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    exact hv_ne (hker v hv0)
  exact ⟨hcoerc, hpos, isUnit_iff_ne_zero.mpr hdet_ne⟩

/-- **Exact `O(λ)` and `O(λ²)` Frobenius Inverse-Matrix Perturbation Bounds:**
For any `3 × 3` matrix `H` with `frobSq H ≤ (1/2)²`, writing `γ = 1 + H`:
1. `frobSq (γ⁻¹ - 1) ≤ 4 * frobSq H`, so every entry satisfies `|(γ⁻¹ - 1)_{ij}| ≤ 2 √(frobSq H)`.
2. `frobSq (γ⁻¹ - (1 - H)) ≤ 4 * (frobSq H)²`. -/
theorem inv_pert_frob_le {H : Matrix (Fin 3) (Fin 3) ℝ} (hsmall : frobSq H ≤ (1 / 2 : ℝ) ^ 2) :
    let γ : Matrix (Fin 3) (Fin 3) ℝ := 1 + H
    frobSq (γ⁻¹ - 1) ≤ 4 * frobSq H ∧
    frobSq (γ⁻¹ - (1 - H)) ≤ 4 * (frobSq H) ^ 2 := by
  intro γ
  obtain ⟨hcoerc, _, hunit⟩ := posDef_add_pert hsmall
  -- Key column-wise bound: for any w : Fin 3 → ℝ, ‖γ⁻¹ w‖₂² ≤ 4 ‖w‖₂²
  have hcol : ∀ w : Fin 3 → ℝ, ∑ i : Fin 3, (γ⁻¹ *ᵥ w) i ^ 2 ≤ 4 * ∑ i : Fin 3, (w i) ^ 2 := by
    intro w
    let u := γ⁻¹ *ᵥ w
    have hgu : γ *ᵥ u = w := by
      simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv γ hunit, Matrix.one_mulVec]
    have h1 := hcoerc u
    have hpair : ∑ i : Fin 3, ∑ j : Fin 3, u i * γ i j * u j = ∑ i : Fin 3, u i * w i := by
      have hrew : ∑ i : Fin 3, ∑ j : Fin 3, u i * γ i j * u j = ∑ i : Fin 3, u i * (γ *ᵥ u) i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold Matrix.mulVec dotProduct
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hrew, hgu]
    rw [hpair] at h1
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w
    have hunn : 0 ≤ ∑ i : Fin 3, (u i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hwnn : 0 ≤ ∑ i : Fin 3, (w i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq : ((1 / 2 : ℝ) * ∑ i : Fin 3, (u i) ^ 2) ^ 2 ≤
        (∑ i : Fin 3, (u i) ^ 2) * (∑ i : Fin 3, (w i) ^ 2) :=
      (pow_le_pow_left₀ (by positivity) h1 2).trans hcs
    by_cases hu0 : ∑ i : Fin 3, (u i) ^ 2 = 0
    · rw [hu0]; positivity
    · have hupos : 0 < ∑ i : Fin 3, (u i) ^ 2 := lt_of_le_of_ne hunn (Ne.symm hu0)
      nlinarith
  -- Matrix product bound: frobSq (γ⁻¹ * A) ≤ 4 * frobSq A
  have hmul_frob : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, frobSq (γ⁻¹ * A) ≤ 4 * frobSq A := fun A => by
    unfold frobSq
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hc := hcol (fun i => A i j)
    have heq : ∀ i : Fin 3, (γ⁻¹ * A) i j = (γ⁻¹ *ᵥ (fun k => A k j)) i := fun i => rfl
    simp_rw [heq]
    exact hc
  -- First identity: γ⁻¹ - 1 = -(γ⁻¹ * H)
  have hid1 : γ⁻¹ - 1 = -(γ⁻¹ * H) := by
    have hm : γ⁻¹ * γ = 1 := Matrix.nonsing_inv_mul γ hunit
    have hexp : γ⁻¹ * (1 + H) = 1 := hm
    rw [Matrix.mul_add, Matrix.mul_one] at hexp
    calc
      γ⁻¹ - 1 = γ⁻¹ - (γ⁻¹ + γ⁻¹ * H) := by rw [hexp]
      _ = -(γ⁻¹ * H) := by abel
  -- Second identity: γ⁻¹ - (1 - H) = γ⁻¹ * (H * H)
  have hid2 : γ⁻¹ - (1 - H) = γ⁻¹ * (H * H) := by
    calc
      γ⁻¹ - (1 - H) = (γ⁻¹ - 1) + H := by abel
      _ = -(γ⁻¹ * H) + 1 * H := by rw [hid1, Matrix.one_mul]
      _ = -((γ⁻¹ - 1) * H) := by rw [Matrix.sub_mul, Matrix.one_mul]; abel
      _ = -(-(γ⁻¹ * H) * H) := by rw [hid1]
      _ = γ⁻¹ * (H * H) := by rw [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  -- Submultiplicativity: frobSq (H * H) ≤ (frobSq H)²
  have hsubmul : frobSq (H * H) ≤ (frobSq H) ^ 2 := by
    unfold frobSq
    have hentry : ∀ i j : Fin 3, ((H * H) i j) ^ 2 ≤
        (∑ k : Fin 3, (H i k) ^ 2) * (∑ k : Fin 3, (H k j) ^ 2) := fun i j => by
      simpa [Matrix.mul_apply] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => H i k) (fun k => H k j)
    calc
      ∑ i : Fin 3, ∑ j : Fin 3, ((H * H) i j) ^ 2
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, (∑ k : Fin 3, (H i k) ^ 2) * (∑ k : Fin 3, (H k j) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
      _ = (∑ i : Fin 3, ∑ k : Fin 3, (H i k) ^ 2) * (∑ j : Fin 3, ∑ k : Fin 3, (H k j) ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ i : Fin 3, ∑ j : Fin 3, (H i j) ^ 2) ^ 2 := by
          rw [pow_two (∑ i : Fin 3, ∑ j : Fin 3, (H i j) ^ 2)]
          congr 1
          exact Finset.sum_comm
  refine ⟨?_, ?_⟩
  · rw [hid1]
    have hneg : frobSq (-(γ⁻¹ * H)) = frobSq (γ⁻¹ * H) := by
      unfold frobSq; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp
    rw [hneg]
    exact hmul_frob H
  · rw [hid2]
    exact (hmul_frob (H * H)).trans (mul_le_mul_of_nonneg_left hsubmul (by norm_num))

/-- The actual oscillating conformal metric `γ_λ(x) = I + λ h_λ(x)` as a `3 × 3` matrix. -/
def oscMetric {J : Type} [Fintype J] (B : J → NullDustBeam) (l : ℝ) (x : X) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  1 + Matrix.of (fun i j => waveMetricPert B l i j x)

/-- **Uniform Positivity & `O(λ)` Inverse Metric Bound for `γ_λ = I + λ h_λ` on `closedBallE 1`:**
For any smooth TT null-dust beam family `B`, there exist `λ_m ∈ (0, 1]` and `M_g ≥ 0` such that
for ALL `λ ∈ (0, λ_m]` and ALL `x ∈ closedBallE 1`:
1. `oscMetric B l x` is symmetric and strictly positive definite,
2. Every entry of `(oscMetric B l x)⁻¹ - 1` is bounded by `λ * M_g`. -/
theorem oscMetric_posDef_and_inv_bound {J : Type} [Fintype J]
    (B : J → NullDustBeam) (hB : ∀ a, IsTTBeam (B a)) :
    ∃ (l_m M_g : ℝ), 0 < l_m ∧ l_m ≤ 1 ∧ 0 ≤ M_g ∧
      ∀ l : ℝ, 0 < l → l ≤ l_m → ∀ x ∈ closedBallE 1,
        (∀ i j, oscMetric B l x i j = oscMetric B l x j i) ∧
        (∀ v : Fin 3 → ℝ, (1 / 2 : ℝ) * (∑ i : Fin 3, (v i) ^ 2) ≤
          ∑ i : Fin 3, ∑ j : Fin 3, v i * oscMetric B l x i j * v j) ∧
        IsUnit (oscMetric B l x).det ∧
        ∀ i j : Fin 3, |((oscMetric B l x)⁻¹ - 1) i j| ≤ l * M_g := by
  let maj : X → ℝ := fun x =>
    ∑ i : Fin 3, ∑ j : Fin 3, (∑ a : J, |(B a).amp x * (B a).pol i j x|) ^ 2
  have hmaj_cont : Continuous maj :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_finsetSum _ fun a _ =>
        ((hB a).smooth_amp.continuous.mul ((hB a).smooth_pol i j).continuous).abs).pow 2
  obtain ⟨K0, hK0⟩ := (closedBallE_isCompact 1).exists_bound_of_continuousOn hmaj_cont.continuousOn
  let M_frob : ℝ := Real.sqrt (max K0 0)
  have hMf_nn : 0 ≤ M_frob := Real.sqrt_nonneg _
  have hmaj_le : ∀ x ∈ closedBallE 1, maj x ≤ M_frob ^ 2 := fun x hx => by
    rw [Real.sq_sqrt (le_max_right K0 0)]
    have h1 := hK0 x hx
    rw [Real.norm_eq_abs] at h1
    exact ((le_abs_self _).trans h1).trans (le_max_left K0 0)
  let l_m : ℝ := min 1 (1 / (2 * (M_frob + 1)))
  have hlm_pos : 0 < l_m := lt_min one_pos (by positivity)
  have hlm_le1 : l_m ≤ 1 := min_le_left _ _
  refine ⟨l_m, 2 * M_frob, hlm_pos, hlm_le1, by positivity, fun l hl hll x hx => ?_⟩
  let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => waveMetricPert B l i j x
  have hH_frob : frobSq H ≤ (l * M_frob) ^ 2 := by
    have h1 : frobSq H ≤ l ^ 2 * maj x := by
      unfold frobSq H maj waveMetricPert
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [Matrix.of_apply]
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg l)
      have habs : |∑ a : J, (B a).amp x * (B a).pol i j x * Real.cos ((B a).phase x / l)| ≤
          ∑ a : J, |(B a).amp x * (B a).pol i j x| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      have hsq : |∑ a : J, (B a).amp x * (B a).pol i j x * Real.cos ((B a).phase x / l)| ^ 2 ≤
          (∑ a : J, |(B a).amp x * (B a).pol i j x|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs] at hsq
    calc
      frobSq H ≤ l ^ 2 * maj x := h1
      _ ≤ l ^ 2 * M_frob ^ 2 := mul_le_mul_of_nonneg_left (hmaj_le x hx) (sq_nonneg l)
      _ = (l * M_frob) ^ 2 := by ring
  have hlm_half : l * M_frob ≤ 1 / 2 := by
    have h2 : l ≤ 1 / (2 * (M_frob + 1)) := hll.trans (min_le_right _ _)
    have h3 : l * (2 * (M_frob + 1)) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 2 * (M_frob + 1))).mp h2
    nlinarith
  have hsmall : frobSq H ≤ (1 / 2 : ℝ) ^ 2 :=
    hH_frob.trans (pow_le_pow_left₀ (mul_nonneg hl.le hMf_nn) hlm_half 2)
  obtain ⟨hcoerc, _, hunit⟩ := posDef_add_pert hsmall
  have hinv := (inv_pert_frob_le hsmall).1
  refine ⟨fun i j => ?_, hcoerc, hunit, fun i j => ?_⟩
  · unfold oscMetric waveMetricPert
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.one_apply]
    congr 1
    · by_cases h : i = j <;> simp [h, eq_comm]
    · congr 1
      refine Finset.sum_congr rfl fun a _ => by rw [(hB a).pol_symm i j x]
  · have h1 := abs_entry_le_sqrt_frobSq ((oscMetric B l x)⁻¹ - 1) i j
    have h2 : frobSq ((oscMetric B l x)⁻¹ - 1) ≤ (2 * (l * M_frob)) ^ 2 := by
      calc
        frobSq ((oscMetric B l x)⁻¹ - 1) ≤ 4 * frobSq H := hinv
        _ ≤ 4 * (l * M_frob) ^ 2 := mul_le_mul_of_nonneg_left hH_frob (by norm_num)
        _ = (2 * (l * M_frob)) ^ 2 := by ring
    calc
      |((oscMetric B l x)⁻¹ - 1) i j| ≤ Real.sqrt (frobSq ((oscMetric B l x)⁻¹ - 1)) := h1
      _ ≤ Real.sqrt ((2 * (l * M_frob)) ^ 2) := Real.sqrt_le_sqrt h2
      _ = 2 * (l * M_frob) := Real.sqrt_sq (by positivity)
      _ = l * (2 * M_frob) := by ring

/-- **Exact Harmonic/TT Christoffel Drift Cancellation (`O(λ)` Uniform Bound):**
For the oscillating TT metric perturbation `h_λ = waveMetricPert B l`, the contracted first-order
Christoffel drift `∑_k (∂_k h_{ki} - (1/2) ∂_i (tr h))` has **ZERO `O(1)` oscillating part**
(cancelled identically by `pol_traceFree` and `pol_transverse`) and is uniformly bounded by
`λ * M_Γ` on `closedBallE 1` for all `λ ∈ (0, 1]`. -/
theorem oscMetric_tt_drift_bound {J : Type} [Fintype J]
    (B : J → NullDustBeam) (hB : ∀ a, IsTTBeam (B a)) :
    ∃ M_Γ : ℝ, 0 ≤ M_Γ ∧ ∀ l : ℝ, 0 < l → l ≤ 1 → ∀ (i : I), ∀ x ∈ closedBallE 1,
      |(∑ k : I, D (waveMetricPert B l k i) k x) -
        (1 / 2 : ℝ) * D (fun y => ∑ m : I, waveMetricPert B l m m y) i x| ≤ l * M_Γ := by
  -- Exact identity for the contracted Christoffel drift (O(1) part vanishes identically!)
  have hdrift_eq : ∀ (l : ℝ) (hl : l ≠ 0) (i : I) (x : X),
      (∑ k : I, D (waveMetricPert B l k i) k x) -
        (1 / 2 : ℝ) * D (fun y => ∑ m : I, waveMetricPert B l m m y) i x =
      l * ∑ a : J, (∑ k : I, D (fun y => (B a).amp y * (B a).pol k i y) k x) *
        Real.cos ((B a).phase x / l) := by
    intro l hl i x
    have htr0 : (fun y => ∑ m : I, waveMetricPert B l m m y) = fun _ => (0 : ℝ) := by
      funext y
      unfold waveMetricPert
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h0 : ∀ a : J, ∑ m : I, (B a).amp y * (B a).pol m m y * Real.cos ((B a).phase y / l) = 0 := by
        intro a
        have hfac : ∑ m : I, (B a).amp y * (B a).pol m m y * Real.cos ((B a).phase y / l) =
            (B a).amp y * Real.cos ((B a).phase y / l) * ∑ m : I, (B a).pol m m y := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
        rw [hfac, (hB a).pol_traceFree y, mul_zero]
      simp [h0]
    rw [htr0, show D (fun _ : X => (0 : ℝ)) i x = 0 by simp [D], mul_zero, sub_zero]
    have hdk : ∀ k : I, D (waveMetricPert B l k i) k x =
        l * ∑ a : J, (D (fun y => (B a).amp y * (B a).pol k i y) k x * Real.cos ((B a).phase x / l) -
          l⁻¹ * ((B a).amp x * (B a).pol k i x * D (B a).phase k x) * Real.sin ((B a).phase x / l)) := fun k => by
      let F : J → Field := fun a => (fun y => (B a).amp y * (B a).pol k i y) * C (baseMode (B a).phase) l
      have hF : ∀ a : J, Smooth (F a) := fun a =>
        ((hB a).smooth_amp.mul ((hB a).smooth_pol k i)).mul (smoothC (hB a).smooth_phase l)
      have hEq : waveMetricPert B l k i = l • (fun y => ∑ a : J, F a y) := by
        funext y; simp [waveMetricPert, F, baseMode_C]
      change jet (waveMetricPert B l k i) (.inl k) x = _
      rw [hEq, jet_scale (ContDiff.sum fun a _ => hF a), jet_sum hF]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      have hj := cosJet (m := baseMode (B a).phase) (f := fun y => (B a).amp y * (B a).pol k i y)
        (hB a).smooth_phase ((hB a).smooth_amp.mul ((hB a).smooth_pol k i)) l (.inl k) x
      have hbm : (baseMode (B a).phase).phase = (B a).phase := rfl
      simpa [F, jet, crossTerm, principal, baseMode_C, baseMode_S, hbm] using hj
    simp_rw [hdk]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    have htrans : ∑ k : I, l⁻¹ * ((B a).amp x * (B a).pol k i x * D (B a).phase k x) *
        Real.sin ((B a).phase x / l) = 0 := by
      have hfac : ∑ k : I, l⁻¹ * ((B a).amp x * (B a).pol k i x * D (B a).phase k x) *
          Real.sin ((B a).phase x / l) =
          l⁻¹ * (B a).amp x * Real.sin ((B a).phase x / l) *
            ∑ k : I, (B a).pol i k x * D (B a).phase k x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [(hB a).pol_symm k i x]; ring
      rw [hfac, (hB a).pol_transverse i x, mul_zero]
    rw [htrans, sub_zero]
  let maj : X → ℝ := fun x =>
    ∑ i : I, ∑ a : J, |∑ k : I, D (fun y => (B a).amp y * (B a).pol k i y) k x|
  have hmaj_cont : Continuous maj :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ =>
      (continuous_finsetSum _ fun k _ =>
        (smoothD ((hB a).smooth_amp.mul ((hB a).smooth_pol k i)) k).continuous).abs
  obtain ⟨M0, hM0⟩ := (closedBallE_isCompact 1).exists_bound_of_continuousOn hmaj_cont.continuousOn
  refine ⟨|M0|, abs_nonneg _, fun l hl _ i x hx => ?_⟩
  rw [hdrift_eq l hl.ne' i x, abs_mul, abs_of_pos hl]
  refine mul_le_mul_of_nonneg_left ?_ hl.le
  have h1 : |∑ a : J, (∑ k : I, D (fun y => (B a).amp y * (B a).pol k i y) k x) *
      Real.cos ((B a).phase x / l)| ≤ maj x := by
    calc
      |∑ a : J, (∑ k : I, D (fun y => (B a).amp y * (B a).pol k i y) k x) *
          Real.cos ((B a).phase x / l)|
        ≤ ∑ a : J, |(∑ k : I, D (fun y => (B a).amp y * (B a).pol k i y) k x) *
            Real.cos ((B a).phase x / l)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : J, |∑ k : I, D (fun y => (B a).amp y * (B a).pol k i y) k x| :=
          Finset.sum_le_sum fun a _ => by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      _ ≤ maj x := by
          unfold maj
          exact Finset.single_le_sum
            (f := fun m => ∑ a : J, |∑ k : I, D (fun y => (B a).amp y * (B a).pol k m y) k x|)
            (fun m _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ i)
  have h2 := hM0 x hx
  rw [Real.norm_eq_abs] at h2
  exact h1.trans ((le_abs_self _).trans (h2.trans (le_abs_self _)))

/-! ### 2. Wavelength-Uniform `O(λ)` Sobolev Operator Perturbation `oscLinPert : Patch →L[ℝ] Data` -/

lemma mulL2B_memLp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : Vec 3 → ℝ) (ha : Continuous a) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x ∈ unitBall, |a x| ≤ M) (f : L2B V) :
    MemLp (fun x => a x • (f : Vec 3 → V) x) 2 (volume.restrict unitBall) := by
  have hf := Lp.memLp f
  refine MemLp.mono (hf.const_smul M)
    ((ha.aestronglyMeasurable).smul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem unitBall_measurableSet] with x hx
  rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)

/-- Bounded linear multiplication operator `f ↦ a · f` on `L2B V` for any continuous weight `a`
bounded by `M` on `unitBall`. -/
def mulL2B {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : Vec 3 → ℝ) (ha : Continuous a) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x ∈ unitBall, |a x| ≤ M) : L2B V →L[ℝ] L2B V :=
  LinearMap.mkContinuous
    { toFun := fun f => (mulL2B_memLp a ha hM hb f).toLp (fun x => a x • (f : Vec 3 → V) x)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(mulL2B_memLp a ha hM hb (f + g)).coeFn_toLp,
          Lp.coeFn_add ((mulL2B_memLp a ha hM hb f).toLp _) ((mulL2B_memLp a ha hM hb g).toLp _),
          (mulL2B_memLp a ha hM hb f).coeFn_toLp, (mulL2B_memLp a ha hM hb g).coeFn_toLp,
          Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, smul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(mulL2B_memLp a ha hM hb (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((mulL2B_memLp a ha hM hb f).toLp _),
          (mulL2B_memLp a ha hM hb f).coeFn_toLp, Lp.coeFn_smul c f] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_comm] }
    M (fun f => by
      change ‖(mulL2B_memLp a ha hM hb f).toLp (fun x => a x • (f : Vec 3 → V) x)‖ ≤ M * ‖f‖
      have hle : ∀ᵐ x ∂volume.restrict unitBall,
          ‖((mulL2B_memLp a ha hM hb f).toLp (fun x => a x • (f : Vec 3 → V) x) : Vec 3 → V) x‖ ≤
          ‖(M • f : L2B V) x‖ := by
        filter_upwards [(mulL2B_memLp a ha hM hb f).coeFn_toLp, Lp.coeFn_smul M f,
          ae_restrict_mem unitBall_measurableSet] with x h1 h2 hx
        rw [h1, h2, Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hM]
        exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)
      have hnorm : ‖(mulL2B_memLp a ha hM hb f).toLp (fun x => a x • (f : Vec 3 → V) x)‖ ≤ ‖M • f‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top (M • f)) ?_
        exact eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hle
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hM] at hnorm
      exact hnorm)

lemma mulL2B_eq_of_bounds {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : Vec 3 → ℝ) (ha₁ ha₂ : Continuous a) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hb₁ : ∀ x ∈ unitBall, |a x| ≤ M₁) (hb₂ : ∀ x ∈ unitBall, |a x| ≤ M₂) :
    mulL2B (V := V) a ha₁ hM₁ hb₁ = mulL2B (V := V) a ha₂ hM₂ hb₂ := by
  ext1 f
  apply Lp.ext
  filter_upwards [(mulL2B_memLp a ha₁ hM₁ hb₁ f).coeFn_toLp,
    (mulL2B_memLp a ha₂ hM₂ hb₂ f).coeFn_toLp] with x h1 h2
  exact h1.trans h2.symm

lemma mulL2B_opNorm_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : Vec 3 → ℝ) (ha : Continuous a) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x ∈ unitBall, |a x| ≤ M) :
    ‖mulL2B (V := V) a ha hM hb‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ hM _

/-- Coordinate projection `L2B Sym2Tensor →L[ℝ] L2B ℝ` onto matrix entry `(i, j)`. -/
def entryL2B (i j : Fin 3) : L2B Sym2Tensor →L[ℝ] L2B ℝ :=
  (Sym2Tensor.entryCLM i j).compLpL 2 (volume.restrict unitBall)

lemma entryL2B_opNorm_le (i j : Fin 3) : ‖entryL2B i j‖ ≤ 1 := by
  have h1 : ‖Sym2Tensor.entryCLM i j‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun S => by
      simpa [Real.norm_eq_abs] using Sym2Tensor.entry_abs_le_norm S i j
  exact (ContinuousLinearMap.norm_compLpL_le (Sym2Tensor.entryCLM i j)).trans h1

/-- Embed scalar `L2B ℝ` into the `j`-th coordinate of `L2B EuclVec`. -/
def coordEmbedE3 (j : Fin 3) : ℝ →L[ℝ] EuclVec :=
  LinearMap.mkContinuous
    { toFun := fun r => toE3 (Pi.single j r)
      map_add' := fun a b => by
        rw [Pi.single_add, map_add]
      map_smul' := fun c a => by
        rw [RingHom.id_apply, Pi.single_smul, map_smul] }
    1 (fun r => by
      change ‖toE3 (Pi.single j r)‖ ≤ 1 * ‖r‖
      rw [one_mul, Real.norm_eq_abs]
      have hsq : ‖toE3 (Pi.single j r)‖ ^ 2 = r ^ 2 := by
        rw [norm_toE3_sq, euclNormSq]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Pi.single_eq_of_ne hij]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      nlinarith [sq_abs r, abs_nonneg r, norm_nonneg (toE3 (Pi.single j r))])

def coordEmbedL2B (j : Fin 3) : L2B ℝ →L[ℝ] L2B EuclVec :=
  (coordEmbedE3 j).compLpL 2 (volume.restrict unitBall)

lemma coordEmbedL2B_opNorm_le (j : Fin 3) : ‖coordEmbedL2B j‖ ≤ 1 := by
  have h1 : ‖coordEmbedE3 j‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact (ContinuousLinearMap.norm_compLpL_le (coordEmbedE3 j)).trans h1

lemma restrictB_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (u : L2R3 V) :
    ‖restrictB u‖ ≤ ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) ?_
  rw [eLpNorm_congr_ae (restrictB_coeFn u)]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- Second weak derivative of `h : H02 Sym2Tensor` restricted to `L2B Sym2Tensor`. -/
def h02D2B (a b : Fin 3) : H02 Sym2Tensor →L[ℝ] L2B Sym2Tensor :=
  restrictB.comp ((H2Space.d2CLM a b).comp (H02Submodule Sym2Tensor).subtypeL)

/-- First weak derivative of `h : H02 Sym2Tensor` restricted to `L2B Sym2Tensor`. -/
def h02D1B (a : Fin 3) : H02 Sym2Tensor →L[ℝ] L2B Sym2Tensor :=
  restrictB.comp ((H2Space.d1CLM a).comp (H02Submodule Sym2Tensor).subtypeL)

/-- First weak derivative of `k : H01 Sym2Tensor` restricted to `L2B Sym2Tensor`. -/
def h01D1B (a : Fin 3) : H01 Sym2Tensor →L[ℝ] L2B Sym2Tensor :=
  restrictB.comp ((H1Space.d1CLM a).comp (H01Submodule Sym2Tensor).subtypeL)

lemma h02D2B_opNorm_le (a b : Fin 3) : ‖h02D2B a b‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]
  change ‖restrictB (u.1.d2 a b)‖ ≤ ‖u‖
  exact (restrictB_norm_le _).trans (H2Space.norm_d2_le_norm u.1 a b)

lemma h02D1B_opNorm_le (a : Fin 3) : ‖h02D1B a‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]
  change ‖restrictB (u.1.d1 a)‖ ≤ ‖u‖
  exact (restrictB_norm_le _).trans (H2Space.norm_d1_le_norm u.1 a)

lemma h01D1B_opNorm_le (a : Fin 3) : ‖h01D1B a‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]
  change ‖restrictB (u.1.d1 a)‖ ≤ ‖u‖
  exact (restrictB_norm_le _).trans (H1Space.norm_d1_le_norm u.1 a)

/-- **Coupled Oscillating-Metric Principal Perturbation Operator `δL_λ : Patch →L[ℝ] Data`:**
Given the actual inverse-metric defect `δg(x)_{ab} = (oscMetric B l x)⁻¹_{ab} - δ_{ab}` (bounded
by `M` on `unitBall`), constructs the exact bounded linear principal perturbation of the
linearized Einstein constraint operator:
- `δL_H(h) = ∑_{a,b,i} (δg_{ai} ∂_a∂_b h_{bi} + δg_{bi} ∂_a∂_b h_{ai} - δg_{ab} ∂_a∂_b h_{ii} - δg_{ii} ∂_a∂_b h_{ab})`,
- `δL_M(k)_j = 2 ∑_{i,a} δg_{ia} ∂_a k_{ij} - 2 ∑_{a,b} δg_{ab} ∂_j k_{ab}`. -/
def metricLinPert (δg : Fin 3 → Fin 3 → Vec 3 → ℝ)
    (hcont : ∀ a b, Continuous (δg a b)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ a b, ∀ x ∈ unitBall, |δg a b x| ≤ M) : Patch →L[ℝ] Data :=
  let dH : H02 Sym2Tensor →L[ℝ] L2B ℝ :=
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin 3,
      ((mulL2B (δg a i) (hcont a i) hM (hb a i)).comp ((entryL2B b i).comp (h02D2B a b)) +
       (mulL2B (δg b i) (hcont b i) hM (hb b i)).comp ((entryL2B a i).comp (h02D2B a b)) -
       (mulL2B (δg a b) (hcont a b) hM (hb a b)).comp ((entryL2B i i).comp (h02D2B a b)) -
       (mulL2B (δg i i) (hcont i i) hM (hb i i)).comp ((entryL2B a b).comp (h02D2B a b)))
  let dM : H01 Sym2Tensor →L[ℝ] L2B EuclVec :=
    ∑ j : Fin 3, (coordEmbedL2B j).comp
      ((2 : ℝ) • ∑ a : Fin 3, ∑ b : Fin 3,
        ((mulL2B (δg b a) (hcont b a) hM (hb b a)).comp ((entryL2B b j).comp (h01D1B a)) -
         (mulL2B (δg a b) (hcont a b) hM (hb a b)).comp ((entryL2B a b).comp (h01D1B j))))
  dH.prodMap dM

lemma metricLinPert_opNorm_le (δg : Fin 3 → Fin 3 → Vec 3 → ℝ)
    (hcont : ∀ a b, Continuous (δg a b)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ a b, ∀ x ∈ unitBall, |δg a b x| ≤ M) :
    ‖metricLinPert δg hcont hM hb‖ ≤ 108 * M := by
  have htermH : ∀ (p q r s a b : Fin 3) (u : H02 Sym2Tensor),
      ‖((mulL2B (V := ℝ) (δg p q) (hcont p q) hM (hb p q)).comp
        ((entryL2B r s).comp (h02D2B a b))) u‖ ≤ M * ‖u‖ := fun p q r s a b u => by
    have h1 := (mulL2B (V := ℝ) (δg p q) (hcont p q) hM (hb p q)).le_opNorm
      ((entryL2B r s) (h02D2B a b u))
    have h2 := (entryL2B r s).le_opNorm (h02D2B a b u)
    have h3 := (h02D2B a b).le_opNorm u
    have hm := mulL2B_opNorm_le (V := ℝ) (δg p q) (hcont p q) hM (hb p q)
    have he := entryL2B_opNorm_le r s
    have hd := h02D2B_opNorm_le a b
    have h23 : ‖entryL2B r s (h02D2B a b u)‖ ≤ ‖u‖ := by
      calc
        ‖entryL2B r s (h02D2B a b u)‖ ≤ ‖entryL2B r s‖ * ‖h02D2B a b u‖ := h2
        _ ≤ 1 * (1 * ‖u‖) := mul_le_mul he (h3.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg u)))
            (norm_nonneg _) zero_le_one
        _ = ‖u‖ := by ring
    exact h1.trans (mul_le_mul hm h23 (norm_nonneg _) hM)
  have htermM : ∀ (p q r s a : Fin 3) (v : H01 Sym2Tensor),
      ‖((mulL2B (V := ℝ) (δg p q) (hcont p q) hM (hb p q)).comp
        ((entryL2B r s).comp (h01D1B a))) v‖ ≤ M * ‖v‖ := fun p q r s a v => by
    have h1 := (mulL2B (V := ℝ) (δg p q) (hcont p q) hM (hb p q)).le_opNorm
      ((entryL2B r s) (h01D1B a v))
    have h2 := (entryL2B r s).le_opNorm (h01D1B a v)
    have h3 := (h01D1B a).le_opNorm v
    have hm := mulL2B_opNorm_le (V := ℝ) (δg p q) (hcont p q) hM (hb p q)
    have he := entryL2B_opNorm_le r s
    have hd := h01D1B_opNorm_le a
    have h23 : ‖entryL2B r s (h01D1B a v)‖ ≤ ‖v‖ := by
      calc
        ‖entryL2B r s (h01D1B a v)‖ ≤ ‖entryL2B r s‖ * ‖h01D1B a v‖ := h2
        _ ≤ 1 * (1 * ‖v‖) := mul_le_mul he (h3.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg v)))
            (norm_nonneg _) zero_le_one
        _ = ‖v‖ := by ring
    exact h1.trans (mul_le_mul hm h23 (norm_nonneg _) hM)
  unfold metricLinPert
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · change ‖∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin 3,
      (((mulL2B (δg a i) (hcont a i) hM (hb a i)).comp ((entryL2B b i).comp (h02D2B a b))) z.1 +
       ((mulL2B (δg b i) (hcont b i) hM (hb b i)).comp ((entryL2B a i).comp (h02D2B a b))) z.1 -
       ((mulL2B (δg a b) (hcont a b) hM (hb a b)).comp ((entryL2B i i).comp (h02D2B a b))) z.1 -
       ((mulL2B (δg i i) (hcont i i) hM (hb i i)).comp ((entryL2B a b).comp (h02D2B a b))) z.1)‖ ≤
      108 * M * ‖z‖
    have hsum : ‖∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin 3,
        (((mulL2B (δg a i) (hcont a i) hM (hb a i)).comp ((entryL2B b i).comp (h02D2B a b))) z.1 +
         ((mulL2B (δg b i) (hcont b i) hM (hb b i)).comp ((entryL2B a i).comp (h02D2B a b))) z.1 -
         ((mulL2B (δg a b) (hcont a b) hM (hb a b)).comp ((entryL2B i i).comp (h02D2B a b))) z.1 -
         ((mulL2B (δg i i) (hcont i i) hM (hb i i)).comp ((entryL2B a b).comp (h02D2B a b))) z.1)‖ ≤
        108 * M * ‖z.1‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ a : Fin 3, ‖∑ b : Fin 3, ∑ i : Fin 3, _‖
          ≤ ∑ _a : Fin 3, (36 * M * ‖z.1‖) := by
            refine Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans ?_
            calc
              ∑ b : Fin 3, ‖∑ i : Fin 3, _‖
                ≤ ∑ _b : Fin 3, (12 * M * ‖z.1‖) := by
                  refine Finset.sum_le_sum fun b _ => (norm_sum_le _ _).trans ?_
                  calc
                    ∑ i : Fin 3, ‖_‖ ≤ ∑ _i : Fin 3, (4 * M * ‖z.1‖) := by
                      refine Finset.sum_le_sum fun i _ => ?_
                      have h1 := htermH a i b i a b z.1
                      have h2 := htermH b i a i a b z.1
                      have h3 := htermH a b i i a b z.1
                      have h4 := htermH i i a b a b z.1
                      have t1 := norm_sub_le
                        ((((mulL2B (δg a i) (hcont a i) hM (hb a i)).comp ((entryL2B b i).comp (h02D2B a b))) z.1 +
                          ((mulL2B (δg b i) (hcont b i) hM (hb b i)).comp ((entryL2B a i).comp (h02D2B a b))) z.1) -
                         ((mulL2B (δg a b) (hcont a b) hM (hb a b)).comp ((entryL2B i i).comp (h02D2B a b))) z.1)
                        (((mulL2B (δg i i) (hcont i i) hM (hb i i)).comp ((entryL2B a b).comp (h02D2B a b))) z.1)
                      have t2 := norm_sub_le
                        (((mulL2B (δg a i) (hcont a i) hM (hb a i)).comp ((entryL2B b i).comp (h02D2B a b))) z.1 +
                         ((mulL2B (δg b i) (hcont b i) hM (hb b i)).comp ((entryL2B a i).comp (h02D2B a b))) z.1)
                        (((mulL2B (δg a b) (hcont a b) hM (hb a b)).comp ((entryL2B i i).comp (h02D2B a b))) z.1)
                      have t3 := norm_add_le
                        (((mulL2B (δg a i) (hcont a i) hM (hb a i)).comp ((entryL2B b i).comp (h02D2B a b))) z.1)
                        (((mulL2B (δg b i) (hcont b i) hM (hb b i)).comp ((entryL2B a i).comp (h02D2B a b))) z.1)
                      linarith
                    _ = 12 * M * ‖z.1‖ := by simp; ring
              _ = 36 * M * ‖z.1‖ := by simp; ring
        _ = 108 * M * ‖z.1‖ := by simp; ring
    exact hsum.trans (mul_le_mul_of_nonneg_left (norm_fst_le z) (by positivity))
  · change ‖∑ j : Fin 3, (coordEmbedL2B j)
      ((2 : ℝ) • ∑ a : Fin 3, ∑ b : Fin 3,
        (((mulL2B (δg b a) (hcont b a) hM (hb b a)).comp ((entryL2B b j).comp (h01D1B a))) z.2 -
         ((mulL2B (δg a b) (hcont a b) hM (hb a b)).comp ((entryL2B a b).comp (h01D1B j))) z.2))‖ ≤
      108 * M * ‖z‖
    have hsum : ‖∑ j : Fin 3, (coordEmbedL2B j)
        ((2 : ℝ) • ∑ a : Fin 3, ∑ b : Fin 3,
          (((mulL2B (δg b a) (hcont b a) hM (hb b a)).comp ((entryL2B b j).comp (h01D1B a))) z.2 -
           ((mulL2B (δg a b) (hcont a b) hM (hb a b)).comp ((entryL2B a b).comp (h01D1B j))) z.2))‖ ≤
        108 * M * ‖z.2‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ j : Fin 3, ‖_‖ ≤ ∑ _j : Fin 3, (36 * M * ‖z.2‖) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine ((coordEmbedL2B j).le_opNorm _).trans ?_
          refine (mul_le_mul_of_nonneg_right (coordEmbedL2B_opNorm_le j) (norm_nonneg _)).trans ?_
          rw [one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hin : ‖∑ a : Fin 3, ∑ b : Fin 3,
              (((mulL2B (δg b a) (hcont b a) hM (hb b a)).comp ((entryL2B b j).comp (h01D1B a))) z.2 -
               ((mulL2B (δg a b) (hcont a b) hM (hb a b)).comp ((entryL2B a b).comp (h01D1B j))) z.2)‖ ≤
              18 * M * ‖z.2‖ := by
            refine (norm_sum_le _ _).trans ?_
            calc
              ∑ a : Fin 3, ‖∑ b : Fin 3, _‖ ≤ ∑ _a : Fin 3, (6 * M * ‖z.2‖) := by
                refine Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans ?_
                calc
                  ∑ b : Fin 3, ‖_‖ ≤ ∑ _b : Fin 3, (2 * M * ‖z.2‖) := by
                    refine Finset.sum_le_sum fun b _ => ?_
                    have hA := htermM b a b j a z.2
                    have hB := htermM a b a b j z.2
                    linarith [norm_sub_le
                      (((mulL2B (δg b a) (hcont b a) hM (hb b a)).comp ((entryL2B b j).comp (h01D1B a))) z.2)
                      (((mulL2B (δg a b) (hcont a b) hM (hb a b)).comp ((entryL2B a b).comp (h01D1B j))) z.2)]
                  _ = 6 * M * ‖z.2‖ := by simp; ring
              _ = 18 * M * ‖z.2‖ := by simp; ring
          linarith
        _ = 108 * M * ‖z.2‖ := by simp; ring
    exact hsum.trans (mul_le_mul_of_nonneg_left (norm_snd_le z) (by positivity))

/-- First-order contracted Christoffel drift perturbation operator `Patch →L[ℝ] Data`:
`δL^{drift}_H(h) = ∑_{i, j} Γ_i (∂_j h_{ij} - ∂_i h_{jj})` and `0` on the momentum component. -/
def driftLinPert (Γ : Fin 3 → Vec 3 → ℝ)
    (hcont : ∀ i, Continuous (Γ i)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ i, ∀ x ∈ unitBall, |Γ i x| ≤ M) : Patch →L[ℝ] Data :=
  let dH : H02 Sym2Tensor →L[ℝ] L2B ℝ :=
    ∑ i : Fin 3, ∑ j : Fin 3,
      ((mulL2B (Γ i) (hcont i) hM (hb i)).comp ((entryL2B i j).comp (h02D1B j)) -
       (mulL2B (Γ i) (hcont i) hM (hb i)).comp ((entryL2B j j).comp (h02D1B i)))
  dH.prodMap 0

lemma driftLinPert_opNorm_le (Γ : Fin 3 → Vec 3 → ℝ)
    (hcont : ∀ i, Continuous (Γ i)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ i, ∀ x ∈ unitBall, |Γ i x| ≤ M) :
    ‖driftLinPert Γ hcont hM hb‖ ≤ 18 * M := by
  have hterm : ∀ (i r s a : Fin 3) (u : H02 Sym2Tensor),
      ‖((mulL2B (V := ℝ) (Γ i) (hcont i) hM (hb i)).comp
        ((entryL2B r s).comp (h02D1B a))) u‖ ≤ M * ‖u‖ := fun i r s a u => by
    have h1 := (mulL2B (V := ℝ) (Γ i) (hcont i) hM (hb i)).le_opNorm
      ((entryL2B r s) (h02D1B a u))
    have h2 := (entryL2B r s).le_opNorm (h02D1B a u)
    have h3 := (h02D1B a).le_opNorm u
    have hm := mulL2B_opNorm_le (V := ℝ) (Γ i) (hcont i) hM (hb i)
    have he := entryL2B_opNorm_le r s
    have hd := h02D1B_opNorm_le a
    have h23 : ‖entryL2B r s (h02D1B a u)‖ ≤ ‖u‖ := by
      calc
        ‖entryL2B r s (h02D1B a u)‖ ≤ ‖entryL2B r s‖ * ‖h02D1B a u‖ := h2
        _ ≤ 1 * (1 * ‖u‖) := mul_le_mul he (h3.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg u)))
            (norm_nonneg _) zero_le_one
        _ = ‖u‖ := by ring
    exact h1.trans (mul_le_mul hm h23 (norm_nonneg _) hM)
  unfold driftLinPert
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [Prod.norm_def]
  refine max_le ?_ (by simp; positivity)
  change ‖∑ i : Fin 3, ∑ j : Fin 3,
    (((mulL2B (Γ i) (hcont i) hM (hb i)).comp ((entryL2B i j).comp (h02D1B j))) z.1 -
     ((mulL2B (Γ i) (hcont i) hM (hb i)).comp ((entryL2B j j).comp (h02D1B i))) z.1)‖ ≤
    18 * M * ‖z‖
  have hsum : ‖∑ i : Fin 3, ∑ j : Fin 3,
      (((mulL2B (Γ i) (hcont i) hM (hb i)).comp ((entryL2B i j).comp (h02D1B j))) z.1 -
       ((mulL2B (Γ i) (hcont i) hM (hb i)).comp ((entryL2B j j).comp (h02D1B i))) z.1)‖ ≤
      18 * M * ‖z.1‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ i : Fin 3, ‖∑ j : Fin 3, _‖ ≤ ∑ _i : Fin 3, (6 * M * ‖z.1‖) := by
        refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
        calc
          ∑ j : Fin 3, ‖_‖ ≤ ∑ _j : Fin 3, (2 * M * ‖z.1‖) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h1 := hterm i i j j z.1
            have h2 := hterm i j j i z.1
            linarith [norm_sub_le
              (((mulL2B (Γ i) (hcont i) hM (hb i)).comp ((entryL2B i j).comp (h02D1B j))) z.1)
              (((mulL2B (Γ i) (hcont i) hM (hb i)).comp ((entryL2B j j).comp (h02D1B i))) z.1)]
          _ = 6 * M * ‖z.1‖ := by simp; ring
      _ = 18 * M * ‖z.1‖ := by simp; ring
  exact hsum.trans (mul_le_mul_of_nonneg_left (norm_fst_le z) (by positivity))

/-- Continuous radial retraction `ℝ³ → closedBallE 1`, equal to the identity on `closedBallE 1`. -/
def radClamp (x : Vec 3) : Vec 3 := (max 1 (euclNorm x))⁻¹ • x

lemma radClamp_eq_self {x : Vec 3} (hx : x ∈ closedBallE 1) : radClamp x = x := by
  unfold radClamp
  have hle : euclNorm x ≤ 1 := hx
  rw [max_eq_left hle, inv_one, one_smul]

lemma radClamp_continuous : Continuous radClamp := by
  unfold radClamp
  have hpos : ∀ x : Vec 3, max 1 (euclNorm x) ≠ 0 := fun x =>
    (lt_of_lt_of_le one_pos (le_max_left 1 (euclNorm x))).ne'
  exact ((continuous_const.max euclNormSq_continuous.sqrt).inv₀ hpos).smul continuous_id

lemma radClamp_mem (x : Vec 3) : radClamp x ∈ closedBallE 1 := by
  change euclNorm (radClamp x) ≤ 1
  have hnorm : euclNormSq (radClamp x) = (max 1 (euclNorm x))⁻¹ ^ 2 * euclNormSq x := by
    unfold euclNormSq radClamp
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply, smul_eq_mul, mul_pow]
  have h1 : (max 1 (euclNorm x))⁻¹ * euclNorm x ≤ 1 := by
    have hmpos : 0 < max 1 (euclNorm x) := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [inv_mul_le_iff₀ hmpos, mul_one]
    exact le_max_right 1 (euclNorm x)
  have h0 : 0 ≤ (max 1 (euclNorm x))⁻¹ * euclNorm x := by
    have hmpos : 0 < max 1 (euclNorm x) := lt_of_lt_of_le one_pos (le_max_left _ _)
    exact mul_nonneg (inv_nonneg.mpr hmpos.le) (Real.sqrt_nonneg _)
  unfold euclNorm
  rw [hnorm, ← euclNorm_sq x, ← mul_pow, Real.sqrt_sq h0]
  exact h1

/-- Exact inverse-metric defect `δg_λ(x)_{ab} = ((γ_λ(x))⁻¹ - I)_{ab}` extended continuously
outside `closedBallE 1` via `radClamp`. -/
def oscMetricInvDefect {J : Type} [Fintype J] (B : J → NullDustBeam) (l : ℝ)
    (a b : Fin 3) (x : Vec 3) : ℝ :=
  ((oscMetric B l (radClamp x))⁻¹ - 1) a b

lemma oscMetricInvDefect_eq_on_unitBall {J : Type} [Fintype J] (B : J → NullDustBeam) (l : ℝ)
    (a b : Fin 3) {x : Vec 3} (hx : x ∈ unitBall) :
    oscMetricInvDefect B l a b x = ((oscMetric B l x)⁻¹ - 1) a b := by
  unfold oscMetricInvDefect
  rw [radClamp_eq_self (unitBall_subset_closedBallE_one hx)]

/-- Exact contracted Christoffel drift `Γ_λ(x)_i = ∑_k ∂_k (λ h_{ki}) - (1/2) ∂_i (tr (λ h))`
of the actual oscillating TT metric perturbation `h_λ = waveMetricPert B l`. -/
def oscMetricDrift {J : Type} [Fintype J] (B : J → NullDustBeam) (l : ℝ)
    (i : I) (x : Vec 3) : ℝ :=
  (∑ k : I, D (waveMetricPert B l k i) k x) -
    (1 / 2 : ℝ) * D (fun y => ∑ m : I, waveMetricPert B l m m y) i x

/-- Characterization binding an operator `δL : Patch →L[ℝ] Data` to the EXACT coupled
oscillating-metric linearized perturbation `metricLinPert (oscMetricInvDefect B l) +
driftLinPert (oscMetricDrift B l)` determined by `γ_λ = I + λ h_λ` on `unitBall`. -/
def IsOscMetricPert {J : Type} [Fintype J] (B : J → NullDustBeam) (l : ℝ)
    (δL : Patch →L[ℝ] Data) : Prop :=
  ∃ (hcont_g : ∀ a b, Continuous (oscMetricInvDefect B l a b))
    (hcont_Γ : ∀ i, Continuous (oscMetricDrift B l i))
    (M_g M_Γ : ℝ) (hMg : 0 ≤ M_g) (hMΓ : 0 ≤ M_Γ)
    (hb_g : ∀ a b, ∀ x ∈ unitBall, |oscMetricInvDefect B l a b x| ≤ M_g)
    (hb_Γ : ∀ i, ∀ x ∈ unitBall, |oscMetricDrift B l i x| ≤ M_Γ),
    δL = metricLinPert (oscMetricInvDefect B l) hcont_g hMg hb_g +
         driftLinPert (oscMetricDrift B l) hcont_Γ hMΓ hb_Γ

/-- `IsOscMetricPert B l` uniquely pins down the operator `δL : Patch →L[ℝ] Data`
independently of the auxiliary `L^∞` bound constants `M_g, M_Γ`. -/
theorem isOscMetricPert_unique {J : Type} [Fintype J] (B : J → NullDustBeam) (l : ℝ)
    {δL₁ δL₂ : Patch →L[ℝ] Data}
    (h₁ : IsOscMetricPert B l δL₁) (h₂ : IsOscMetricPert B l δL₂) :
    δL₁ = δL₂ := by
  rcases h₁ with ⟨hg₁, hΓ₁, Mg₁, MΓ₁, hMg₁, hMΓ₁, hbg₁, hbΓ₁, rfl⟩
  rcases h₂ with ⟨hg₂, hΓ₂, Mg₂, MΓ₂, hMg₂, hMΓ₂, hbg₂, hbΓ₂, rfl⟩
  refine congrArg₂ (· + ·) ?_ ?_
  · unfold metricLinPert
    have hmul : ∀ a b, mulL2B (V := ℝ) (oscMetricInvDefect B l a b) (hg₁ a b) hMg₁ (hbg₁ a b) =
        mulL2B (V := ℝ) (oscMetricInvDefect B l a b) (hg₂ a b) hMg₂ (hbg₂ a b) := fun a b =>
      mulL2B_eq_of_bounds _ _ _ hMg₁ hMg₂ _ _
    simp only [hmul]
  · unfold driftLinPert
    have hmul : ∀ i, mulL2B (V := ℝ) (oscMetricDrift B l i) (hΓ₁ i) hMΓ₁ (hbΓ₁ i) =
        mulL2B (V := ℝ) (oscMetricDrift B l i) (hΓ₂ i) hMΓ₂ (hbΓ₂ i) := fun i =>
      mulL2B_eq_of_bounds _ _ _ hMΓ₁ hMΓ₂ _ _
    simp only [hmul]

/-- **Wavelength-Uniform `O(λ)` Operator Perturbation Theorem for the Actual Oscillating Metric `γ_λ = I + λ h_λ`:**
For any smooth TT null-dust beam family `B`, there exist `λ_m ∈ (0, 1]` and `C_op ≥ 0` such that
for every `λ ∈ (0, λ_m]`, the EXACT coupled oscillating-metric operator perturbation
`δL_λ = metricLinPert (oscMetricInvDefect B l) + driftLinPert (oscMetricDrift B l)`
(uniquely pinned to `((oscMetric B l x)⁻¹ - 1)` and `oscMetricDrift B l` on `unitBall`)
satisfies the wavelength-uniform operator norm bound `‖δL_λ‖ ≤ λ * C_op`. -/
theorem oscMetric_operator_pert_bound {J : Type} [Fintype J]
    (B : J → NullDustBeam) (hB : ∀ a, IsTTBeam (B a)) :
    ∃ (l_m C_op : ℝ), 0 < l_m ∧ l_m ≤ 1 ∧ 0 ≤ C_op ∧
      ∀ l : ℝ, 0 < l → l ≤ l_m →
        ∃ δL : Patch →L[ℝ] Data, IsOscMetricPert B l δL ∧ ‖δL‖ ≤ l * C_op := by
  obtain ⟨l_m, M_g, hlm_pos, hlm_le1, hMg_nn, hosc⟩ := oscMetric_posDef_and_inv_bound B hB
  obtain ⟨M_Γ, hMΓ_nn, hdrift⟩ := oscMetric_tt_drift_bound B hB
  refine ⟨l_m, 108 * M_g + 18 * M_Γ, hlm_pos, hlm_le1, by positivity, fun l hl hll => ?_⟩
  have hl1 : l ≤ 1 := hll.trans hlm_le1
  have hentry_cont : ∀ a b : Fin 3, Continuous (fun x : Vec 3 => oscMetric B l (radClamp x) a b) :=
    fun a b => by
      unfold oscMetric waveMetricPert
      simp only [Matrix.add_apply, Matrix.of_apply, Matrix.one_apply]
      refine continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun j _ => ?_))
      have hcd : Continuous (fun y : Vec 3 => (B j).amp y * (B j).pol a b y * Real.cos ((B j).phase y / l)) :=
        ((hB j).smooth_amp.continuous.mul ((hB j).smooth_pol a b).continuous).mul
          (Real.continuous_cos.comp ((hB j).smooth_phase.continuous.div_const l))
      exact hcd.comp radClamp_continuous
  have hdet_ne : ∀ x : Vec 3, (oscMetric B l (radClamp x)).det ≠ 0 := fun x =>
    (hosc l hl hll (radClamp x) (radClamp_mem x)).2.2.1.ne_zero
  have hdet_cont : Continuous (fun x : Vec 3 => (oscMetric B l (radClamp x)).det) := by
    have hform : (fun x : Vec 3 => (oscMetric B l (radClamp x)).det) = fun x =>
        oscMetric B l (radClamp x) 0 0 * oscMetric B l (radClamp x) 1 1 * oscMetric B l (radClamp x) 2 2 -
        oscMetric B l (radClamp x) 0 0 * oscMetric B l (radClamp x) 1 2 * oscMetric B l (radClamp x) 2 1 -
        oscMetric B l (radClamp x) 0 1 * oscMetric B l (radClamp x) 1 0 * oscMetric B l (radClamp x) 2 2 +
        oscMetric B l (radClamp x) 0 1 * oscMetric B l (radClamp x) 1 2 * oscMetric B l (radClamp x) 2 0 +
        oscMetric B l (radClamp x) 0 2 * oscMetric B l (radClamp x) 1 0 * oscMetric B l (radClamp x) 2 1 -
        oscMetric B l (radClamp x) 0 2 * oscMetric B l (radClamp x) 1 1 * oscMetric B l (radClamp x) 2 0 :=
      funext fun x => Matrix.det_fin_three (oscMetric B l (radClamp x))
    rw [hform]
    exact ((((((hentry_cont 0 0).mul (hentry_cont 1 1)).mul (hentry_cont 2 2)).sub
      (((hentry_cont 0 0).mul (hentry_cont 1 2)).mul (hentry_cont 2 1))).sub
      (((hentry_cont 0 1).mul (hentry_cont 1 0)).mul (hentry_cont 2 2))).add
      (((hentry_cont 0 1).mul (hentry_cont 1 2)).mul (hentry_cont 2 0))).add
      (((hentry_cont 0 2).mul (hentry_cont 1 0)).mul (hentry_cont 2 1)) |>.sub
      (((hentry_cont 0 2).mul (hentry_cont 1 1)).mul (hentry_cont 2 0))
  have hδg_cont : ∀ a b : Fin 3, Continuous (oscMetricInvDefect B l a b) := fun a b => by
    have hadj_cont : Continuous (fun x : Vec 3 => (oscMetric B l (radClamp x)).adjugate a b) := by
      have heq : (fun x : Vec 3 => (oscMetric B l (radClamp x)).adjugate a b) = fun x =>
          ((oscMetric B l (radClamp x)).updateRow b (Pi.single a 1)).det :=
        funext fun x => Matrix.adjugate_apply _ a b
      rw [heq]
      have hupd : ∀ i j : Fin 3,
          Continuous (fun x : Vec 3 => ((oscMetric B l (radClamp x)).updateRow b (Pi.single a 1)) i j) :=
        fun i j => by
          by_cases h : i = b
          · subst h; simp only [Matrix.updateRow_self]; exact continuous_const
          · simp only [Matrix.updateRow_ne h]; exact hentry_cont i j
      have hform : (fun x : Vec 3 => ((oscMetric B l (radClamp x)).updateRow b (Pi.single a 1)).det) =
          fun x =>
            let M := (oscMetric B l (radClamp x)).updateRow b (Pi.single a 1)
            M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
            M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0 :=
        funext fun x => Matrix.det_fin_three _
      rw [hform]
      exact ((((((hupd 0 0).mul (hupd 1 1)).mul (hupd 2 2)).sub
        (((hupd 0 0).mul (hupd 1 2)).mul (hupd 2 1))).sub
        (((hupd 0 1).mul (hupd 1 0)).mul (hupd 2 2))).add
        (((hupd 0 1).mul (hupd 1 2)).mul (hupd 2 0))).add
        (((hupd 0 2).mul (hupd 1 0)).mul (hupd 2 1)) |>.sub
        (((hupd 0 2).mul (hupd 1 1)).mul (hupd 2 0))
    have hformula : oscMetricInvDefect B l a b = fun x =>
        (oscMetric B l (radClamp x)).det⁻¹ * (oscMetric B l (radClamp x)).adjugate a b -
        (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by
      funext x
      unfold oscMetricInvDefect
      simp only [Matrix.sub_apply]
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [hformula]
    exact ((hdet_cont.inv₀ hdet_ne).mul hadj_cont).sub continuous_const
  have hδg_bound : ∀ a b, ∀ x ∈ unitBall, |oscMetricInvDefect B l a b x| ≤ l * M_g := fun a b x _ =>
    (hosc l hl hll (radClamp x) (radClamp_mem x)).2.2.2 a b
  have hw_smooth : ∀ p q : I, Smooth (waveMetricPert B l p q) := fun p q =>
    contDiff_const.mul (ContDiff.sum fun a _ =>
      ((hB a).smooth_amp.mul ((hB a).smooth_pol p q)).mul
        (Real.contDiff_cos.comp ((hB a).smooth_phase.div_const l)))
  have hΓ_cont : ∀ i : I, Continuous (oscMetricDrift B l i) := fun i => by
    unfold oscMetricDrift
    refine (continuous_finsetSum _ fun k _ => (smoothD (hw_smooth k i) k).continuous).sub ?_
    exact continuous_const.mul (smoothD (ContDiff.sum fun m _ => hw_smooth m m) i).continuous
  have hΓ_bound : ∀ i : I, ∀ x ∈ unitBall, |oscMetricDrift B l i x| ≤ l * M_Γ := fun i x hx =>
    hdrift l hl hl1 i x (unitBall_subset_closedBallE_one hx)
  let δL : Patch →L[ℝ] Data :=
    metricLinPert (oscMetricInvDefect B l) hδg_cont (mul_nonneg hl.le hMg_nn) hδg_bound +
    driftLinPert (oscMetricDrift B l) hΓ_cont (mul_nonneg hl.le hMΓ_nn) hΓ_bound
  refine ⟨δL, ⟨hδg_cont, hΓ_cont, l * M_g, l * M_Γ, mul_nonneg hl.le hMg_nn,
    mul_nonneg hl.le hMΓ_nn, hδg_bound, hΓ_bound, rfl⟩, ?_⟩
  have h1 := metricLinPert_opNorm_le (oscMetricInvDefect B l) hδg_cont (mul_nonneg hl.le hMg_nn) hδg_bound
  have h2 := driftLinPert_opNorm_le (oscMetricDrift B l) hΓ_cont (mul_nonneg hl.le hMΓ_nn) hΓ_bound
  have hadd : ‖δL‖ ≤
      ‖metricLinPert (oscMetricInvDefect B l) hδg_cont (mul_nonneg hl.le hMg_nn) hδg_bound‖ +
      ‖driftLinPert (oscMetricDrift B l) hΓ_cont (mul_nonneg hl.le hMΓ_nn) hΓ_bound‖ :=
    ContinuousLinearMap.opNorm_add_le _ _
  calc
    ‖δL‖ ≤ ‖metricLinPert (oscMetricInvDefect B l) hδg_cont (mul_nonneg hl.le hMg_nn) hδg_bound‖ +
        ‖driftLinPert (oscMetricDrift B l) hΓ_cont (mul_nonneg hl.le hMΓ_nn) hΓ_bound‖ := hadd
    _ ≤ 108 * (l * M_g) + 18 * (l * M_Γ) := add_le_add h1 h2
    _ = l * (108 * M_g + 18 * M_Γ) := by ring

/-! ### 3. Concrete Einstein Nonlinearities: Conformal `φ⁻⁷` and Extrinsic `(tr k)² - |k|²` -/

/-- Exact nonlinear conformal Lichnerowicz remainder `R_conf(u) = (1 + u)⁻⁷ - 1 + 7 u`
(from `φ = 1 + u` in Touati `(B.1)`). -/
def conformalRem (u : ℝ) : ℝ := (1 + u)⁻¹ ^ 7 - 1 + 7 * u

lemma conformalRem_zero : conformalRem 0 = 0 := by unfold conformalRem; norm_num

/-- **Exact Local Quadratic Lipschitz Bound for the Conformal `φ⁻⁷` Nonlinearity:**
For all `u, v ∈ [-1/2, 1/2]`, `|conformalRem u - conformalRem v| ≤ (7 * 2^18) * (|u| + |v|) * |u - v|`. -/
theorem conformalRem_lipschitz {u v : ℝ} (hu : |u| ≤ 1 / 2) (hv : |v| ≤ 1 / 2) :
    |conformalRem u - conformalRem v| ≤ (7 * 2 ^ 18 : ℝ) * (|u| + |v|) * |u - v| := by
  let r : ℝ := max |u| |v|
  have hr_nn : 0 ≤ r := le_max_of_le_left (abs_nonneg u)
  have hr_half : r ≤ 1 / 2 := max_le hu hv
  have hr_le_sum : r ≤ |u| + |v| := max_le (le_add_of_nonneg_right (abs_nonneg v))
    (le_add_of_nonneg_left (abs_nonneg u))
  have hderiv : ∀ t ∈ Set.Icc (-r) r,
      HasDerivAt conformalRem (7 - 7 * ((1 + t) ^ 8)⁻¹) t := fun t ht => by
    have ht_abs : |t| ≤ 1 / 2 := (abs_le.mpr ht).trans hr_half
    have hpos : 0 < 1 + t := by linarith [(abs_le.mp ht_abs).1]
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => (1 + s)⁻¹) (-((1 + t) ^ 2)⁻¹ * 1) t :=
      (hasDerivAt_inv hpos.ne').comp t h1
    have h3 : HasDerivAt (fun s : ℝ => (1 + s)⁻¹ ^ 7)
        (7 * (1 + t)⁻¹ ^ 6 * (-((1 + t) ^ 2)⁻¹ * 1)) t := by
      have hp := (hasDerivAt_pow 7 ((1 + t)⁻¹)).comp t h2
      simpa only [Function.comp_def, Nat.cast_ofNat, Nat.add_one_sub_one] using hp
    have h4 : HasDerivAt (fun s : ℝ => 7 * s) 7 t := by simpa using (hasDerivAt_id t).const_mul 7
    have h5 : HasDerivAt conformalRem (7 * (1 + t)⁻¹ ^ 6 * (-((1 + t) ^ 2)⁻¹ * 1) + 7) t :=
      (h3.sub_const 1).add h4
    have hval : 7 * (1 + t)⁻¹ ^ 6 * (-((1 + t) ^ 2)⁻¹ * 1) + 7 = 7 - 7 * ((1 + t) ^ 8)⁻¹ := by
      field_simp [hpos.ne']
      ring
    exact h5.congr_deriv hval
  have hderiv_bound : ∀ t ∈ Set.Icc (-r) r,
      ‖7 - 7 * ((1 + t) ^ 8)⁻¹‖ ≤ (7 * 2 ^ 18 : ℝ) * r := fun t ht => by
    have ht_r : |t| ≤ r := abs_le.mpr ht
    have ht_half : |t| ≤ 1 / 2 := ht_r.trans hr_half
    have hlow : (1 / 2 : ℝ) ≤ 1 + t := by linarith [(abs_le.mp ht_half).1]
    have hup : 1 + t ≤ 2 := by linarith [(abs_le.mp ht_half).2]
    have hpos : 0 < 1 + t := by linarith
    have hfac : 7 - 7 * ((1 + t) ^ 8)⁻¹ =
        7 * t * (∑ k ∈ Finset.range 8, (1 + t) ^ k) / (1 + t) ^ 8 := by
      have hgeom : (1 + t) ^ 8 - 1 = t * ∑ k ∈ Finset.range 8, (1 + t) ^ k := by
        have h := geom_sum_mul (1 + t) 8
        have hsub : 1 + t - 1 = t := by ring
        rw [hsub] at h
        linarith
      field_simp [hpos.ne']
      linarith
    rw [Real.norm_eq_abs, hfac, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7),
      abs_of_pos (pow_pos hpos 8)]
    have hsum_le : |∑ k ∈ Finset.range 8, (1 + t) ^ k| ≤ 8 * 2 ^ 7 := by
      calc
        |∑ k ∈ Finset.range 8, (1 + t) ^ k|
          ≤ ∑ k ∈ Finset.range 8, |(1 + t) ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range 8, (2 : ℝ) ^ 7 := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_of_pos (pow_pos hpos k)]
            have hk7 : k ≤ 7 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            calc
              (1 + t) ^ k ≤ 2 ^ k := pow_le_pow_left₀ hpos.le hup k
              _ ≤ 2 ^ 7 := pow_le_pow_right₀ (by norm_num) hk7
        _ = 8 * 2 ^ 7 := by simp
    have hden_ge : (1 / 2 : ℝ) ^ 8 ≤ (1 + t) ^ 8 := pow_le_pow_left₀ (by norm_num) hlow 8
    have hnum_le : 7 * |t| * |∑ k ∈ Finset.range 8, (1 + t) ^ k| ≤ 7 * r * (8 * 2 ^ 7) := by
      calc
        7 * |t| * |∑ k ∈ Finset.range 8, (1 + t) ^ k|
          ≤ 7 * r * |∑ k ∈ Finset.range 8, (1 + t) ^ k| := by
            gcongr
        _ ≤ 7 * r * (8 * 2 ^ 7) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    calc
      7 * |t| * |∑ k ∈ Finset.range 8, (1 + t) ^ k| / (1 + t) ^ 8
        ≤ (7 * r * (8 * 2 ^ 7)) / (1 / 2 : ℝ) ^ 8 :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = 7 * 2 ^ 18 * r := by norm_num; ring
  have hu_mem : u ∈ Set.Icc (-r) r := abs_le.mp (le_max_left |u| |v|)
  have hv_mem : v ∈ Set.Icc (-r) r := abs_le.mp (le_max_right |u| |v|)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := conformalRem) (f' := fun t => 7 - 7 * ((1 + t) ^ 8)⁻¹) (s := Set.Icc (-r) r)
    (C := (7 * 2 ^ 18 : ℝ) * r)
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hderiv_bound (convex_Icc (-r) r) hv_mem hu_mem
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  exact hmvt.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr_le_sum (by positivity)) (abs_nonneg _))

/-- Exact extrinsic curvature quadratic Hamiltonian nonlinearity `Q_K(k) = (tr k)² - |k|²`
on `Sym2Tensor` (matching `Einstein.hamiltonian`). -/
def extrinsicQuad (k : Sym2Tensor) : ℝ :=
  (Sym2Tensor.trCLM k) ^ 2 - ‖k‖ ^ 2

lemma extrinsicQuad_zero : extrinsicQuad 0 = 0 := by
  unfold extrinsicQuad; simp

/-- **Exact Local Quadratic Lipschitz Bound for `(tr k)² - |k|²` on `Sym2Tensor`:**
`|extrinsicQuad k₁ - extrinsicQuad k₂| ≤ 4 * (‖k₁‖ + ‖k₂‖) * ‖k₁ - k₂‖`. -/
theorem extrinsicQuad_lipschitz (k₁ k₂ : Sym2Tensor) :
    |extrinsicQuad k₁ - extrinsicQuad k₂| ≤ 4 * (‖k₁‖ + ‖k₂‖) * ‖k₁ - k₂‖ := by
  have htr_le : ∀ k : Sym2Tensor, |Sym2Tensor.trCLM k| ≤ Real.sqrt 3 * ‖k‖ := fun k => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
      (fun _ => (1 : ℝ)) (fun i => k.val i i)
    have hdiag : ∑ i : Fin 3, (k.val i i) ^ 2 ≤ ‖k‖ ^ 2 := by
      rw [Sym2Tensor.norm_sq_eq k]
      exact Finset.sum_le_sum fun i _ =>
        Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have htr_eq : Sym2Tensor.trCLM k = ∑ i : Fin 3, 1 * k.val i i := by
      change ∑ i : Fin 3, k.val i i = _; simp
    have hsq : |Sym2Tensor.trCLM k| ^ 2 ≤ (Real.sqrt 3 * ‖k‖) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), htr_eq]
      exact hcs.trans (by simp; nlinarith)
    have hnn : 0 ≤ Real.sqrt 3 * ‖k‖ := mul_nonneg (Real.sqrt_nonneg 3) (norm_nonneg k)
    nlinarith [abs_nonneg (Sym2Tensor.trCLM k)]
  have htr_diff : |(Sym2Tensor.trCLM k₁) ^ 2 - (Sym2Tensor.trCLM k₂) ^ 2| ≤
      3 * (‖k₁‖ + ‖k₂‖) * ‖k₁ - k₂‖ := by
    rw [sq_sub_sq, abs_mul, ← map_add, ← map_sub]
    have h1 := htr_le (k₁ + k₂)
    have h2 := htr_le (k₁ - k₂)
    have h3 : ‖k₁ + k₂‖ ≤ ‖k₁‖ + ‖k₂‖ := norm_add_le k₁ k₂
    calc
      |Sym2Tensor.trCLM (k₁ + k₂)| * |Sym2Tensor.trCLM (k₁ - k₂)|
        ≤ (Real.sqrt 3 * (‖k₁‖ + ‖k₂‖)) * (Real.sqrt 3 * ‖k₁ - k₂‖) :=
          mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg 3))) h2
            (abs_nonneg _) (by positivity)
      _ = (Real.sqrt 3 * Real.sqrt 3) * (‖k₁‖ + ‖k₂‖) * ‖k₁ - k₂‖ := by ring
      _ = 3 * (‖k₁‖ + ‖k₂‖) * ‖k₁ - k₂‖ := by rw [Real.mul_self_sqrt (by norm_num)]
  have hnorm_diff : |‖k₁‖ ^ 2 - ‖k₂‖ ^ 2| ≤ (‖k₁‖ + ‖k₂‖) * ‖k₁ - k₂‖ := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg k₁) (norm_nonneg k₂))]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le k₁ k₂)
      (add_nonneg (norm_nonneg k₁) (norm_nonneg k₂))
  unfold extrinsicQuad
  have hrew : ((Sym2Tensor.trCLM k₁) ^ 2 - ‖k₁‖ ^ 2) - ((Sym2Tensor.trCLM k₂) ^ 2 - ‖k₂‖ ^ 2) =
      ((Sym2Tensor.trCLM k₁) ^ 2 - (Sym2Tensor.trCLM k₂) ^ 2) - (‖k₁‖ ^ 2 - ‖k₂‖ ^ 2) := by ring
  rw [hrew]
  exact (abs_sub _ _).trans (by linarith)

instance : CompactSpace (closedBallE 1) :=
  isCompact_iff_compactSpace.mp (closedBallE_isCompact 1)

/-- Safely clamped conformal remainder agreeing identically with `conformalRem u` on `[-1/2, 1/2]`
and continuous on all of `ℝ` (since `1 + max u (-3/4) ≥ 1/4 > 0`). -/
def conformalRemSafe (u : ℝ) : ℝ := conformalRem (max u (-3 / 4))

lemma conformalRemSafe_eq {u : ℝ} (hu : |u| ≤ 1 / 2) : conformalRemSafe u = conformalRem u := by
  unfold conformalRemSafe
  have hge : (-3 / 4 : ℝ) ≤ u := by linarith [(abs_le.mp hu).1]
  rw [max_eq_left hge]

lemma conformalRemSafe_continuous : Continuous conformalRemSafe := by
  unfold conformalRemSafe conformalRem
  have hmax : Continuous (fun u : ℝ => max u (-3 / 4)) := continuous_id.max continuous_const
  have hpos : ∀ u : ℝ, 1 + max u (-3 / 4) ≠ 0 := fun u => by
    have : (-3 / 4 : ℝ) ≤ max u (-3 / 4) := le_max_right _ _
    linarith
  exact ((((continuous_const.add hmax).inv₀ hpos).pow 7).sub continuous_const).add
    (continuous_const.mul hmax)

/-- Continuous Einstein constraint nonlinearity map on `C(closedBallE 1, ℝ × Sym2Tensor)`,
evaluating `(u, k) ↦ (conformalRemSafe u + extrinsicQuad k, 0)`. On the physical ball `‖z‖ ≤ 1/2`,
this equals the exact Einstein nonlinearity `(conformalRem u + extrinsicQuad k, 0)` pointwise. -/
def einsteinNLMap (z : C(closedBallE 1, ℝ × Sym2Tensor)) : C(closedBallE 1, ℝ × Sym2Tensor) :=
  ⟨fun x => (conformalRemSafe (z x).1 + extrinsicQuad (z x).2, 0), by
    refine Continuous.prodMk ?_ continuous_const
    have h1 : Continuous (fun x : closedBallE 1 => (z x).1) := continuous_fst.comp z.continuous
    have h2 : Continuous (fun x : closedBallE 1 => (z x).2) := continuous_snd.comp z.continuous
    exact (conformalRemSafe_continuous.comp h1).add
      (((Sym2Tensor.trCLM.continuous.comp h2).pow 2).sub (h2.norm.pow 2))⟩

lemma einsteinNLMap_zero : einsteinNLMap 0 = 0 := by
  ext x : 1
  change (conformalRemSafe 0 + extrinsicQuad 0, (0 : Sym2Tensor)) = (0, 0)
  rw [conformalRemSafe_eq (by norm_num : |(0 : ℝ)| ≤ 1 / 2), conformalRem_zero, extrinsicQuad_zero,
    add_zero]

lemma einsteinNLMap_lipschitz {z₁ z₂ : C(closedBallE 1, ℝ × Sym2Tensor)}
    (h1 : ‖z₁‖ ≤ 1 / 2) (h2 : ‖z₂‖ ≤ 1 / 2) :
    ‖einsteinNLMap z₁ - einsteinNLMap z₂‖ ≤
      (7 * 2 ^ 18 + 4 : ℝ) * (‖z₁‖ + ‖z₂‖) * ‖z₁ - z₂‖ := by
  have hCnn : 0 ≤ (7 * 2 ^ 18 + 4 : ℝ) * (‖z₁‖ + ‖z₂‖) * ‖z₁ - z₂‖ := by positivity
  rw [ContinuousMap.norm_le _ hCnn]
  intro x
  have hu1 : |(z₁ x).1| ≤ ‖z₁‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le (z₁ x)).trans (ContinuousMap.norm_coe_le_norm z₁ x)
  have hu2 : |(z₂ x).1| ≤ ‖z₂‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le (z₂ x)).trans (ContinuousMap.norm_coe_le_norm z₂ x)
  have hk1 : ‖(z₁ x).2‖ ≤ ‖z₁‖ :=
    (norm_snd_le (z₁ x)).trans (ContinuousMap.norm_coe_le_norm z₁ x)
  have hk2 : ‖(z₂ x).2‖ ≤ ‖z₂‖ :=
    (norm_snd_le (z₂ x)).trans (ContinuousMap.norm_coe_le_norm z₂ x)
  have hdu : |(z₁ x).1 - (z₂ x).1| ≤ ‖z₁ - z₂‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le ((z₁ - z₂) x)).trans (ContinuousMap.norm_coe_le_norm (z₁ - z₂) x)
  have hdk : ‖(z₁ x).2 - (z₂ x).2‖ ≤ ‖z₁ - z₂‖ :=
    (norm_snd_le ((z₁ - z₂) x)).trans (ContinuousMap.norm_coe_le_norm (z₁ - z₂) x)
  change ‖((conformalRemSafe (z₁ x).1 + extrinsicQuad (z₁ x).2) -
    (conformalRemSafe (z₂ x).1 + extrinsicQuad (z₂ x).2), (0 : Sym2Tensor) - 0)‖ ≤ _
  rw [Prod.norm_def, sub_self, norm_zero, Real.norm_eq_abs, max_eq_left (abs_nonneg _),
    conformalRemSafe_eq (hu1.trans h1), conformalRemSafe_eq (hu2.trans h2)]
  have hrew : (conformalRem (z₁ x).1 + extrinsicQuad (z₁ x).2) -
      (conformalRem (z₂ x).1 + extrinsicQuad (z₂ x).2) =
      (conformalRem (z₁ x).1 - conformalRem (z₂ x).1) +
      (extrinsicQuad (z₁ x).2 - extrinsicQuad (z₂ x).2) := by ring
  rw [hrew]
  have hconf := conformalRem_lipschitz (hu1.trans h1) (hu2.trans h2)
  have hext := extrinsicQuad_lipschitz (z₁ x).2 (z₂ x).2
  have hconf' : |conformalRem (z₁ x).1 - conformalRem (z₂ x).1| ≤
      (7 * 2 ^ 18 : ℝ) * (‖z₁‖ + ‖z₂‖) * ‖z₁ - z₂‖ :=
    hconf.trans (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hu1 hu2) (by positivity))
      hdu (abs_nonneg _) (by positivity))
  have hext' : |extrinsicQuad (z₁ x).2 - extrinsicQuad (z₂ x).2| ≤
      4 * (‖z₁‖ + ‖z₂‖) * ‖z₁ - z₂‖ :=
    hext.trans (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hk1 hk2) (by positivity))
      hdk (norm_nonneg _) (by positivity))
  exact (abs_add_le _ _).trans (by linarith)

/-- **Concrete Banach-Space Contraction for the Actual Conformal `φ⁻⁷` + Extrinsic `(tr k)² - |k|²`
Einstein Nonlinearity on `C(closedBallE 1, ℝ × Sym2Tensor)`:**
Given any bounded linear right-inverse `R` of norm `‖R‖` and any `O(λ²)` forcing family `d_λ`,
there exists an explicit `λ₀ ∈ (0, 1]` such that for ALL `λ ∈ (0, λ₀]`, the nonlinear fixed-point
equation `z = R (d_λ - einsteinNLMap z)` has a unique `O(λ²)` continuous solution `z_λ` on
`closedBallE 1` satisfying `|u_λ(x)| ≤ 1/2` and the exact pointwise Einstein nonlinearity
`(einsteinNLMap z_λ) x = (conformalRem (z_λ x).1 + extrinsicQuad (z_λ x).2, 0)` everywhere! -/
theorem conformal_extrinsic_contraction
    (R : C(closedBallE 1, ℝ × Sym2Tensor) →L[ℝ] C(closedBallE 1, ℝ × Sym2Tensor))
    {B : ℝ} (hB : 0 ≤ B)
    (d : ℝ → C(closedBallE 1, ℝ × Sym2Tensor))
    (hd : ∀ l : ℝ, 0 < l → l ≤ 1 → ‖d l‖ ≤ l ^ 2 * B) :
    ∃ (l₀ : ℝ), 0 < l₀ ∧ l₀ ≤ 1 ∧ ∀ l : ℝ, 0 < l → l ≤ l₀ →
      let r := 2 * (‖R‖ * B + 1) * l ^ 2
      ∃ z : C(closedBallE 1, ℝ × Sym2Tensor),
        ‖z‖ ≤ r ∧ r ≤ 1 / 2 ∧
        (∀ x : closedBallE 1, |(z x).1| ≤ 1 / 2 ∧
          (einsteinNLMap z) x = (conformalRem (z x).1 + extrinsicQuad (z x).2, 0)) ∧
        z = R (d l - einsteinNLMap z) := by
  let A : ℝ := 7 * 2 ^ 18 + 4
  have hA : 0 < A := by positivity
  let C_r : ℝ := 2 * (‖R‖ * B + 1)
  have hCr_pos : 0 < C_r := by positivity
  let denom : ℝ := 4 * (‖R‖ + 1) * A * C_r + 2 * C_r + 1
  have hdenom_pos : 0 < denom := by positivity
  let l₀ : ℝ := min 1 (1 / denom)
  have hl₀_pos : 0 < l₀ := lt_min one_pos (by positivity)
  have hl₀_le1 : l₀ ≤ 1 := min_le_left _ _
  refine ⟨l₀, hl₀_pos, hl₀_le1, fun l hl hll => ?_⟩
  have hl1 : l ≤ 1 := hll.trans hl₀_le1
  have hl_inv : l ≤ 1 / denom := hll.trans (min_le_right _ _)
  have hl_denom : l * denom ≤ 1 := (le_div_iff₀ hdenom_pos).mp hl_inv
  have hl2_le_l : l ^ 2 ≤ l := by nlinarith
  let r : ℝ := C_r * l ^ 2
  have hr_nn : 0 ≤ r := by positivity
  have hr_half : r ≤ 1 / 2 := by
    have h1 : 2 * r ≤ 2 * C_r * l := by unfold r; nlinarith [hCr_pos]
    have h2 : 2 * C_r * l ≤ l * denom := by
      unfold denom
      have : 0 ≤ 4 * (‖R‖ + 1) * A * C_r + 1 := by positivity
      nlinarith
    linarith
  let F : C(closedBallE 1, ℝ × Sym2Tensor) → C(closedBallE 1, ℝ × Sym2Tensor) :=
    fun z => R (d l - einsteinNLMap z)
  have hF0 : ‖F 0‖ ≤ r / 2 := by
    change ‖R (d l - einsteinNLMap 0)‖ ≤ r / 2
    rw [einsteinNLMap_zero, sub_zero]
    calc
      ‖R (d l)‖ ≤ ‖R‖ * ‖d l‖ := R.le_opNorm _
      _ ≤ ‖R‖ * (l ^ 2 * B) := mul_le_mul_of_nonneg_left (hd l hl hl1) (norm_nonneg R)
      _ ≤ (‖R‖ * B + 1) * l ^ 2 := by nlinarith [sq_nonneg l]
      _ = r / 2 := by unfold r C_r; ring
  have hFlip : ∀ x y : C(closedBallE 1, ℝ × Sym2Tensor),
      ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x - F y‖ ≤ ‖x - y‖ / 2 := by
    intro x y hx hy
    have hdiff : F x - F y = R (einsteinNLMap y - einsteinNLMap x) := by
      unfold F
      rw [← map_sub, sub_sub_sub_cancel_left]
    rw [hdiff]
    have hlip := einsteinNLMap_lipschitz (hy.trans hr_half) (hx.trans hr_half)
    have hcoeff : ‖R‖ * (2 * A * r) ≤ 1 / 2 := by
      have h1 : 2 * A * r ≤ 2 * A * C_r * l := by unfold r; nlinarith [hA, hCr_pos]
      have h2 : ‖R‖ * (2 * A * r) ≤ (‖R‖ + 1) * (2 * A * C_r * l) := by
        have ha := mul_le_mul_of_nonneg_left h1 (norm_nonneg R)
        have hb : 0 ≤ 2 * A * C_r * l := by positivity
        nlinarith
      have h3 : 2 * ((‖R‖ + 1) * (2 * A * C_r * l)) ≤ l * denom := by
        unfold denom
        have : 0 ≤ 2 * C_r + 1 := by positivity
        nlinarith
      linarith
    calc
      ‖R (einsteinNLMap y - einsteinNLMap x)‖
        ≤ ‖R‖ * ‖einsteinNLMap y - einsteinNLMap x‖ := R.le_opNorm _
      _ ≤ ‖R‖ * (A * (‖y‖ + ‖x‖) * ‖y - x‖) := mul_le_mul_of_nonneg_left hlip (norm_nonneg R)
      _ ≤ ‖R‖ * (A * (r + r) * ‖y - x‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hy hx) hA.le)
              (norm_nonneg _)) (norm_nonneg R)
      _ = (‖R‖ * (2 * A * r)) * ‖x - y‖ := by rw [norm_sub_rev y x]; ring
      _ ≤ (1 / 2 : ℝ) * ‖x - y‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
      _ = ‖x - y‖ / 2 := by ring
  obtain ⟨z, hz_eq, hz_le, _⟩ := half_fixed F hr_nn hF0 hFlip
  refine ⟨z, hz_le, hr_half, fun x => ?_, hz_eq.symm⟩
  have hux : |(z x).1| ≤ 1 / 2 := by
    have h1 : |(z x).1| ≤ ‖z‖ := by
      rw [← Real.norm_eq_abs]
      exact (norm_fst_le (z x)).trans (ContinuousMap.norm_coe_le_norm z x)
    exact h1.trans (hz_le.trans hr_half)
  refine ⟨hux, ?_⟩
  change (conformalRemSafe (z x).1 + extrinsicQuad (z x).2, (0 : Sym2Tensor)) = _
  rw [conformalRemSafe_eq hux]

/-! ### 4. End-to-End Coupled Oscillating-Metric + Nonlinear + Zero-KID Global Sobolev Repair -/

/-- **Concrete Instantiation of `Wave3.Dust.nonlinear` with Coupled Oscillating Metric `δL_λ`
and Local Quadratic Nonlinearity `Q_nl`:**
Explicitly verifies the smallness (`‖S0‖ * ‖d‖ ≤ r / 2`) and local contraction Lipschitz
(`‖S0‖ * ‖Q x - Q y‖ ≤ ‖x - y‖ / 2`) hypotheses of `Wave3.Dust.nonlinear` for `Q_λ = δL_λ + Q_nl`
for ALL `λ ∈ (0, λ₀]`, with `r_λ = O(λ²)`. -/
theorem coupled_osc_nonlinear_repair {J : Type} [Fintype J] [DecidableEq J]
    (B : J → NullDustBeam) (hB : ∀ a, IsTTBeam (B a))
    (hsep : Separated flatCoeff (fun a => (B a).phase))
    (Q_nl : Patch → Data) (hQ0 : Q_nl 0 = 0)
    {A : ℝ} (hA : 0 ≤ A)
    (hQlip : ∀ x y : Patch, ‖Q_nl x - Q_nl y‖ ≤ A * (‖x‖ + ‖y‖) * ‖x - y‖) :
    ∃ (l₀ C_r C_op : ℝ), 0 < l₀ ∧ l₀ ≤ 1 ∧ 0 < C_r ∧ 0 ≤ C_op ∧
      ∀ l : ℝ, 0 < l → l ≤ l₀ →
        ∃ (d : Data) (δL : Patch →L[ℝ] Data) (z : Patch),
          Represents flatCoeff
            (fun c => load (fun a => (B a).phase) (normalized (derivedH B) (derivedP B) c)) l d ∧
          IsOscMetricPert B l δL ∧
          ‖δL‖ ≤ l * C_op ∧
          ‖z‖ ≤ l ^ 2 * C_r ∧
          OnShell z (d - (δL z + Q_nl z)) ∧
          (proj0 (d - (δL z + Q_nl z)) = 0 →
            weakLin0 z = (zeroExt (d - (δL z + Q_nl z)).1, zeroExt (d - (δL z + Q_nl z)).2)) := by
  obtain ⟨M, hM_nn, hpb⟩ :=
    (null_dust_parametrix_and_patch B hB hsep).2
  obtain ⟨l_m, C_op, hlm_pos, hlm_le1, hCop_nn, hosc⟩ :=
    oscMetric_operator_pert_bound B hB
  let C_r : ℝ := 2 * (‖S0‖ * M + 1)
  have hCr_pos : 0 < C_r := by positivity
  let denom : ℝ := 4 * (‖S0‖ + 1) * (C_op + 2 * A * C_r + 1)
  have hdenom_pos : 0 < denom := by positivity
  let l₀ : ℝ := min l_m (1 / denom)
  have hl₀_pos : 0 < l₀ := lt_min hlm_pos (by positivity)
  have hl₀_le1 : l₀ ≤ 1 := (min_le_left _ _).trans hlm_le1
  refine ⟨l₀, C_r, C_op, hl₀_pos, hl₀_le1, hCr_pos, hCop_nn, fun l hl hll => ?_⟩
  have hl1 : l ≤ 1 := hll.trans hl₀_le1
  have hllm : l ≤ l_m := hll.trans (min_le_left _ _)
  obtain ⟨d, hrep, hd_le, _, _, _⟩ := hpb l hl hl1
  obtain ⟨δL, hδL_osc, hδL_le⟩ := hosc l hl hllm
  let r : ℝ := l ^ 2 * C_r
  have hr_nn : 0 ≤ r := by positivity
  have hd_small : ‖S0‖ * ‖d‖ ≤ r / 2 := by
    calc
      ‖S0‖ * ‖d‖ ≤ ‖S0‖ * (l ^ 2 * M) := mul_le_mul_of_nonneg_left hd_le (norm_nonneg S0)
      _ ≤ l ^ 2 * (‖S0‖ * M + 1) := by nlinarith [sq_nonneg l]
      _ = r / 2 := by unfold r C_r; ring
  let Q : Patch → Data := fun z => δL z + Q_nl z
  have hQ_zero : Q 0 = 0 := by simp [Q, hQ0]
  have hQ_lip : ∀ x y : Patch, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖S0‖ * ‖Q x - Q y‖ ≤ ‖x - y‖ / 2 := by
    intro x y hx hy
    have hdiff : Q x - Q y = δL (x - y) + (Q_nl x - Q_nl y) := by
      simp only [Q, map_sub]; abel
    have hnorm : ‖Q x - Q y‖ ≤ (l * C_op + 2 * A * r) * ‖x - y‖ := by
      rw [hdiff]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖δL (x - y)‖ ≤ (l * C_op) * ‖x - y‖ :=
        (δL.le_opNorm _).trans (mul_le_mul_of_nonneg_right hδL_le (norm_nonneg _))
      have h2 : ‖Q_nl x - Q_nl y‖ ≤ (2 * A * r) * ‖x - y‖ := by
        calc
          ‖Q_nl x - Q_nl y‖ ≤ A * (‖x‖ + ‖y‖) * ‖x - y‖ := hQlip x y
          _ ≤ A * (r + r) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hx hy) hA) (norm_nonneg _)
          _ = (2 * A * r) * ‖x - y‖ := by ring
      linarith
    have hcoeff : ‖S0‖ * (l * C_op + 2 * A * r) ≤ 1 / 2 := by
      have hl_inv : l ≤ 1 / denom := hll.trans (min_le_right _ _)
      have hl_denom : l * denom ≤ 1 := (le_div_iff₀ hdenom_pos).mp hl_inv
      have hr_le : r ≤ l * C_r := by
        unfold r
        nlinarith [sq_nonneg l, hCr_pos]
      have hsum : l * C_op + 2 * A * r ≤ l * (C_op + 2 * A * C_r + 1) := by
        have h2 : 2 * A * r ≤ 2 * A * (l * C_r) := mul_le_mul_of_nonneg_left hr_le (by positivity)
        nlinarith
      have hprod : ‖S0‖ * (l * C_op + 2 * A * r) ≤ (‖S0‖ + 1) * (l * (C_op + 2 * A * C_r + 1)) := by
        have h1 : ‖S0‖ * (l * C_op + 2 * A * r) ≤ ‖S0‖ * (l * (C_op + 2 * A * C_r + 1)) :=
          mul_le_mul_of_nonneg_left hsum (norm_nonneg S0)
        have h2 : 0 ≤ l * (C_op + 2 * A * C_r + 1) := by positivity
        nlinarith
      unfold denom at hl_denom
      linarith
    calc
      ‖S0‖ * ‖Q x - Q y‖ ≤ ‖S0‖ * ((l * C_op + 2 * A * r) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hnorm (norm_nonneg S0)
      _ = (‖S0‖ * (l * C_op + 2 * A * r)) * ‖x - y‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖x - y‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
      _ = ‖x - y‖ / 2 := by ring
  obtain ⟨z, hz_le, hshell, hglob⟩ := nonlinear d hr_nn hd_small Q hQ_zero hQ_lip
  exact ⟨d, δL, z, hrep, hδL_osc, hδL_le, hz_le, hshell, hglob⟩

/-- **Unified End-to-End Global Coupled Nonlinear Zero-KID-Obstruction Repair:**
Unifies `null_dust_source` (explicit derivation from TT null-dust beams `B`),
`kid_elimination` (exact elimination of all 10 KID moments via smooth polynomial tensors), and
`oscMetric_operator_pert_bound` (actual `O(λ)` coupled oscillating metric `γ_λ = I + λ h_λ`)
inside a single Banach half-contraction `z ↦ S0 (kidBalanced (d_λ - (δL_λ z + Q_nl z)))`.
For ALL `λ ∈ (0, λ₀]`, yields a patch `z_λ ∈ H₀²(B; Sym²) × H₀¹(B; Sym²)` and smooth symmetric
counter-perturbation `(h_KID, k_KID)` with `O(λ²)` bounds solving:
1. `proj0 (kidBalanced (d_λ - (δL_λ z_λ + Q_nl z_λ))) = 0` (ZERO KID moments!),
2. `weakLin0 z_λ = (zeroExt d_bal.1, zeroExt d_bal.2)` **GLOBALLY on all of `ℝ³`**, AND
3. `weakLin0 z_λ + δL_λ z_λ + Q_nl z_λ + linEinstein I 0 (h_KID, k_KID) = d_λ` a.e. on **ALL of `unitBall`**! -/
theorem coupled_null_dust_global_repair {J : Type} [Fintype J] [DecidableEq J]
    (B : J → NullDustBeam) (hB : ∀ a, IsTTBeam (B a))
    (hsep : Separated flatCoeff (fun a => (B a).phase))
    (Q_nl : Patch → Data) (hQ0 : Q_nl 0 = 0)
    {A : ℝ} (hA : 0 ≤ A)
    (hQlip : ∀ x y : Patch, ‖Q_nl x - Q_nl y‖ ≤ A * (‖x‖ + ‖y‖) * ‖x - y‖) :
    ∃ (l₀ C_r C_c C_op : ℝ), 0 < l₀ ∧ l₀ ≤ 1 ∧ 0 < C_r ∧ 0 ≤ C_c ∧ 0 ≤ C_op ∧
      ∀ l : ℝ, 0 < l → l ≤ l₀ →
        ∃ (d : Data) (δL : Patch →L[ℝ] Data) (z : Patch),
          let r_data : Data := d - (δL z + Q_nl z)
          let d_bal : Data := kidBalanced r_data
          Represents flatCoeff
            (fun c => load (fun a => (B a).phase) (normalized (derivedH B) (derivedP B) c)) l d ∧
          IsOscMetricPert B l δL ∧
          ‖δL‖ ≤ l * C_op ∧
          ‖z‖ ≤ l ^ 2 * C_r ∧
          (∀ α : Fin 4, |kidCoeffH r_data α| ≤ l ^ 2 * C_c) ∧
          (∀ β : Fin 6, |kidCoeffM r_data β| ≤ l ^ 2 * C_c) ∧
          proj0 d_bal = 0 ∧
          weakLin0 z = (zeroExt d_bal.1, zeroExt d_bal.2) ∧
          (∀ᵐ x ∂volume.restrict unitBall,
            (weakLin0 z).1 x + (δL z + Q_nl z).1 x +
              linHamiltonian flatMetric zeroExtrinsic (kidCounterH r_data) (kidCounterK r_data) x = d.1 x ∧
            (weakLin0 z).2 x + (δL z + Q_nl z).2 x +
              toE3 (linMomentum flatMetric zeroExtrinsic (kidCounterH r_data) (kidCounterK r_data) x) = d.2 x) := by
  obtain ⟨M, hM_nn, hpb⟩ := (null_dust_parametrix_and_patch B hB hsep).2
  obtain ⟨l_m, C_op, hlm_pos, hlm_le1, hCop_nn, hosc⟩ := oscMetric_operator_pert_bound B hB
  obtain ⟨C_ck, C_b, hCck_nn, hCb_nn, hgeom⟩ := geometric_kid_elimination
  -- Linearity of `kidBalanced`: `kidBalanced (d₁ - d₂) = kidBalanced d₁ - kidBalanced d₂`
  have hbal_sub : ∀ d₁ d₂ : Data, kidBalanced d₁ - kidBalanced d₂ = kidBalanced (d₁ - d₂) := by
    intro d₁ d₂
    apply Prod.ext
    · simp only [Prod.fst_sub, kidBalanced, kidCoeffH, map_sub, sub_div, sub_smul,
        Finset.sum_sub_distrib]
      abel
    · simp only [Prod.snd_sub, kidBalanced, kidCoeffM, map_sub, sub_div, sub_smul,
        Finset.sum_sub_distrib]
      abel
  let C_r : ℝ := 2 * (‖S0‖ * C_b * M + 1)
  have hCr_pos : 0 < C_r := by positivity
  let denom : ℝ := 4 * (‖S0‖ * C_b + 1) * (C_op + 2 * A * C_r + 1)
  have hdenom_pos : 0 < denom := by positivity
  let l₀ : ℝ := min l_m (1 / denom)
  have hl₀_pos : 0 < l₀ := lt_min hlm_pos (by positivity)
  have hl₀_le1 : l₀ ≤ 1 := (min_le_left _ _).trans hlm_le1
  let C_c : ℝ := C_ck * (M + C_op * C_r + A * C_r ^ 2)
  have hCc_nn : 0 ≤ C_c := by positivity
  refine ⟨l₀, C_r, C_c, C_op, hl₀_pos, hl₀_le1, hCr_pos, hCc_nn, hCop_nn, fun l hl hll => ?_⟩
  have hl1 : l ≤ 1 := hll.trans hl₀_le1
  have hllm : l ≤ l_m := hll.trans (min_le_left _ _)
  obtain ⟨d, hrep, hd_le, _, _, _⟩ := hpb l hl hl1
  obtain ⟨δL, hδL_osc, hδL_le⟩ := hosc l hl hllm
  let r : ℝ := l ^ 2 * C_r
  have hr_nn : 0 ≤ r := by positivity
  let Q : Patch → Data := fun z => δL z + Q_nl z
  let F : Patch → Patch := fun z => S0 (kidBalanced (d - Q z))
  have hF0 : ‖F 0‖ ≤ r / 2 := by
    have hq0 : Q 0 = 0 := by simp [Q, hQ0]
    have hS0d := (hgeom d).2.2.2.2.2.1
    change ‖S0 (kidBalanced (d - Q 0))‖ ≤ r / 2
    rw [hq0, sub_zero]
    calc
      ‖S0 (kidBalanced d)‖ ≤ (‖S0‖ * C_b) * ‖d‖ := hS0d
      _ ≤ (‖S0‖ * C_b) * (l ^ 2 * M) := mul_le_mul_of_nonneg_left hd_le (by positivity)
      _ ≤ l ^ 2 * (‖S0‖ * C_b * M + 1) := by nlinarith [sq_nonneg l]
      _ = r / 2 := by unfold r C_r; ring
  have hFlip : ∀ x y : Patch, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x - F y‖ ≤ ‖x - y‖ / 2 := by
    intro x y hx hy
    have hdiff : F x - F y = S0 (kidBalanced (Q y - Q x)) := by
      unfold F
      rw [← map_sub, hbal_sub, sub_sub_sub_cancel_left]
    rw [hdiff]
    have hS0 := (hgeom (Q y - Q x)).2.2.2.2.2.1
    have hQdiff : Q y - Q x = δL (y - x) + (Q_nl y - Q_nl x) := by
      simp only [Q, map_sub]; abel
    have hQnorm : ‖Q y - Q x‖ ≤ (l * C_op + 2 * A * r) * ‖x - y‖ := by
      rw [hQdiff]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖δL (y - x)‖ ≤ (l * C_op) * ‖x - y‖ := by
        rw [norm_sub_rev x y]
        exact (δL.le_opNorm _).trans (mul_le_mul_of_nonneg_right hδL_le (norm_nonneg _))
      have h2 : ‖Q_nl y - Q_nl x‖ ≤ (2 * A * r) * ‖x - y‖ := by
        rw [norm_sub_rev x y]
        calc
          ‖Q_nl y - Q_nl x‖ ≤ A * (‖y‖ + ‖x‖) * ‖y - x‖ := hQlip y x
          _ ≤ A * (r + r) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hy hx) hA) (norm_nonneg _)
          _ = (2 * A * r) * ‖y - x‖ := by ring
      linarith
    have hcoeff : (‖S0‖ * C_b) * (l * C_op + 2 * A * r) ≤ 1 / 2 := by
      have hl_inv : l ≤ 1 / denom := hll.trans (min_le_right _ _)
      have hl_denom : l * denom ≤ 1 := (le_div_iff₀ hdenom_pos).mp hl_inv
      have hr_le : r ≤ l * C_r := by unfold r; nlinarith [sq_nonneg l, hCr_pos]
      have hsum : l * C_op + 2 * A * r ≤ l * (C_op + 2 * A * C_r + 1) := by
        have h2 : 2 * A * r ≤ 2 * A * (l * C_r) := mul_le_mul_of_nonneg_left hr_le (by positivity)
        nlinarith
      have hprod : (‖S0‖ * C_b) * (l * C_op + 2 * A * r) ≤
          (‖S0‖ * C_b + 1) * (l * (C_op + 2 * A * C_r + 1)) := by
        have h1 := mul_le_mul_of_nonneg_left hsum (mul_nonneg (norm_nonneg S0) hCb_nn)
        have h2 : 0 ≤ l * (C_op + 2 * A * C_r + 1) := by positivity
        nlinarith
      unfold denom at hl_denom
      linarith
    calc
      ‖S0 (kidBalanced (Q y - Q x))‖ ≤ (‖S0‖ * C_b) * ‖Q y - Q x‖ := hS0
      _ ≤ (‖S0‖ * C_b) * ((l * C_op + 2 * A * r) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hQnorm (mul_nonneg (norm_nonneg S0) hCb_nn)
      _ = ((‖S0‖ * C_b) * (l * C_op + 2 * A * r)) * ‖x - y‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖x - y‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
      _ = ‖x - y‖ / 2 := by ring
  obtain ⟨z, hz_eq, hz_le, _⟩ := half_fixed F hr_nn hF0 hFlip
  let r_data : Data := d - (δL z + Q_nl z)
  obtain ⟨_, hproj, hcH, hcM, _, _, hglob, hfull⟩ := hgeom r_data
  have hr_norm : ‖r_data‖ ≤ l ^ 2 * (M + C_op * C_r + A * C_r ^ 2) := by
    have hQz : ‖δL z + Q_nl z‖ ≤ l ^ 2 * (C_op * C_r + A * C_r ^ 2) := by
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖δL z‖ ≤ l ^ 2 * (C_op * C_r) := by
        calc
          ‖δL z‖ ≤ ‖δL‖ * ‖z‖ := δL.le_opNorm z
          _ ≤ (l * C_op) * (l ^ 2 * C_r) := mul_le_mul hδL_le hz_le (norm_nonneg z) (by positivity)
          _ ≤ (1 * C_op) * (l ^ 2 * C_r) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl1 hCop_nn) (by positivity)
          _ = l ^ 2 * (C_op * C_r) := by ring
      have h2 : ‖Q_nl z‖ ≤ l ^ 2 * (A * C_r ^ 2) := by
        have hq := hQlip z 0
        rw [hQ0, sub_zero, norm_zero, add_zero, sub_zero] at hq
        calc
          ‖Q_nl z‖ ≤ A * ‖z‖ * ‖z‖ := hq
          _ ≤ A * (l ^ 2 * C_r) * (l ^ 2 * C_r) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hz_le hA) hz_le (norm_nonneg z) (by positivity)
          _ = l ^ 2 * (l ^ 2 * (A * C_r ^ 2)) := by ring
          _ ≤ l ^ 2 * (1 * (A * C_r ^ 2)) := by
            have hl2 : l ^ 2 ≤ 1 := by nlinarith
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl2 (by positivity)) (sq_nonneg l)
          _ = l ^ 2 * (A * C_r ^ 2) := by ring
      linarith
    calc
      ‖d - (δL z + Q_nl z)‖ ≤ ‖d‖ + ‖δL z + Q_nl z‖ := norm_sub_le _ _
      _ ≤ l ^ 2 * M + l ^ 2 * (C_op * C_r + A * C_r ^ 2) := add_le_add hd_le hQz
      _ = l ^ 2 * (M + C_op * C_r + A * C_r ^ 2) := by ring
  refine ⟨d, δL, z, hrep, hδL_osc, hδL_le, hz_le, fun α => ?_, fun β => ?_, hproj, ?_, ?_⟩
  · exact (hcH α).trans ((mul_le_mul_of_nonneg_left hr_norm hCck_nn).trans_eq (by unfold C_c; ring))
  · exact (hcM β).trans ((mul_le_mul_of_nonneg_left hr_norm hCck_nn).trans_eq (by unfold C_c; ring))
  · simpa only [F, Q, r_data, hz_eq] using hglob
  · have hfull' : ∀ᵐ x ∂volume.restrict unitBall,
        (weakLin0 z).1 x + linHamiltonian flatMetric zeroExtrinsic (kidCounterH r_data) (kidCounterK r_data) x =
          r_data.1 x ∧
        (weakLin0 z).2 x + toE3 (linMomentum flatMetric zeroExtrinsic (kidCounterH r_data) (kidCounterK r_data) x) =
          r_data.2 x := by
      simpa only [F, Q, r_data, hz_eq] using hfull
    filter_upwards [hfull', Lp.coeFn_sub d.1 (δL z + Q_nl z).1, Lp.coeFn_sub d.2 (δL z + Q_nl z).2]
      with x hx hs1 hs2
    constructor
    · have h1 := hx.1
      change (weakLin0 z).1 x + linHamiltonian flatMetric zeroExtrinsic (kidCounterH r_data) (kidCounterK r_data) x =
        (d.1 - (δL z + Q_nl z).1 : L2B ℝ) x at h1
      rw [hs1, Pi.sub_apply] at h1
      linarith
    · have h2 := hx.2
      change (weakLin0 z).2 x + toE3 (linMomentum flatMetric zeroExtrinsic (kidCounterH r_data) (kidCounterK r_data) x) =
        (d.2 - (δL z + Q_nl z).2 : L2B EuclVec) x at h2
      rw [hs2, Pi.sub_apply] at h2
      have hadd := congrArg (· + (δL z + Q_nl z).2 x) h2
      rw [sub_add_cancel] at hadd
      rw [← hadd]
      abel

end Wave3.Dust
