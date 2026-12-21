module
public import null_dust.flat
public import null_dust.null_dust_source
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
@[expose] public section
noncomputable section

/-!
# Exact Elimination of the Ten Killing Initial Data (KID) Moments

In `null_dust.flat`, the flat linearized Einstein solver `S0` solves the weak constraint
equations modulo the 10-dimensional flat KID projection `proj0 = (projH, projM)` supported on
the inner closed half-ball. This module eliminates all ten KID moments identically via three
interlocking verified results:

1. **General Invertible `10 × 10` Pairing Matrix Elimination (`eliminate_kid_general`)**:
   Given ANY 10 counter-perturbation sources `Φ : Fin 10 → Data` whose `10 × 10` pairing matrix
   `G_{γδ} = moment0 γ (Φ δ)` is invertible (`IsUnit G.det`), solving `G c = -m(d)` produces an
   explicit counter-term `δd = ∑ δ, c δ • Φ δ` with `‖δd‖ ≤ K * ‖d‖` such that `d_bal = d + δd`
   has ALL 10 KID moments identically zero (`proj0 d_bal = 0`), yielding a **GLOBAL** weak
   linearized Einstein repair `weakLin0 (S0 d_bal) = (zeroExt d_bal.1, zeroExt d_bal.2)` on
   all of `ℝ³`.

2. **Compactly Supported Dual-Bump Elimination (`eliminate_kid_dualBumps`)**:
   Instantiates `eliminate_kid_general` with the 10 smooth compactly supported dual bumps in
   `C_c^∞(B(0, 1/2))` (`dualBumpHL2`, `dualBumpML2`), whose pairing matrix is `1 : Matrix (Fin 10) (Fin 10) ℝ`
   (`det = 1`).

3. **Explicit Geometric Metric/Extrinsic Counter-Perturbations & Diagonal Gram Matrix (`kidMetricH`,
   `kidExtK`, `kidGram_diagonal_pos`, `global_patch_beams_no_kid`, `global_null_dust_no_kid`)**:
   We construct 10 concrete smooth symmetric polynomial 2-tensors `(kidMetricH α, kidExtK β)` on
   `ℝ³` satisfying the exact linearized Einstein identities:
   - `linHamiltonian flatMetric zeroExtrinsic (kidMetricH α) 0 x = affineLapse α x` (`α : Fin 4`),
   - `linMomentum flatMetric zeroExtrinsic 0 (kidExtK β) x = killingShift β x` (`β : Fin 6`).
   Using coordinate-reflection symmetry of `unitBall`, we prove their `10 × 10` KID pairing matrix
   is **strictly diagonal with strictly positive diagonal entries** (`0 < det`). Subtracting
   the unique `O(λ²)` linear combination `(h_KID, k_KID)` eliminates all 10 KID moments of the
   oscillatory residual `d_λ` identically, yielding:
   - a **GLOBAL** zero-KID-obstruction weak repair `weakLin0 (S0 d_bal) = (zeroExt d_bal.1, zeroExt d_bal.2)`
     on ALL of `ℝ³` with `‖S0 d_bal‖ ≤ C λ²`, AND
   - an exact **full-ball** repair `weakLin0 (S0 d_bal) + linEinstein I 0 (h_KID, k_KID) = d_λ`
     almost everywhere on the ENTIRE unit ball `unitBall` (eliminating the inner-ball obstruction).
-/

namespace Wave3.Dust

open Gromov.Physics Gromov.Physics.Einstein Gromov.Physics.Einstein.FlatCorrection
open MeasureTheory Filter Topology Set
open scoped ContDiff BigOperators Matrix RealInnerProductSpace

/-! ### 1. General Invertible `10 × 10` KID Moment Elimination -/

/-- The `10 × 10` KID moment pairing matrix `G_{γδ} = moment0 γ (Φ δ)`. -/
def momentMatrix (Φ : Fin 10 → Data) : Matrix (Fin 10) (Fin 10) ℝ :=
  fun γ δ => moment0 γ (Φ δ)

/-- Moment vector `m(d) ∈ ℝ¹⁰` of data `d : Data`. -/
def momentVec (d : Data) : Fin 10 → ℝ := fun γ => moment0 γ d

lemma moment0_lt (γ : Fin 10) (h : γ.val < 4) (d : Data) :
    moment0 γ d = momentH ⟨γ.val, h⟩ d.1 := by
  simp [moment0, h]

lemma moment0_ge (γ : Fin 10) (h : ¬γ.val < 4) (d : Data) :
    moment0 γ d = momentM ⟨γ.val - 4, by omega⟩ d.2 := by
  simp [moment0, h]

/-- Characterization: `proj0 d = 0` iff all 10 KID moments `moment0 γ d` vanish. -/
lemma proj0_eq_zero_of_moments_zero {d : Data} (hm : ∀ γ : Fin 10, moment0 γ d = 0) :
    proj0 d = 0 := by
  have hH : projH d.1 = 0 := by
    rw [projH_apply]
    refine Finset.sum_eq_zero fun α _ => ?_
    have hα : moment0 ⟨α.val, by omega⟩ d = 0 := hm ⟨α.val, by omega⟩
    rw [moment0_lt ⟨α.val, by omega⟩ α.isLt d] at hα
    simp [hα]
  have hM : projM d.2 = 0 := by
    rw [projM_apply]
    refine Finset.sum_eq_zero fun β _ => ?_
    let γ : Fin 10 := ⟨β.val + 4, by omega⟩
    have hge : ¬γ.val < 4 := by dsimp only [γ]; omega
    have hβ : moment0 γ d = 0 := hm γ
    rw [moment0_ge γ hge d] at hβ
    have hfin : (⟨γ.val - 4, by omega⟩ : Fin 6) = β := by
      ext; simp [γ]
    rw [hfin] at hβ
    simp [hβ]
  exact Prod.ext hH hM

/-- Linear norm bound for a matrix-vector product `|((A *ᵥ v) i)| ≤ (∑ j, |A i j|) * ‖v‖_∞`. -/
lemma abs_mulVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) (i : Fin m)
    {M : ℝ} (hv : ∀ j, |v j| ≤ M) :
    |(A *ᵥ v) i| ≤ (∑ j : Fin n, |A i j|) * M := by
  unfold Matrix.mulVec dotProduct
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)

/-- **General `10 × 10` KID Moment Elimination Theorem:**
For ANY 10 counter-perturbation fields `Φ : Fin 10 → Data` whose `10 × 10` KID pairing matrix
`G = momentMatrix Φ` is invertible (`IsUnit G.det`), there exists a constant `K ≥ 0` (independent
of `d`) such that for every `d : Data`, the explicit linear combination `δd = ∑ δ, c δ • Φ δ`
(with `c = -(G⁻¹ *ᵥ momentVec d)`) eliminates all 10 KID moments identically (`proj0 (d + δd) = 0`),
satisfies `‖δd‖ ≤ K * ‖d‖`, and yields a **GLOBAL** weak linearized Einstein repair on all of `ℝ³`:
`weakLin0 (S0 (d + δd)) = (zeroExt (d + δd).1, zeroExt (d + δd).2)`. -/
theorem eliminate_kid_general (Φ : Fin 10 → Data) (hinv : IsUnit (momentMatrix Φ).det) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : Data,
      let c : Fin 10 → ℝ := -((momentMatrix Φ)⁻¹ *ᵥ momentVec d)
      let δd : Data := ∑ δ : Fin 10, c δ • Φ δ
      let d_bal : Data := d + δd
      (∀ γ : Fin 10, moment0 γ d_bal = 0) ∧
      proj0 d_bal = 0 ∧
      ‖δd‖ ≤ K * ‖d‖ ∧
      ‖d_bal‖ ≤ (1 + K) * ‖d‖ ∧
      ‖S0 d_bal‖ ≤ ‖S0‖ * (1 + K) * ‖d‖ ∧
      weakLin0 (S0 d_bal) = (zeroExt d_bal.1, zeroExt d_bal.2) := by
  let G := momentMatrix Φ
  let M_mom : ℝ := ∑ γ : Fin 10, ‖moment0 γ‖
  have hM_nn : 0 ≤ M_mom := Finset.sum_nonneg fun γ _ => norm_nonneg _
  let K : ℝ := ∑ δ : Fin 10, (∑ γ : Fin 10, |G⁻¹ δ γ|) * M_mom * ‖Φ δ‖
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun δ _ =>
    mul_nonneg (mul_nonneg (Finset.sum_nonneg fun γ _ => abs_nonneg _) hM_nn) (norm_nonneg _)
  refine ⟨K, hK_nn, fun d => ?_⟩
  let c : Fin 10 → ℝ := -(G⁻¹ *ᵥ momentVec d)
  let δd : Data := ∑ δ : Fin 10, c δ • Φ δ
  let d_bal : Data := d + δd
  have hmul : G *ᵥ c = -momentVec d := by
    simp only [c, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hinv,
      Matrix.one_mulVec]
  have hmom0 : ∀ γ : Fin 10, moment0 γ d_bal = 0 := fun γ => by
    simp only [d_bal, δd, map_add, map_sum, map_smul, smul_eq_mul]
    have hsum : ∑ δ : Fin 10, c δ * moment0 γ (Φ δ) = (G *ᵥ c) γ := by
      unfold G momentMatrix Matrix.mulVec dotProduct
      exact Finset.sum_congr rfl fun δ _ => mul_comm _ _
    rw [hsum, hmul]
    simp [momentVec]
  have hproj0 : proj0 d_bal = 0 := proj0_eq_zero_of_moments_zero hmom0
  have hmv_le : ∀ γ : Fin 10, |momentVec d γ| ≤ M_mom * ‖d‖ := fun γ => by
    unfold momentVec
    have h1 : |moment0 γ d| ≤ ‖moment0 γ‖ * ‖d‖ := by
      simpa [Real.norm_eq_abs] using (moment0 γ).le_opNorm d
    have h2 : ‖moment0 γ‖ ≤ M_mom :=
      Finset.single_le_sum (fun i _ => norm_nonneg (moment0 i)) (Finset.mem_univ γ)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg d))
  have hc_le : ∀ δ : Fin 10, |c δ| ≤ (∑ γ : Fin 10, |G⁻¹ δ γ|) * M_mom * ‖d‖ := fun δ => by
    have h1 : |c δ| = |(G⁻¹ *ᵥ momentVec d) δ| := by simp [c]
    rw [h1]
    exact (abs_mulVec_le G⁻¹ (momentVec d) δ hmv_le).trans_eq (by ring)
  have hδd_le : ‖δd‖ ≤ K * ‖d‖ := by
    unfold δd K
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |c δ| * ‖Φ δ‖ ≤ ((∑ γ : Fin 10, |G⁻¹ δ γ|) * M_mom * ‖d‖) * ‖Φ δ‖ :=
        mul_le_mul_of_nonneg_right (hc_le δ) (norm_nonneg _)
      _ = (∑ γ : Fin 10, |G⁻¹ δ γ|) * M_mom * ‖Φ δ‖ * ‖d‖ := by ring
  have hdbal_le : ‖d_bal‖ ≤ (1 + K) * ‖d‖ := by
    calc
      ‖d + δd‖ ≤ ‖d‖ + ‖δd‖ := norm_add_le d δd
      _ ≤ ‖d‖ + K * ‖d‖ := add_le_add le_rfl hδd_le
      _ = (1 + K) * ‖d‖ := by ring
  have hS0_le : ‖S0 d_bal‖ ≤ ‖S0‖ * (1 + K) * ‖d‖ := by
    calc
      ‖S0 d_bal‖ ≤ ‖S0‖ * ‖d_bal‖ := S0.le_opNorm d_bal
      _ ≤ ‖S0‖ * ((1 + K) * ‖d‖) := mul_le_mul_of_nonneg_left hdbal_le (norm_nonneg S0)
      _ = ‖S0‖ * (1 + K) * ‖d‖ := by ring
  exact ⟨hmom0, hproj0, hδd_le, hdbal_le, hS0_le, balanced d_bal hproj0⟩

/-! ### 2. Compactly Supported `C_c^∞(B(0, 1/2))` Dual-Bump Basis (`momentMatrix = I₁₀`) -/

/-- The 10 smooth compactly supported dual bumps in `C_c^∞(B(0, 1/2))` packaged in `Data`. -/
def dualBumpData (γ : Fin 10) : Data :=
  if h : γ.val < 4 then (dualBumpHL2 ⟨γ.val, h⟩, 0)
  else (0, dualBumpML2 ⟨γ.val - 4, by omega⟩)

/-- Exact identity pairing matrix `momentMatrix dualBumpData = 1` (`det = 1`). -/
theorem momentMatrix_dualBumpData : momentMatrix dualBumpData = 1 := by
  ext γ δ
  unfold momentMatrix
  simp only [Matrix.one_apply]
  by_cases hγ : γ.val < 4
  · rw [moment0_lt γ hγ]
    unfold dualBumpData
    by_cases hδ : δ.val < 4
    · simp only [hδ, ↓reduceDIte, momentH_dualBumpHL2]
      by_cases he : γ = δ
      · subst he; simp
      · have hne : (⟨δ.val, hδ⟩ : Fin 4) ≠ ⟨γ.val, hγ⟩ := fun h => he (Fin.ext (congrArg Fin.val h).symm)
        simp [he, hne]
    · simp only [hδ, ↓reduceDIte, map_zero]
      have hne : γ ≠ δ := fun h => by subst h; exact hδ hγ
      simp [hne]
  · rw [moment0_ge γ hγ]
    unfold dualBumpData
    by_cases hδ : δ.val < 4
    · simp only [hδ, ↓reduceDIte, map_zero]
      have hne : γ ≠ δ := fun h => by subst h; exact hγ hδ
      simp [hne]
    · simp only [hδ, ↓reduceDIte, momentM_dualBumpML2]
      by_cases he : γ = δ
      · subst he; simp
      · have hne : (⟨δ.val - 4, by omega⟩ : Fin 6) ≠ ⟨γ.val - 4, by omega⟩ := by
          intro h
          have hv : δ.val - 4 = γ.val - 4 := congrArg Fin.val h
          exact he (Fin.ext (by omega))
        simp [he, hne]

/-- Exact elimination of all 10 KID moments via smooth `C_c^∞(B(0, 1/2))` dual bumps. -/
theorem eliminate_kid_dualBumps :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : Data,
      let δd : Data := ∑ δ : Fin 10, (-moment0 δ d) • dualBumpData δ
      let d_bal : Data := d + δd
      (∀ γ : Fin 10, moment0 γ d_bal = 0) ∧
      proj0 d_bal = 0 ∧
      ‖δd‖ ≤ K * ‖d‖ ∧
      ‖S0 d_bal‖ ≤ ‖S0‖ * (1 + K) * ‖d‖ ∧
      weakLin0 (S0 d_bal) = (zeroExt d_bal.1, zeroExt d_bal.2) := by
  have hunit : IsUnit (momentMatrix dualBumpData).det := by
    rw [momentMatrix_dualBumpData, Matrix.det_one]; exact isUnit_one
  obtain ⟨K, hK_nn, helim⟩ := eliminate_kid_general dualBumpData hunit
  refine ⟨K, hK_nn, fun d => ?_⟩
  have hd := helim d
  have hinv1 : (momentMatrix dualBumpData)⁻¹ = 1 := by
    calc
      (momentMatrix dualBumpData)⁻¹ = 1 * (momentMatrix dualBumpData)⁻¹ := (Matrix.one_mul _).symm
      _ = momentMatrix dualBumpData * (momentMatrix dualBumpData)⁻¹ := by
        rw [momentMatrix_dualBumpData]
      _ = 1 := Matrix.mul_nonsing_inv _ hunit
  have hc : -((momentMatrix dualBumpData)⁻¹ *ᵥ momentVec d) = fun δ => -moment0 δ d := by
    rw [hinv1, Matrix.one_mulVec]; rfl
  simp only [hc] at hd
  exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2⟩

/-! ### 3. Reflection Symmetry of `unitBall` and Exact Diagonal KID Gram Matrix -/

/-- Coordinate reflection `x ↦ (x₀, ..., -x_k, ..., x₂)` on `Vec 3 = Fin 3 → ℝ`. -/
def flipCoord (k : Fin 3) (x : Vec 3) : Vec 3 := Function.update x k (-x k)

lemma flipCoord_involutive (k : Fin 3) (x : Vec 3) : flipCoord k (flipCoord k x) = x := by
  ext i
  unfold flipCoord
  by_cases hi : i = k
  · subst hi; simp
  · simp [hi]

lemma flipCoord_mem_unitBall (k : Fin 3) (x : Vec 3) :
    flipCoord k x ∈ unitBall ↔ x ∈ unitBall := by
  simp only [mem_unitBall_iff, euclNormSq, flipCoord]
  have heq : ∑ i : Fin 3, (Function.update x k (-x k) i) ^ 2 = ∑ i : Fin 3, (x i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = k
    · subst hi; simp
    · simp [hi]
  rw [heq]

lemma flipCoord_measurePreserving (k : Fin 3) :
    MeasurePreserving (flipCoord k) volume volume := by
  let f : Fin 3 → ℝ → ℝ := fun i => if i = k then Neg.neg else id
  have hmp : MeasurePreserving (fun (x : Fin 3 → ℝ) (i : Fin 3) => f i (x i))
      (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ))
      (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)) := by
    refine MeasureTheory.measurePreserving_pi _ _ fun i => ?_
    unfold f
    split_ifs
    · exact Measure.measurePreserving_neg volume
    · exact MeasurePreserving.id volume
  have heq : (fun (x : Fin 3 → ℝ) (i : Fin 3) => f i (x i)) = flipCoord k := by
    funext x i
    unfold f flipCoord
    by_cases hi : i = k
    · subst hi; simp
    · simp [hi]
  rwa [heq] at hmp

/-- Any function on `ℝ³` that is odd in one coordinate `k` integrates to `0` over `unitBall`. -/
theorem integral_unitBall_odd (k : Fin 3) {f : Vec 3 → ℝ}
    (hodd : ∀ x : Vec 3, f (flipCoord k x) = -f x) :
    ∫ x in unitBall, f x = 0 := by
  have hmeas : Measurable (flipCoord k) := by
    have hcont : Continuous (flipCoord k) := by
      refine continuous_pi fun i => ?_
      unfold flipCoord
      by_cases hi : i = k
      · subst hi; simpa using (continuous_apply (A := fun _ : Fin 3 => ℝ) i).neg
      · simpa [hi] using continuous_apply (A := fun _ : Fin 3 => ℝ) i
    exact hcont.measurable
  let e : Vec 3 ≃ᵐ Vec 3 :=
    { toFun := flipCoord k
      invFun := flipCoord k
      left_inv := flipCoord_involutive k
      right_inv := flipCoord_involutive k
      measurable_toFun := hmeas
      measurable_invFun := hmeas }
  have hmp : MeasurePreserving e volume volume := flipCoord_measurePreserving k
  have hcomp := hmp.integral_comp e.measurableEmbedding (Set.indicator unitBall f)
  have hneg : ∫ x : Vec 3, Set.indicator unitBall f (e x) = -∫ x : Vec 3, Set.indicator unitBall f x := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change Set.indicator unitBall f (flipCoord k x) = -Set.indicator unitBall f x
    by_cases hx : x ∈ unitBall
    · have hfx : flipCoord k x ∈ unitBall := (flipCoord_mem_unitBall k x).mpr hx
      simp [Set.indicator_of_mem hx, Set.indicator_of_mem hfx, hodd x]
    · have hfx : flipCoord k x ∉ unitBall := fun h => hx ((flipCoord_mem_unitBall k x).mp h)
      simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hfx]
  rw [← integral_indicator unitBall_measurableSet]
  linarith

/-- The 10 flat KID basis modes packaged in `Data = L2B ℝ × L2B EuclVec`. -/
def kidBasisData (γ : Fin 10) : Data :=
  if h : γ.val < 4 then (affineLapseL2 ⟨γ.val, h⟩, 0)
  else (0, killingShiftL2 ⟨γ.val - 4, by omega⟩)

lemma momentH_affineLapseL2_diag_pos (α : Fin 4) :
    0 < momentH α (affineLapseL2 α) := by
  have hne : affineLapseL2 α ≠ 0 := affineLapseL2_linearIndependent.ne_zero α
  have hpos : 0 < ‖affineLapseL2 α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have heq : momentH α (affineLapseL2 α) = ‖affineLapseL2 α‖ ^ 2 := by
    unfold momentH
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  linarith

lemma momentM_killingShiftL2_diag_pos (β : Fin 6) :
    0 < momentM β (killingShiftL2 β) := by
  have hne : killingShiftL2 β ≠ 0 := killingShiftL2_linearIndependent.ne_zero β
  have hpos : 0 < ‖killingShiftL2 β‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have heq : momentM β (killingShiftL2 β) = ‖killingShiftL2 β‖ ^ 2 := by
    unfold momentM
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  linarith

lemma momentH_affineLapseL2_offDiag {α β : Fin 4} (hne : α ≠ β) :
    momentH α (affineLapseL2 β) = 0 := by
  rw [momentH_eq_integral]
  have heq : ∫ x in unitBall, (affineLapseL2 β : Vec 3 → ℝ) x * affineLapse α x =
      ∫ x in unitBall, affineLapse β x * affineLapse α x := by
    refine integral_congr_ae ?_
    filter_upwards [affineLapseL2_coeFn β] with x hx
    rw [hx]
  rw [heq]
  fin_cases α <;> fin_cases β
  all_goals try exact (hne rfl).elim
  · exact integral_unitBall_odd 0 fun x => by simp [affineLapse, flipCoord]
  · exact integral_unitBall_odd 1 fun x => by simp [affineLapse, flipCoord]
  · exact integral_unitBall_odd 2 fun x => by simp [affineLapse, flipCoord]
  · exact integral_unitBall_odd 0 fun x => by simp [affineLapse, flipCoord]
  · exact integral_unitBall_odd 0 fun x => by simp [affineLapse, flipCoord]
  · exact integral_unitBall_odd 0 fun x => by simp [affineLapse, flipCoord]
  · exact integral_unitBall_odd 1 fun x => by simp [affineLapse, flipCoord]
  · exact integral_unitBall_odd 0 fun x => by simp [affineLapse, flipCoord]
  · exact integral_unitBall_odd 1 fun x => by simp [affineLapse, flipCoord]
  · exact integral_unitBall_odd 2 fun x => by simp [affineLapse, flipCoord]
  · exact integral_unitBall_odd 0 fun x => by simp [affineLapse, flipCoord]
  · exact integral_unitBall_odd 1 fun x => by simp [affineLapse, flipCoord]

lemma momentM_killingShiftL2_offDiag {α β : Fin 6} (hne : α ≠ β) :
    momentM α (killingShiftL2 β) = 0 := by
  rw [momentM_eq_integral]
  have hinner : ∀ u v : Vec 3, ⟪toE3 u, toE3 v⟫ = euclInner u v := fun u v => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    unfold dotProduct euclInner
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have heq : ∫ x in unitBall, ⟪(killingShiftL2 β : Vec 3 → EuclVec) x, toE3 (killingShift α x)⟫ =
      ∫ x in unitBall, euclInner (killingShift β x) (killingShift α x) := by
    refine integral_congr_ae ?_
    filter_upwards [killingShiftL2_coeFn β] with x hx
    rw [hx, hinner]
  rw [heq]
  fin_cases α <;> fin_cases β
  all_goals try exact (hne rfl).elim
  all_goals
    simp only [euclInner, Fin.sum_univ_three, killingShift, eVec, Pi.single_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, zero_mul, add_zero, zero_add]
  all_goals
    first
    | exact integral_zero _ _
    | (apply integral_unitBall_odd 0; intro x; simp [flipCoord]; done)
    | (apply integral_unitBall_odd 0; intro x; simp [flipCoord]; ring; done)
    | (apply integral_unitBall_odd 1; intro x; simp [flipCoord]; done)
    | (apply integral_unitBall_odd 2; intro x; simp [flipCoord])

/-- **Strictly Diagonal Positive `10 × 10` KID Gram Matrix:**
The `10 × 10` moment pairing matrix of `kidBasisData` is diagonal with strictly positive diagonal
entries, hence has strictly positive determinant (`IsUnit det`). -/
theorem kidGram_diagonal_pos :
    (∀ γ δ : Fin 10, γ ≠ δ → momentMatrix kidBasisData γ δ = 0) ∧
    (∀ γ : Fin 10, 0 < momentMatrix kidBasisData γ γ) ∧
    0 < (momentMatrix kidBasisData).det ∧
    IsUnit (momentMatrix kidBasisData).det := by
  have hoff : ∀ γ δ : Fin 10, γ ≠ δ → momentMatrix kidBasisData γ δ = 0 := by
    intro γ δ hne
    unfold momentMatrix
    by_cases hγ : γ.val < 4
    · rw [moment0_lt γ hγ]
      unfold kidBasisData
      by_cases hδ : δ.val < 4
      · simp only [hδ, ↓reduceDIte]
        refine momentH_affineLapseL2_offDiag fun h => ?_
        have hv : γ.val = δ.val := congrArg (Fin.val (n := 4)) h
        exact hne (Fin.ext hv)
      · simp only [hδ, ↓reduceDIte, map_zero]
    · rw [moment0_ge γ hγ]
      unfold kidBasisData
      by_cases hδ : δ.val < 4
      · simp only [hδ, ↓reduceDIte, map_zero]
      · simp only [hδ, ↓reduceDIte]
        refine momentM_killingShiftL2_offDiag fun h => ?_
        have hv : γ.val - 4 = δ.val - 4 := congrArg Fin.val h
        exact hne (Fin.ext (by omega))
  have hdiag : ∀ γ : Fin 10, 0 < momentMatrix kidBasisData γ γ := by
    intro γ
    unfold momentMatrix
    by_cases hγ : γ.val < 4
    · rw [moment0_lt γ hγ]
      simp only [kidBasisData, hγ, ↓reduceDIte]
      exact momentH_affineLapseL2_diag_pos ⟨γ.val, hγ⟩
    · rw [moment0_ge γ hγ]
      simp only [kidBasisData, hγ, ↓reduceDIte]
      exact momentM_killingShiftL2_diag_pos ⟨γ.val - 4, by omega⟩
  have hmat_diag : momentMatrix kidBasisData = Matrix.diagonal (fun γ => momentMatrix kidBasisData γ γ) := by
    ext γ δ
    by_cases h : γ = δ
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ h, hoff γ δ h]
  have hdet_pos : 0 < (momentMatrix kidBasisData).det := by
    rw [hmat_diag, Matrix.det_diagonal]
    exact Finset.prod_pos fun γ _ => hdiag γ
  exact ⟨hoff, hdiag, hdet_pos, isUnit_iff_ne_zero.mpr hdet_pos.ne'⟩

/-! ### 4. Explicit Smooth Geometric Symmetric 2-Tensors Realizing All 10 KID Basis Modes -/

/-- Pure conformal metric perturbation `f(x) · I₃`. -/
def confTensor (f : Vec 3 → ℝ) (x : Vec 3) : SMat 3 :=
  fun i j => if i = j then f x else 0

/-- Trace-free symmetric quadratic 2-tensor producing the infinitesimal rotation `(a, b)`
under `linMomentum flatMetric zeroExtrinsic`:
`k_{aa} = -(1/4) x_a x_b`, `k_{bb} = (1/4) x_a x_b`, `k_{ab} = k_{ba} = (1/8)(x_a² - x_b²)`. -/
def rotTensor (a b : Fin 3) (x : Vec 3) : SMat 3 :=
  fun i j =>
    if i = a ∧ j = a then -(1 / 4 : ℝ) * (x a * x b)
    else if i = b ∧ j = b then (1 / 4 : ℝ) * (x a * x b)
    else if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (1 / 8 : ℝ) * ((x a) ^ 2 - (x b) ^ 2)
    else 0

/-- The 4 explicit smooth symmetric polynomial metric perturbations `kidMetricH α` (`α : Fin 4`)
whose linearized Hamiltonian image is identically `affineLapse α` on all of `ℝ³`. -/
def kidMetricH : Fin 4 → Vec 3 → SMat 3
  | 0 => confTensor (fun x => -(1 / 12 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2))
  | 1 => confTensor (fun x => -(1 / 12 : ℝ) * (x 0) ^ 3)
  | 2 => confTensor (fun x => -(1 / 12 : ℝ) * (x 1) ^ 3)
  | 3 => confTensor (fun x => -(1 / 12 : ℝ) * (x 2) ^ 3)

/-- The 6 explicit smooth symmetric polynomial extrinsic perturbations `kidExtK β` (`β : Fin 6`)
whose linearized momentum image is identically `killingShift β` on all of `ℝ³`. -/
def kidExtK : Fin 6 → Vec 3 → SMat 3
  | 0 => confTensor (fun x => -(1 / 4 : ℝ) * x 0)
  | 1 => confTensor (fun x => -(1 / 4 : ℝ) * x 1)
  | 2 => confTensor (fun x => -(1 / 4 : ℝ) * x 2)
  | 3 => rotTensor 0 1
  | 4 => rotTensor 0 2
  | 5 => rotTensor 1 2

lemma confTensor_symm (f : Vec 3 → ℝ) (x : Vec 3) : IsSymm (confTensor f x) := fun i j => by
  unfold confTensor; by_cases h : i = j <;> simp [h, eq_comm]

lemma rotTensor_symm (a b : Fin 3) (x : Vec 3) : IsSymm (rotTensor a b x) := fun i j => by
  unfold rotTensor
  by_cases haa : i = a ∧ j = a
  · rcases haa with ⟨rfl, rfl⟩; simp
  · by_cases hbb : i = b ∧ j = b
    · rcases hbb with ⟨rfl, rfl⟩; simp
    · by_cases hab : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
      · have hab' : (j = a ∧ i = b) ∨ (j = b ∧ i = a) := by tauto
        have haa' : ¬(j = a ∧ i = a) := fun h => haa ⟨h.2, h.1⟩
        have hbb' : ¬(j = b ∧ i = b) := fun h => hbb ⟨h.2, h.1⟩
        simp [haa, hbb, hab, haa', hbb', hab']
      · have hab' : ¬((j = a ∧ i = b) ∨ (j = b ∧ i = a)) := fun h => hab (by tauto)
        have haa' : ¬(j = a ∧ i = a) := fun h => haa ⟨h.2, h.1⟩
        have hbb' : ¬(j = b ∧ i = b) := fun h => hbb ⟨h.2, h.1⟩
        simp [haa, hbb, hab, haa', hbb', hab']

lemma kidMetricH_symm (α : Fin 4) (x : Vec 3) : IsSymm (kidMetricH α x) := by
  fin_cases α
  · exact confTensor_symm (fun y => -(1 / 12 : ℝ) * ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2)) x
  · exact confTensor_symm (fun y => -(1 / 12 : ℝ) * (y 0) ^ 3) x
  · exact confTensor_symm (fun y => -(1 / 12 : ℝ) * (y 1) ^ 3) x
  · exact confTensor_symm (fun y => -(1 / 12 : ℝ) * (y 2) ^ 3) x

lemma kidExtK_symm (β : Fin 6) (x : Vec 3) : IsSymm (kidExtK β x) := by
  fin_cases β
  · exact confTensor_symm (fun y => -(1 / 4 : ℝ) * y 0) x
  · exact confTensor_symm (fun y => -(1 / 4 : ℝ) * y 1) x
  · exact confTensor_symm (fun y => -(1 / 4 : ℝ) * y 2) x
  · exact rotTensor_symm 0 1 x
  · exact rotTensor_symm 0 2 x
  · exact rotTensor_symm 1 2 x

lemma confTensor_contDiff {f : Vec 3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (confTensor f) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  unfold confTensor
  by_cases h : i = j <;> simp [h, hf, contDiff_const]

lemma rotTensor_contDiff (a b : Fin 3) : ContDiff ℝ ∞ (rotTensor a b) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  unfold rotTensor
  split_ifs
  · exact contDiff_const.mul
      ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) a).mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) b))
  · exact contDiff_const.mul
      ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) a).mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) b))
  · exact contDiff_const.mul
      (((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) a).pow 2).sub
       ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) b).pow 2))
  · exact contDiff_const

lemma kidMetricH_contDiff (α : Fin 4) : ContDiff ℝ ∞ (kidMetricH α) := by
  fin_cases α
  · exact confTensor_contDiff (contDiff_const.mul
      ((((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).pow 2).add
        ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).pow 2)).add
       ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).pow 2)))
  · exact confTensor_contDiff (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).pow 3))
  · exact confTensor_contDiff (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).pow 3))
  · exact confTensor_contDiff (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).pow 3))

lemma kidExtK_contDiff (β : Fin 6) : ContDiff ℝ ∞ (kidExtK β) := by
  fin_cases β
  · exact confTensor_contDiff (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0))
  · exact confTensor_contDiff (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1))
  · exact confTensor_contDiff (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2))
  · exact rotTensor_contDiff 0 1
  · exact rotTensor_contDiff 0 2
  · exact rotTensor_contDiff 1 2

private lemma pderiv_coord_sq (i a : Fin 3) (x : Vec 3) :
    pderiv i (fun y : Vec 3 => (y a) ^ 2) x = if i = a then 2 * x a else 0 := by
  have heq : (fun y : Vec 3 => (y a) ^ 2) = fun y => y a * y a := funext fun y => sq (y a)
  rw [heq, pderiv_mul i (differentiableAt_pi.mp differentiableAt_id a)
      (differentiableAt_pi.mp differentiableAt_id a), pderiv_coord]
  split_ifs <;> ring

private lemma diffAt_coord_pow (a : Fin 3) (m : ℕ) (x : Vec 3) :
    DifferentiableAt ℝ (fun y : Vec 3 => (y a) ^ m) x :=
  ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) a : ContDiff ℝ ∞ _).pow m).differentiable (by simp) x

private lemma pderiv_coord_cube (i a : Fin 3) (x : Vec 3) :
    pderiv i (fun y : Vec 3 => (y a) ^ 3) x = if i = a then 3 * (x a) ^ 2 else 0 := by
  have heq : (fun y : Vec 3 => (y a) ^ 3) = fun y => (y a) ^ 2 * y a := funext fun y => by ring
  rw [heq, pderiv_mul i (diffAt_coord_pow a 2 x) (differentiableAt_pi.mp differentiableAt_id a),
    pderiv_coord_sq, pderiv_coord]
  split_ifs <;> ring

private lemma pderiv_coord_mul (i a b : Fin 3) (x : Vec 3) :
    pderiv i (fun y : Vec 3 => y a * y b) x =
      (if i = a then 1 else 0) * x b + x a * (if i = b then 1 else 0) := by
  rw [pderiv_mul i (differentiableAt_pi.mp differentiableAt_id a)
      (differentiableAt_pi.mp differentiableAt_id b), pderiv_coord, pderiv_coord]

private lemma flatLinH_confTensor {f : Vec 3 → ℝ} (hf : ContDiff ℝ ∞ f) (x : Vec 3) :
    flatLinH (confTensor f) x = -2 * ∑ a : Fin 3, pderiv a (pderiv a f) x := by
  unfold flatLinH
  have h1 : (∑ i : Fin 3, ∑ j : Fin 3,
      pderiv i (fun y => pderiv j (fun z => confTensor f z i j) y) x) =
      ∑ a : Fin 3, pderiv a (pderiv a f) x := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [confTensor]
    · intro j _ hji
      have h0 : (fun z : Vec 3 => confTensor f z i j) = fun _ => 0 :=
        funext fun z => by simp [confTensor, hji.symm]
      rw [h0]
      have h0' : (fun y : Vec 3 => pderiv j (fun _ : Vec 3 => (0 : ℝ)) y) = fun _ => 0 :=
        funext fun y => pderiv_const j 0 y
      rw [h0', pderiv_const]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have htr : (fun z : Vec 3 => ∑ i : Fin 3, confTensor f z i i) = fun z => 3 * f z := by
    funext z; simp [confTensor]
  have h2 : ∑ a : Fin 3, pderiv a (fun y => pderiv a (fun z => ∑ i : Fin 3, confTensor f z i i) y) x =
      3 * ∑ a : Fin 3, pderiv a (pderiv a f) x := by
    rw [htr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hd1 : (fun y : Vec 3 => pderiv a (fun z => 3 * f z) y) = fun y => 3 * pderiv a f y :=
      funext fun y => pderiv_const_mul a 3 (hf.differentiable (by simp) y)
    rw [hd1, pderiv_const_mul a 3 ((pderiv_contDiff a hf).differentiable (by simp) x)]
  rw [h1, h2]
  ring

/-- **Exact Linearized Hamiltonian Realization:**
`linHamiltonian flatMetric zeroExtrinsic (kidMetricH α) 0 x = affineLapse α x` for all `α : Fin 4`
and all `x ∈ ℝ³`. -/
theorem linHamiltonian_kidMetricH (α : Fin 4) (x : Vec 3) :
    linHamiltonian flatMetric zeroExtrinsic (kidMetricH α) 0 x = affineLapse α x := by
  rw [linHamiltonian_flat_eq (kidMetricH_contDiff α) x]
  have hd2_sq : ∀ a k : Fin 3,
      pderiv k (pderiv k (fun y : Vec 3 => (y a) ^ 2)) x = if k = a then 2 else 0 := fun a k => by
    have h1 : pderiv k (fun y : Vec 3 => (y a) ^ 2) = fun y => if k = a then 2 * y a else 0 :=
      funext fun y => pderiv_coord_sq k a y
    rw [h1]
    by_cases hka : k = a
    · subst hka
      simp only [↓reduceIte]
      rw [pderiv_const_mul k 2 (differentiableAt_pi.mp differentiableAt_id k), pderiv_coord]
      simp
    · simp only [hka, ↓reduceIte, pderiv_const]
  have hd2_cube : ∀ a k : Fin 3,
      pderiv k (pderiv k (fun y : Vec 3 => (y a) ^ 3)) x = if k = a then 6 * x a else 0 := fun a k => by
    have h1 : pderiv k (fun y : Vec 3 => (y a) ^ 3) = fun y => if k = a then 3 * (y a) ^ 2 else 0 :=
      funext fun y => pderiv_coord_cube k a y
    rw [h1]
    by_cases hka : k = a
    · subst hka
      simp only [↓reduceIte]
      rw [pderiv_const_mul k 3 (diffAt_coord_pow k 2 x), pderiv_coord_sq]
      simp; ring
    · simp only [hka, ↓reduceIte, pderiv_const]
  fin_cases α
  · change flatLinH (confTensor (fun y => -(1 / 12 : ℝ) * ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2))) x = 1
    have hf : ContDiff ℝ ∞ (fun y : Vec 3 => -(1 / 12 : ℝ) * ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2)) :=
      contDiff_const.mul ((((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).pow 2).add
        ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).pow 2)).add
        ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).pow 2))
    rw [flatLinH_confTensor hf x]
    have hterm : ∀ k : Fin 3,
        pderiv k (pderiv k (fun y : Vec 3 => -(1 / 12 : ℝ) * ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2))) x =
        -(1 / 6 : ℝ) := fun k => by
      have hd1 : pderiv k (fun y : Vec 3 => -(1 / 12 : ℝ) * ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2)) =
          fun y => -(1 / 12 : ℝ) * (pderiv k (fun z : Vec 3 => (z 0) ^ 2) y +
            pderiv k (fun z : Vec 3 => (z 1) ^ 2) y + pderiv k (fun z : Vec 3 => (z 2) ^ 2) y) := by
        funext y
        have h0 := diffAt_coord_pow 0 2 y
        have h1 := diffAt_coord_pow 1 2 y
        have h2 := diffAt_coord_pow 2 2 y
        rw [pderiv_const_mul k _ ((h0.fun_add h1).fun_add h2),
          pderiv_add k (h0.fun_add h1) h2, pderiv_add k h0 h1]
      rw [hd1]
      have hc0 : ContDiff ℝ ∞ (pderiv k fun z : Vec 3 => (z 0) ^ 2) :=
        pderiv_contDiff k ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).pow 2)
      have hc1 : ContDiff ℝ ∞ (pderiv k fun z : Vec 3 => (z 1) ^ 2) :=
        pderiv_contDiff k ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).pow 2)
      have hc2 : ContDiff ℝ ∞ (pderiv k fun z : Vec 3 => (z 2) ^ 2) :=
        pderiv_contDiff k ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).pow 2)
      rw [pderiv_const_mul k _ (((hc0.add hc1).add hc2).differentiable (by simp) x),
        pderiv_add k ((hc0.add hc1).differentiable (by simp) x) (hc2.differentiable (by simp) x),
        pderiv_add k (hc0.differentiable (by simp) x) (hc1.differentiable (by simp) x),
        hd2_sq 0 k, hd2_sq 1 k, hd2_sq 2 k]
      fin_cases k <;> norm_num
    simp_rw [hterm, Fin.sum_univ_three]
    norm_num
  · change flatLinH (confTensor (fun y => -(1 / 12 : ℝ) * (y 0) ^ 3)) x = x 0
    have hf : ContDiff ℝ ∞ (fun y : Vec 3 => -(1 / 12 : ℝ) * (y 0) ^ 3) :=
      contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).pow 3)
    rw [flatLinH_confTensor hf x]
    have hterm : ∀ k : Fin 3,
        pderiv k (pderiv k (fun y : Vec 3 => -(1 / 12 : ℝ) * (y 0) ^ 3)) x =
        if k = 0 then -(1 / 2 : ℝ) * x 0 else 0 := fun k => by
      have hd1 : pderiv k (fun y : Vec 3 => -(1 / 12 : ℝ) * (y 0) ^ 3) =
          fun y => -(1 / 12 : ℝ) * pderiv k (fun z : Vec 3 => (z 0) ^ 3) y :=
        funext fun y => pderiv_const_mul k _ ((differentiableAt_pi.mp differentiableAt_id 0).pow 3)
      rw [hd1, pderiv_const_mul k _ ((pderiv_contDiff k ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).pow 3)).differentiable (by simp) x),
        hd2_cube 0 k]
      split_ifs <;> ring
    simp_rw [hterm, Fin.sum_univ_three]
    norm_num; ring
  · change flatLinH (confTensor (fun y => -(1 / 12 : ℝ) * (y 1) ^ 3)) x = x 1
    have hf : ContDiff ℝ ∞ (fun y : Vec 3 => -(1 / 12 : ℝ) * (y 1) ^ 3) :=
      contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).pow 3)
    rw [flatLinH_confTensor hf x]
    have hterm : ∀ k : Fin 3,
        pderiv k (pderiv k (fun y : Vec 3 => -(1 / 12 : ℝ) * (y 1) ^ 3)) x =
        if k = 1 then -(1 / 2 : ℝ) * x 1 else 0 := fun k => by
      have hd1 : pderiv k (fun y : Vec 3 => -(1 / 12 : ℝ) * (y 1) ^ 3) =
          fun y => -(1 / 12 : ℝ) * pderiv k (fun z : Vec 3 => (z 1) ^ 3) y :=
        funext fun y => pderiv_const_mul k _ ((differentiableAt_pi.mp differentiableAt_id 1).pow 3)
      rw [hd1, pderiv_const_mul k _ ((pderiv_contDiff k ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).pow 3)).differentiable (by simp) x),
        hd2_cube 1 k]
      split_ifs <;> ring
    simp_rw [hterm, Fin.sum_univ_three]
    norm_num; ring
  · change flatLinH (confTensor (fun y => -(1 / 12 : ℝ) * (y 2) ^ 3)) x = x 2
    have hf : ContDiff ℝ ∞ (fun y : Vec 3 => -(1 / 12 : ℝ) * (y 2) ^ 3) :=
      contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).pow 3)
    rw [flatLinH_confTensor hf x]
    have hterm : ∀ k : Fin 3,
        pderiv k (pderiv k (fun y : Vec 3 => -(1 / 12 : ℝ) * (y 2) ^ 3)) x =
        if k = 2 then -(1 / 2 : ℝ) * x 2 else 0 := fun k => by
      have hd1 : pderiv k (fun y : Vec 3 => -(1 / 12 : ℝ) * (y 2) ^ 3) =
          fun y => -(1 / 12 : ℝ) * pderiv k (fun z : Vec 3 => (z 2) ^ 3) y :=
        funext fun y => pderiv_const_mul k _ ((differentiableAt_pi.mp differentiableAt_id 2).pow 3)
      rw [hd1, pderiv_const_mul k _ ((pderiv_contDiff k ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).pow 3)).differentiable (by simp) x),
        hd2_cube 2 k]
      split_ifs <;> ring
    simp_rw [hterm, Fin.sum_univ_three]
    norm_num; ring

private lemma flatLinM_confTensor {f : Vec 3 → ℝ} (hf : ContDiff ℝ ∞ f) (x : Vec 3) (j : Fin 3) :
    flatLinM (confTensor f) x j = -4 * pderiv j f x := by
  unfold flatLinM
  have h1 : ∑ i : Fin 3, pderiv i (fun y => confTensor f y j i) x = pderiv j f x := by
    rw [Finset.sum_eq_single j]
    · simp [confTensor]
    · intro i _ hij
      have h0 : (fun y : Vec 3 => confTensor f y j i) = fun _ => 0 :=
        funext fun y => by simp [confTensor, hij.symm]
      rw [h0, pderiv_const]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have htr : (fun y : Vec 3 => ∑ a : Fin 3, confTensor f y a a) = fun y => 3 * f y := by
    funext y; simp [confTensor]
  rw [h1, htr, pderiv_const_mul j 3 (hf.differentiable (by simp) x)]
  ring

private lemma flatLinM_rotTensor {a b : Fin 3} (hab : a ≠ b) (x : Vec 3) (j : Fin 3) :
    flatLinM (rotTensor a b) x j =
      (if j = a then -x b else if j = b then x a else 0) := by
  unfold flatLinM
  have htr : (fun y : Vec 3 => ∑ c : Fin 3, rotTensor a b y c c) = fun _ => 0 := by
    funext y
    have hsum : ∑ c : Fin 3, rotTensor a b y c c =
        rotTensor a b y a a + rotTensor a b y b b := by
      rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin 3)))]
      · rw [Finset.sum_pair hab]
      · intro c _ hc
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        simp [rotTensor, hc.1, hc.2]
    rw [hsum]
    simp [rotTensor, hab.symm]
  rw [htr, pderiv_const, sub_zero]
  have hd_mul : DifferentiableAt ℝ (fun y : Vec 3 => y a * y b) x :=
    ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) a : ContDiff ℝ ∞ _).mul
      (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) b : ContDiff ℝ ∞ _)).differentiable (by simp) x
  have hd_sq_a : DifferentiableAt ℝ (fun y : Vec 3 => (y a) ^ 2) x := diffAt_coord_pow a 2 x
  have hd_sq_b : DifferentiableAt ℝ (fun y : Vec 3 => (y b) ^ 2) x := diffAt_coord_pow b 2 x
  have hd_aa : ∀ i : Fin 3, pderiv i (fun y => rotTensor a b y a a) x =
      -(1 / 4 : ℝ) * ((if i = a then 1 else 0) * x b + x a * (if i = b then 1 else 0)) := fun i => by
    have hfun : (fun y => rotTensor a b y a a) = fun y => -(1 / 4 : ℝ) * (y a * y b) :=
      funext fun y => by simp [rotTensor]
    rw [hfun, pderiv_const_mul i _ hd_mul, pderiv_coord_mul]
  have hd_bb : ∀ i : Fin 3, pderiv i (fun y => rotTensor a b y b b) x =
      (1 / 4 : ℝ) * ((if i = a then 1 else 0) * x b + x a * (if i = b then 1 else 0)) := fun i => by
    have hfun : (fun y => rotTensor a b y b b) = fun y => (1 / 4 : ℝ) * (y a * y b) :=
      funext fun y => by simp [rotTensor, hab.symm]
    rw [hfun, pderiv_const_mul i _ hd_mul, pderiv_coord_mul]
  have hd_ab : ∀ i : Fin 3, pderiv i (fun y => rotTensor a b y a b) x =
      (1 / 8 : ℝ) * ((if i = a then 2 * x a else 0) - (if i = b then 2 * x b else 0)) := fun i => by
    have hfun : (fun y => rotTensor a b y a b) = fun y => (1 / 8 : ℝ) * ((y a) ^ 2 - (y b) ^ 2) :=
      funext fun y => by simp [rotTensor, hab, hab.symm]
    rw [hfun, pderiv_const_mul i _ (hd_sq_a.fun_sub hd_sq_b),
      pderiv_sub i hd_sq_a hd_sq_b, pderiv_coord_sq, pderiv_coord_sq]
  have hd_ba : ∀ i : Fin 3, pderiv i (fun y => rotTensor a b y b a) x =
      (1 / 8 : ℝ) * ((if i = a then 2 * x a else 0) - (if i = b then 2 * x b else 0)) := fun i => by
    have hfun : (fun y => rotTensor a b y b a) = fun y => rotTensor a b y a b :=
      funext fun y => rotTensor_symm a b y b a
    rw [hfun, hd_ab]
  by_cases hja : j = a
  · subst hja
    simp only [↓reduceIte]
    have hsum : ∑ i : Fin 3, pderiv i (fun y => rotTensor j b y j i) x =
        pderiv j (fun y => rotTensor j b y j j) x + pderiv b (fun y => rotTensor j b y j b) x := by
      rw [← Finset.sum_subset (Finset.subset_univ ({j, b} : Finset (Fin 3)))]
      · rw [Finset.sum_pair hab]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have h0 : (fun y => rotTensor j b y j i) = fun _ => 0 :=
          funext fun y => by simp [rotTensor, hi.1, hi.2, hab]
        rw [h0, pderiv_const]
    rw [hsum, hd_aa j, hd_ab b]
    simp [hab, hab.symm]; ring
  · by_cases hjb : j = b
    · subst hjb
      simp only [hja, ↓reduceIte]
      have hsum : ∑ i : Fin 3, pderiv i (fun y => rotTensor a j y j i) x =
          pderiv a (fun y => rotTensor a j y j a) x + pderiv j (fun y => rotTensor a j y j j) x := by
        rw [← Finset.sum_subset (Finset.subset_univ ({a, j} : Finset (Fin 3)))]
        · rw [Finset.sum_pair hab]
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          have h0 : (fun y => rotTensor a j y j i) = fun _ => 0 :=
            funext fun y => by simp [rotTensor, hi.1, hi.2, hab.symm]
          rw [h0, pderiv_const]
      rw [hsum, hd_ba a, hd_bb j]
      simp [hab, hab.symm]; ring
    · simp only [hja, hjb, ↓reduceIte]
      have hsum0 : ∑ i : Fin 3, pderiv i (fun y => rotTensor a b y j i) x = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have h0 : (fun y => rotTensor a b y j i) = fun _ => 0 :=
          funext fun y => by simp [rotTensor, hja, hjb]
        rw [h0, pderiv_const]
      rw [hsum0, mul_zero]

/-- **Exact Linearized Momentum Realization:**
`linMomentum flatMetric zeroExtrinsic 0 (kidExtK β) x = killingShift β x` for all `β : Fin 6`
and all `x ∈ ℝ³`. -/
theorem linMomentum_kidExtK (β : Fin 6) (x : Vec 3) :
    linMomentum flatMetric zeroExtrinsic 0 (kidExtK β) x = killingShift β x := by
  rw [linMomentum_flat_eq (kidExtK_contDiff β) (kidExtK_symm β) x]
  funext j
  fin_cases β
  · change flatLinM (confTensor (fun y => -(1 / 4 : ℝ) * y 0)) x j = eVec 0 j
    rw [flatLinM_confTensor (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)) x j,
      pderiv_const_mul j _ (differentiableAt_pi.mp differentiableAt_id 0), pderiv_coord]
    simp only [eVec, Pi.single_apply]; split_ifs <;> norm_num
  · change flatLinM (confTensor (fun y => -(1 / 4 : ℝ) * y 1)) x j = eVec 1 j
    rw [flatLinM_confTensor (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1)) x j,
      pderiv_const_mul j _ (differentiableAt_pi.mp differentiableAt_id 1), pderiv_coord]
    simp only [eVec, Pi.single_apply]; split_ifs <;> norm_num
  · change flatLinM (confTensor (fun y => -(1 / 4 : ℝ) * y 2)) x j = eVec 2 j
    rw [flatLinM_confTensor (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2)) x j,
      pderiv_const_mul j _ (differentiableAt_pi.mp differentiableAt_id 2), pderiv_coord]
    simp only [eVec, Pi.single_apply]; split_ifs <;> norm_num
  · change flatLinM (rotTensor 0 1) x j = ![-x 1, x 0, 0] j
    rw [flatLinM_rotTensor (by decide : (0 : Fin 3) ≠ 1) x j]
    fin_cases j <;> simp
  · change flatLinM (rotTensor 0 2) x j = ![-x 2, 0, x 0] j
    rw [flatLinM_rotTensor (by decide : (0 : Fin 3) ≠ 2) x j]
    fin_cases j <;> simp
  · change flatLinM (rotTensor 1 2) x j = ![0, -x 2, x 1] j
    rw [flatLinM_rotTensor (by decide : (1 : Fin 3) ≠ 2) x j]
    fin_cases j <;> simp

/-! ### 5. Full Global Zero-KID-Obstruction Linearized Einstein Repair -/

/-- Exact Hamiltonian KID counter-coefficients `c_H α = momentH α d.1 / ‖affineLapseL2 α‖²`. -/
def kidCoeffH (d : Data) (α : Fin 4) : ℝ :=
  momentH α d.1 / ‖affineLapseL2 α‖ ^ 2

/-- Exact momentum KID counter-coefficients `c_M β = momentM β d.2 / ‖killingShiftL2 β‖²`. -/
def kidCoeffM (d : Data) (β : Fin 6) : ℝ :=
  momentM β d.2 / ‖killingShiftL2 β‖ ^ 2

/-- Explicit smooth symmetric metric counter-perturbation `h_KID(d) = ∑_α c_H(d, α) kidMetricH α`. -/
def kidCounterH (d : Data) (x : Vec 3) : SMat 3 :=
  fun i j => ∑ α : Fin 4, kidCoeffH d α * kidMetricH α x i j

/-- Explicit smooth symmetric extrinsic counter-perturbation `k_KID(d) = ∑_β c_M(d, β) kidExtK β`. -/
def kidCounterK (d : Data) (x : Vec 3) : SMat 3 :=
  fun i j => ∑ β : Fin 6, kidCoeffM d β * kidExtK β x i j

/-- KID-balanced residual `d_bal(d) = (d.1 - ∑_α c_H α • affineLapseL2 α, d.2 - ∑_β c_M β • killingShiftL2 β)`. -/
def kidBalanced (d : Data) : Data :=
  (d.1 - ∑ α : Fin 4, kidCoeffH d α • affineLapseL2 α,
   d.2 - ∑ β : Fin 6, kidCoeffM d β • killingShiftL2 β)

lemma kidCounterH_contDiff (d : Data) : ContDiff ℝ ∞ (kidCounterH d) :=
  contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
    ContDiff.sum fun α _ =>
      contDiff_const.mul (contDiff_pi.mp (contDiff_pi.mp (kidMetricH_contDiff α) i) j)

lemma kidCounterK_contDiff (d : Data) : ContDiff ℝ ∞ (kidCounterK d) :=
  contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
    ContDiff.sum fun β _ =>
      contDiff_const.mul (contDiff_pi.mp (contDiff_pi.mp (kidExtK_contDiff β) i) j)

lemma kidCounterH_symm (d : Data) (x : Vec 3) : IsSymm (kidCounterH d x) := fun i j =>
  Finset.sum_congr rfl fun α _ => by rw [kidMetricH_symm α x i j]

lemma kidCounterK_symm (d : Data) (x : Vec 3) : IsSymm (kidCounterK d x) := fun i j =>
  Finset.sum_congr rfl fun β _ => by rw [kidExtK_symm β x i j]

lemma linHamiltonian_kidCounter (d : Data) (x : Vec 3) :
    linHamiltonian flatMetric zeroExtrinsic (kidCounterH d) (kidCounterK d) x =
      ∑ α : Fin 4, kidCoeffH d α * affineLapse α x := by
  rw [linHamiltonian_flat_eq (kidCounterH_contDiff d) x]
  have hlin : flatLinH (kidCounterH d) x = ∑ α : Fin 4, kidCoeffH d α * flatLinH (kidMetricH α) x := by
    unfold flatLinH
    have h1 : ∀ i j : Fin 3,
        pderiv i (fun y => pderiv j (fun z => kidCounterH d z i j) y) x =
        ∑ α : Fin 4, kidCoeffH d α * pderiv i (fun y => pderiv j (fun z => kidMetricH α z i j) y) x := fun i j => by
      have hd1 : (fun y => pderiv j (fun z => kidCounterH d z i j) y) =
          fun y => ∑ α : Fin 4, kidCoeffH d α * pderiv j (fun z => kidMetricH α z i j) y := by
        funext y
        unfold kidCounterH
        rw [pderiv_sum Finset.univ j fun α _ =>
          (contDiff_const.mul (contDiff_pi.mp (contDiff_pi.mp (kidMetricH_contDiff α) i) j)).differentiable (by simp) y]
        exact Finset.sum_congr rfl fun α _ =>
          pderiv_const_mul j _ ((contDiff_pi.mp (contDiff_pi.mp (kidMetricH_contDiff α) i) j).differentiable (by simp) y)
      rw [hd1, pderiv_sum Finset.univ i fun α _ =>
        (contDiff_const.mul (pderiv_contDiff j (contDiff_pi.mp (contDiff_pi.mp (kidMetricH_contDiff α) i) j))).differentiable (by simp) x]
      exact Finset.sum_congr rfl fun α _ =>
        pderiv_const_mul i _ ((pderiv_contDiff j (contDiff_pi.mp (contDiff_pi.mp (kidMetricH_contDiff α) i) j)).differentiable (by simp) x)
    have h2 : ∀ a : Fin 3,
        pderiv a (fun y => pderiv a (fun z => ∑ i : Fin 3, kidCounterH d z i i) y) x =
        ∑ α : Fin 4, kidCoeffH d α * pderiv a (fun y => pderiv a (fun z => ∑ i : Fin 3, kidMetricH α z i i) y) x := fun a => by
      have htr : (fun z => ∑ i : Fin 3, kidCounterH d z i i) =
          fun z => ∑ α : Fin 4, kidCoeffH d α * ∑ i : Fin 3, kidMetricH α z i i := by
        funext z
        unfold kidCounterH
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun α _ => (Finset.mul_sum _ _ _).symm
      rw [htr]
      have hsm : ∀ α : Fin 4, ContDiff ℝ ∞ (fun z => ∑ i : Fin 3, kidMetricH α z i i) := fun α =>
        ContDiff.sum fun i _ => contDiff_pi.mp (contDiff_pi.mp (kidMetricH_contDiff α) i) i
      have hd1 : (fun y => pderiv a (fun z => ∑ α : Fin 4, kidCoeffH d α * ∑ i : Fin 3, kidMetricH α z i i) y) =
          fun y => ∑ α : Fin 4, kidCoeffH d α * pderiv a (fun z => ∑ i : Fin 3, kidMetricH α z i i) y := by
        funext y
        rw [pderiv_sum Finset.univ a fun α _ => (contDiff_const.mul (hsm α)).differentiable (by simp) y]
        exact Finset.sum_congr rfl fun α _ => pderiv_const_mul a _ ((hsm α).differentiable (by simp) y)
      rw [hd1, pderiv_sum Finset.univ a fun α _ =>
        (contDiff_const.mul (pderiv_contDiff a (hsm α))).differentiable (by simp) x]
      exact Finset.sum_congr rfl fun α _ =>
        pderiv_const_mul a _ ((pderiv_contDiff a (hsm α)).differentiable (by simp) x)
    simp_rw [h1, h2]
    have hswap1 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ α : Fin 4,
        kidCoeffH d α * pderiv i (fun y => pderiv j (fun z => kidMetricH α z i j) y) x =
        ∑ α : Fin 4, kidCoeffH d α *
          ∑ i : Fin 3, ∑ j : Fin 3, pderiv i (fun y => pderiv j (fun z => kidMetricH α z i j) y) x := by
      calc
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ α : Fin 4,
            kidCoeffH d α * pderiv i (fun y => pderiv j (fun z => kidMetricH α z i j) y) x
          = ∑ i : Fin 3, ∑ α : Fin 4, ∑ j : Fin 3,
            kidCoeffH d α * pderiv i (fun y => pderiv j (fun z => kidMetricH α z i j) y) x :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ α : Fin 4, ∑ i : Fin 3, ∑ j : Fin 3,
            kidCoeffH d α * pderiv i (fun y => pderiv j (fun z => kidMetricH α z i j) y) x := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hswap2 : ∑ a : Fin 3, ∑ α : Fin 4,
        kidCoeffH d α * pderiv a (fun y => pderiv a (fun z => ∑ i : Fin 3, kidMetricH α z i i) y) x =
        ∑ α : Fin 4, kidCoeffH d α *
          ∑ a : Fin 3, pderiv a (fun y => pderiv a (fun z => ∑ i : Fin 3, kidMetricH α z i i) y) x := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ => (Finset.mul_sum _ _ _).symm
    rw [hswap1, hswap2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  rw [hlin]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← linHamiltonian_flat_eq (kidMetricH_contDiff α) x (k := 0), linHamiltonian_kidMetricH α x]

lemma linMomentum_kidCounter (d : Data) (x : Vec 3) :
    linMomentum flatMetric zeroExtrinsic (kidCounterH d) (kidCounterK d) x =
      ∑ β : Fin 6, kidCoeffM d β • killingShift β x := by
  rw [linMomentum_flat_eq (kidCounterK_contDiff d) (kidCounterK_symm d) x]
  funext j
  have hlin : flatLinM (kidCounterK d) x j = ∑ β : Fin 6, kidCoeffM d β * flatLinM (kidExtK β) x j := by
    unfold flatLinM
    have h1 : ∀ i : Fin 3, pderiv i (fun y => kidCounterK d y j i) x =
        ∑ β : Fin 6, kidCoeffM d β * pderiv i (fun y => kidExtK β y j i) x := fun i => by
      unfold kidCounterK
      rw [pderiv_sum Finset.univ i fun β _ =>
        (contDiff_const.mul (contDiff_pi.mp (contDiff_pi.mp (kidExtK_contDiff β) j) i)).differentiable (by simp) x]
      exact Finset.sum_congr rfl fun β _ =>
        pderiv_const_mul i _ ((contDiff_pi.mp (contDiff_pi.mp (kidExtK_contDiff β) j) i).differentiable (by simp) x)
    have htr : (fun y => ∑ a : Fin 3, kidCounterK d y a a) =
        fun y => ∑ β : Fin 6, kidCoeffM d β * ∑ a : Fin 3, kidExtK β y a a := by
      funext y; unfold kidCounterK; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun β _ => (Finset.mul_sum _ _ _).symm
    have h2 : pderiv j (fun y => ∑ a : Fin 3, kidCounterK d y a a) x =
        ∑ β : Fin 6, kidCoeffM d β * pderiv j (fun y => ∑ a : Fin 3, kidExtK β y a a) x := by
      rw [htr]
      have hsm : ∀ β : Fin 6, ContDiff ℝ ∞ (fun y => ∑ a : Fin 3, kidExtK β y a a) := fun β =>
        ContDiff.sum fun a _ => contDiff_pi.mp (contDiff_pi.mp (kidExtK_contDiff β) a) a
      rw [pderiv_sum Finset.univ j fun β _ => (contDiff_const.mul (hsm β)).differentiable (by simp) x]
      exact Finset.sum_congr rfl fun β _ => pderiv_const_mul j _ ((hsm β).differentiable (by simp) x)
    simp_rw [h1, h2]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← Finset.mul_sum]; ring
  rw [hlin]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hβ := congrFun (linMomentum_kidExtK β x) j
  rw [linMomentum_flat_eq (kidExtK_contDiff β) (kidExtK_symm β) x] at hβ
  rw [hβ]

/-- **Exact Geometric KID Elimination & Full-Ball Linearized Einstein Repair:**
For EVERY `d : Data`, subtracting the explicit smooth symmetric polynomial counter-perturbation
`(kidCounterH d, kidCounterK d)` eliminates all 10 KID moments identically (`proj0 (kidBalanced d) = 0`),
giving:
1. `weakLin0 (S0 (kidBalanced d)) = (zeroExt (kidBalanced d).1, zeroExt (kidBalanced d).2)`
   **globally on all of `ℝ³`** (ZERO KID obstruction!),
2. On the **ENTIRE** unit ball `unitBall` (not just the annulus!), almost everywhere:
   `(weakLin0 (S0 (kidBalanced d))).1 x + linHamiltonian I 0 (kidCounterH d) (kidCounterK d) x = d.1 x`
   and
   `(weakLin0 (S0 (kidBalanced d))).2 x + toE3 (linMomentum I 0 (kidCounterH d) (kidCounterK d) x) = d.2 x`!
3. Uniform linear bounds on `kidCoeffH`, `kidCoeffM`, `kidBalanced d`, and `S0 (kidBalanced d)`! -/
theorem geometric_kid_elimination :
    ∃ C_c C_b : ℝ, 0 ≤ C_c ∧ 0 ≤ C_b ∧ ∀ d : Data,
      (∀ γ : Fin 10, moment0 γ (kidBalanced d) = 0) ∧
      proj0 (kidBalanced d) = 0 ∧
      (∀ α : Fin 4, |kidCoeffH d α| ≤ C_c * ‖d‖) ∧
      (∀ β : Fin 6, |kidCoeffM d β| ≤ C_c * ‖d‖) ∧
      ‖kidBalanced d‖ ≤ C_b * ‖d‖ ∧
      ‖S0 (kidBalanced d)‖ ≤ (‖S0‖ * C_b) * ‖d‖ ∧
      weakLin0 (S0 (kidBalanced d)) = (zeroExt (kidBalanced d).1, zeroExt (kidBalanced d).2) ∧
      (∀ᵐ x ∂volume.restrict unitBall,
        (weakLin0 (S0 (kidBalanced d))).1 x +
          linHamiltonian flatMetric zeroExtrinsic (kidCounterH d) (kidCounterK d) x = d.1 x ∧
        (weakLin0 (S0 (kidBalanced d))).2 x +
          toE3 (linMomentum flatMetric zeroExtrinsic (kidCounterH d) (kidCounterK d) x) = d.2 x) := by
  let C_c : ℝ :=
    (∑ α : Fin 4, ‖momentH α‖ / ‖affineLapseL2 α‖ ^ 2) +
    (∑ β : Fin 6, ‖momentM β‖ / ‖killingShiftL2 β‖ ^ 2)
  have hCc_nn : 0 ≤ C_c := add_nonneg
    (Finset.sum_nonneg fun α _ => div_nonneg (norm_nonneg _) (sq_nonneg _))
    (Finset.sum_nonneg fun β _ => div_nonneg (norm_nonneg _) (sq_nonneg _))
  let C_b : ℝ := 1 + C_c * ((∑ α : Fin 4, ‖affineLapseL2 α‖) + (∑ β : Fin 6, ‖killingShiftL2 β‖))
  have hCb_nn : 0 ≤ C_b := by
    have hs1 : 0 ≤ ∑ α : Fin 4, ‖affineLapseL2 α‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hs2 : 0 ≤ ∑ β : Fin 6, ‖killingShiftL2 β‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    positivity
  refine ⟨C_c, C_b, hCc_nn, hCb_nn, fun d => ?_⟩
  have hmomH : ∀ α : Fin 4, momentH α (kidBalanced d).1 = 0 := fun α => by
    simp only [kidBalanced, map_sub, map_sum, map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single α]
    · have hpos := momentH_affineLapseL2_diag_pos α
      have heq : momentH α (affineLapseL2 α) = ‖affineLapseL2 α‖ ^ 2 := by
        unfold momentH; rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
      rw [heq] at hpos ⊢
      unfold kidCoeffH
      rw [div_mul_cancel₀ _ hpos.ne', sub_self]
    · intro β _ hβα
      rw [momentH_affineLapseL2_offDiag hβα.symm, mul_zero]
    · intro hα; exact (hα (Finset.mem_univ α)).elim
  have hmomM : ∀ β : Fin 6, momentM β (kidBalanced d).2 = 0 := fun β => by
    simp only [kidBalanced, map_sub, map_sum, map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single β]
    · have hpos := momentM_killingShiftL2_diag_pos β
      have heq : momentM β (killingShiftL2 β) = ‖killingShiftL2 β‖ ^ 2 := by
        unfold momentM; rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
      rw [heq] at hpos ⊢
      unfold kidCoeffM
      rw [div_mul_cancel₀ _ hpos.ne', sub_self]
    · intro α _ hαβ
      rw [momentM_killingShiftL2_offDiag hαβ.symm, mul_zero]
    · intro hβ; exact (hβ (Finset.mem_univ β)).elim
  have hmom0 : ∀ γ : Fin 10, moment0 γ (kidBalanced d) = 0 := fun γ => by
    unfold moment0
    split_ifs with h
    · exact hmomH ⟨γ.val, h⟩
    · exact hmomM ⟨γ.val - 4, by omega⟩
  have hproj0 : proj0 (kidBalanced d) = 0 := proj0_eq_zero_of_moments_zero hmom0
  have hcH_le : ∀ α : Fin 4, |kidCoeffH d α| ≤ C_c * ‖d‖ := fun α => by
    unfold kidCoeffH
    rw [abs_div, abs_of_nonneg (sq_nonneg ‖affineLapseL2 α‖)]
    have h1 : |momentH α d.1| ≤ ‖momentH α‖ * ‖d.1‖ := by
      simpa [Real.norm_eq_abs] using (momentH α).le_opNorm d.1
    have h2 : ‖d.1‖ ≤ ‖d‖ := norm_fst_le d
    have h3 : ‖momentH α‖ / ‖affineLapseL2 α‖ ^ 2 ≤ C_c :=
      (Finset.single_le_sum (f := fun i : Fin 4 => ‖momentH i‖ / ‖affineLapseL2 i‖ ^ 2)
        (fun i _ => div_nonneg (norm_nonneg _) (sq_nonneg _))
        (Finset.mem_univ α)).trans (le_add_of_nonneg_right
          (Finset.sum_nonneg fun _ _ => div_nonneg (norm_nonneg _) (sq_nonneg _)))
    calc
      |momentH α d.1| / ‖affineLapseL2 α‖ ^ 2
        ≤ (‖momentH α‖ * ‖d‖) / ‖affineLapseL2 α‖ ^ 2 :=
          div_le_div_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))) (sq_nonneg _)
      _ = (‖momentH α‖ / ‖affineLapseL2 α‖ ^ 2) * ‖d‖ := by ring
      _ ≤ C_c * ‖d‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg d)
  have hcM_le : ∀ β : Fin 6, |kidCoeffM d β| ≤ C_c * ‖d‖ := fun β => by
    unfold kidCoeffM
    rw [abs_div, abs_of_nonneg (sq_nonneg ‖killingShiftL2 β‖)]
    have h1 : |momentM β d.2| ≤ ‖momentM β‖ * ‖d.2‖ := by
      simpa [Real.norm_eq_abs] using (momentM β).le_opNorm d.2
    have h2 : ‖d.2‖ ≤ ‖d‖ := norm_snd_le d
    have h3 : ‖momentM β‖ / ‖killingShiftL2 β‖ ^ 2 ≤ C_c :=
      (Finset.single_le_sum (f := fun i : Fin 6 => ‖momentM i‖ / ‖killingShiftL2 i‖ ^ 2)
        (fun i _ => div_nonneg (norm_nonneg _) (sq_nonneg _))
        (Finset.mem_univ β)).trans (le_add_of_nonneg_left
          (Finset.sum_nonneg fun _ _ => div_nonneg (norm_nonneg _) (sq_nonneg _)))
    calc
      |momentM β d.2| / ‖killingShiftL2 β‖ ^ 2
        ≤ (‖momentM β‖ * ‖d‖) / ‖killingShiftL2 β‖ ^ 2 :=
          div_le_div_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))) (sq_nonneg _)
      _ = (‖momentM β‖ / ‖killingShiftL2 β‖ ^ 2) * ‖d‖ := by ring
      _ ≤ C_c * ‖d‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg d)
  have hbal1 : ‖(kidBalanced d).1‖ ≤ C_b * ‖d‖ := by
    have hsub : ‖(kidBalanced d).1‖ ≤ ‖d.1‖ + ∑ α : Fin 4, |kidCoeffH d α| * ‖affineLapseL2 α‖ := by
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
    have hsum : ∑ α : Fin 4, |kidCoeffH d α| * ‖affineLapseL2 α‖ ≤
        C_c * (∑ α : Fin 4, ‖affineLapseL2 α‖) * ‖d‖ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun α _ => ?_
      calc
        |kidCoeffH d α| * ‖affineLapseL2 α‖ ≤ (C_c * ‖d‖) * ‖affineLapseL2 α‖ :=
          mul_le_mul_of_nonneg_right (hcH_le α) (norm_nonneg _)
        _ = C_c * ‖affineLapseL2 α‖ * ‖d‖ := by ring
    have hsum2 : C_c * (∑ α : Fin 4, ‖affineLapseL2 α‖) ≤
        C_c * ((∑ α : Fin 4, ‖affineLapseL2 α‖) + (∑ β : Fin 6, ‖killingShiftL2 β‖)) :=
      mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hCc_nn
    calc
      ‖(kidBalanced d).1‖ ≤ ‖d‖ + C_c * (∑ α : Fin 4, ‖affineLapseL2 α‖) * ‖d‖ :=
        hsub.trans (add_le_add (norm_fst_le d) hsum)
      _ = (1 + C_c * (∑ α : Fin 4, ‖affineLapseL2 α‖)) * ‖d‖ := by ring
      _ ≤ C_b * ‖d‖ := mul_le_mul_of_nonneg_right (add_le_add le_rfl hsum2) (norm_nonneg d)
  have hbal2 : ‖(kidBalanced d).2‖ ≤ C_b * ‖d‖ := by
    have hsub : ‖(kidBalanced d).2‖ ≤ ‖d.2‖ + ∑ β : Fin 6, |kidCoeffM d β| * ‖killingShiftL2 β‖ := by
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
    have hsum : ∑ β : Fin 6, |kidCoeffM d β| * ‖killingShiftL2 β‖ ≤
        C_c * (∑ β : Fin 6, ‖killingShiftL2 β‖) * ‖d‖ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun β _ => ?_
      calc
        |kidCoeffM d β| * ‖killingShiftL2 β‖ ≤ (C_c * ‖d‖) * ‖killingShiftL2 β‖ :=
          mul_le_mul_of_nonneg_right (hcM_le β) (norm_nonneg _)
        _ = C_c * ‖killingShiftL2 β‖ * ‖d‖ := by ring
    have hsum2 : C_c * (∑ β : Fin 6, ‖killingShiftL2 β‖) ≤
        C_c * ((∑ α : Fin 4, ‖affineLapseL2 α‖) + (∑ β : Fin 6, ‖killingShiftL2 β‖)) :=
      mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hCc_nn
    calc
      ‖(kidBalanced d).2‖ ≤ ‖d‖ + C_c * (∑ β : Fin 6, ‖killingShiftL2 β‖) * ‖d‖ :=
        hsub.trans (add_le_add (norm_snd_le d) hsum)
      _ = (1 + C_c * (∑ β : Fin 6, ‖killingShiftL2 β‖)) * ‖d‖ := by ring
      _ ≤ C_b * ‖d‖ := mul_le_mul_of_nonneg_right (add_le_add le_rfl hsum2) (norm_nonneg d)
  have hbal : ‖kidBalanced d‖ ≤ C_b * ‖d‖ := by
    rw [Prod.norm_def]; exact max_le hbal1 hbal2
  have hS0 : ‖S0 (kidBalanced d)‖ ≤ (‖S0‖ * C_b) * ‖d‖ :=
    (S0.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hbal (norm_nonneg S0)).trans_eq (by ring))
  have hglob := balanced (kidBalanced d) hproj0
  -- Full-ball a.e. equality: weakLin0 (S0 (kidBalanced d)) + linEinstein (h_KID, k_KID) = d on unitBall
  have haeH : (∑ α : Fin 4, kidCoeffH d α • affineLapseL2 α : L2B ℝ) =ᵐ[volume.restrict unitBall]
      fun x => ∑ α : Fin 4, kidCoeffH d α * affineLapse α x := by
    have hgen : ∀ (s : Finset (Fin 4)),
        ((∑ α ∈ s, kidCoeffH d α • affineLapseL2 α : L2B ℝ) : Vec 3 → ℝ) =ᵐ[volume.restrict unitBall]
          fun x => ∑ α ∈ s, kidCoeffH d α * affineLapse α x := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        rw [Finset.sum_empty]
        exact (Lp.coeFn_zero ℝ 2 (volume.restrict unitBall)).mono fun x hx => by
          simpa [Finset.sum_empty] using hx
      | cons α s _ ih =>
        rw [Finset.sum_cons]
        filter_upwards [Lp.coeFn_add (kidCoeffH d α • affineLapseL2 α) _,
          Lp.coeFn_smul (kidCoeffH d α) (affineLapseL2 α), affineLapseL2_coeFn α, ih]
          with x h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Finset.sum_cons]
    exact hgen Finset.univ
  have haeM : (∑ β : Fin 6, kidCoeffM d β • killingShiftL2 β : L2B EuclVec) =ᵐ[volume.restrict unitBall]
      fun x => toE3 (∑ β : Fin 6, kidCoeffM d β • killingShift β x) := by
    have hgen : ∀ (s : Finset (Fin 6)),
        ((∑ β ∈ s, kidCoeffM d β • killingShiftL2 β : L2B EuclVec) : Vec 3 → EuclVec) =ᵐ[volume.restrict unitBall]
          fun x => ∑ β ∈ s, kidCoeffM d β • toE3 (killingShift β x) := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        rw [Finset.sum_empty]
        exact (Lp.coeFn_zero EuclVec 2 (volume.restrict unitBall)).mono fun x hx => by
          simpa [Finset.sum_empty] using hx
      | cons β s _ ih =>
        rw [Finset.sum_cons]
        filter_upwards [Lp.coeFn_add (kidCoeffM d β • killingShiftL2 β) _,
          Lp.coeFn_smul (kidCoeffM d β) (killingShiftL2 β), killingShiftL2_coeFn β, ih]
          with x h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Finset.sum_cons]
    filter_upwards [hgen Finset.univ] with x hx
    rw [hx, map_sum]
    exact Finset.sum_congr rfl fun β _ => (map_smul toE3 _ _).symm
  have hfull : ∀ᵐ x ∂volume.restrict unitBall,
      (weakLin0 (S0 (kidBalanced d))).1 x +
        linHamiltonian flatMetric zeroExtrinsic (kidCounterH d) (kidCounterK d) x = d.1 x ∧
      (weakLin0 (S0 (kidBalanced d))).2 x +
        toE3 (linMomentum flatMetric zeroExtrinsic (kidCounterH d) (kidCounterK d) x) = d.2 x := by
    rw [hglob]
    filter_upwards [ae_restrict_mem unitBall_measurableSet,
      ae_restrict_of_ae (zeroExt_coeFn (kidBalanced d).1),
      ae_restrict_of_ae (zeroExt_coeFn (kidBalanced d).2),
      Lp.coeFn_sub d.1 (∑ α : Fin 4, kidCoeffH d α • affineLapseL2 α),
      Lp.coeFn_sub d.2 (∑ β : Fin 6, kidCoeffM d β • killingShiftL2 β),
      haeH, haeM] with x hx hz1 hz2 hsub1 hsub2 hH hM
    constructor
    · rw [hz1, Set.indicator_of_mem hx]
      simp only [kidBalanced, hsub1, Pi.sub_apply, hH, linHamiltonian_kidCounter d x]
      ring
    · rw [hz2, Set.indicator_of_mem hx]
      simp only [kidBalanced, hsub2, Pi.sub_apply, hM, linMomentum_kidCounter d x]
      exact sub_add_cancel _ _
  exact ⟨hmom0, hproj0, hcH_le, hcM_le, hbal, hS0, hglob, hfull⟩

/-- **Global Zero-KID-Obstruction Oscillatory Beam Repair (`patch_beams` upgraded):**
For any smooth operator `A`, separated beam phases `u`, and smooth four-channel sources `(h, p)`,
adding the explicit `O(λ²)` smooth symmetric polynomial counter-perturbation `(kidCounterH d, kidCounterK d)`
eliminates all 10 KID moments identically, yielding a **GLOBAL** weak linearized Einstein repair on
all of `ℝ³` and an exact full-ball equation on ALL of `unitBall` with uniform `O(λ²)` bounds! -/
theorem global_patch_beams_no_kid {J : Type} [Fintype J] [DecidableEq J]
    {A : Coeff} {u : J → Field}
    (hA : ∀ s, Smooth (A s)) (hu : Separated A u)
    {h : Harmonic J → Field} {p : I → Harmonic J → Field}
    (hh : ∀ k, Smooth (h k)) (hp : ∀ i k, Smooth (p i k)) :
    ∃ B C_c C_z : ℝ, 0 ≤ B ∧ 0 ≤ C_c ∧ 0 ≤ C_z ∧
      ∀ l : ℝ, 0 < l → l ≤ 1 →
        ∃ d : Data, Represents A (fun c => load u (normalized h p c)) l d ∧
          ‖d‖ ≤ l ^ 2 * B ∧
          (∀ α : Fin 4, |kidCoeffH d α| ≤ l ^ 2 * C_c) ∧
          (∀ β : Fin 6, |kidCoeffM d β| ≤ l ^ 2 * C_c) ∧
          proj0 (kidBalanced d) = 0 ∧
          ‖S0 (kidBalanced d)‖ ≤ l ^ 2 * C_z ∧
          weakLin0 (S0 (kidBalanced d)) =
            (zeroExt (kidBalanced d).1, zeroExt (kidBalanced d).2) ∧
          (∀ᵐ x ∂volume.restrict unitBall,
            (weakLin0 (S0 (kidBalanced d))).1 x +
              linHamiltonian flatMetric zeroExtrinsic (kidCounterH d) (kidCounterK d) x = d.1 x ∧
            (weakLin0 (S0 (kidBalanced d))).2 x +
              toE3 (linMomentum flatMetric zeroExtrinsic (kidCounterH d) (kidCounterK d) x) = d.2 x) := by
  obtain ⟨B, hB_nn, hpb⟩ := patch_beams hA hu hh hp
  obtain ⟨C_c, C_b, hCc_nn, hCb_nn, helim⟩ := geometric_kid_elimination
  refine ⟨B, C_c * B, ‖S0‖ * C_b * B, hB_nn, mul_nonneg hCc_nn hB_nn,
    mul_nonneg (mul_nonneg (norm_nonneg S0) hCb_nn) hB_nn, fun l hl hl' => ?_⟩
  obtain ⟨d, hrep, hd_le, _, _, _⟩ := hpb l hl hl'
  obtain ⟨_, hproj, hcH, hcM, _, hS0, hglob, hfull⟩ := helim d
  refine ⟨d, hrep, hd_le, fun α => ?_, fun β => ?_, hproj, ?_, hglob, hfull⟩
  · exact (hcH α).trans ((mul_le_mul_of_nonneg_left hd_le hCc_nn).trans_eq (by ring))
  · exact (hcM β).trans ((mul_le_mul_of_nonneg_left hd_le hCc_nn).trans_eq (by ring))
  · exact hS0.trans ((mul_le_mul_of_nonneg_left hd_le (mul_nonneg (norm_nonneg S0) hCb_nn)).trans_eq (by ring))

/-- **End-to-End Null-Dust Global Repair with Zero KID Obstruction:**
Combines `null_dust_source` (explicit derivation from TT null-dust beams `B`) with
`global_patch_beams_no_kid` (exact elimination of all 10 KID moments). -/
theorem global_null_dust_no_kid {J : Type} [Fintype J] [DecidableEq J]
    (B : J → NullDustBeam) (hB : ∀ a, IsTTBeam (B a))
    (hsep : Separated flatCoeff (fun a => (B a).phase)) :
    ∃ M C_c C_z : ℝ, 0 ≤ M ∧ 0 ≤ C_c ∧ 0 ≤ C_z ∧
      ∀ l : ℝ, 0 < l → l ≤ 1 →
        ∃ d : Data, Represents flatCoeff
          (fun c => load (fun a => (B a).phase) (normalized (derivedH B) (derivedP B) c)) l d ∧
          ‖d‖ ≤ l ^ 2 * M ∧
          (∀ α : Fin 4, |kidCoeffH d α| ≤ l ^ 2 * C_c) ∧
          (∀ β : Fin 6, |kidCoeffM d β| ≤ l ^ 2 * C_c) ∧
          proj0 (kidBalanced d) = 0 ∧
          ‖S0 (kidBalanced d)‖ ≤ l ^ 2 * C_z ∧
          weakLin0 (S0 (kidBalanced d)) =
            (zeroExt (kidBalanced d).1, zeroExt (kidBalanced d).2) := by
  obtain ⟨M, C_c, C_z, hM, hCc, hCz, h⟩ :=
    global_patch_beams_no_kid flatCoeff_smooth hsep (derivedH_smooth B hB) (derivedP_smooth B hB)
  refine ⟨M, C_c, C_z, hM, hCc, hCz, fun l hl hl' => ?_⟩
  obtain ⟨d, h1, h2, h3, h4, h5, h6, h7, _⟩ := h l hl hl'
  exact ⟨d, h1, h2, h3, h4, h5, h6, h7⟩

end Wave3.Dust
