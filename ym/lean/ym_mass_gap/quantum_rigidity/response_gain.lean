module

public import ym_mass_gap.quantum_rigidity.stress_response
public import Mathlib.Tactic.FieldSimp

/-!
# Incremental information from an additional stress probe

The residual quotient and sufficient response test of
ym/notes/wightman/stress-response.md §3.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
namespace YMMassGap.ResponseGain
open StressResponse
open PackingGram (patch projected)
variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local instance (Z : ι → E) : (patch Z).HasOrthogonalProjection := by
  let : FiniteDimensional ℂ (patch Z) := FiniteDimensional.span_of_finite ℂ (Set.finite_range Z)
  infer_instance

def extend (Z : ι → E) (W : E) : Option ι → E
  | none => W
  | some i => Z i

private theorem decomposition (Z : ι → E) (W A : E) :
    projected A (extend Z W) = projected A Z +
      (Submodule.span ℂ {W - projected W Z}).starProjection A := by
  let V := patch Z
  let U := patch (extend Z W)
  let d := W - V.starProjection W
  let L := Submodule.span ℂ {d}
  have sub : V ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨some i,rfl⟩
  have hd : d ∈ U := U.sub_mem (Submodule.subset_span ⟨none,rfl⟩)
    (sub (V.starProjection_apply_mem W))
  have dl : L ≤ U := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hd)
  have ho (x : E) (hx : x ∈ V) : ⟪L.starProjection A,x⟫_ℂ = 0 := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (L.starProjection_apply_mem A)
    rw [← hc, inner_smul_left]
    exact mul_eq_zero_of_right _ (V.starProjection_inner_eq_zero W x hx)
  let D := A - (V.starProjection A + L.starProjection A)
  have ctrl (x : E) (hx : x ∈ V) : ⟪D,x⟫_ℂ = 0 := by
    unfold D
    rw [← sub_sub, inner_sub_left, ho x hx, V.starProjection_inner_eq_zero A x hx, sub_zero]
  have add : ⟪D,W⟫_ℂ = 0 := by
    have e : ⟪d,V.starProjection A⟫_ℂ = 0 :=
      V.starProjection_inner_eq_zero W _ (V.starProjection_apply_mem A)
    have f : ⟪V.starProjection A,d⟫_ℂ = 0 := by rw [← inner_conj_symm, e, map_zero]
    conv_lhs => rhs; rw [show W = d + V.starProjection W by unfold d; abel]
    rw [inner_add_right, ctrl _ (V.starProjection_apply_mem W), add_zero]
    unfold D
    rw [add_comm, ← sub_sub, inner_sub_left, f, L.starProjection_inner_eq_zero A d
      (Submodule.subset_span (Set.mem_singleton d)), sub_zero]
  change U.starProjection A = V.starProjection A + L.starProjection A
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact U.add_mem (sub (V.starProjection_apply_mem A)) (dl (L.starProjection_apply_mem A))
  intro w hw
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
  rw [inner_sum]
  apply sum_eq_zero
  intro i _
  rw [inner_smul_right]
  apply mul_eq_zero_of_right
  cases i with
  | none => exact add
  | some i => exact ctrl (Z i) (Submodule.subset_span (Set.mem_range_self i))

theorem gain (Z : ι → E) (W A : E) :
    value (extend Z W) A = value Z A + score A (W - projected W Z) := by
  let d := W - projected W Z
  let L := Submodule.span ℂ {d}
  have h : ⟪projected A Z,L.starProjection A⟫_ℂ = 0 := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (L.starProjection_apply_mem A)
    rw [← hc, inner_smul_right, ← inner_conj_symm]
    have e : ⟪d,projected A Z⟫_ℂ = 0 := (patch Z).starProjection_inner_eq_zero W _
      ((patch Z).starProjection_apply_mem A)
    rw [e, map_zero, mul_zero]
  unfold value
  rw [decomposition]
  change 2*‖projected A Z + L.starProjection A‖^2 = _ + score A d
  have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
  simp only [← sq] at hh
  rw [hh, mul_add]
  congr 1
  unfold L score
  rw [Submodule.starProjection_singleton, norm_smul, norm_div, RCLike.ofReal_eq_complex_ofReal, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hd : d = 0
  · simp [hd]
  field_simp [norm_ne_zero_iff.mpr hd]

theorem gram_gain (Z : ι → E) (W A : E) (hw : ‖W‖ = 1) (H : Matrix ι ι ℂ)
    (inv : gram Z * H * gram Z = gram Z) :
    let b := response Z W
    value (extend Z W) A - value Z A =
      2 * ‖⟪W,A⟫_ℂ - pair b (H *ᵥ response Z A)‖^2 / (1 - (pair b (H *ᵥ b)).re) := by
  have h : ⟪projected W Z,A⟫_ℂ = pair (response Z W) (H *ᵥ response Z A) := by
    unfold projected
    rw [Submodule.inner_starProjection_left_eq_right, ← show trial Z (H *ᵥ response Z A) = (patch Z).starProjection A from optimizer Z A H inv,
      ← inner_conj_symm W, pairing]
    simp only [pair, map_sum, map_mul, starRingEnd_self_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have e : ‖W - projected W Z‖^2 = 1 - ‖projected W Z‖^2 := by
    have d := Submodule.norm_sq_eq_add_norm_sq_starProjection W (patch Z)
    rw [Submodule.starProjection_orthogonal_val, hw, one_pow] at d
    unfold projected
    linarith
  dsimp only
  rw [gain, add_sub_cancel_left, score, inner_sub_left, h, e, quadratic _ _ _ inv,
    Complex.ofReal_re]

theorem sufficient (Z : ι → E) (A : E) {B C c : ℝ} (hc : 0 < c) (hB : 0 < B) (hC : 0 < C)
    (cost : ∀ v, ‖trial Z v‖^2 ≤ C * ∑ i, ‖v i‖^2)
    (signal : c*B ≤ ∑ i, ‖response Z A i‖^2) :
    2*c/C*B ≤ value Z A := by
  let r := response Z A
  let W := trial Z r
  let S := ∑ i, ‖r i‖^2
  have pos : 0 < S := (mul_pos hc hB).trans_le signal
  have e : ⟪W,A⟫_ℂ = (S:ℂ) := by
    unfold W S
    rw [pairing, Complex.ofReal_sum]
    simp only [pair, r, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  have hw : W ≠ 0 := by
    intro h
    rw [h, inner_zero_left] at e
    exact pos.ne (by exact_mod_cast e)
  apply le_trans _ (bound Z A W ((Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨r,rfl⟩))
  rw [score, e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos, div_mul_eq_mul_div,
    div_le_div_iff₀ hC (pow_pos (norm_pos_iff.mpr hw) 2)]
  calc
    _ ≤ 2*c*B * (C*S) := mul_le_mul_of_nonneg_left (cost r) (by positivity)
    _ ≤ _ := by
      have l : c*B ≤ S := signal
      linarith only [mul_le_mul_of_nonneg_right l (mul_pos hC pos).le]

theorem improvement (Z Y : ι → E) (A : E)
    (same : response Z A = response Y A)
    (contract : ∀ v, ‖trial Y v‖ ≤ ‖trial Z v‖) :
    value Z A ≤ value Y A := by
  obtain ⟨W,hw,e⟩ := (maximum Z A).1
  obtain ⟨v,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
  change score A (trial Z v) = _ at e
  rw [← e]
  apply le_trans _ (bound Y A (trial Y v) ((Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨v,rfl⟩))
  rw [score, score, pairing, same, ← pairing]
  by_cases h : trial Y v = 0
  · simp [h]
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos (norm_pos_iff.mpr h) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (contract v) 2)

theorem conditional (Z : ι → E) (A : E) (S : Submodule ℂ E) [S.HasOrthogonalProjection]
    (ha : A ∈ S) : value Z A ≤ value (fun i => S.starProjection (Z i)) A := by
  apply improvement
  · funext i
    unfold response
    rw [Submodule.inner_starProjection_left_eq_right, S.starProjection_eq_self_iff.mpr ha]
  · intro v
    simpa only [trial, map_sum, map_smul] using S.norm_starProjection_apply_le (trial Z v)

end YMMassGap.ResponseGain
