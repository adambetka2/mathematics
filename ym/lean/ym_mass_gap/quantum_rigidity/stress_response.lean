module

public import ym_mass_gap.quantum_rigidity.packing_gram

/-!
# Optimizing complex stress probes at a fixed cutoff

Sections 2–3 of ym/notes/wightman/stress-response.md. Inner products
are conjugate linear in the first entry. This note uses the probes
in the first slot of the response, unlike stress-packing.md.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
namespace YMMassGap.StressResponse
variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def gram (Z : ι → E) : Matrix ι ι ℂ := Matrix.of fun i j => ⟪Z i,Z j⟫_ℂ
def response (Z : ι → E) (A : E) (i : ι) := ⟪Z i,A⟫_ℂ
def trial (Z : ι → E) (v : ι → ℂ) := ∑ i, v i • Z i
def pair (v r : ι → ℂ) := ∑ i, conj (v i) * r i
def score (A W : E) := 2*‖⟪W,A⟫_ℂ‖^2 / ‖W‖^2
def value (Z : ι → E) (A : E) := 2*‖PackingGram.projected A Z‖^2

theorem pairing (Z : ι → E) (A : E) (v : ι → ℂ) :
    ⟪trial Z v,A⟫_ℂ = pair v (response Z A) := by
  simp [trial, pair, response, sum_inner, inner_smul_left]

theorem normal (Z : ι → E) (v : ι → ℂ) :
    response Z (trial Z v) = gram Z *ᵥ v := by
  funext i
  simp [trial, response, gram, mulVec, dotProduct, inner_sum, inner_smul_right, mul_comm]

theorem cost (Z : ι → E) (v : ι → ℂ) :
    ((‖trial Z v‖^2 : ℝ) : ℂ) = pair v (gram Z *ᵥ v) := by
  rw [← normal, ← pairing, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

local instance (Z : ι → E) : (PackingGram.patch Z).HasOrthogonalProjection := by
  let : FiniteDimensional ℂ (PackingGram.patch Z) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range Z)
  infer_instance

theorem in_range (Z : ι → E) (A : E) : ∃ v, gram Z *ᵥ v = response Z A := by
  let V := PackingGram.patch Z
  obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (V.starProjection_apply_mem A)
  refine ⟨v, ?_⟩
  rw [← normal, trial, hv]
  funext i
  have h := V.starProjection_inner_eq_zero A (Z i) (Submodule.subset_span (Set.mem_range_self i))
  rw [inner_sub_left, sub_eq_zero] at h
  unfold response
  rw [← inner_conj_symm, ← h, inner_conj_symm]

theorem optimizer (Z : ι → E) (A : E) (H : Matrix ι ι ℂ)
    (inv : gram Z * H * gram Z = gram Z) :
    trial Z (H *ᵥ response Z A) = PackingGram.projected A Z := by
  have h : response Z (trial Z (H *ᵥ response Z A)) = response Z A := by
    obtain ⟨c,hc⟩ := in_range Z A
    rw [normal, ← hc, mulVec_mulVec, mulVec_mulVec, inv]
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨_,rfl⟩
  · intro w hw
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
    rw [inner_sum]
    apply sum_eq_zero
    intro i _
    have e : ⟪Z i,trial Z (H *ᵥ response Z A)⟫_ℂ = ⟪Z i,A⟫_ℂ := congrFun h i
    rw [inner_smul_right, inner_sub_left, ← inner_conj_symm A, ← e, inner_conj_symm,
      sub_self, mul_zero]

theorem project_pair (Z : ι → E) (A W : E) (hw : W ∈ PackingGram.patch Z) :
    ⟪W,A⟫_ℂ = ⟪W,PackingGram.projected A Z⟫_ℂ := by
  have h := (PackingGram.patch Z).starProjection_inner_eq_zero A W hw
  rw [inner_sub_left, sub_eq_zero] at h
  rw [← inner_conj_symm, h, inner_conj_symm]
  rfl

theorem self (Z : ι → E) (A : E) :
    ⟪PackingGram.projected A Z,A⟫_ℂ = (‖PackingGram.projected A Z‖^2 : ℝ) := by
  rw [project_pair Z A (PackingGram.projected A Z) ((PackingGram.patch Z).starProjection_apply_mem A),
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

theorem quadratic (Z : ι → E) (A : E) (H : Matrix ι ι ℂ)
    (inv : gram Z * H * gram Z = gram Z) :
    pair (response Z A) (H *ᵥ response Z A) = (‖PackingGram.projected A Z‖^2 : ℝ) := by
  rw [← self, ← optimizer Z A H inv, pairing]
  have e := self Z A
  rw [← optimizer Z A H inv, pairing] at e
  rw [e]
  have c := congrArg (conj : ℂ → ℂ) e
  simp only [pair, map_sum, map_mul, starRingEnd_self_apply, Complex.conj_ofReal] at c
  rw [← c]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem bound (Z : ι → E) (A W : E) (hw : W ∈ PackingGram.patch Z) :
    score A W ≤ value Z A := by
  unfold score value
  rw [project_pair Z A W hw]
  by_cases h : W = 0
  · simp [h]
  rw [div_le_iff₀ (pow_pos (norm_pos_iff.mpr h) 2)]
  have l := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ)
    W (PackingGram.projected A Z)) 2
  rw [mul_pow] at l
  linarith

theorem maximum (Z : ι → E) (A : E) :
    IsGreatest {r | ∃ W ∈ PackingGram.patch Z, score A W = r} (value Z A) := by
  refine ⟨⟨PackingGram.projected A Z, (PackingGram.patch Z).starProjection_apply_mem A, ?_⟩, ?_⟩
  · unfold score value
    rw [self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases h : PackingGram.projected A Z = 0
    · simp [h]
    field_simp [norm_ne_zero_iff.mpr h]
  · rintro _ ⟨W,hw,rfl⟩
    exact bound Z A W hw

end YMMassGap.StressResponse
