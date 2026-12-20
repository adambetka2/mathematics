module

public import ym_mass_gap.quantum_rigidity.packing_gram
public import ym_mass_gap.quantum_rigidity.stress_innovation
public import ym_mass_gap.quantum_rigidity.stress_limit

/-!
# The complex odd dictionary in stress-block.md (1)

Here the trial is in the first slot, so the Gram matrix has entries
⟪W i, W j⟫ and the coefficients involve no conjugation. A generalized
inverse satisfying G H G = G suffices, even for dependent trials.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter Real
open scoped ComplexInnerProductSpace ComplexConjugate Topology
namespace YMMassGap.BlockGram
open PackingGram StressInnovation

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def G (W : ι → E) : Matrix ι ι ℂ := Matrix.of fun i j => ⟪W i,W j⟫
def r (W : ι → E) (A : E) (i : ι) := ⟪W i,A⟫
def trial (W : ι → E) (c : ι → ℂ) := ∑ i, c i • W i

private theorem normal (W : ι → E) (c : ι → ℂ) :
    r W (trial W c) = G W *ᵥ c := by
  funext i
  simp [r,trial,G,inner_sum,inner_smul_right,mulVec,dotProduct,mul_comm]

local instance (W : ι → E) : (patch W).HasOrthogonalProjection := by
  let : FiniteDimensional ℂ (patch W) := FiniteDimensional.span_of_finite ℂ (Set.finite_range W)
  infer_instance

theorem solve (W : ι → E) (A : E) (H : Matrix ι ι ℂ) (inv : G W * H * G W = G W) :
    (patch W).starProjection A = trial W (H *ᵥ r W A) := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    ((patch W).starProjection_apply_mem A)
  have e : G W *ᵥ c = r W A := by
    rw [← normal,trial,hc]
    funext i
    exact ((patch W).inner_starProjection_left_eq_right _ _).symm.trans (by
      rw [Submodule.starProjection_eq_self_iff.mpr
        (show W i ∈ patch W from Submodule.subset_span (Set.mem_range_self i)),r])
  have t : r W (trial W (H *ᵥ r W A)) = r W A := by
    rw [normal,← e,mulVec_mulVec,mulVec_mulVec,inv]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨_,rfl⟩
  · intro w hw
    obtain ⟨v,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
    rw [inner_eq_zero_symm,sum_inner]
    exact sum_eq_zero fun i _ => by
      rw [inner_smul_left, inner_sub_right, show ⟪W i, trial W (H *ᵥ r W A)⟫ = ⟪W i,A⟫
        from congrFun t i, sub_self,mul_zero]

def value (W : ι → E) (A : E) (H : Matrix ι ι ℂ) :=
  ∑ i, conj (r W A i) * (H *ᵥ r W A) i

theorem quadratic (W : ι → E) (A : E) (H : Matrix ι ι ℂ) (inv : G W * H * G W = G W) :
    value W A H = ((‖(patch W).starProjection A‖^2 : ℝ) : ℂ) := by
  have p := (patch W).inner_starProjection_left_eq_right A ((patch W).starProjection A)
  rw [Submodule.starProjection_eq_self_iff.mpr ((patch W).starProjection_apply_mem _),
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at p
  rw [p,solve W A H inv,trial,inner_sum]
  exact sum_congr rfl fun i _ => by rw [r,inner_conj_symm,inner_smul_right,mul_comm]

theorem optimum (W : ι → E) (A : E) (H : Matrix ι ι ℂ) (inv : G W * H * G W = G W) :
    IsGreatest {x : ℝ | ∃ c : ι → ℂ, score A (trial W c) = x}
      (2*(value W A H).re) := by
  rw [quadratic W A H inv,Complex.ofReal_re]
  let P := (patch W).starProjection A
  have eq (c : ι → ℂ) : ⟪trial W c,A⟫ = ⟪trial W c,P⟫ := by
    have e := (patch W).inner_starProjection_left_eq_right (trial W c) A
    rw [Submodule.starProjection_eq_self_iff.mpr
      (show trial W c ∈ patch W from (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨c,rfl⟩)] at e
    exact e
  constructor
  · refine ⟨H *ᵥ r W A,?_⟩
    change score A (trial W _) = 2*‖P‖^2
    unfold score
    rw [eq,← solve W A H inv]
    change 2 * ‖⟪P,P⟫‖^2 / ‖P‖^2 = _
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg P)]
    by_cases h : P = 0
    · simp [h]
    field_simp
  · rintro x ⟨c,rfl⟩
    unfold score
    rw [eq]
    by_cases h : trial W c = 0
    · rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0),div_zero]
      positivity
    rw [div_le_iff₀ (by positivity)]
    have e := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) (trial W c) P) 2
    change _ ≤ 2*‖P‖^2 * _
    linarith only [e]

/-- Passing the later-norm fraction test gives the one-step exponent,
twice the corresponding edge exponent. -/
theorem step {I : Type*} {l : Filter I} {A B S : I → ℝ} {C : ℕ → I → ℝ}
    {η x y z : ℝ} {c : ℕ → ℝ} (he : 0 < η)
    (hx : Tendsto A l (𝓝 x)) (hz : Tendsto B l (𝓝 z))
    (hc : ∀ q, Tendsto (C q) l (𝓝 (c q))) (hxz : z ≤ x) (px : 0 ≤ x)
    (bound : ∀ q, c q ≤ x) (box : StressLimit.Estimate l A B C S)
    (hit : ∃ᶠ i in l, η*B i ≤ S i) (reflect : y^2 ≤ x*z) :
    exp (2*(log (1+η)/4)) * y ≤ x := by
  have gain : (1+η)*z ≤ x := by
    by_contra! h
    obtain ⟨d,h₁,h₂⟩ := exists_between (show x-z < η*z by linarith)
    obtain ⟨i,win,h₃,h₄⟩ := (hit.and_eventually
      ((StressLimit.eventual hx hz hc hxz px bound box d h₁).and
        ((hz.const_mul η).eventually_const_lt h₂))).exists
    exact h₄.not_ge (win.trans h₃.le)
  apply le_of_sq_le_sq _ px
  rw [mul_pow,sq (exp _),← exp_add,show 2*(log (1+η)/4)+2*(log (1+η)/4) = log (1+η) by ring,
    exp_log (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left reflect (by positivity : 0 ≤ 1+η),
    mul_le_mul_of_nonneg_left gain px]

end YMMassGap.BlockGram
