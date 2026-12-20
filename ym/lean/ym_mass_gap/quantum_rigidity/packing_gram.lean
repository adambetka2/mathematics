module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Within-patch Gram projection

See ym/notes/wightman/stress-packing.md, Proof. With the mark in the
first slot of the response, the normal equations use the transpose Gram
matrix. For real probes this is the usual Gram matrix. Only the first
Penrose identity is needed, and we prove existence of a matrix satisfying
it even for dependent probes.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
namespace YMMassGap.PackingGram
variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem exists_inverse (G : Matrix ι ι ℂ) : ∃ H, G * H * G = G := by
  classical
  let f := G.mulVecLin
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨p,hp⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  refine ⟨(g.comp p).toMatrix', Matrix.mulVecLin_injective ?_⟩
  rw [mulVecLin_mul, mulVecLin_mul, LinearMap.mulVecLin_toMatrix']
  apply LinearMap.ext
  intro x
  change f (g (p (f.range.subtype (f.rangeRestrict x)))) = f x
  have ep : p (f.range.subtype (f.rangeRestrict x)) = f.rangeRestrict x :=
    LinearMap.congr_fun hp _
  rw [ep]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict x))

def gram (Z : ι → E) : Matrix ι ι ℂ := Matrix.of fun i j => ⟪Z j,Z i⟫_ℂ
def response (F : E) (Z : ι → E) (i : ι) := ⟪F,Z i⟫_ℂ
def synth (Z : ι → E) (c : ι → ℂ) := ∑ i, conj (c i) • Z i

private theorem normal (Z : ι → E) (c : ι → ℂ) :
    response (synth Z c) Z = gram Z *ᵥ c := by
  funext i
  simp [synth, gram, response, sum_inner, inner_smul_left, mulVec, dotProduct, mul_comm]

abbrev patch (Z : ι → E) := Submodule.span ℂ (Set.range Z)

local instance (Z : ι → E) : (patch Z).HasOrthogonalProjection := by
  let : FiniteDimensional ℂ (patch Z) := FiniteDimensional.span_of_finite ℂ (Set.finite_range Z)
  infer_instance

private theorem in_range (F : E) (Z : ι → E) : ∃ c, gram Z *ᵥ c = response F Z := by
  let V := patch Z
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (V.starProjection_apply_mem F)
  refine ⟨fun i => conj (c i), ?_⟩
  rw [← normal]
  simp only [synth, starRingEnd_self_apply, hc]
  funext i
  have h := V.starProjection_inner_eq_zero F (Z i) (Submodule.subset_span (Set.mem_range_self i))
  rw [inner_sub_left, sub_eq_zero] at h
  exact h.symm

theorem projection (F : E) (Z : ι → E) (H : Matrix ι ι ℂ)
    (inv : gram Z * H * gram Z = gram Z) :
    (patch Z).starProjection F = synth Z (H *ᵥ response F Z) := by
  have h : response (synth Z (H *ᵥ response F Z)) Z = response F Z := by
    obtain ⟨c,hc⟩ := in_range F Z
    rw [normal, ← hc, mulVec_mulVec, mulVec_mulVec, inv]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨_,rfl⟩
  · intro w hw
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
    rw [inner_sum]
    apply sum_eq_zero
    intro i _
    rw [inner_smul_right, inner_sub_left]
    exact mul_eq_zero_of_right _ (sub_eq_zero.mpr (congrFun h i).symm)

def projected (F : E) (Z : ι → E) := (patch Z).starProjection F

/-- r* H r is the squared projection norm for every generalized inverse,
including the Moore–Penrose inverse. -/
theorem quadratic (F : E) (Z : ι → E) (H : Matrix ι ι ℂ)
    (inv : gram Z * H * gram Z = gram Z) :
    (∑ i, conj (response F Z i) * (H *ᵥ response F Z) i) =
      (‖projected F Z‖^2 : ℝ) := by
  have h : ⟪projected F Z,F⟫_ℂ = (‖projected F Z‖^2 : ℝ) := by
    have e := (patch Z).starProjection_inner_eq_zero F _
      ((patch Z).starProjection_apply_mem F)
    rw [inner_sub_left, sub_eq_zero] at e
    unfold projected
    rw [← inner_conj_symm, e, inner_self_conj, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  rw [← h, projected, projection F Z H inv, synth, sum_inner]
  apply sum_congr rfl
  intro i _
  rw [inner_smul_left, response, inner_conj_symm, mul_comm]
  simp

/-- Distinct patches may be combined without forming any cross-patch
inverse. Only the original probe vectors must be orthogonal across patches. -/
theorem packed {κ : Type*} (P : Finset κ) (F : E) (Z : κ → ι → E)
    (H : κ → Matrix ι ι ℂ) (inv : ∀ x ∈ P, gram (Z x) * H x * gram (Z x) = gram (Z x))
    (orth : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ i j, ⟪Z x i,Z y j⟫_ℂ = 0) :
    let V := ∑ x ∈ P, projected F (Z x)
    ⟪F,V⟫_ℂ = (‖V‖^2 : ℝ) ∧ (‖V‖^2 : ℝ) =
      (∑ x ∈ P, ∑ i, conj (response F (Z x) i) * (H x *ᵥ response F (Z x)) i : ℂ) := by
  let v x := projected F (Z x)
  have cross (x : κ) (hx : x ∈ P) (y : κ) (hy : y ∈ P) (hne : x ≠ y) :
      ⟪v x,v y⟫_ℂ = 0 := by
    unfold v projected
    rw [projection F _ _ (inv x hx), projection F _ _ (inv y hy)]
    simp [synth, sum_inner, inner_sum, inner_smul_left, inner_smul_right, orth x hx y hy hne]
  have self (w : E) : ⟪w,w⟫_ℂ = (‖w‖^2 : ℝ) := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  have e : ((‖∑ x ∈ P, v x‖^2 : ℝ) : ℂ) = ∑ x ∈ P, ⟪v x,v x⟫_ℂ := by
    rw [← self, sum_inner]
    apply sum_congr rfl
    intro x hx
    rw [inner_sum, sum_eq_single_of_mem x hx (fun y hy hne => cross x hx y hy hne.symm)]
  dsimp only
  constructor
  · rw [inner_sum, e]
    apply sum_congr rfl
    intro x _
    have h := (patch (Z x)).starProjection_inner_eq_zero F _
      ((patch (Z x)).starProjection_apply_mem F)
    exact sub_eq_zero.mp (by rw [← inner_sub_left]; exact h)
  · rw [e]
    apply sum_congr rfl
    intro x hx
    rw [self, quadratic _ _ _ (inv x hx)]

end YMMassGap.PackingGram
