module
public import wave3.free_surfaces.rotation
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "I" => 𝓘(ℝ,Plane)


namespace Veronese
open Matrix
abbrev Vec3 := Fin 3 → ℝ
def dir (z : Plane) : Vec3 := ![1,z.1,z.2]
def inv (z : Plane) : ℝ := (1+z.1^2+z.2^2)⁻¹
def form (v : Vec3) := (vecMulVec v v).trace⁻¹ • vecMulVec v v

lemma inv_smooth : ContDiff ℝ ∞ inv := by
  unfold inv
  exact ContDiff.inv (by fun_prop) (by intro x; positivity)

lemma inv_0 : fderiv ℝ inv 0 = 0 := by
  have h : (fun z : Plane => inv (-z)) = inv := by funext z; simp [inv]
  have h' := (inv_smooth.differentiable (by simp) (-(0:Plane))).hasFDerivAt.comp 0
    (hasFDerivAt_id (𝕜 := ℝ) (0:Plane)).neg
  have h'' : fderiv ℝ (fun z : Plane => inv (-z)) 0 = _ := h'.fderiv
  rw [h] at h''
  apply ContinuousLinearMap.ext
  intro u
  have he := congrArg (fun L : Plane →L[ℝ] ℝ => L u) h''
  simp at he
  simp; linarith

lemma smulD (x u : Plane) :
    D u (inv • model) x =
    (fderiv ℝ inv x u) • model x + inv x • D u model x := by
  unfold D
  rw [fderiv_smul (inv_smooth.differentiable (by simp) x)
    (model_smooth.differentiable (by simp) x)]
  simp [add_comm]

lemma smulDD (u v : Plane) :
    D u (D v (inv • model)) 0 = D u (D v model) 0 := by
  have he : D v (inv • model) =
      (fun z => fderiv ℝ inv z v) • model + inv • D v model := funext fun x => smulD x v
  have hs : DifferentiableAt ℝ (fun z => fderiv ℝ inv z v) 0 :=
    (((inv_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp) 0)
  have ht := model_smooth.differentiable (by simp) 0
  have hi := inv_smooth.differentiable (by simp) 0
  have hv := (D_smooth model_smooth.contDiffAt v (x := 0)).differentiableAt (by simp)
  have hm : model 0 = 0 := by ext i; fin_cases i <;> simp [model]
  have hx : inv 0 = 1 := by simp [inv]
  rw [he,D_add (hs.smul ht) (hi.smul hv)]
  unfold D
  erw [fderiv_smul hs ht,fderiv_smul hi hv]
  simp [inv_0,hm,hx,D]; rfl

lemma standard : Regular (inv • model) 0 := by
  have he (v : Plane) : D v (inv • model) 0 = D v model 0 := by
    rw [smulD,inv_0,show inv 0 = 1 by simp [inv]]
    simp
  refine ⟨(inv_smooth.smul model_smooth).contDiffAt,?_⟩
  unfold frame
  simp only [smulDD,he]
  exact model_det

lemma form_eq (z : Plane) :
    form (dir z) = dev ((inv • model) z) + form (dir 0) := by
  have hc : (vecMulVec (dir z) (dir z)).trace = 1+z.1^2+z.2^2 := by
    simp [trace,dir,Fin.sum_univ_succ]; ring
  have ht : (vecMulVec (dir 0) (dir 0)).trace = 1 := by simp [trace,dir,Fin.sum_univ_succ]
  have h0 : 1+z.1^2+z.2^2 ≠ 0 := by positivity
  unfold form
  rw [hc,ht]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dir,dev,inv,model] <;> field_simp <;> ring_nf; simp

lemma form_rot (z : Plane) (A : Mat3) (ha : Aᵀ * A = 1) (r : ℝ) (hr : r ≠ 0) :
    form (r • (A *ᵥ dir z)) = A * form (dir z) * Aᵀ := by
  have ht : trace (A * vecMulVec (dir z) (dir z) * Aᵀ) = trace (vecMulVec (dir z) (dir z)) := by
    rw [trace_mul_comm,← Matrix.mul_assoc,ha,one_mul]
  have he : vecMulVec (A *ᵥ dir z) (A *ᵥ dir z) = A * vecMulVec (dir z) (dir z) * Aᵀ := by
    rw [mul_vecMulVec,vecMulVec_mul,vecMul_transpose]
  unfold form
  rw [smul_vecMulVec,vecMulVec_smul,he,trace_smul,trace_smul,ht]
  simp [smul_smul,hr,mul_assoc]

lemma rotate (z : Plane) (A : Mat3) (ha : Aᵀ * A = 1) (r : ℝ) (hr : r ≠ 0) :
    enc (form (r • (A *ᵥ dir z))) =
      affine (mat (action A)) (enc (A * form (dir 0) * Aᵀ)) ((inv • model) z) := by
  rw [form_rot z A ha r hr,form_eq,Matrix.mul_add,Matrix.add_mul,map_add,affine,mat_apply]
  rfl
end Veronese
end Wave3.FreeSurfaces
