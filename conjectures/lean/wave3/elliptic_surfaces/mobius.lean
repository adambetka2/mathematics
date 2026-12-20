module
public import wave3.elliptic_surfaces.transition
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Calculus.Deriv.Inv
@[expose] public section
noncomputable section
namespace Wave3.Elliptic
open scoped ComplexConjugate

def coords (w : ℂ) : Plane := (w.re,w.im)
def point (x : Plane) : ℂ := ⟨x.1,x.2⟩
@[simp] lemma point_coords (w : ℂ) : point (coords w) = w := rfl
@[simp] lemma coords_point (x : Plane) : coords (point x) = x := rfl

def diskMap (a : ℝ) (r w : ℂ) : ℂ := (w-a*r)/(1-a*conj r*w)

variable {a : ℝ} {r w : ℂ}

lemma diskMap_ne (ha : 0 < a) (ha' : a < 1) (hr : ‖r‖ = 1) (hw : ‖w‖ < 1) :
    (1 - (a:ℂ)*conj r*w) ≠ 0 := by
  have h : ‖(a:ℂ)*conj r*w‖ < 1 := by
    rw [norm_mul,norm_mul,Complex.norm_conj,hr,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ha]
    exact (mul_lt_of_lt_one_right ha hw).trans ha'
  intro he
  rw [←sub_eq_zero.mp he,norm_one] at h
  exact lt_irrefl _ h

lemma disk_norm (a : ℝ) (hr : ‖r‖ = 1) (w : ℂ) :
    ‖1 - (a:ℂ)*conj r*w‖^2 - ‖w-a*r‖^2 = (1-a^2)*(1-‖w‖^2) := by
  have e : (1*conj ((a:ℂ)*conj r*w)).re = (w*conj ((a:ℂ)*r)).re := by
    rw [one_mul,Complex.conj_re,map_mul,Complex.conj_ofReal,mul_comm w]
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_sub,e]
  simp only [Complex.normSq_eq_norm_sq,norm_mul,Complex.norm_conj,hr,norm_one,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

lemma diskMap_lt (ha : 0 < a) (ha' : a < 1) (hr : ‖r‖ = 1) (hw : ‖w‖ < 1) :
    ‖diskMap a r w‖ < 1 := by
  rw [diskMap,norm_div,div_lt_one (norm_pos_iff.mpr (diskMap_ne ha ha' hr hw))]
  have e := disk_norm a hr w
  have h : 0 < (1-a^2)*(1-‖w‖^2) :=
    mul_pos (by nlinarith) (by nlinarith [norm_nonneg w])
  nlinarith [norm_nonneg (w-a*r),norm_nonneg (1-(a:ℂ)*conj r*w)]

lemma s_coords (w : ℂ) : s (coords w) = (1-‖w‖^2)/2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [s,coords]
  ring

lemma disk_scale (ha : 0 < a) (ha' : a < 1) (hr : ‖r‖ = 1) (hw : ‖w‖ < 1) :
    s (coords (diskMap a r w)) * ‖1 - (a:ℂ)*conj r*w‖^2 = s (coords w)*(1-a^2) := by
  have h := norm_ne_zero_iff.mpr (diskMap_ne ha ha' hr hw)
  rw [s_coords,s_coords,diskMap,norm_div,div_pow,div_mul_eq_mul_div,sub_mul,one_mul,
    div_mul_cancel₀ _ (pow_ne_zero 2 h),disk_norm a hr]
  ring

def phase (θ : ℝ) : ℂ := (Real.cos θ : ℂ) + Real.sin θ * Complex.I

lemma phase_arg (z : ℂ) : phase (-2 * z.arg) * z^2 = (‖z‖ : ℂ)^2 := by
  have he (θ : ℝ) : phase θ = Complex.exp ((θ:ℂ)*Complex.I) := by
    rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
    rfl
  rw [he]
  conv_lhs => rhs; lhs; rw [←Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_pow,mul_left_comm, sq (Complex.exp _),←Complex.exp_add,←Complex.exp_add]
  push_cast
  ring_nf
  simp

lemma disk_deriv (ha : 0 < a) (ha' : a < 1) (hr : ‖r‖ = 1) (hw : ‖w‖ < 1) :
    HasDerivAt (diskMap a r) ((1-(a:ℂ)^2)/(1-a*conj r*w)^2) w := by
  have e : conj r * r = 1 := by rw [Complex.conj_mul',hr]; norm_num
  have h := ((hasDerivAt_id' w).sub_const ((a:ℂ)*r)).div
    (((hasDerivAt_id' w).const_mul ((a:ℂ)*conj r)).const_sub 1) (diskMap_ne ha ha' hr hw)
  convert h using 1
  all_goals try rfl
  apply congrArg (· / (1-(a:ℂ)*conj r*w)^2)
  linear_combination (a:ℂ)^2 * e

lemma disk_phase (ha : 0 < a) (ha' : a < 1) (hr : ‖r‖ = 1) (hw : ‖w‖ < 1) :
    (s (coords w) : ℂ)*((1-(a:ℂ)^2)/(1-a*conj r*w)^2) =
    (s (coords (diskMap a r w)) : ℂ)*phase (-2 * Complex.arg (1-a*conj r*w)) := by
  rw [←mul_div_assoc,div_eq_iff (pow_ne_zero 2 (diskMap_ne ha ha' hr hw)),
    mul_assoc,phase_arg]
  exact_mod_cast (disk_scale ha ha' hr hw).symm

lemma rotation_diskMap (ha : 0 < a) (ha' : a < 1) (hr : ‖r‖ = 1) (hw : ‖w‖ < 1) :
    RotationAt (coords ∘ diskMap a r ∘ point) (coords w)
      (-2 * Complex.arg (1 - (a:ℂ)*conj r*w)) := by
  let G := coords ∘ diskMap a r ∘ point
  have d := (disk_deriv ha ha' hr hw).hasFDerivAt.restrictScalars ℝ
  have h₁ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt (x := coords w)
  have h₂ := Complex.equivRealProdCLM.toContinuousLinearMap.hasFDerivAt (x := diskMap a r w)
  have h : HasFDerivAt G _ (coords w) :=
    h₂.comp (coords w) (d.comp (coords w) h₁)
  have eq (u : Plane) :
      fderiv ℝ G (coords w) (s (coords w) • u) =
      coords (point u * ((s (coords (diskMap a r w)) : ℂ) *
        phase (-2 * Complex.arg (1-a*conj r*w)))) := by
    rw [h.fderiv,←disk_phase ha ha' hr hw]
    change coords (point (s (coords w) • u) * ((1-(a:ℂ)^2)/(1-a*conj r*w)^2)) = _
    have hs : point (s (coords w) • u) = s (coords w) • point u :=
      Complex.equivRealProdCLM.symm.map_smul _ _
    rw [hs,Complex.real_smul,mul_comm _ (point u),mul_assoc]
  refine ⟨h.differentiableAt,?_,?_⟩
  · rw [eq]
    ext <;> simp [ex,ey,coords,point,phase,-Complex.ofReal_sin,-Complex.ofReal_cos]
    <;> ring
  · rw [eq]
    ext <;> simp [ex,ey,coords,point,phase,-Complex.ofReal_sin,-Complex.ofReal_cos]
    <;> ring
end Wave3.Elliptic
