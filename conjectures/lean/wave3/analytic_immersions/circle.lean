module
public import wave3.analytic_immersions.speed
@[expose] public section
noncomputable section
namespace Wave3.Warp
open Real Function
open scoped ContDiff
variable {m : ℕ}

def polar (r u : ℝ) := (r * cos u, r * sin u)

lemma polar_energy (r u : X m → ℝ) (x v : X m) {b c : ℝ}
    (h : HasDerivAt (fun s : ℝ => r (x+s • v)) b 0)
    (k : HasDerivAt (fun s : ℝ => u (x+s • v)) c 0) :
    energy (fun z => polar (r z) (u z)) x v = b^2 + (r x*c)^2 := by
  unfold energy polar
  erw [(h.mul k.cos).deriv,(h.mul k.sin).deriv]
  simp only [zero_smul,add_zero]
  linear_combination (b^2+(r x*c)^2) * sin_sq_add_cos_sq (u x)

lemma polar_smooth {r u : X m → ℝ} (h : ContDiff ℝ ω r) (k : ContDiff ℝ ω u) :
    ContDiff ℝ ω (fun z => polar (r z) (u z)) :=
  (h.mul k.cos).prodMk (h.mul k.sin)

lemma polar_per (r u : ℝ) (k : ℤ) : polar r (u+k*P) = polar r u := by
  unfold polar P
  rw [sin_add_int_mul_two_pi,cos_add_int_mul_two_pi]

lemma path (a b : ℝ) : HasDerivAt (fun s : ℝ => a+s*b) b 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a)

def fiber (f : Fin m → Speed) (N : ℕ) (i : Fin m) (x : X m) :=
  polar ((f i).f x.1 / N) (N*x.2 i)

lemma fiber_smooth (f : Fin m → Speed) (N : ℕ) (i : Fin m) :
    ContDiff ℝ ω (fiber f N i) := by
  apply polar_smooth
  · exact ((f i).smooth.comp contDiff_fst).div_const _
  · fun_prop

lemma fiber_per (f : Fin m → Speed) (N : ℕ) (i : Fin m) {x y : X m} (h : Translates x y) :
    fiber f N i y = fiber f N i x := by
  obtain ⟨k,hk⟩ := h.1
  obtain ⟨l,hl⟩ := h.2 i
  have e := (f i).per.zsmul k x.1
  rw [zsmul_eq_mul] at e
  unfold fiber
  rw [hk,e,hl,show (N:ℝ)*(x.2 i+l*P) = N*x.2 i + ((N:ℤ)*l : ℤ)*P by push_cast; ring]
  exact polar_per _ _ _

lemma fiber_energy (f : Fin m → Speed) (N : ℕ) (hN : 0 < (N:ℝ)) (i : Fin m) (x v : X m) :
    energy (fiber f N i) x v =
      (deriv (f i).f x.1)^2 * v.1^2 / (N:ℝ)^2 + ((f i).f x.1 * v.2 i)^2 := by
  have h := ((f i).diff x.1).hasDerivAt.comp_of_eq 0 (path x.1 v.1) (by simp)
  have k := (path (x.2 i) (v.2 i)).const_mul (N:ℝ)
  rw [show energy (fiber f N i) x v = _ from
    polar_energy (fun z => (f i).f z.1 / N) (fun z => N*z.2 i) x v (h.div_const _) k]
  field_simp
end Wave3.Warp
