module
public import wave3.elliptic_surfaces.frame
@[expose] public section
noncomputable section
namespace Wave3.Elliptic
open scoped RealInnerProductSpace ContDiff
open Topology Filter
variable {F : Frame} {z : Plane} {f X Y : Plane → V} {u : Plane}

/-- Pointwise expansion in the four tangent and normal vectors. -/
lemma Ortho.expand (o : Ortho F z) (xx : ⟪F.X z,F.X z⟫ = 1) (v : V) :
    v = ⟪v,F.X z⟫ • F.X z + ⟪v,F.Y z⟫ • F.Y z +
      ⟪v,F.N z⟫ • F.N z + ⟪v,F.M z⟫ • F.M z := by
  let b : Fin 4 → V := ![F.X z,F.Y z,F.N z,F.M z]
  have orth : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [b,o.xy,o.nx,o.ny,o.mx,o.my,o.mn,
        real_inner_comm (F.X z) (F.Y z),real_inner_comm (F.N z) (F.X z),
        real_inner_comm (F.N z) (F.Y z),real_inner_comm (F.M z) (F.X z),
        real_inner_comm (F.M z) (F.Y z),real_inner_comm (F.M z) (F.N z)]
    · simpa using xx
    · simpa using o.yy
    · simpa using o.nn
    · simpa using o.mm
  have hs := orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [V])
  have e := (OrthonormalBasis.mk orth hs.ge).sum_repr' v
  rw [OrthonormalBasis.coe_mk] at e
  simpa [b,Fin.sum_univ_succ,real_inner_comm v,add_assoc] using e.symm

lemma immersion_smooth (hf : ContDiffAt ℝ ∞ f z)
    (hx : X =ᶠ[𝓝 z] fun w => s w • D u f w) : ContDiffAt ℝ ∞ X z := by
  have hs : ContDiffAt ℝ ∞ s z := by unfold s; fun_prop
  have hu : ContDiffAt ℝ ∞ (D u f) z :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact (hs.smul hu).congr_of_eventuallyEq hx

lemma immersion_second (hf : ContDiffAt ℝ ∞ f z)
    (hx : X =ᶠ[𝓝 z] fun w => s w • D u f w) (v : Plane) :
    s z • D v X z = (-z.1*v.1-z.2*v.2) • X z +
      (s z)^2 • fderiv ℝ (fderiv ℝ f) z v u := by
  have hd := (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hu : DifferentiableAt ℝ (D u f) z := hd.clm_apply (differentiableAt_const u)
  have hs : DifferentiableAt ℝ s z := by unfold s; fun_prop
  have ds' : fderiv ℝ s z v = -z.1*v.1-z.2*v.2 := by
    have h₁ : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
    have h₂ : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
    have h := (((hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) z).sub (h₁.mul h₁)).sub
      (h₂.mul h₂)).mul (hasFDerivAt_const (2:ℝ)⁻¹ z)
    unfold s
    simp only [div_eq_mul_inv,pow_two]
    erw [h.fderiv]
    simp
    ring
  change s z • fderiv ℝ X z v = _
  rw [hx.fderiv_eq,hx.eq_of_nhds]
  erw [(hs.hasFDerivAt.smul hu.hasFDerivAt).fderiv]
  simp [ds',smul_add,smul_smul,sq,add_comm,mul_comm]
  unfold D
  rw [fderiv_clm_apply hd (differentiableAt_const u)]
  simp

lemma tangent_pair (hx : DifferentiableAt ℝ X z) (hy : DifferentiableAt ℝ Y z)
    {r : ℝ} (h : ∀ᶠ w in 𝓝 z, ⟪X w,Y w⟫ = r) (v : Plane) :
    spin v X Y z + spin v Y X z = 0 := by
  have e : (fun w => ⟪X w,Y w⟫) =ᶠ[𝓝 z] fun _ => r := h
  have he := congrArg (fun L : Plane →L[ℝ] ℝ => L v) (e.fderiv_eq (𝕜 := ℝ))
  simp only [fderiv_inner_apply ℝ hx hy,fderiv_fun_const] at he
  change _ + _ = (0 : ℝ) at he
  unfold spin D
  rw [←mul_add,add_comm,real_inner_comm (X z),he,mul_zero]

lemma immersion_equations (hf : ContDiffAt ℝ ∞ f z)
    (hx : F.X =ᶠ[𝓝 z] fun w => s w • D ex f w)
    (hy : F.Y =ᶠ[𝓝 z] fun w => s w • D ey f w)
    (ho : ∀ᶠ w in 𝓝 z, Ortho F w ∧ ⟪F.X w,F.X w⟫ = 1) :
    Equations F z (spin ex F.X F.N z) (spin ey F.X F.N z) (spin ey F.Y F.N z)
      (spin ex F.X F.M z) (spin ey F.X F.M z) (spin ey F.Y F.M z) := by
  obtain ⟨o,hxx⟩ := ho.self_of_nhds
  have dx := (immersion_smooth hf hx).differentiableAt (by simp)
  have dy := (immersion_smooth hf hy).differentiableAt (by simp)
  have xx (u : Plane) : spin u F.X F.X z = 0 := by
    linarith [tangent_pair dx dx (ho.mono fun _ hw => hw.2) u]
  have yy (u : Plane) : spin u F.Y F.Y z = 0 := by
    linarith [tangent_pair dy dy (ho.mono fun _ hw => hw.1.yy) u]
  have xy := tangent_pair dx dy (ho.mono fun _ hw => hw.1.xy)
  have mixed (Z : Plane → V) : spin ey F.X Z z - spin ex F.Y Z z =
      -z.2 * ⟪F.X z,Z z⟫ + z.1 * ⟪F.Y z,Z z⟫ := by
    rw [spin,spin,←real_inner_smul_left,←real_inner_smul_left,
      immersion_second hf hx,immersion_second hf hy,hf.isSymmSndFDerivAt (by simp) ey ex]
    simp only [inner_add_left,real_inner_smul_left,ex,ey]
    ring
  have mx := mixed F.X
  have my := mixed F.Y
  have mn := mixed F.N
  have mm := mixed F.M
  rw [xx,hxx,real_inner_comm (F.X z),o.xy] at mx
  rw [yy,o.xy,o.yy] at my
  rw [real_inner_comm (F.N z),real_inner_comm (F.N z),o.nx,o.ny] at mn
  rw [real_inner_comm (F.M z),real_inner_comm (F.M z),o.mx,o.my] at mm
  have ax : spin ex F.X F.Y z = -z.2 := by linarith [xy ex]
  have bx : spin ey F.X F.Y z = z.1 := by linarith
  have ay : spin ex F.Y F.X z = z.2 := by linarith
  have by' : spin ey F.Y F.X z = -z.1 := by linarith [xy ey]
  have bn : spin ex F.Y F.N z = spin ey F.X F.N z := by linarith
  have bm : spin ex F.Y F.M z = spin ey F.X F.M z := by linarith
  have expand (u : Plane) (Z : Plane → V) :
      s z • D u Z z = spin u Z F.X z • F.X z + spin u Z F.Y z • F.Y z +
        spin u Z F.N z • F.N z + spin u Z F.M z • F.M z := by
    simpa only [real_inner_smul_left,spin] using o.expand hxx (s z • D u Z z)
  unfold Equations
  simp only [expand,xx,yy,ax,bx,ay,by',bn,bm,zero_smul,add_zero,zero_add,and_self]

lemma immersion_exists (hf : ContDiffAt ℝ ∞ f z)
    (hx : F.X =ᶠ[𝓝 z] fun w => s w • D ex f w)
    (hy : F.Y =ᶠ[𝓝 z] fun w => s w • D ey f w)
    (ho : ∀ᶠ w in 𝓝 z, Ortho F w ∧ ⟪F.X w,F.X w⟫ = 1) :
    ∃ a b c d e g, Equations F z a b c d e g :=
  ⟨_,_,_,_,_,_,immersion_equations hf hx hy ho⟩
end Wave3.Elliptic
