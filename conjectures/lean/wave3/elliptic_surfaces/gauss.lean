module
public import wave3.elliptic_surfaces.frame
@[expose] public section
noncomputable section
namespace Wave3.Elliptic
open scoped unitInterval RealInnerProductSpace ContDiff
open Topology
variable {F : Frame} {z : Plane} {a b c d e f : ℝ}

lemma spins (o : Ortho F z) (q : Equations F z a b c d e f) :
    spin ex F.X F.Y z = -z.2 ∧ spin ey F.X F.Y z = z.1 := by
  simp only [spin, ← real_inner_smul_left, q.1,q.2.1]
  simp only [inner_add_left,
    real_inner_smul_left,o.yy,o.ny,o.my,mul_zero,add_zero,mul_one,and_self]

lemma wedge (o : Ortho F z) (q : Equations F z a b c d e f) :
    s z ^ 2 * (⟪D ex F.X z,D ey F.Y z⟫ - ⟪D ey F.X z,D ex F.Y z⟫) =
      a*c-b^2+(d*f-e^2) := by
  have scale (u v : V) : s z ^ 2 * ⟪u,v⟫ = ⟪s z • u,s z • v⟫ := by
    rw [real_inner_smul_left,real_inner_smul_right]; ring
  rw [mul_sub,scale,scale,q.1,q.2.1,q.2.2.1,q.2.2.2]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    o.nx,o.ny,o.nn,o.mx,o.my,o.mn,o.mm,real_inner_comm (F.X z) (F.Y z),
    real_inner_comm (F.M z) (F.Y z),real_inner_comm (F.N z) (F.Y z),
    real_inner_comm (F.M z) (F.N z),o.xy]
  ring

lemma ds (z u : Plane) : fderiv ℝ s z u = -z.1*u.1-z.2*u.2 := by
  have h₁ : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have h₂ : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have h := (((hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) z).sub (h₁.mul h₁)).sub
    (h₂.mul h₂)).mul (hasFDerivAt_const (2:ℝ)⁻¹ z)
  unfold s
  simp only [div_eq_mul_inv,pow_two]
  erw [h.fderiv]
  simp
  ring

lemma dspin {X Y : Plane → V} (hx : ContDiffAt ℝ ∞ X z)
    (hy : ContDiffAt ℝ ∞ Y z) (u v : Plane) :
    fderiv ℝ (spin u X Y) z v = (-z.1*v.1-z.2*v.2) * ⟪D u X z,Y z⟫ +
      s z * (⟪D u X z,D v Y z⟫ + ⟪fderiv ℝ (fderiv ℝ X) z v u,Y z⟫) := by
  have hd := hx.fderiv_right (m := 1) (by simp) |>.differentiableAt (by simp)
  have hu : DifferentiableAt ℝ (D u X) z := hd.clm_apply (differentiableAt_const u)
  have hv := hy.differentiableAt (by simp)
  have hs : DifferentiableAt ℝ s z := by unfold s; fun_prop
  unfold spin
  erw [(hs.hasFDerivAt.mul (hu.inner ℝ hv).hasFDerivAt).fderiv]
  simp [fderiv_inner_apply ℝ hu hv, ds]
  unfold D
  rw [fderiv_clm_apply hd (differentiableAt_const u)]
  simp [mul_comm,add_comm]

lemma curvature (hx : ContDiffAt ℝ ∞ F.X z) (hy : ContDiffAt ℝ ∞ F.Y z)
    (h : ∀ᶠ w in 𝓝 z, Ortho F w ∧ ∃ a b c d e f, Equations F w a b c d e f)
    (q : Equations F z a b c d e f) : a*c-b^2+(d*f-e^2) = -1 := by
  have h₁ : spin ex F.X F.Y =ᶠ[𝓝 z] fun w => -w.2 := by
    filter_upwards [h] with w hw
    obtain ⟨o,_,_,_,_,_,_,p⟩ := hw
    exact (spins o p).1
  have h₂ : spin ey F.X F.Y =ᶠ[𝓝 z] Prod.fst := by
    filter_upwards [h] with w hw
    obtain ⟨o,_,_,_,_,_,_,p⟩ := hw
    exact (spins o p).2
  have a₁ := DFunLike.congr_fun (h₁.fderiv_eq (𝕜 := ℝ)) ey
  have a₂ := DFunLike.congr_fun (h₂.fderiv_eq (𝕜 := ℝ)) ex
  rw [dspin hx hy] at a₁ a₂
  rw [hx.isSymmSndFDerivAt (by simp) ey ex] at a₁
  simp [ey,ex,hasFDerivAt_fst.fderiv,hasFDerivAt_snd.fderiv] at a₁ a₂
  have o := h.self_of_nhds.1
  obtain ⟨b₁,b₂⟩ := spins o q
  simp only [spin,ex,ey] at b₁ b₂
  rw [← wedge o q]
  unfold ex ey
  have hid : 2 * s z = 1 - z.1^2 - z.2^2 := by unfold s; ring
  linear_combination s z * a₁ - s z * a₂ + z.2 * b₁ - z.1 * b₂ - hid
end Wave3.Elliptic
