module

public import ym_mass_gap.shift.double

/-!
# Scalar inequalities for limits of continued matrix elements

The boundary vectors themselves need have no limit. The limit of
the paired readings suffices for reflection inequalities.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Complex Filter
open scoped Topology ComplexConjugate

namespace YMMassGap.Shift.Wave

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g h : ℝ → ℝ → H} {a b d : ℂ}

def Gram (f g : ℝ → ℝ → H) (a : ℂ) :=
  ∃ v : ℝ → ℂ, Tendsto v (𝓝[>] 0) (𝓝 a) ∧ ∀ r, Pairing (f r) (g r) (v r)

theorem Gram.adjoint (p : Gram f g a) : Gram g f (conj a) := by
  obtain ⟨v,t,l⟩ := p
  exact ⟨_,(continuous_conj.tendsto _).comp t,fun r => (l r).adjoint⟩

theorem Gram.sub_left (p : Gram f h a) (q : Gram g h b) : Gram (f-g) h (a-b) := by
  obtain ⟨v,t,l⟩ := p
  obtain ⟨w,u,k⟩ := q
  exact ⟨_,t.sub u,fun r => (l r).sub_left (k r)⟩

theorem Gram.sub_right (p : Gram h f a) (q : Gram h g b) : Gram h (f-g) (a-b) := by
  obtain ⟨v,t,l⟩ := p
  obtain ⟨w,u,k⟩ := q
  exact ⟨_,t.sub u,fun r => (l r).sub_right (k r)⟩

theorem Gram.smul_left (p : Gram f g a) (c : ℂ) : Gram (c • f) g (conj c * a) := by
  obtain ⟨v,t,l⟩ := p
  exact ⟨_,t.const_mul _,fun r => (l r).smul_left c⟩

theorem Gram.smul_right (p : Gram f g a) (c : ℂ) : Gram f (c • g) (c * a) := by
  obtain ⟨v,t,l⟩ := p
  exact ⟨_,t.const_mul _,fun r => (l r).smul_right c⟩

theorem Gram.unique (p : Gram f g a) (q : Gram f g b) : a = b := by
  obtain ⟨v,t,l⟩ := p
  obtain ⟨w,u,k⟩ := q
  exact tendsto_nhds_unique (t.congr' (Eventually.of_forall fun r => (l r).unique (k r))) u

theorem Gram.nonneg (p : Gram f f a) : 0 ≤ a.re := by
  obtain ⟨v,t,l⟩ := p
  exact ge_of_tendsto' ((continuous_re.tendsto _).comp t) (fun r => (l r).positive)

theorem Gram.square (p : Gram f f a) (q : Gram f g b) (s : Gram g g d) (c : ℂ) :
    0 ≤ (a - c*b - conj c * (conj b - c*d)).re :=
  ((p.sub_right (q.smul_right c)).sub_left
    ((q.adjoint.sub_right (s.smul_right c)).smul_left c)).nonneg

theorem Gram.tilt (p : Gram f f a) (q : Gram f g b) (s : Gram g g d) (c : ℝ) :
    0 ≤ a.re - 2*c*b.re + c^2*d.re := by
  have sq := p.square q s c
  simp only [sub_re,mul_re,mul_im,sub_im,conj_re,conj_im,ofReal_re,ofReal_im] at sq
  linarith only [sq]

theorem Gram.bound (p : Gram f f a) (q : Gram f g b) (s : Gram g g d) :
    ‖b‖ ≤ a.re + d.re := by
  have r : |b.re| ≤ (a.re+d.re)/2 := by
    exact abs_le.mpr ⟨by linarith only [p.tilt q s (-1)],by linarith only [p.tilt q s 1]⟩
  have i : |b.im| ≤ (a.re+d.re)/2 := by
    have l := p.square q s I
    have u := p.square q s (-I)
    simp only [sub_re,mul_re,mul_im,sub_im,conj_re,conj_im,I_re,I_im,neg_re,neg_im] at l u
    exact abs_le.mpr ⟨by linarith only [l],by linarith only [u]⟩
  exact (norm_le_abs_re_add_abs_im _).trans (by linarith only [r,i])

end YMMassGap.Shift.Wave
