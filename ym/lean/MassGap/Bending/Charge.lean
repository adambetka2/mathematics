module

public import MassGap.Bending.Glue

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Metric Set Filter Topology
namespace YMMassGap.Bending.Charge

theorem rotation {F : ℂ → ℂ} (hd : Differentiable ℂ F) {A δ : ℝ} (ha : 0 ≤ A)
    (hp : 0 < δ)
    (h : ∀ z : ℂ, ‖F z‖ ≤ A*Real.exp (δ/4*‖z‖-δ*|z.im|)) (c : ℂ) : F c = 0 := by
  let G := fun z : ℂ => F (c+z)*F (c+I*z)
  let B := A*A*Real.exp (δ/2*‖c‖+2*δ*|c.im|)
  have hh (z : ℂ) : ‖G z‖ ≤ B*Real.exp (-(‖z‖*(δ/2))) := by
    rw [show G z = _ from rfl,norm_mul]
    refine (mul_le_mul (h _) (h _) (norm_nonneg _) (by positivity)).trans ?_
    unfold B
    rw [mul_mul_mul_comm A,← Real.exp_add,mul_assoc (A*A),← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h₀ : |z.im| ≤ |c.im+z.im|+|c.im| := by
      simpa only [add_sub_cancel_left] using abs_sub (c.im+z.im) c.im
    have h₁ : |z.re| ≤ |c.im+z.re|+|c.im| := by
      simpa only [add_sub_cancel_left] using abs_sub (c.im+z.re) c.im
    have h₂ := norm_add_le c (I*z)
    rw [norm_mul,norm_I,one_mul] at h₂
    rw [add_im,add_im,I_mul_im]
    apply le_of_sub_nonneg
    have he := z.norm_le_abs_re_add_abs_im
    linarith only [mul_le_mul_of_nonneg_left (norm_add_le c z) hp.le,
      mul_le_mul_of_nonneg_left h₂ hp.le,mul_le_mul_of_nonneg_left h₀ hp.le,
      mul_le_mul_of_nonneg_left h₁ hp.le,mul_le_mul_of_nonneg_left he hp.le]
  have hl := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.atTop_mul_const (show 0 < δ/2 by positivity))).const_mul B
  rw [mul_zero] at hl
  have he : ‖G 0‖ ≤ 0 := by
    refine ge_of_tendsto hl ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    apply Ward.disk_max (X:=fun _ => 1) continuous_const
      (fun z _ _ => by unfold G;fun_prop) _ (show ‖(0:ℂ)‖ ≤ R by simpa using hR.le) (by norm_num)
    intro z _ _ hz
    simpa only [hz.resolve_right one_ne_zero] using! hh z
  simpa [G] using norm_le_zero_iff.mp he

theorem separate {J : ℂ → ℂ} (hd : Differentiable ℂ J) {A b δ : ℝ}
    (ha : 0 ≤ A) (hp : 0 < δ)
    (h : ∀ z : ℂ, ‖J z‖ ≤ A*Real.exp (δ/4*‖z‖-b*z.im-δ*|z.im|)) (c : ℂ) :
    J c = 0 := by
  let F := fun z : ℂ => J z * Complex.exp (-I*b*z)
  have he : F c = 0 := by
    refine rotation (F:=F) (by unfold F;fun_prop) ha hp ?_ c
    intro z
    unfold F
    rw [norm_mul,Complex.norm_exp]
    refine (mul_le_mul_of_nonneg_right (h z) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc,← Real.exp_add,mul_re,mul_re,mul_im]
    simp only [neg_re,neg_im,I_re,I_im,ofReal_re,ofReal_im]
    congr 2
    ring
  exact (mul_eq_zero.mp he).resolve_right (Complex.exp_ne_zero _)

structure Jump (F G : ℂ → ℂ) (α β : ℝ) : Prop where
  ward : ∀ z : ℂ, z.im = 0 → F z - G z = 1
  lower : DifferentiableOn ℂ F Glue.lower
  upper : DifferentiableOn ℂ G Glue.upper
  temper : ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 ≤ A ∧
    (∀ z : ℂ, z.im ≤ 0 → ‖F z-1‖ ≤ A*Real.exp (ε*‖z‖-α*z.im)) ∧
    (∀ z : ℂ, 0 ≤ z.im → ‖G z‖ ≤ A*Real.exp (ε*‖z‖-β*z.im))

theorem constant {F G : ℂ → ℂ} {α β : ℝ} (h : Jump F G α β) (hα : α < β) :
    (∀ z : ℂ, z.im ≤ 0 → F z = 1) ∧ (∀ z : ℂ, 0 ≤ z.im → G z = 0) := by
  let δ := (β-α)/2
  have hp : 0 < δ := by unfold δ;linarith
  obtain ⟨A,ha,hf,hg⟩ := h.temper (δ/4) (by positivity)
  have glued : Differentiable ℂ (fun z => if z.im ≤ 0 then F z-1 else G z) := by
    intro z
    apply Glue.across (f:=fun z => F z-1) (g:=G) (h.lower.sub_const _) h.upper
    refine Eventually.of_forall fun u hu => ?_
    have he := h.ward u hu
    rw [← he]
    abel
  have hz (c : ℂ) : (if c.im ≤ 0 then F c-1 else G c) = 0 := by
    refine separate glued (b:=(α+β)/2) ha hp ?_ c
    intro z
    split
    next hi =>
      rw [abs_of_nonpos hi,show δ/4*‖z‖-(α+β)/2*z.im-δ*(-z.im) = δ/4*‖z‖-α*z.im by unfold δ;ring]
      exact hf z hi
    next hi =>
      have h₁ := (not_le.mp hi).le
      rw [abs_of_nonneg h₁,show δ/4*‖z‖-(α+β)/2*z.im-δ*z.im = δ/4*‖z‖-β*z.im by unfold δ;ring]
      exact hg z h₁
  constructor
  · intro z ht
    simpa only [ite_eq_left ht,sub_eq_zero] using hz z
  · intro z ht
    rcases ht.eq_or_lt with he|hl
    · have h₀ := h.ward z he.symm
      have hh := hz z
      rw [ite_eq_left he.ge,sub_eq_zero] at hh
      rw [hh] at h₀
      exact sub_eq_self.mp h₀
    · simpa only [ite_eq_right hl.not_ge] using hz z

def Inputs (X : Type*) [MeasurableSpace X] (m M : ℝ) : Prop :=
  ∀ τ ρ : ℝ, 0 < τ → 0 < ρ → ρ < (M-3*τ)/2 →
    ∃ (L : Fourier.Slice X τ ((M-3*τ)/2)) (C : ℝ) (N : ℕ) (F G : ℂ → ℂ),
      Jump F G (2*τ) (M-τ) ∧
      (∀ s : ℝ, 1 ≤ s → L.transform s 0 = F (-I*s)) ∧
      (∀ s : ℝ, 1 ≤ s → ∀ z : ℂ, ‖z‖ ≤ ρ → z.im = 0 →
        ‖L.transform s z‖ ≤ C*(1+s)^N * Real.exp (s*(3*τ+(m-√(m^2+z.re^2)))))

theorem packets {X : Type*} [MeasurableSpace X] {m M : ℝ} (h : Inputs X m M) :
    Ward.Packets m M := by
  apply Fourier.packets (X:=X)
  intro τ ρ ht hr hρ
  obtain ⟨L,C,N,F,G,hj,he,hb⟩ := h τ ρ ht hr hρ
  refine ⟨L,C,N,?_,hb⟩
  intro s hs
  rw [he s hs,(constant hj (by linarith)).1 _ (by simp;linarith),norm_one]

theorem threshold {X : Type*} [MeasurableSpace X] {m M : ℝ} (hm : 0 ≤ m) (h : Inputs X m M) :
    M ≤ 2*m := Ward.threshold hm (packets h)

end YMMassGap.Bending.Charge
