module

public import MassGap.Bending.Boxes

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Filter Real
namespace YMMassGap.Bending.Slabs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Cuts (y p q : H) : Prop where
  near : ‖p‖^2 + ‖y-p‖^2 = ‖y‖^2
  far : ‖q‖^2 + ‖y-q‖^2 = ‖y‖^2

variable {y p q v z : H} {θ w η : ℝ}

theorem dual (C : Cuts y p q) (hv : ‖v‖ = 1) (hz : ‖z‖ = 1)
    (hp : ⟪p,z⟫ = 0) (hq : ⟪y-q,v⟫ = 0) :
    ⟪y,v⟫^2 + ⟪y,z⟫^2 - ‖y‖^2 ≤ ‖q‖^2 - ‖p‖^2 := by
  have hh (a b : H) (h : ‖b‖ = 1) : ⟪a,b⟫^2 ≤ ‖a‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [h] using abs_real_inner_le_norm a b) _
  have hn := hh (y-p) z hz
  rw [inner_sub_left,hp,sub_zero] at hn
  rw [inner_sub_left,sub_eq_zero] at hq
  rw [hq]
  linarith only [hn,hh q v hv,C.near]

theorem inversion (y : H) (hv : ‖v‖ = 1) :
    ‖y-‖y‖^2 • v‖ = ‖y‖*‖y-v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [norm_sub_sq_real,mul_pow,norm_sub_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),hv]
  ring

theorem near_lower (hv : ‖v‖ = 1) (hz : ‖z‖ = 1)
    (hw : 0 ≤ w) (hc : w ≤ ⟪v,z⟫) (he : ‖y-v‖ ≤ θ*w) (hθ : θ ≤ 1) :
    (1-θ)*w*‖y‖ ≤ ⟪y,z⟫ := by
  rcases le_total ‖y‖ 1 with h|h
  · have hh := real_inner_le_norm (v-y) z
    rw [inner_sub_left,hz,mul_one,norm_sub_rev] at hh
    linarith only [hc,hh,he,mul_le_mul_of_nonneg_left h (mul_nonneg (sub_nonneg.mpr hθ) hw)]
  · have hh := real_inner_le_norm (‖y‖^2 • v-y) z
    rw [inner_sub_left,real_inner_smul_left,hz,mul_one,norm_sub_rev,inversion y hv] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left he (norm_nonneg y),
      mul_le_mul_of_nonneg_left hc (sq_nonneg ‖y‖),
      mul_le_mul_of_nonneg_left h (mul_nonneg hw (norm_nonneg y))]

theorem far_upper (hv : ‖v‖ = 1) (hq : ⟪y-q,v⟫ = 0)
    (hq' : ⟪y-q,q⟫ = 0) (he : ‖y-v‖ ≤ θ*w) :
    ‖y-q‖ ≤ ‖y‖*(θ*w) := by
  have hl : ‖y-q‖^2 ≤ ‖y-‖y‖^2 • v‖^2 := by
    rw [show y-‖y‖^2 • v = y-q+(q-‖y‖^2 • v) by abel,norm_add_sq_real,
      inner_sub_right,real_inner_smul_right,hq,hq']
    linarith only [sq_nonneg ‖q-‖y‖^2 • v‖]
  rw [inversion y hv] at hl
  have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hl
  exact h.trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))

theorem contraction (C : Cuts y p q) (hv : ‖v‖ = 1) (hz : ‖z‖ = 1)
    (hp : ⟪p,z⟫ = 0) (hq : ⟪y-q,v⟫ = 0) (hq' : ⟪y-q,q⟫ = 0)
    (hθ : θ ≤ 1/2) (hη : 0 ≤ η) (hw : η ≤ w) (hc : w ≤ ⟪v,z⟫)
    (he : ‖y-v‖ ≤ θ*w) :
    ‖p‖^2 ≤ (1-(1-2*θ)*η^2)*‖q‖^2 := by
  have tw := hη.trans hw
  have tn : 0 ≤ 1-θ := by linarith
  have hn := near_lower hv hz tw hc he (by linarith)
  have h := real_inner_le_norm (y-p) z
  rw [inner_sub_left,hp,sub_zero,hz,mul_one] at h
  have hl := pow_le_pow_left₀ (show 0 ≤ (1-θ)*w*‖y‖ by positivity) (hn.trans h) 2
  have hu := pow_le_pow_left₀ (norm_nonneg _) (far_upper hv hq hq' he) 2
  have hh : η^2*‖q‖^2 ≤ w^2*‖y‖^2 := mul_le_mul (pow_le_pow_left₀ hη hw 2)
    (by linarith only [C.far,sq_nonneg ‖y-q‖]) (sq_nonneg _) (sq_nonneg _)
  linarith only [hl,hu,C.near,C.far,mul_le_mul_of_nonneg_left hh (show 0 ≤ 1-2*θ by linarith)]

theorem witnesses (C : Cuts y p q) (hv : ‖v‖ = 1) (hz : ‖z‖ = 1)
    (hp : ⟪p,z⟫ = 0) (hq : ⟪y-q,v⟫ = 0)
    {G R : H} (hvG : ⟪G,v⟫ = ⟪y,v⟫) (hzG : ⟪G,z⟫ = ⟪y,z⟫)
    (hr : ‖y‖ ≤ ‖G-R‖) {δ : ℝ} (hd : 0 ≤ δ)
    (he : (1+δ)*‖G-R‖^2 ≤ ⟪G,v⟫^2 + ⟪G,z⟫^2) :
    ‖p‖^2 ≤ (1-δ)*‖q‖^2 := by
  rw [hvG,hzG] at he
  have hh := pow_le_pow_left₀ (norm_nonneg _) hr 2
  have hl : ‖q‖^2 ≤ ‖G-R‖^2 := by linarith only [C.far,hh,sq_nonneg ‖y-q‖]
  linarith only [hh,he,dual C hv hz hp hq,mul_le_mul_of_nonneg_left hl hd]

structure Trial (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (θ η A B : ℝ) where
  y : H
  p : H
  q : H
  v : H
  z : H
  c : ℝ
  w : ℝ
  hc : 0 < c
  Aeq : A = c*‖q‖^2
  Beq : B = c*‖p‖^2
  cuts : Cuts y p q
  unitV : ‖v‖ = 1
  unitZ : ‖z‖ = 1
  orthP : ⟪p,z⟫ = 0
  orthV : ⟪y-q,v⟫ = 0
  orthQ : ⟪y-q,q⟫ = 0
  low : η ≤ w
  test : w ≤ ⟪v,z⟫
  error : ‖y-v‖ ≤ θ*w

theorem physical {S : Spectrum} {C : ℕ → ℕ → ℝ} {N : ℕ → ℕ} {t₀ Δ m : ℝ}
    (hm : 0 ≤ m) (hw : Ward.Packets m S.edge) (M : Boxes.Match S C N t₀ Δ)
    (hθ : θ < 1/2) (hη : 0 < η) (hpos : 0 < 1-(1-2*θ)*η^2)
    (h : ∀ᶠ i in atTop, Nonempty (Trial H θ η (C i (N i-1)) (C i (N i)))) :
    -log (1-(1-2*θ)*η^2)/(2*Δ) ≤ m := by
  apply Boxes.mass hm hw M.step
  apply Boxes.one_step M hpos.le
  filter_upwards [h] with i hi
  obtain ⟨T⟩ := hi
  simp only [T.Aeq,T.Beq]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (contraction T.cuts T.unitV T.unitZ T.orthP T.orthV T.orthQ
    hθ.le hη.le T.low T.test T.error) T.hc.le

end YMMassGap.Bending.Slabs
