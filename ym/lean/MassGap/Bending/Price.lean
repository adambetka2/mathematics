module

public import MassGap.Bending.Relative
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Filter Real Set Topology
namespace YMMassGap.Bending.Price

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (Q : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) {f y : H} {p m L : ℝ}

def quotes (f : H) (p : ℝ) := {q : ℝ | ∃ x : H,
  ‖x‖ = 1 ∧ p ≤ ⟪f,x⟫^2 ∧ Q x x = q}

def price (f : H) (p : ℝ) := sInf (quotes Q f p)

structure Bottom (m : ℝ) : Prop where
  low : ∀ x : H, ‖x‖ = 1 → m ≤ Q x x
  sharp : ∀ c, m < c → ∃ x : H, ‖x‖ = 1 ∧ Q x x < c

variable {Q}

theorem self (hf : ‖f‖ = 1) (hp : p ≤ 1) : Q f f ∈ quotes Q f p := by
  refine ⟨f,hf,?_,rfl⟩
  simpa [real_inner_self_eq_norm_sq,hf]

theorem test (hm : Bottom Q m) (hf : ‖f‖ = 1) (hx : p ≤ ⟪y,f⟫^2) :
    price Q y p ≤ Q f f := by
  refine csInf_le ⟨m,?_⟩ ⟨f,hf,hx,rfl⟩
  rintro _ ⟨x,hh,_,rfl⟩
  exact hm.low x hh

theorem cone (hm : Bottom Q m) (hx : p*‖y‖^2 ≤ ⟪f,y⟫^2) :
    price Q f p * ‖y‖^2 ≤ Q y y := by
  by_cases h : y = 0
  · simp [h]
  have hy := norm_pos_iff.mpr h
  have hn : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hy.ne']
  have hu : p ≤ ⟪f,‖y‖⁻¹ • y⟫^2 := by
    rw [real_inner_smul_right,mul_pow,inv_pow,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    exact hx
  have hh := test hm hn hu
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at hh
  rw [← mul_assoc,← sq,inv_pow,← div_eq_inv_mul,le_div_iff₀ (by positivity)] at hh
  exact hh

theorem roots {a : ℝ} (hu : p < 1) (ha : a^2 < p) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ r*s*(1-p) = p-a^2 ∧
      p * (1+2*r*a+r^2) = (a+r)^2 ∧
      p * (1-2*s*a+s^2) = (a-s)^2 := by
  let d := √(p*(1-a^2)/(1-p))
  have hd : d^2*(1-p) = p*(1-a^2) := by
    unfold d
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg ((sq_nonneg _).trans ha.le)
      (by linarith)) (by linarith)),div_mul_cancel₀ _ (by linarith)]
  have he : a^2 < d^2 := by
    apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hu.le)
    linarith only [hd,ha]
  have hg : |a| < d := (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by rwa [sq_abs])
  exact ⟨d-a,d+a,by linarith [(abs_lt.mp hg).2],by linarith [(abs_lt.mp hg).1],
    by linarith only [hd],by linarith only [hd],by linarith only [hd]⟩

theorem shift (hm : Bottom Q m) (hf : ‖f‖ = 1) (hy : ‖y‖ = 1) {r : ℝ}
    (h : p * (1+2*r*⟪f,y⟫+r^2) = (⟪f,y⟫+r)^2) :
    price Q f p * (1+2*r*⟪f,y⟫+r^2) ≤ Q y y+r*(Q y f+Q f y)+r^2*Q f f := by
  have hh : ‖y+r • f‖^2 = 1+2*r*⟪f,y⟫+r^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm y f,norm_smul,
      Real.norm_eq_abs,mul_pow, sq_abs,hf,hy];ring
  have hs : p*‖y+r • f‖^2 ≤ ⟪f,y+r • f⟫^2 := by
    rw [hh,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hf,
      one_pow,mul_one,h]
  have hn := cone hm hs
  rw [hh] at hn
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at hn
  linarith only [hn]

theorem mix (hm : Bottom Q m) (hf : ‖f‖ = 1) (hy : ‖y‖ = 1)
    (hp : 0 ≤ p) (hu : p < 1) :
    price Q f p ≤ p*Q f f+(1-p)*Q y y := by
  let a := ⟪f,y⟫
  let P := price Q f p
  have hf' : P ≤ Q f f := test hm hf (by simpa [real_inner_self_eq_norm_sq,hf] using hu.le)
  rcases le_or_gt p (a^2) with h|h
  · have hy' : P ≤ Q y y := test hm hy h
    linarith only [mul_le_mul_of_nonneg_left hf' hp,
      mul_le_mul_of_nonneg_left hy' (sub_nonneg.mpr hu.le)]
  obtain ⟨r,s,hr,hs,he,h₁,h₂⟩ := roots hu h
  have ha := shift hm hf hy h₁
  have hb := shift hm hf hy (r:=-s) (p:=p) (by unfold a at h₂;linarith only [h₂])
  have hw : P*(1+r*s) ≤ Q y y+r*s*Q f f := by
    apply le_of_mul_le_mul_left _ (add_pos hr hs)
    unfold P
    linarith only [mul_le_mul_of_nonneg_left ha hs.le,mul_le_mul_of_nonneg_left hb hr.le]
  have hh := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hu.le)
  change P ≤ _
  linarith only [hh,congrArg (fun z => z*P) he,congrArg (fun z => z*Q f f) he,
    mul_le_mul_of_nonneg_left hf' (sq_nonneg a)]

theorem ceiling (hm : Bottom Q m) (hf : ‖f‖ = 1) (hp : 0 ≤ p) (hu : p < 1) :
    price Q f p ≤ p*Q f f+(1-p)*m := by
  by_contra! h
  have hd := sub_pos.mpr hu
  obtain ⟨y,hy,h₀⟩ := hm.sharp ((price Q f p-p*Q f f)/(1-p)) (by
    rw [lt_div_iff₀ hd];linarith)
  rw [lt_div_iff₀ hd] at h₀
  linarith only [h₀,mix hm hf hy hp hu]

theorem finite_gap (hm : Bottom Q m) (hf : ‖f‖ = 1) (hp : 0 ≤ p) (hu : p < 1)
    (hl : ∀ x : H, ‖x‖ = 1 → p ≤ ⟪f,x⟫^2 → p * Q f f+(1-p)*L ≤ Q x x) : L ≤ m := by
  have hb : p*Q f f+(1-p)*L ≤ price Q f p := by
    refine le_csInf ⟨_,self hf hu.le⟩ ?_
    rintro _ ⟨x,hx,h,rfl⟩
    exact hl x hx h
  exact le_of_mul_le_mul_left (le_of_add_le_add_left
    (hb.trans (ceiling hm hf hp hu))) (sub_pos.mpr hu)

structure Sector (Q : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (f : H) (m g : ℝ) : Prop where
  le : m ≤ g
  split : ∀ x, ∃ z w : H,
    ‖x‖^2 = ‖z‖^2+‖w‖^2 ∧ ⟪f,x⟫ = ⟪f,z⟫ ∧
    g*‖z‖^2 ≤ Q z z ∧ m*‖w‖^2 ≤ Q w w ∧ Q x x = Q z z+Q w w

variable {g : ℝ} {S : Spectrum} {F : ℝ → H}

theorem floor (hf : ‖f‖ = 1) (hs : Sector Q f m g) (hu : p ≤ 1) :
    p*g+(1-p)*m ≤ price Q f p := by
  refine le_csInf ⟨_,self hf hu⟩ ?_
  rintro _ ⟨x,hx,h,rfl⟩
  obtain ⟨z,w,he,ha,h₁,h₂,h₃⟩ := hs.split x
  rw [ha,← sq_abs] at h
  rw [hx,one_pow] at he
  have hb := abs_real_inner_le_norm f z
  rw [hf,one_mul] at hb
  have hh := h.trans (pow_le_pow_left₀ (abs_nonneg _) hb 2)
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hs.le),
    congrArg (fun y => m*y) he]

structure Cooled (S : Spectrum) (Q : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (F : ℝ → H) (m : ℝ) : Prop where
  bottom : Bottom Q m
  unit : ∀ t, S.cut < t → ‖F t‖ = 1
  energy : ∀ t, S.cut < t → Q (F t) (F t) = S.M t
  support : ∀ t, S.cut < t → Sector Q (F t) m S.edge

theorem limit (h : Cooled S Q F m) (hp : 0 ≤ p) (hu : p < 1) :
    Tendsto (fun t => price Q (F t) p) atTop (𝓝 (p*S.edge+(1-p)*m)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((S.mean_limit.const_mul p).add_const ((1-p)*m)) ?_ ?_
  · filter_upwards [eventually_gt_atTop S.cut] with t ht using floor (h.unit t ht) (h.support t ht) hu.le
  · filter_upwards [eventually_gt_atTop S.cut] with t ht
    simpa only [h.energy t ht] using ceiling h.bottom (h.unit t ht) hp hu

theorem recover (h : Cooled S Q F m) (hp : 0 ≤ p) (hu : p < 1) :
    Tendsto (fun t => (price Q (F t) p-p*S.M t)/(1-p)) atTop (𝓝 m) := by
  have hh := ((limit h hp hu).sub (S.mean_limit.const_mul p)).div_const (1-p)
  rwa [add_sub_cancel_left,mul_div_cancel_left₀ _ (sub_pos.mpr hu).ne'] at hh

theorem ward (h : Cooled S Q F m) (hm : 0 ≤ m) (hw : Ward.Packets m S.edge)
    (hp : 0 ≤ p) (hu : p < 1)
    (hl : ∃ᶠ t in atTop, L ≤ price Q (F t) p) :
    L/(1+p) ≤ m := by
  have he := ge_of_tendsto_of_frequently (limit h hp hu) hl
  rw [div_le_iff₀ (by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_left (Ward.threshold hm hw) hp]

end YMMassGap.Bending.Price
