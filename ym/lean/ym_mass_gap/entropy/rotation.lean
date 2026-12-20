module

public import ym_mass_gap.master_assembly.su2_schwinger_dyson

/-! A uniform lower bound on local quadratic fluctuations in the Wilson measure.
For each configuration one of the two opposite rotations costs at most one
unit of action. Haar invariance allows both choices to be integrated. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real
open YMMassGap.MasterAssembly.SU2SchwingerDyson
namespace YMMassGap.LinkRotation

variable {L T : ℕ} [NeZero L] [NeZero T]

def loss (b : ℝ) := 1 + 3*(1+6*b)*(2+4*exp 1)

theorem angle {b : ℝ} (hb : 0 ≤ b) :
    ∃ t : ℝ, 6*b*(1-cos t) ≤ 1 ∧ 1 ≤ (1+6*b)*sin t^2 := by
  let d := 1+6*b
  have hd : 1 ≤ d := by unfold d; linarith
  have dp : 0 < d := by linarith
  have p : 0 < 1/d := by positivity
  have q : 1/d ≤ 1 := (div_le_one dp).mpr hd
  refine ⟨arccos (1-1/d),?_⟩
  rw [sin_sq]
  rw [cos_arccos (by linarith) (by linarith)]
  have e : d*(1/d) = 1 := by field_simp
  have f : d*(1/d)^2 = 1/d := by field_simp
  unfold d at *
  constructor <;> linarith

theorem favorable (hL : 2 ≤ L) (hT : 2 ≤ T) {b t : ℝ} (hb : 0 ≤ b)
    (ht : 6*b*(1-cos t) ≤ 1) (e : Link4 L T) (i : Fin 3) (U : Config4 L T) :
    ∃ s ∈ ({t,-t} : Set ℝ), wilsonWeight4 b U ≤
      exp 1 * wilsonWeight4 b (singleLinkMul e (rotPath i s) U) := by
  have q := qdot_sq_le (U e).1 (stapleSum4 U e)
  rw [qnormSq_su2,one_mul] at q
  have ub : qdot (U e).1 (stapleSum4 U e) ≤ 6 := by
    nlinarith [qnormSq_stapleSum4_le U e]
  have cost := mul_le_mul_of_nonneg_left ub
    (mul_nonneg hb (sub_nonneg.mpr (cos_le_one t)))
  obtain ⟨s,hs,hc,hy⟩ : ∃ s ∈ ({t,-t} : Set ℝ), cos s = cos t ∧
      0 ≤ sin s*qdot (imagUnit i * U e).1 (stapleSum4 U e) := by
    rcases le_total 0 (sin t*qdot (imagUnit i * U e).1 (stapleSum4 U e)) with h|h
    · exact ⟨t,by simp,rfl,h⟩
    · exact ⟨-t,by simp,cos_neg _,by rw [sin_neg,neg_mul]; exact neg_nonneg.mpr h⟩
  refine ⟨s,hs,?_⟩
  have wt (V : Config4 L T) : wilsonWeight4 b V = exp (b*wilsonAction4 1 V) := by
    simp [wilsonWeight4,wilsonAction4]
  rw [wt,wt,← exp_add,exp_le_exp,wilsonAction4_singleLinkMul hL hT,
    qdot_rotPath_mul,hc,linkPlaqSum4]
  linarith only [cost,ht,mul_nonneg hb hy]

omit [NeZero L] [NeZero T] in
theorem shift_integral (e : Link4 L T) (h : SU2) (F : Config4 L T → ℝ) :
    ∫ U, F (singleLinkMul e h U) ∂configHaar4 L T = ∫ U, F U ∂configHaar4 L T := by
  simp_rw [← singleLinkMulEquiv_apply]
  exact (measurePreserving_singleLinkMulEquiv e h).integral_comp' F

omit [NeZero L] [NeZero T] in
theorem shift_cont (e : Link4 L T) (h : SU2) : Continuous (singleLinkMul e h) := by
  refine continuous_pi fun k => ?_
  by_cases hk : k = e
  · simp only [singleLinkMul,hk,↓reduceIte]
    exact continuous_const.mul (continuous_apply _)
  · simp only [singleLinkMul,hk,↓reduceIte]
    exact continuous_apply _

theorem direction (hL : 2 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b) (e : Link4 L T)
    (i : Fin 3) {F : Config4 L T → ℝ} (hc : Continuous F) (hp : ∀ U, 0 ≤ F U)
    (quad : ∀ U s, sin s^2*F (singleLinkMul e (imagUnit i) U) ≤
      2*F U + 2*F (singleLinkMul e (rotPath i s) U)) :
    wilsonExpect4 L T b (fun U => F (singleLinkMul e (imagUnit i) U)) ≤
      (1+6*b)*(2+4*exp 1)*wilsonExpect4 L T b F := by
  obtain ⟨t,ht,st⟩ := angle hb
  let μ := configHaar4 L T
  let W := fun U : Config4 L T => wilsonWeight4 b U
  let f := fun U => F U * W U
  let g := fun s U => f (singleLinkMul e (rotPath i s) U)
  have cw : Continuous W := (continuous_wilsonAction4 b).rexp
  have cf : Continuous f := hc.mul cw
  have wp (U) : 0 < W U := exp_pos _
  have gp (s U) : 0 ≤ g s U := mul_nonneg (hp _) (wp _).le
  have ig (s) : Integrable (g s) μ :=
    (cf.comp (shift_cont _ _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ff : Integrable f μ :=
    cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have p : 0 ≤ 1+6*b := by positivity
  have bound : ∫ U, F (singleLinkMul e (imagUnit i) U)*W U ∂μ ≤
      ∫ U, (1+6*b)*(2*f U + (2*exp 1)*(g t U + g (-t) U)) ∂μ := by
    refine integral_mono (((hc.comp (shift_cont _ _)).mul cw).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (((ff.const_mul _).add
      (((ig t).add (ig (-t))).const_mul _)).const_mul _) fun U => ?_
    obtain ⟨s,hs,w⟩ := favorable hL hT hb ht e i U
    have ge : g s U ≤ g t U + g (-t) U := by
      rcases hs with rfl|hs
      · exact le_add_of_nonneg_right (gp _ _)
      · rw [Set.mem_singleton_iff.mp hs]
        exact le_add_of_nonneg_left (gp _ _)
    have m : F (singleLinkMul e (rotPath i s) U) * W U ≤ exp 1 * (g t U + g (-t) U) := by
      refine (mul_le_mul_of_nonneg_left w (hp _)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ge (exp_pos _).le
    have ss : sin s ^ 2 = sin t ^ 2 := by
      rcases hs with rfl|hs
      · rfl
      · rw [Set.mem_singleton_iff.mp hs,sin_neg,neg_sq]
    have a := mul_le_mul_of_nonneg_right (quad U s) (wp U).le
    rw [ss] at a
    have h := mul_le_mul_of_nonneg_right st (mul_nonneg (hp (singleLinkMul e (imagUnit i) U))
      (wp U).le)
    rw [one_mul] at h
    refine h.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ p
    unfold f
    linarith only [a,m]
  have eq (s) : ∫ U, g s U ∂μ = ∫ U, f U ∂μ := shift_integral _ _ f
  have ia : Integrable (fun U => g t U + g (-t) U) μ := (ig t).add (ig (-t))
  rw [integral_const_mul, integral_add (ff.const_mul _) (ia.const_mul _),
    integral_const_mul, integral_const_mul, integral_add (ig t) (ig (-t)), eq, eq] at bound
  unfold wilsonExpect4
  rw [mul_left_comm ((1+6*b)*(2+4*exp 1))]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (wilsonPartition4_pos L T b).le)
  refine bound.trans_eq ?_
  change _ = _ * ∫ U, f U ∂μ
  ring

theorem average (hL : 2 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b) (e : Link4 L T)
    {F G : Config4 L T → ℝ} (hc : Continuous F) (hp : ∀ U, 0 ≤ F U)
    (quad : ∀ i U s, sin s^2*F (singleLinkMul e (imagUnit i) U) ≤
      2*F U + 2*F (singleLinkMul e (rotPath i s) U))
    (trace : ∀ U, F U + ∑ i, F (singleLinkMul e (imagUnit i) U) = G U) :
    wilsonExpect4 L T b G ≤ loss b * wilsonExpect4 L T b F := by
  let f := fun i U => F (singleLinkMul e (imagUnit i) U)
  have cw : Continuous (fun U : Config4 L T => wilsonWeight4 b U) :=
    (continuous_wilsonAction4 b).rexp
  have ig (i) : Integrable (fun U => f i U * wilsonWeight4 b U) (configHaar4 L T) :=
    ((hc.comp (shift_cont _ _)).mul cw).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have eq : wilsonExpect4 L T b G = wilsonExpect4 L T b F +
      ∑ i, wilsonExpect4 L T b (f i) := by
    unfold wilsonExpect4
    have gh (U) : G U * wilsonWeight4 b U = F U * wilsonWeight4 b U +
        ∑ i, f i U * wilsonWeight4 b U := by
      rw [← trace,add_mul,Finset.sum_mul]
    simp_rw [gh]
    have ij : Integrable (fun U => F U * wilsonWeight4 b U) (configHaar4 L T) :=
      (hc.mul cw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add ij (integrable_finsetSum Finset.univ (fun i _ => ig i)),
      integral_finsetSum _ (fun i _ => ig i),mul_add,Finset.mul_sum]
  rw [eq,Fin.sum_univ_three]
  have hi (i) : wilsonExpect4 L T b (f i) ≤ (1+6*b)*(2+4*exp 1)*wilsonExpect4 L T b F :=
    direction hL hT hb e i hc hp (quad i)
  unfold loss
  linarith only [hi 0, hi 1, hi 2]

end YMMassGap.LinkRotation
