module

public import MassGap.Feedback.Circle
public import MassGap.Feedback.Compare

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real MeasureTheory
namespace YMMassGap.Feedback
variable {L T : ℕ} [NeZero L] [NeZero T] {b : ℝ}

def weight (b : ℝ) (e : Link4 L T) :=
  let t := e.1.2.2.2
  if e.2 = 3 then plane (rate b) t + plane (rate b) (finSuccMod t)
  else load b * plane (rate b) t

omit [NeZero L] in
theorem lower (h : Good b) (e : Link4 L T) :
    exp (rate b * dist e.1.2.2.2) ≤ weight b e := by
  have hh : exp (rate b * dist e.1.2.2.2) ≤ plane (rate b) e.1.2.2.2 :=
    le_add_of_nonneg_right (exp_pos _).le
  refine hh.trans ?_
  simp only [weight]
  split
  · exact le_add_of_nonneg_right (plane_pos _ _).le
  · exact le_mul_of_one_le_left (plane_pos _ _).le h.load_ge

omit [NeZero L] in
theorem weight_pos (h : Good b) (e : Link4 L T) : 0 < weight b e :=
  lt_of_lt_of_le (exp_pos _) (lower h e)

def cap (b : ℝ) (R : ℕ) := (load b + 2) * (2 * exp (rate b * ((R+1:ℕ):ℝ)))

theorem cap_pos (hb : Good b) (R : ℕ) : 0 < cap b R :=
  mul_pos (by linarith [hb.load_ge]) (by positivity)

omit [NeZero L] in
theorem upper (h : Good b) {e : Link4 L T} {R : ℕ} (ht : dist e.1.2.2.2 ≤ R) :
    weight b e ≤ cap b R := by
  have hl : 0 ≤ rate b := (gap_pos h.pos).le
  have h₀ := plane_upper hl (Nat.le_succ_of_le ht)
  have h₁ := plane_upper hl ((positions e.1.2.2.2).1.1.trans (Nat.succ_le_succ ht))
  have h₂ : 0 ≤ load b := by linarith [h.load_ge]
  have h₃ := mul_le_mul_of_nonneg_left h₀ h₂
  simp only [weight,cap]
  split
  · linarith only [h₀,h₁,mul_nonneg h₂ (exp_pos (rate b * ((R+1:ℕ):ℝ))).le]
  · linarith only [h₃,exp_pos (rate b * ((R+1:ℕ):ℝ))]

set_option maxHeartbeats 1500000 in
theorem count (b : ℝ) (x : Site4 L T) (μ : Fin 4) :
    let a := plane (rate b) x.2.2.2
    let y := plane (rate b) (finSuccMod x.2.2.2)
    let z := plane (rate b) (finPredMod x.2.2.2)
    (∑ γ : Fin 4, if γ ≠ μ then six (weight b) x μ γ else 0) =
      if μ = 3 then 6*(a+y) + 6*load b*a + 6*load b*y
      else 12*load b*a + load b*(y+z) + 2*(a+y)+2*(z+a) := by
  fin_cases μ <;>
    norm_num [Fin.sum_univ_four,six,weight,stepSite4,backSite4,finSuccMod_finPredMod] <;> ring

theorem harmonic (h : Good b) (e : Link4 L T) :
    ∑ f, wilson4DMatrix (b/4) e f * weight b f ≤ weight b e := by
  rcases e with ⟨x,μ⟩
  refine (row_le (weight b) (fun f => (weight_pos h f).le) h.1.le x μ).trans ?_
  rw [count]
  simp only [weight]
  split
  · exact (h.temporal _ _).le
  · exact h.spatial (recur (gap_pos h.pos).le _)

theorem finite (hb : Good b)
    (A B : Finset (Link4 L T)) {R k : ℕ}
    (ha : ∀ e ∈ A, dist e.1.2.2.2 ≤ R) (hd : ∀ e ∈ B, k ≤ dist e.1.2.2.2)
    {F G : Config4 L T → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    {v : Link4 L T → ℝ} (hF_lip : IsLinkLip F v) (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hG_meas : Measurable G) (hG_bd : ∃ MG : ℝ, ∀ U, |G U| ≤ MG)
    (hG_dep : ∀ U V, (∀ e ∈ B, U e = V e) → G U = G V)
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    |wilsonCov4 L T b F G| ≤
      (∑ e ∈ A, v e) * oscG * cap b R * exp (-rate b*k) := by
  rw [wilsonCov4_eq_gibbsCov]
  let w (e : Link4 L T) := weight b e * exp (-rate b*k)
  have hw (e : Link4 L T) : ∑ f, wilson4DMatrix (b/4) e f * w f ≤ w e := by
    unfold w
    simp_rw [← mul_assoc,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (harmonic hb e) (exp_pos _).le
  have hnt (e : Link4 L T) : 0 ≤ w e :=
    mul_nonneg (weight_pos hb e).le (exp_pos _).le
  have hgt (e : Link4 L T) (he : e ∈ B) : 1 ≤ w e := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (lower hb e)
      (exp_pos (-rate b*k)).le)
    rw [← exp_add]
    apply Real.one_le_exp
    have hu : (k:ℝ) ≤ dist e.1.2.2.2 := by exact_mod_cast hd e he
    have hl : 0 < rate b := gap_pos hb.pos
    nlinarith
  have hs : ∃ r : ℝ, ∀ U : Config4 L T, |wilsonAction4 b U| ≤ r := by
    rw [wilsonAction4_eq_weighted]
    exact bounded_wilsonWeightedAction4 _
  have hv (e : Link4 L T) :
      HasSingleLinkVarBound (wilsonAction4 b) (fun i j => 4 * wilson4DMatrix (b/4) i j) e := by
    simp_rw [Slab.matrix_four]
    rw [wilsonAction4_eq_weighted]
    exact hasSingleLinkVarBound_wilsonWeightedAction4 (fun _ _ => by rw [abs_of_pos hb.1]) e
  have hp := hb.1
  have hu := hb.2
  have he := cov_profile (continuous_wilsonAction4 b).measurable hs B
    (show 0 < 18*b by positivity) (show 18*b < 1 by linarith)
    (wilson4DMatrix_nonneg (show 0 ≤ b/4 by positivity)) (wilson4DMatrix_diag (b/4))
    (fun e _ => (wilson4DMatrix_row_sum_le (show 0 ≤ b/4 by positivity) e).trans
      (by linarith)) (fun e _ => hv e) (fun e _ => hw e) hnt hgt
    hF_meas hF_bd hF_lip hG_meas hG_bd hG_dep hoscG
  have hsum : ∑ e, w e * v e ≤ (cap b R * exp (-rate b*k)) * ∑ e ∈ A, v e := by
    rw [← Finset.sum_subset (Finset.subset_univ A),Finset.mul_sum]
    · refine Finset.sum_le_sum fun e he' => ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (upper hb (ha e he')) (exp_pos _).le) (hF_lip.1 e)
    · intro e _ ha'
      simp [hv_supp e ha']
  have hn := (abs_nonneg _).trans (hoscG (fun _ => 1) (fun _ => 1))
  exact he.trans ((mul_le_mul_of_nonneg_right hsum hn).trans (le_of_eq (by ring)))

end YMMassGap.Feedback
