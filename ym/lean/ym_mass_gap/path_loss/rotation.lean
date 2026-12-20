module

public import ym_mass_gap.angular.faces

/-! A symmetric rotation with a controlled second moment. Only the six incident
plaquettes occur in the pointwise estimate, even in a dense cut. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real MeasureTheory Finset
namespace YMMassGap.PathLoss
open MasterAssembly.SU2SchwingerDyson Holonomy Angular
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G H : Config4 L T → ℝ} {e j : Link4 L T} {b : ℝ}


lemma unit_cost (e : Link4 L T) (t : ℝ) (U : Config4 L T) :
    qdot (rotPath 0 t * U e).1 (stapleSum4 U e) ≤ 6 := by
  have p := qdot_sq_le (rotPath 0 t * U e).1 (stapleSum4 U e)
  rw [qnormSq_su2,one_mul] at p
  nlinarith only [p,qnormSq_stapleSum4_le U e,
    sq_nonneg (qdot (rotPath 0 t * U e).1 (stapleSum4 U e) - 6)]

/-- Use the rotation through twice the angle to absorb the linear part of
the change in the action. Its density ratio has mean one. -/
theorem density_square (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b) (e : Link4 L T)
    {t : ℝ} (ht : 12*b*(1-cos t) ≤ 1) (U : Config4 L T) :
    shiftRatio b e (rotPath 0 t) U ^ 2 ≤
      3 * shiftRatio b e (rotPath 0 (2*t)) U := by
  have act (V : Config4 L T) : wilsonAction4 b V = b * wilsonAction4 1 V := by
    simp [wilsonAction4]
  unfold shiftRatio
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (by linarith only [exp_one_lt_d9] : exp 1 ≤ 3) (exp_pos _).le)
  rw [sq,← exp_add,← exp_add,exp_le_exp]
  simp only [act,wilsonAction4_singleLinkMul hL hT,linkPlaqSum4,qdot_rotPath_mul,
    cos_two_mul,sin_two_mul]
  have p := mul_le_mul_of_nonneg_left (unit_cost e t U)
    (mul_nonneg hb (sub_nonneg.mpr (cos_le_one t)))
  rw [qdot_rotPath_mul] at p
  linarith only [ht,p]

lemma reverse (t : ℝ) : (rotPath 0 t)⁻¹ = rotPath 0 (-t) := by
  apply Subtype.ext
  funext k
  change SU2.qconj (rotPath 0 t).1 k = (rotPath 0 (-t)).1 k
  fin_cases k <;> simp [rotPath,SU2.qconj]

def weighted (b : ℝ) (e : Link4 L T) (t : ℝ) (G : Config4 L T → ℝ) (U : Config4 L T) :=
  shiftRatio b e (rotPath 0 t) U * G U

lemma weight_obs (b : ℝ) (e : Link4 L T) (t : ℝ) (hg : Observable G) :
    Observable (weighted b e t G) := (ratio_obs b e _).mul hg

theorem swap (b : ℝ) (t : ℝ) (hg : Observable G) (out : Blind e G) (hf : Observable F) :
    pair b (weighted b e t G) F =
      pair b G (fun U => F (singleLinkMul e (rotPath 0 (-t)) U)) := by
  have eq : adj b e (rotPath 0 (-t)) G = fun U => weighted b e t G U - G U := by
    funext U
    rw [adj,out,reverse,neg_neg,weighted]
  have p := pair_adjoint b e (rotPath 0 (-t)) hg hf
  rw [eq,pair_sub b (weight_obs b e t hg) hg hf,pair_symm b G (diff _ _ _)] at p
  unfold diff at p
  rw [pair_sub b (rotated hf e _) hf hg,pair_symm b F G,pair_symm b (fun U => F (singleLinkMul e (rotPath 0 (-t)) U)) G] at p
  linarith only [p]

lemma weight_square (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b)
    {t : ℝ} (ht : 12*b*(1-cos t) ≤ 1) (hg : Observable G) (out : Blind e G) :
    pair b (weighted b e t G) (weighted b e t G) ≤ 3 * pair b G G := by
  have w := weight_obs b e t hg
  have p := mono_exp b (w.mul w) ((Observable.const 3).mul ((weight_obs b e (2*t) hg).mul hg))
    (fun U => by
      unfold weighted
      linarith only [mul_le_mul_of_nonneg_right (density_square hL hT hb e ht U) (sq_nonneg (G U))])
  rw [Holonomy.expect_mul] at p
  have q := swap b (2*t) hg out hg
  rw [show (fun U => G (singleLinkMul e (rotPath 0 (-(2*t))) U)) = G from funext (out _)] at q
  exact p.trans_eq (congrArg (fun z => 3*z) q)

def hit (e : Link4 L T) (t : ℝ) (F : Config4 L T → ℝ) (U : Config4 L T) :=
  2*F U - F (singleLinkMul e (rotPath 0 t) U) - F (singleLinkMul e (rotPath 0 (-t)) U)

def score (b : ℝ) (e : Link4 L T) (t : ℝ) (G : Config4 L T → ℝ) (U : Config4 L T) :=
  2*G U - weighted b e (-t) G U - weighted b e t G U

omit [NeZero L] [NeZero T] in
lemma hit_obs (e : Link4 L T) (t : ℝ) (hf : Observable F) : Observable (hit e t F) :=
  (((Observable.const 2).mul hf).sub (rotated hf e _)).sub (rotated hf e _)

lemma score_obs (b : ℝ) (e : Link4 L T) (t : ℝ) (hg : Observable G) :
    Observable (score b e t G) :=
  (((Observable.const 2).mul hg).sub (weight_obs b e _ hg)).sub (weight_obs b e _ hg)

theorem score_pair (b t : ℝ) (hf : Observable F) (hg : Observable G) (out : Blind e G) :
    pair b (score b e t G) F = pair b (hit e t F) G := by
  have hw := weight_obs b e (-t) hg
  have hr := rotated hf e (rotPath 0 t)
  unfold score hit
  rw [pair_sub b (((Observable.const 2).mul hg).sub hw) (weight_obs b e _ hg) hf,
    pair_sub b ((Observable.const 2).mul hg) hw hf,
    pair_sub b (((Observable.const 2).mul hf).sub hr) (rotated hf e _) hg,
    pair_sub b ((Observable.const 2).mul hf) hr hg,
    pair_scale,pair_scale,swap b _ hg out hf,swap b _ hg out hf,neg_neg]
  simp only [pair_symm b G]

theorem score_square (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b)
    {t : ℝ} (ht : 12*b*(1-cos t) ≤ 1) (hg : Observable G) (out : Blind e G) :
    pair b (score b e t G) (score b e t G) ≤ 8 * pair b G G := by
  have p := weight_square hL hT hb ht hg out
  have q := weight_square hL hT hb (t:=-t) (by rwa [cos_neg]) hg out
  have w (x : ℝ) : pair b (weighted b e x G) G = pair b G G := by
    rw [swap b x hg out hg]
    congr 1
    exact funext (out _)
  let X := weighted b e (-t) G
  let Y := weighted b e t G
  have hx : Observable X := weight_obs _ _ _ hg
  have hy : Observable Y := weight_obs _ _ _ hg
  have aux := pair_square b 1 hx hy
  have a : pair b X G = pair b G G := w _
  have c : pair b Y G = pair b G G := w _
  change pair b X X ≤ _ at q
  change pair b Y Y ≤ _ at p
  change pair b (fun U => 2 * G U - X U - Y U) (fun U => 2 * G U - X U - Y U) ≤ _
  have k := (Observable.const 2).mul hg
  have s := (k.sub hx).sub hy
  rw [pair_sub b (k.sub hx) hy s,pair_sub b k hx s,pair_scale]
  rw [pair_symm b G _,pair_symm b X (fun U => _ - _),pair_symm b Y (fun U => _ - _)]
  rw [pair_sub b (k.sub hx) hy hg,pair_sub b k hx hg,pair_scale,
      pair_sub b (k.sub hx) hy hx,pair_sub b k hx hx,pair_scale,
      pair_sub b (k.sub hx) hy hy,pair_sub b k hx hy,pair_scale,
      pair_symm b G X,pair_symm b G Y,pair_symm b Y X]
  linarith only [p,q,aux,a,c]

end YMMassGap.PathLoss
