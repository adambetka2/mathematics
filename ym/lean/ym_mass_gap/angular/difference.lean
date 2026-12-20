module

public import ym_mass_gap.angular.prediction

/-! Exact adjoints of finite differences for the interacting Wilson law.
Each adjoint contains the full change in the six incident faces. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real MeasureTheory Finset
namespace YMMassGap.Angular
open MasterAssembly.SU2SchwingerDyson Holonomy
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G : Config4 L T → ℝ} {e : Link4 L T} {b : ℝ}

variable {g : SU2}

def diff (e : Link4 L T) (g : SU2) (F : Config4 L T → ℝ) (U : Config4 L T) : ℝ :=
  F (singleLinkMul e g U) - F U

def shiftRatio (b : ℝ) (e : Link4 L T) (g : SU2) (U : Config4 L T) : ℝ :=
  exp (wilsonAction4 b (singleLinkMul e g U) - wilsonAction4 b U)

def adj (b : ℝ) (e : Link4 L T) (g : SU2) (F : Config4 L T → ℝ) (U : Config4 L T) : ℝ :=
  shiftRatio b e g⁻¹ U * F (singleLinkMul e g⁻¹ U) - F U

def op (b : ℝ) (e : Link4 L T) (g : SU2) (F : Config4 L T → ℝ) :=
  adj b e g (diff e g F)

def pair (b : ℝ) (F G : Config4 L T → ℝ) : ℝ :=
  wilsonExpect4 L T b (fun U => F U * G U)

omit [NeZero L] [NeZero T] in
lemma diff_obs (e : Link4 L T) (g : SU2) (hf : Observable F) :
    Observable (diff e g F) := (rotated hf e g).sub hf

lemma ratio_obs (b : ℝ) (e : Link4 L T) (g : SU2) : Observable (shiftRatio b e g) := by
  let M := |b| * ((Fintype.card (Site4 L T) * plaqPairs4.card : ℕ) : ℝ)
  have hs : Observable (wilsonAction4 (L:=L) (T:=T) b) :=
    ⟨(continuous_wilsonAction4 b).measurable,M,wilsonAction4_abs_le b⟩
  have hd := (rotated hs e g).sub hs
  obtain ⟨C,hC⟩ := hd.2
  exact ⟨hd.1.exp,exp C,fun U => by
    rw [shiftRatio,abs_of_pos (exp_pos _),exp_le_exp]
    exact (le_abs_self _).trans (hC U)⟩

lemma adj_obs (b : ℝ) (e : Link4 L T) (g : SU2) (hf : Observable F) :
    Observable (adj b e g F) := ((ratio_obs b e g⁻¹).mul (rotated hf e g⁻¹)).sub hf

lemma op_obs (b : ℝ) (e : Link4 L T) (g : SU2) (hf : Observable F) :
    Observable (op b e g F) := adj_obs b e g (diff_obs e g hf)

lemma pair_symm (b : ℝ) (F G : Config4 L T → ℝ) : pair b F G = pair b G F := by
  unfold pair
  congr 1
  funext U
  rw [mul_comm]

lemma pair_sub {H : Config4 L T → ℝ} (b : ℝ) (hf : Observable F)
    (hg : Observable G) (hh : Observable H) :
    pair b (fun U => F U - G U) H = pair b F H - pair b G H := by
  unfold pair
  simp_rw [sub_mul]
  exact expect_sub b (hf.mul hh) (hg.mul hh)

lemma pair_scale (b a : ℝ) (F G : Config4 L T → ℝ) :
    pair b (fun U => a * F U) G = a * pair b F G := by
  unfold pair
  simp_rw [mul_assoc]
  exact Holonomy.expect_mul _ _ _

lemma pair_pos (b : ℝ) (F : Config4 L T → ℝ) : 0 ≤ pair b F F :=
  mul_nonneg (inv_nonneg.mpr (wilsonPartition4_pos L T b).le)
    (integral_nonneg (fun _ => mul_nonneg (mul_self_nonneg _) (exp_pos _).le))

lemma pair_diff (b : ℝ) (e : Link4 L T) (g : SU2) (F : Config4 L T → ℝ) :
    pair b (diff e g F) (diff e g F) = response b e g F := by
  simp only [pair,diff,response,error,sq]

lemma pair_adjoint (b : ℝ) (e : Link4 L T) (g : SU2)
    (hf : Observable F) (hg : Observable G) :
    pair b (adj b e g F) G = pair b F (diff e g G) := by
  have p := (ratio_obs b e g⁻¹).mul (rotated hf e g⁻¹)
  unfold adj diff
  rw [pair_sub b p hf hg,pair_symm b F (fun U => _ - _),pair_sub b (rotated hg e g) hg hf,
      pair_symm b G F]
  congr 1
  unfold pair wilsonExpect4
  congr 1
  let f := fun U => G (singleLinkMul e g U) * F U * wilsonWeight4 b U
  refine Eq.trans ?_ ((measurePreserving_singleLinkMulEquiv e g⁻¹).integral_comp' f)
  apply integral_congr_ae
  filter_upwards with U
  have inv : singleLinkMul e g (singleLinkMul e g⁻¹ U) = U := by
    funext j
    by_cases hj : j = e <;> simp [singleLinkMul,hj]
  have ratio : shiftRatio b e g⁻¹ U * wilsonWeight4 b U =
      wilsonWeight4 b (singleLinkMul e g⁻¹ U) := by
    rw [shiftRatio,wilsonWeight4,← exp_add,sub_add_cancel]; rfl
  simp only [f,singleLinkMulEquiv_apply,inv]
  rw [← ratio]
  ring

lemma pair_op (b : ℝ) (e : Link4 L T) (g : SU2)
    (hf : Observable F) (hg : Observable G) :
    pair b (op b e g F) G = pair b (diff e g F) (diff e g G) :=
  pair_adjoint b e g (diff_obs e g hf) hg

/-- A form of Cauchy with no division by a variance. -/
lemma pair_square (b c : ℝ) (hf : Observable F) (hg : Observable G) :
    2 * c * pair b F G ≤ c^2 * pair b F F + pair b G G := by
  have hc := (Observable.const c).mul hf
  have w := pair_pos b (fun U => c * F U - G U)
  rw [pair_sub b hc hg (hc.sub hg),pair_symm b _ (fun U => _ - _),
    pair_sub b hc hg hc,pair_symm b G (fun U => _ - _),
    pair_sub b hc hg hg,pair_scale,pair_scale,pair_symm b F (fun U => c * F U),
    pair_scale,pair_symm b G (fun U => c * F U),pair_scale] at w
  linarith only [w]

end YMMassGap.Angular
