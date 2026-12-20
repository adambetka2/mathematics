module

public import ym_mass_gap.angular.difference

/-! Rotations based at links with disjoint incident face sets commute even
after taking the weighted adjoint. This allows many-link estimates. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real MeasureTheory Finset
namespace YMMassGap.Angular
open MasterAssembly.SU2SchwingerDyson Holonomy
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G : Config4 L T → ℝ} {e : Link4 L T} {b : ℝ}

variable {j : Link4 L T} {g h : SU2} {s : Finset (Link4 L T)}

/-- No rotation at a different selected link changes the staple. -/
def Separate (s : Finset (Link4 L T)) : Prop :=
  ∀ e ∈ s, ∀ j ∈ s, e ≠ j → ∀ g U, stapleSum4 (singleLinkMul e g U) j = stapleSum4 U j

lemma Separate.subset {r : Finset (Link4 L T)} (hs : Separate s) (h : r ⊆ s) :
    Separate r := fun e he j hj => hs e (h he) j (h hj)

omit [NeZero L] [NeZero T] in
lemma commute (ne : e ≠ j) (g h : SU2) (U : Config4 L T) :
    singleLinkMul e g (singleLinkMul j h U) = singleLinkMul j h (singleLinkMul e g U) := by
  funext k
  by_cases hk : k = e
  · simp [singleLinkMul,hk,ne]
  · simp [singleLinkMul,hk]

lemma Separate.ratio (hs : Separate s) (hL : 2 ≤ L) (hT : 2 ≤ T) (b : ℝ)
    (he : e ∈ s) (hj : j ∈ s) (ne : e ≠ j) (g h : SU2) (U : Config4 L T) :
    shiftRatio b j h (singleLinkMul e g U) = shiftRatio b j h U := by
  have act (V : Config4 L T) : wilsonAction4 b V = b * wilsonAction4 1 V := by
    simp [wilsonAction4]
  have atj : singleLinkMul e g U j = U j := by simp [singleLinkMul,Ne.symm ne]
  unfold shiftRatio
  simp only [act, wilsonAction4_singleLinkMul hL hT j h, linkPlaqSum4,atj,hs e he j hj ne g U]
  congr 1
  ring

lemma Separate.exchange (hs : Separate s) (hL : 2 ≤ L) (hT : 2 ≤ T) (b : ℝ)
    (he : e ∈ s) (hj : j ∈ s) (ne : e ≠ j) (g h : SU2) (F : Config4 L T → ℝ) :
    diff e g (op b j h F) = op b j h (diff e g F) := by
  funext U
  have a : ∀ V : Config4 L T, singleLinkMul j h (singleLinkMul j h⁻¹ V) = V := by
    intro V
    funext k
    by_cases hk : k = j <;> simp [singleLinkMul,hk]
  simp only [diff,op,adj,hs.ratio hL hT b he hj ne g h⁻¹ U,a]
  rw [commute ne g h U,commute ne g h⁻¹ U]
  ring

/-- The cross term is a nonnegative mixed second difference. -/
lemma Separate.cross (hs : Separate s) (hL : 2 ≤ L) (hT : 2 ≤ T) (b : ℝ)
    (he : e ∈ s) (hj : j ∈ s) (ne : e ≠ j) (g h : SU2) (hf : Observable F) :
    pair b (op b e g F) (op b j h F) = response b j h (diff e g F) := by
  rw [pair_op b e g hf (op_obs b j h hf), hs.exchange hL hT b he hj ne, pair_symm,
    pair_op b j h (diff_obs e g hf) (diff_obs e g hf),pair_diff]

/-- Diagonal estimate, uniform in the volume. -/
lemma diagonal (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b) (e : Link4 L T)
    (g : SU2) {a : ℝ} (ha : 0 ≤ a) (hc : 2 * (1 - SU2.normTrace g) ≤ a^2)
    (hf : Observable F) :
    pair b (op b e g F) (op b e g F) ≤ (4 * exp (6*a*b)) * response b e g F := by
  let c := 4 * exp (6*a*b)
  have cp : 0 < c := by unfold c; positivity
  let A := op b e g F
  have hh : Observable A := op_obs b e g hf
  have h0 : error b A (fun _ => 0) = pair b A A := by simp [error,pair,sq]
  have h1 := local_response hL hT hb g ha hc hh (.const 0) (e:=e) (fun _ _ => rfl)
  rw [h0] at h1
  have h2 : response b e g A ≤ c * pair b A A := by
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (pair_pos _ _))
    unfold c
    linarith only [one_le_exp (show 0 ≤ 6*a*b by positivity)]
  have t := pair_square b c (diff_obs e g hf) (diff_obs e g hh)
  rw [← pair_op b e g hf hh,pair_diff,pair_diff] at t
  change 2*c*pair b A A ≤ c^2 * response b e g F + response b e g A at t
  change pair b A A ≤ c * response b e g F
  apply le_of_mul_le_mul_left _ cp
  linarith only [t,h2]

end YMMassGap.Angular
