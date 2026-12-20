import ShiftPadded

/-!
# The reflected diagonal controls every mixed pair

Move the two words separately in space and time, then use translation
invariance to put the entire displacement on the second word.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate

namespace YMMassGap.Shift.OpenAI.TubeWave

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {m n : ℕ} (P : PhaseSource T χ H A)

def postpone (h e : Fin n → ℝ) (t : ℝ) (i : Fin n) := h i + e i*t

theorem postpone_strict {h e : Fin n → ℝ} (hh : StrictMono h) (he : Monotone e)
    {t : ℝ} (ht : 0 ≤ t) : StrictMono (postpone h e t) :=
  fun _ _ ij => add_lt_add_of_lt_of_le (hh ij) (mul_le_mul_of_nonneg_right (he ij.le) ht)

theorem step_l (i : Fin m) : step m n (i.castAdd n) = 0 := by
  rw [step,Fin.val_castAdd,ite_eq_left i.isLt]

theorem step_r (j : Fin n) : step m n (Fin.natAdd m j) = 1 := by
  rw [step,ite_eq_right (by simp)]

theorem space_add (a b : ℝ) : space (a+b) = space a + space b := by
  ext i
  simp [space]
  split <;> simp

theorem space_zero : space 0 = 0 := by ext i; simp [space]

theorem jump_zero (e : Fin n → ℝ) (x : Points n) : jump e x 0 = x := by
  have h : carry e 0 = 0 := by ext i; simp [carry]
  rw [jump,space_zero,h,add_zero]

namespace Block

variable (U V : Block T)

def move (t s : ℝ) : Block T where
  n := U.n
  v := U.v
  x := U.x + together (space s)
  flat := by
    intro i
    change time (U.x i + space s) = 0
    simp [time,space,show timeAxis ≠ 0 by decide,show U.x i timeAxis = 0 from U.flat i]
  h := raise U.h (max t 0)
  pos := fun i => add_pos_of_pos_of_nonneg (U.pos i) (le_max_right _ _)
  ordered := raise_strict U.ordered _

def later (t : ℝ) := postpone (U.heights V) (step U.n V.n) t

theorem later_strict {t : ℝ} (ht : 0 ≤ t) : StrictMono (U.later V t) :=
  postpone_strict (U.height_ordered V) (step_mono _ _) ht

theorem move_time {r u : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (s t : ℝ) :
    (U.move r s).heights (V.move u t) = raise (U.later V (r+u)) (-r) := by
  apply funext
  intro (i : Fin (U.n+V.n))
  change Fin.append (fun j : Fin U.n => -raise U.h (max r 0) j.rev)
    (raise V.h (max u 0)) i = _
  induction i using Fin.addCases <;>
    simp only [later,heights,raise,postpone,Fin.append_left,Fin.append_right,
      max_eq_left hr,max_eq_left hu,step_l,step_r] <;> ring

theorem move_space (r u s t : ℝ) :
    (U.move r s).points (V.move u t) =
      jump (step U.n V.n) (U.points V) (t-s) + together (space s) := by
  apply PiLp.ext
  intro (i : Fin (U.n+V.n))
  change Fin.append (fun j : Fin U.n => U.x j.rev + space s)
    (fun j : Fin V.n => V.x j + space t) i =
    Fin.append (fun j : Fin U.n => U.x j.rev) V.x.ofLp i + step U.n V.n i • space (t-s) + space s
  induction i using Fin.addCases
  · rw [Fin.append_left,Fin.append_left,step_l,zero_smul,add_zero]
  · rw [Fin.append_right,Fin.append_right,step_r,one_smul,add_assoc,← space_add,sub_add_cancel]

theorem moved_kernel {r u : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (s t : ℝ) :
    kernel P (U.move r s) (V.move u t) =
    center P (U.labels V) (U.later V (r+u)) (jump (step U.n V.n) (U.points V) (t-s)) := by
  change center P (U.labels V) ((U.move r s).heights (V.move u t))
    ((U.move r s).points (V.move u t)) = _
  rw [move_time U V hr hu,move_space]
  exact center_invariant P _ (U.later_strict V (add_nonneg hr hu)) _ _ _

def difference (A : WightmanTheory H T.labels) (r : ℝ) :=
  (U.move r 1).boundary A - (U.move r 0).boundary A

def mixed (t : ℝ) :=
  contrast (step U.n V.n) (center P (U.labels V) (U.later V t)) (U.points V)

def diag (t : ℝ) := (mixed P U U t).re

theorem diff_gram {r u : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) :
    Wave.Gram (U.difference A r) (V.difference A u) (mixed P U V (r+u)) := by
  have g (a b) := gram P (U.move r a) (V.move u b)
  have w := ((g 1 1).sub_right (g 1 0)).sub_left ((g 0 1).sub_right (g 0 0))
  simp only [moved_kernel P U V hr hu,sub_self,zero_sub,sub_zero,jump_zero] at w
  unfold mixed contrast difference
  convert w using 1
  abel

theorem diff_half {t : ℝ} (ht : 0 ≤ t) :
    Wave.Gram (U.difference A (t/2)) (V.difference A (t/2)) (mixed P U V t) := by
  simpa only [add_halves] using diff_gram P U V (show 0 ≤ t/2 by positivity) (show 0 ≤ t/2 by positivity)

theorem diag_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ diag P U t :=
  (diff_half P U U ht).nonneg

theorem mixed_bound {t : ℝ} (ht : 0 ≤ t) :
    ‖mixed P U V t‖ ≤ diag P U t + diag P V t :=
  (diff_half P U U ht).bound (diff_half P U V ht) (diff_half P V V ht)

theorem reflected {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (c : ℝ) :
    0 ≤ diag P U t - 2*c*diag P U (t+a) + c^2*diag P U (t+2*a) := by
  have p := diff_half P U U ht
  have hp : 0 ≤ t/2+a := add_nonneg (show 0 ≤ t/2 by positivity) ha
  have q := diff_gram P U U (show 0 ≤ t/2 by positivity) hp
  have s := diff_gram P U U hp hp
  rw [show t/2+(t/2+a) = t+a by ring] at q
  rw [show t/2+a+(t/2+a) = t+2*a by ring] at s
  exact p.tilt q s c

theorem diag_bounded : ∃ K, ∀ t : ℝ, 0 ≤ t → diag P U t ≤ K := by
  obtain ⟨m,K,_,b⟩ := spread_bound P (U.labels U) (step U.n U.n)
  obtain ⟨c,hc,gap₀⟩ := gap (U.height_ordered U)
  refine ⟨K*c⁻¹^m,fun t ht => (re_le_norm _).trans ?_⟩
  let y := Hierarchy.complexShift 1 (U.later U t) (U.points U)
  have e (i) : (y i).im = U.later U t i := by simp [y,Hierarchy.complexShift]
  have sp (i j) (h : i < j) : c ≤ (y j).im - (y i).im := by
    rw [e,e,later,postpone,postpone]
    linarith only [gap₀ i j h,mul_le_mul_of_nonneg_right (step_mono U.n U.n h.le) ht]
  have same (u : ℝ) : Hierarchy.complexShift 1 (U.later U t)
      (jump (step U.n U.n) (U.points U) u) = y := by
    funext i
    change (↑(q (U.points U + carry (step U.n U.n) (space u)) i):ℂ) + _ = _
    rw [q_side]
    rfl
  unfold mixed contrast center
  rw [same,same]
  exact b _ _ _ hc sp

end Block

end YMMassGap.Shift.OpenAI.TubeWave

#print axioms YMMassGap.Shift.OpenAI.TubeWave.Block.mixed_bound
#print axioms YMMassGap.Shift.OpenAI.TubeWave.Block.reflected
