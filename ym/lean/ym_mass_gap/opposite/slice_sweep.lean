module

public import ym_mass_gap.opposite.posterior

/-! Conditional dependence of a whole SU(2) slice. The prefactor counts
spatial links, with no dependence on the number of observable outcomes. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite
open Torus Feedback

variable {L T t : ℕ} {b : ℝ}

def sliceLinks (L : ℕ) (i : Fin T) : Finset (Link4 L T) :=
  Finset.univ.image (fun l : Cube L L L × Fin 3 => ((l.1.1,l.1.2.1,l.1.2.2,i),l.2.castSucc))

theorem slice_support {i : Fin T} {U V : Config4 L T}
    (h : ∀ e ∈ sliceLinks L i, U e = V e) : readAt i U = readAt i V := by
  funext l
  exact h _ (Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩)

theorem slice_time {i : Fin T} {e : Link4 L T} (h : e ∈ sliceLinks L i) :
    e.1.2.2.2 = i := by
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp h
  rfl

theorem slice_count (L : ℕ) (i : Fin T) :
    ((sliceLinks L i).card:ℝ) ≤ 3*(L:ℝ)^3 := by
  unfold sliceLinks
  apply (Nat.cast_le.mpr Finset.card_image_le).trans
  simp only [Finset.card_univ,Cube,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  norm_num
  linarith

def budget (b : ℝ) (L t : ℕ) := 6*(L:ℝ)^3 * cap b 0 * exp (-rate b*t)

variable [NeZero L] [NeZero (2*t)]
theorem sweep_cov (hb : Good b) (ht : 0 < t)
    {u v : Spatial L → ℝ} (cu : Continuous u) (cv : Continuous v)
    (hu : ∀ x, |u x| ≤ 1) (hv : ∀ x, 0 ≤ v x) :
    cov (links su2Haar _) (fullSlab L t b) u v ≤
      budget b L t * mean (links su2Haar _) (fullSlab L t b) v := by
  let A := sliceLinks L (0:Fin (2*t))
  let B := sliceLinks L (middleAt t ht)
  let F := fun U : Config4 L (2*t) => u (readAt 0 U)
  let G := fun U : Config4 L (2*t) => v (readAt (middleAt t ht) U)
  let d := fun e => if e ∈ A then (2:ℝ) else 0
  have ha (e) (h : e ∈ A) : Feedback.dist e.1.2.2.2 ≤ 0 := by
    rw [slice_time h];simp [Feedback.dist]
  have hB (e) (h : e ∈ B) : t ≤ Feedback.dist e.1.2.2.2 := by
    rw [slice_time h];simp [Feedback.dist,middleAt];omega
  have hf : IsLinkLip F d := by
    constructor
    · intro e;unfold d;split <;> norm_num
    intro U V e eq
    unfold F d
    split
    · exact (abs_sub _ _).trans (by linarith only [hu (readAt 0 U),hu (readAt 0 V)])
    · next ne =>
      have same : readAt 0 U = readAt 0 V :=
        slice_support fun a h => eq a (by rintro rfl; exact ne h)
      simp [same]
  have hG : ∃ M, ∀ U, |G U| ≤ M := by
    obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image (cv.comp (read_cont _)).abs.continuousOn
    exact ⟨M,fun U => hM (Set.mem_image_of_mem _ (Set.mem_univ U))⟩
  have h := posterior_finite hb A B ha hB
    (F:=F) (G:=G) (cu.comp (read_cont _)).measurable ⟨1,fun U => hu _⟩ hf
    (fun e he => ite_eq_right he) (cv.comp (read_cont _)).measurable hG
    (fun _ _ h => congrArg v (slice_support h)) (fun _ => hv _)
  have he : wilsonCov4 L (2*t) b F G = cov (links su2Haar _) (fullSlab L t b) u v := by
    unfold wilsonCov4 cov F G
    rw [marked_wilson b ht cu cv,near_avg b ht cu,far_avg b ht cv]
  have hd : (∑ e ∈ A, d e) ≤ 6*(L:ℝ)^3 := by
    rw [Finset.sum_congr (s₂:=A) (g:=fun _ => (2:ℝ)) rfl (fun e he => ite_eq_left he),
      Finset.sum_const,nsmul_eq_mul]
    have l : (A.card:ℝ) ≤ _ := slice_count L (0:Fin (2*t))
    linarith only [l]
  rw [he,show wilsonExpect4 L (2*t) b G = _ from far_avg b ht cv] at h
  refine h.trans ?_
  have nn : 0 ≤ mean (links su2Haar _) (fullSlab L t b) v :=
    integral_nonneg fun x => mul_nonneg (hv x)
      (div_nonneg (sq_nonneg _) (integral_nonneg fun _ => dot_nn _ _))
  unfold budget
  linarith only [mul_le_mul_of_nonneg_right hd
    (mul_nonneg (mul_nonneg nn (cap_pos hb 0).le) (exp_pos (-rate b*t)).le)]

end YMMassGap.Opposite
