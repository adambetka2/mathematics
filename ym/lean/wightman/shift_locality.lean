import ShiftBox

/-!
# Spacelike separation along one axis

Keep the full ball for the Ward identity about the near word.
Use only the separation coordinate for the other end of the cutoff.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace YMMassGap.Shift.OpenAI.Ward

open TubeWave Charge


open Metric

theorem spacelike_iff (z : Spacetime) :
    z ∈ spacelike ↔ |time z| < ‖YangMills.spatial z‖ := by
  change time z^2 - ‖YangMills.spatial z‖^2 < 0 ↔ _
  rw [sub_neg,sq_lt_sq,abs_of_nonneg (norm_nonneg _)]

theorem exterior {n : ℕ} {R s : ℝ} (hs : |s| ≤ n-(2*R+5))
    {x : Spacetime} (hx : time x ∈ tsupport (shutter s))
    (far : YangMills.spatial x ∉ ball (0:Space) n)
    {z : Spacetime} (hz : z ∈ closedBall 0 R) : x-z ∈ spacelike := by
  have t := shutter_support s hx
  rw [mem_closedBall,dist_eq_norm,Real.norm_eq_abs] at t
  rw [mem_ball_zero_iff,not_lt] at far
  rw [mem_closedBall_zero_iff] at hz
  have xt := (abs_le.mp t)
  have st := abs_le.mp hs
  have zt := abs_le.mp ((coord z timeAxis).trans hz)
  have b := norm_le_norm_sub_add (YangMills.spatial x) (YangMills.spatial z)
  have c := (space_bound z).trans hz
  rw [spacelike_iff]
  change |time x - z timeAxis| < ‖YangMills.spatial x - YangMills.spatial z‖
  rw [abs_lt]
  constructor <;> linarith

def near {L : FieldLabels} (R : ℝ) (w : Word L) :=
  ∀ a ∈ w, tsupport a.2 ⊆ closedBall 0 R

theorem near_compact {L : FieldLabels} {w : Word L} (hw : compact w) :
    ∃ R : ℝ, 0 ≤ R ∧ near R w := by
  induction w with
  | nil => exact ⟨0,le_rfl,by simp [near]⟩
  | cons a w ih =>
    obtain ⟨R,r,b⟩ := ih (fun _ hm => hw _ (List.mem_cons_of_mem _ hm))
    obtain ⟨C,c⟩ := (hw a List.mem_cons_self).isCompact.isBounded.exists_norm_le
    refine ⟨max C R,r.trans (le_max_right _ _),fun f hf x hx => ?_⟩
    rcases List.mem_cons.mp hf with rfl | hf
    · exact mem_closedBall_zero_iff.mpr ((c _ hx).trans (le_max_left _ _))
    exact closedBall_subset_closedBall (le_max_right _ _) (b _ hf hx)

theorem near_mono {L : FieldLabels} {w : Word L} {R S : ℝ} (hw : near R w) (h : R ≤ S) :
    near S w := fun a ha => (hw a ha).trans (closedBall_subset_closedBall h)

section
variable {H : HilbertSpace} {L : FieldLabels} (A : WightmanTheory H L)

theorem near_adj {w : Word L} {R : ℝ} (hw : near R w) : near R (adj A w) := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact (tsupport_comp_subset (g:=Complex.conjCLE) (map_zero _) a.2).trans
    (hw _ (List.mem_reverse.mp ha))

theorem moved_in {w : Word L} {R : ℝ} (hw : near R w) (x : Spacetime)
    {a : Letter L} (ha : a ∈ w.map (moved A x))
    {y : Spacetime} (hy : y ∈ tsupport a.2) : ‖y-x‖ ≤ R := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  have e : ⇑(moved A x b).2 = b.2 ∘ (fun u => u-x) := funext (tr_eq _ _ _)
  rw [e] at hy
  exact mem_closedBall_zero_iff.mp
    (hw _ hb (tsupport_comp_subset_preimage _ (by fun_prop : Continuous (fun u => u-x)) hy))

theorem moved_separate {y x : Spacetime} {R p : ℝ} (hy : ‖y-space p‖ ≤ R)
    (hx : |time x| + |x 0| + 2*R < |p|) : y-x ∈ spacelike := by
  have u := abs_le.mp ((coord (y-space p) timeAxis).trans hy)
  have v := abs_le.mp ((coord (y-space p) 0).trans hy)
  have e : (y-space p) timeAxis = time y := by simp [time,space,timeAxis]
  have d : (y-space p) 0 = y 0 - p := by simp [space]
  rw [e] at u
  rw [d] at v
  have c : |y 0 - x 0| ≤ ‖YangMills.spatial (y-x)‖ :=
    coord (YangMills.spatial (y-x)) 0
  rw [spacelike_iff]
  change |time y - time x| < _
  apply lt_of_lt_of_le _ c
  have s := abs_le.mp (le_refl |time x|)
  have j := abs_le.mp (le_refl |x 0|)
  rw [abs_lt]
  rcases lt_abs.mp hx with a|a
  · have := le_abs_self (y 0-x 0)
    constructor <;> linarith
  · have := neg_le_abs (y 0-x 0)
    constructor <;> linarith

theorem word_wide {w : Word L} {n : ℕ} {R p s : ℝ} (hw : near R w)
    (hp : |p| = 2*n) (hs : |s| ≤ n-(2*R+5))
    {a : Letter L} (ha : a ∈ w.map (moved A (space p))) :
    FieldSystem.SpacelikeSeparated a.2 (wide n s) := by
  intro y hy x hx
  apply moved_separate (moved_in A hw _ ha hy)
  obtain ⟨j,t⟩ := wide_limits n s hx
  have e : |time x| ≤ |time x-s|+|s| := by simpa using abs_add_le (time x-s) s
  linarith

theorem word_pair {w u : Word L} {n : ℕ} {R p : ℝ} (hw : near R w) (hu : near R u)
    (hp : |p| = 2*n) (hn : 2*R+5 ≤ n) {a b : Letter L}
    (ha : a ∈ w.map (moved A (space p))) (hb : b ∈ u) :
    FieldSystem.SpacelikeSeparated a.2 b.2 := by
  intro y hy x hx
  apply moved_separate (moved_in A hw _ ha hy)
  have b := mem_closedBall_zero_iff.mp (hu _ hb hx)
  have e : |time x| ≤ R := (coord x timeAxis).trans b
  linarith [(coord x 0).trans b]

theorem adj_translate (w : Word L) (x : Spacetime) :
    adj A (w.map (moved A x)) = (adj A w).map (moved A x) := by
  simp only [adj,List.map_reverse,List.map_map]
  apply congrArg List.reverse
  apply List.map_congr_left
  intro a _
  change (_,conjugateTest (tr A x a.2)) = (_,tr A x (conjugateTest a.2))
  refine Prod.ext rfl ?_
  ext y
  change (starRingEnd ℂ) (tr A x a.2 y) = tr A x (conjugateTest a.2) y
  rw [tr_eq,tr_eq]
  rfl
end

end YMMassGap.Shift.OpenAI.Ward
