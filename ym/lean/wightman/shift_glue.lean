import ShiftRead

/-!
# Discharging the finite gluing premise from the pinned Wilson data

Microscopic token lifts of block labels are chosen using the published
surjections. The common time and space offsets disappear by translation
covariance in each phase before integration over the vacuum mixture.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Real
open scoped Topology
open YMMassGap.Torus YMMassGap.Shift.Cycle
namespace YMMassGap.Shift.OpenAI.TubeWave

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {B : Maxwell.Reference g}
    {p : ℕ → ℕ} {m n : ℕ} {D : WilsonData B C}
    {e : EvenPeriods C}

namespace Block

variable (U : Block T)

def frame : Frame C U.n where
  x i := Track.floor C (place U.x U.h i)
  order := by
    intro i j ij
    simp only [Track.floor,time_place]
    exact U.ordered ij

theorem frame_time (i : Fin U.n) : time (U.frame.x i).z = U.h i :=
  time_place _ _ _

theorem positive : U.frame.Positive := by
  intro i
  rw [frame_time]
  exact U.pos i

theorem room : ∃ d : Length C, 0 < d.unit ∧ U.frame.Inside 0 d.unit := by
  have large : ∀ᶠ m : ℕ in atTop, ∀ i, U.h i < (m:ℝ) :=
    eventually_all.mpr fun i => tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨m,hm,hm'⟩ := (large.and (eventually_gt_atTop 0)).exists
  refine ⟨Length.whole C m,Nat.cast_pos.mpr hm',fun i => ?_⟩
  rw [frame_time]
  exact ⟨U.pos i,hm i⟩

def shifted (r a : ℕ) := U.move (r/2) (-(a:ℝ))

theorem push_time (r a : ℕ) (i : Fin U.n) :
    time ((U.frame.push r a).x i).z = (U.shifted r a).h i := by
  simp [Frame.push,Frame.later,Frame.aside,Track.addTime,Track.addSpace,time,space,clock,
    show timeAxis ≠ 0 by decide,Length.pad,Length.whole,Length.lead,frame,Track.floor,place,
    shifted,move,raise,max_eq_left (show 0 ≤ (r:ℝ)/2 by positivity)]

theorem push_space (r a : ℕ) (i : Fin U.n) {j : Axis} (h : j ≠ timeAxis) :
    ((U.frame.push r a).x i).z j = (U.shifted r a).x i j := by
  simp [Frame.push,Frame.later,Frame.aside,Track.addTime,Track.addSpace,clock,h,
    Length.whole,frame,Track.floor,place,shifted,move,together]

theorem cross_z (r a b : ℕ) :
    (U.frame.cross U.positive r a b).z =
      place ((U.shifted r a).points (U.shifted r b))
        ((U.shifted r a).heights (U.shifted r b)) := by
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  induction i using Fin.addCases with
  | left i =>
    simp only [Frame.z,Frame.cross,Frame.append,Frame.turn,Fin.append_left,WithLp.ofLp_toLp,
      Track.turn,points,heights,place]
    by_cases h : j = timeAxis
    · subst j
      simp only [ite_true]
      erw [Fin.append_left]
      exact congrArg Neg.neg (U.push_time r a i.rev)
    rw [ite_eq_right h,ite_eq_right h]
    erw [Fin.append_left]
    exact U.push_space r a i.rev h
  | right i =>
    simp only [Frame.z,Frame.cross,Frame.append,Fin.append_right,WithLp.ofLp_toLp,
      points,heights,place]
    by_cases h : j = timeAxis
    · subst j
      simp only [ite_true]
      erw [Fin.append_right]
      exact U.push_time r b i
    rw [ite_eq_right h]
    erw [Fin.append_right]
    exact U.push_space r b i h

def lifts (v : Fin U.n → C.Token) := ∀ i, WilsonData.physicalLabel T (v i) = U.v i

theorem lift_exists (r : T.Reconstructed) (ad : D.AdjointOn T) :
    ∃ v, U.lifts v := by
  choose v hv using fun i => ad.covers (tags r U.v i)
  refine ⟨v,fun i => ?_⟩
  unfold WilsonData.physicalLabel
  rw [hv]
  exact congrFun (tags_label r U.v) i

variable {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    (P : PhaseSource T χ H A) (recn : T.Reconstructed) {v : Fin U.n → C.Token}

theorem paired_labels (ad : D.AdjointOn T) (h : U.lifts v) :
    labelsOf (T.project ∘ Frame.paired D v) = U.labels U := by
  funext i
  change WilsonData.physicalLabel T (Frame.paired D v i) = _
  induction i using Fin.addCases <;> simp only [Frame.paired,labels,Fin.append_left,
    Fin.append_right,ad.respects,h _]

include P in
theorem cross_corr (ad : D.AdjointOn T) (h : U.lifts v) (r a b : ℕ) :
    T.correlation (some χ) (T.project ∘ Frame.paired D v) (U.frame.cross U.positive r a b).z =
      read recn U U (some χ) r ((a:ℝ)-b) := by
  let L := U.shifted r a
  let R := U.shifted r b
  have zero : q (L.points R) = 0 := funext (L.times_zero R)
  have w := pure_point P _ zero (L.height_ordered R) (T.project ∘ Frame.paired D v)
  erw [U.paired_labels ad h] at w
  rw [U.cross_z]
  refine w.symm.trans ?_
  have t : 0 ≤ (r:ℝ)/2 := by positivity
  have moved := moved_kernel P U U t t (-(a:ℝ)) (-(b:ℝ))
  rw [show (r:ℝ)/2 + r/2 = r by ring,show -(b:ℝ) - -a = a-b by ring] at moved
  exact moved.trans (read_eq P recn U U (Nat.cast_nonneg r) _).symm

include P in
theorem quartet_corr (ad : D.AdjointOn T) (h : U.lifts v) (hp : StrictMono p)
    (r : ℕ) :
    (U.frame.quartet v D hp U.positive r).value T (some χ) = raw recn U (some χ) r := by
  simp only [Frame.quartet,Frame.part,plus_value,one_value,Term.value,Frame.term,
    cross_corr U P recn ad h,raw,second]
  norm_num
  ring

theorem quartet_value (ad : D.AdjointOn T) (ph : Phases T) (h : U.lifts v)
    (hp : StrictMono p) (r : ℕ) :
    raw recn U none r = (U.frame.quartet v D hp U.positive r).value T none := by
  rw [← raw_mix recn U (Nat.cast_nonneg r),← Formula.mixture _ recn]
  exact integral_congr_ae (Eventually.of_forall fun χ =>
    (quartet_corr U (ph.source χ) recn ad h hp r).symm)

end Block

theorem gluing (e : EvenPeriods C) (hp : StrictMono p) (ad : D.AdjointOn T)
    (ph : Nonempty (Phases T)) (k : ℕ) : Glued T p k := by
  obtain ⟨ph⟩ := ph
  intro recn U
  obtain ⟨v,h⟩ := U.lift_exists recn ad
  obtain ⟨d,pos,i⟩ := U.room
  exact ⟨U.frame.data v e hp D i pos k, U.quartet_value recn ad ph h hp⟩

end YMMassGap.Shift.OpenAI.TubeWave
