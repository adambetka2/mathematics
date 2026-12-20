import ShiftDiagonal
import ym_mass_gap.shift.rhythm

/-!
# A sparse diagonal criterion on the unselected Euclidean hierarchy

All hypotheses on the character measure, including full support, and
all individual reflection inequalities come from the reconstruction.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate

namespace YMMassGap.Shift.OpenAI.TubeWave

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {m n : ℕ} (P : PhaseSource T χ H A) (recn : T.Reconstructed)

def tags (recn : T.Reconstructed) (v : Fin n → T.labels.carrier) (i : Fin n) : T.Tag :=
  (recn.covers (v i)).choose

def labelsOf (v : Fin n → T.Tag) (i : Fin n) := T.toLabel (v i).1 (v i).2

theorem tags_label (v : Fin n → T.labels.carrier) : labelsOf (tags recn v) = v :=
  funext fun i => (recn.covers (v i)).choose_spec

theorem pure_point (x : Points n) (hx : q x = 0) {h : Fin n → ℝ} (hh : StrictMono h)
    (v : Fin n → T.Tag) :
    center P (labelsOf v) h x = T.correlation (some χ) v (place x h) := by
  have e : Hierarchy.complexShift 1 h x = Hierarchy.imaginaryTimes (place x h) := by
    funext i
    have d : time (x i) = 0 := congrFun hx i
    simp [Hierarchy.complexShift,Hierarchy.imaginaryTimes,time_place,d]
  unfold center basic
  rw [e,← space_place x h]
  exact P.euclidean n v _ (by simpa only [time_place] using hh)

theorem separated_place (x : Points n) {h : Fin n → ℝ} (hh : StrictMono h) :
    place x h ∈ WilsonFamily.separated n := by
  intro i j e
  apply hh.injective
  simpa only [time_place] using congrArg time e

namespace Block

variable (U V : Block T)

def site (t s : ℝ) :=
  place (jump (step U.n V.n) (U.points V) s) (U.later V t)

theorem site_sep {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    U.site V t s ∈ WilsonFamily.separated (U.n+V.n) :=
  separated_place _ (U.later_strict V ht)

def read (r : T.Reconstructed) (U V : Block T) (χ : Option T.Character) (t s : ℝ) :=
  T.correlation χ (tags r (U.labels V)) (U.site V t s)

def raw (r : T.Reconstructed) (U : Block T) (χ : Option T.Character) (t : ℝ) :=
  (second (read r U U χ t)).re

theorem read_eq {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    read recn U V (some χ) t s =
    center P (U.labels V) (U.later V t) (jump (step U.n V.n) (U.points V) s) := by
  have h : q (jump (step U.n V.n) (U.points V) s) = 0 :=
    (q_side _ _ _).trans (funext (U.times_zero V))
  have p := pure_point P _ h (U.later_strict V ht) (tags recn (U.labels V))
  rw [tags_label] at p
  exact p.symm

theorem raw_eq {t : ℝ} (ht : 0 ≤ t) :
    raw recn U (some χ) t = diag P U t := by
  simp only [raw,second,read_eq P recn U U ht,jump_zero,diag,mixed,contrast]

theorem read_cont {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    Continuous (fun χ => read recn U V (some χ) t s) :=
  recn.characterContinuity _ _ (U.site_sep V ht s)

theorem raw_cont {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun χ => raw recn U (some χ) t) := by
  have c := read_cont recn U U ht
  exact continuous_re.comp ((((c 0).add (c 0)).sub (c 1)).sub (c (-1)))

theorem raw_mix {t : ℝ} (ht : 0 ≤ t) :
    (∫ χ, raw recn U (some χ) t ∂T.phaseMeasure) = raw recn U none t := by
  have := recn.normalized
  let f (s : ℝ) := fun χ => read recn U U (some χ) t s
  have i (s : ℝ) : Integrable (f s) T.phaseMeasure :=
    (read_cont recn U U ht s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e (s) : (∫ χ, f s χ ∂T.phaseMeasure) = read recn U U none t s :=
    recn.mixture _ _ (U.site_sep U ht s)
  change (∫ χ, (f 0 χ + f 0 χ - f 1 χ - f (-1) χ).re ∂T.phaseMeasure) = _
  erw [integral_re ((((i 0).add (i 0)).sub (i 1)).sub (i (-1)))]
  erw [integral_sub (((i 0).add (i 0)).sub (i 1)) (i (-1)),
    integral_sub ((i 0).add (i 0)) (i 1),integral_add (i 0) (i 0),e,e,e]
  rfl

theorem reflections : Wave.Reflections (diag P U) :=
  ⟨fun _ ht => diag_nonneg P U ht,diag_bounded P U,fun _ _ ht ha => reflected P U ht ha⟩

theorem raw_reflections (ph : Phases T) (χ : T.Character) :
    Wave.Reflections (raw recn U (some χ)) := by
  let S := ph.source χ
  have e := fun (t : ℝ) (ht : 0 ≤ t) => raw_eq S recn U ht
  obtain ⟨p,⟨K,b⟩,s⟩ := reflections S U
  refine ⟨fun t ht => by rw [e t ht]; exact p t ht,⟨K,fun t ht => ?_⟩,fun t a ht ha c => ?_⟩
  · rw [e t ht]
    exact b t ht
  · rw [e _ ht,e _ (by positivity),e _ (by positivity)]
    exact s _ _ ht ha c

end Block

/-- Only one unselected real number per positive word and integer
gap. Arbitrarily late successful readings are enough. -/
def Diagonals (recn : T.Reconstructed) (γ : ℝ) :=
  ∀ U : Block T, Wave.Dips γ (fun n => Block.raw recn U none n)

variable {recn} {γ : ℝ}

theorem single_decay (ph : Phases T) (hγ : 0 ≤ γ)
    (U : Block T) (test : Wave.Dips γ (fun n => Block.raw recn U none n)) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (γ*t) * Block.diag P U t ≤ Real.exp γ * Block.diag P U 0 := by
  have := recn.normalized
  have := recn.fullSupport
  let f := fun χ => Block.raw recn U (some χ)
  have c (n : ℕ) : Continuous (fun χ => f χ n) := Block.raw_cont recn U (Nat.cast_nonneg n)
  have i (n : ℕ) : Integrable (fun χ => f χ n) T.phaseMeasure :=
    (c n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have d : Wave.Dips γ (fun n => ∫ χ, f χ n ∂T.phaseMeasure) := by
    simp only [f,Block.raw_mix recn U (Nat.cast_nonneg _)]
    exact test
  rw [← Block.raw_eq P recn U ht,← Block.raw_eq P recn U le_rfl]
  exact Wave.individual (Block.raw_reflections recn U ph) hγ c i d χ ht

theorem diagonal_decay (ph : Phases T) (hγ : 0 ≤ γ) (test : Diagonals recn γ)
    (U : Block T) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (γ*t) * Block.diag P U t ≤ Real.exp γ * Block.diag P U 0 :=
  single_decay P ph hγ U (test U) ht

theorem mixed_decay (ph : Phases T) (hγ : 0 ≤ γ) (test : Diagonals recn γ)
    (U V : Block T) :
    ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t → Real.exp (γ*t) * ‖Block.mixed P U V t‖ ≤ K := by
  refine ⟨Real.exp γ * Block.diag P U 0 + Real.exp γ * Block.diag P V 0,fun t ht => ?_⟩
  apply (mul_le_mul_of_nonneg_left (Block.mixed_bound P U V ht) (Real.exp_pos _).le).trans
  rw [mul_add]
  exact add_le_add (diagonal_decay P ph hγ test U ht) (diagonal_decay P ph hγ test V ht)

end YMMassGap.Shift.OpenAI.TubeWave

#print axioms YMMassGap.Shift.OpenAI.TubeWave.mixed_decay
