module

public import ym_mass_gap.shift.weighted

/-!
# The two finite observables used by the transfer estimate

Ordinary endpoint moments are reflected squares of reversed words.
The interior norm is the reflected square of a translated difference.
Both use the same normalized full-period Wilson weight.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
open MeasureTheory Set Real
open Gromov.Quantum.ThermalScale YMMassGap.Torus YMMassGap.RigidityStep
open YMMassGap.Shift.Sheet

namespace YMMassGap.Shift.Cycle

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (A : Action G) {t m n : ℕ} [NeZero t]

def total (t : ℕ) [NeZero t] := ∫ U, weight A t (2*t) U ∂law ν t

def mean (f : Loop G t → ℝ) :=
  (∫ U, weight A t (2*t) U * f U ∂law ν t) / total ν A t

theorem half_weight (U : Loop G t) :
    weight A t (2*t) U = weight A t t U * weight A t t (back 0 U) := by
  have e := weight_add A t t t U
  rw [← weight_back A t t (advance t U),back_advance,← Nat.cast_add,← two_mul t,ZMod.natCast_self] at e
  exact e

theorem marked_square {F : Observable G t} (f : Local t F) :
    size (slices ν t) (marked ν A t F) =
      ∫ U, weight A t (2*t) U * (F U * F (back 0 U)) ∂law ν t := by
  let : (links ν (Grid t)).IsInvInvariant :=
    ⟨(measurePreserving_pi _ _ (fun _ : Grid t => Measure.measurePreserving_inv ν)).map_eq⟩
  have b := square (slices ν t) (links ν (Grid t)) (F:=weight A t t * F)
    (NeZero.pos t) (two_mul t).symm ((weight_local A _ _).mul f)
  refine b.trans (integral_congr_ae (Filter.Eventually.of_forall fun U => ?_))
  simp only [half_weight,mul_apply]
  ring

theorem total_stack (t : ℕ) [NeZero t] (h : ℕ) :
    (stack ν A t h).Z t = total ν A t := by
  have d := marked_square ν A (one_local t t)
  have ht := NeZero.pos t
  rw [marked_one ν A ht (by omega)] at d
  change size (slices ν t) (emptySheet ν A t t) = total ν A t
  simpa [total] using d

theorem marked_after (hm : 0 < m) (hn : 0 < n) (hl : m+n < 2*t)
    {F : Observable G t} (f : Local m F) :
    marked ν A (m+n) F = glue (slices ν t) (marked ν A m F) (emptySheet ν A t n) := by
  have e : Cycle.join m F 1 = F := by ext; simp [Cycle.join]
  rw [← marked_one ν A hn (by omega),← marked_join ν A hm hn hl f (one_local t n),e]

theorem Local.pad {F : Observable G t} (f : Local m F) (n : ℕ) : Local (m+n) F := by
  have e : Cycle.join m F 1 = F := by ext; simp [Cycle.join]
  rw [← e]
  exact f.join (one_local t n)

theorem marked_repeat (hm : 0 < m) (hl : 2*m < 2*t) {F : Observable G t} (f : Local m F) :
    Stack.repeatWord (μ:=slices ν t) (marked ν A m F) =
    marked ν A (2*m) (join m F (reverse m F)) := by
  rw [two_mul m,marked_join ν A hm hm (by omega) f (G':=reverse m F) f.back,
    marked_reverse ν A hm (by omega)]
  rfl

theorem endpoint (h : ℕ) (hm : 0 < m) (hl : m < t)
    {F : Observable G t} (f : Local m F) :
    size (slices ν t) ((stack ν A t h).endSheet t m (marked ν A m F)) / (stack ν A t h).Z t =
    mean ν A (fun U => F (back m U) * F (back m (back 0 U))) := by
  let Q := stack ν A t h
  have r : Local m (reverse m F) := f.back
  have sum : m+(t-m) = t := by omega
  have s := marked_after ν A hm (show 0 < t-m by omega) (by omega) r
  rw [sum,marked_reverse ν A hm (by omega)] at s
  have e : flip (Q.endSheet t m (marked ν A m F)) = marked ν A t (reverse m F) := by
    rw [Stack.endSheet,flip_glue,Q.sym _ (by omega),s]
    rfl
  have b := r.pad (t-m)
  rw [sum] at b
  rw [total_stack,← flip_size,e,marked_square ν A b]
  rfl

def skip (p : ℕ) (F : Observable G t) : Observable G t :=
  ⟨fun U => F (advance p U),F.continuous.comp (advance_cont _)⟩

theorem skip_eq (p : ℕ) (F : Observable G t) : skip p F = join p 1 F := by
  ext
  simp [skip,join]

def subtract (h : ℕ) (F : Observable G t) : Observable G t :=
  F.comp ⟨translate h,act_cont (move_cont _) (sideMove t h).continuous⟩ - F

theorem subtract_local (h : ℕ) {F : Observable G t} (f : Local m F) :
    Local m (subtract h F) := (f.act _ _).sub f

theorem marked_subtract (h : ℕ) (m : ℕ) (F : Observable G t) :
    changeBoth (stack ν A t h).s (marked ν A m F) = marked ν A m (subtract h F) := by
  unfold marked
  rw [slide_sheet (stack ν A t h).s (sideMove t h) (sideMove_pres ν t h)]
  congr 1
  ext U
  change weight A t m (translate h U)*F (translate h U)-weight A t m U*F U =
    weight A t m U * (F (translate h U)-F U)
  rw [weight_move,mul_sub]

theorem placed_line {i j : ℕ} (h : ℕ) (hm : 0 < m) (len : i+j+m+2=t)
    {F : Observable G t} (f : Local m F) :
    (stack ν A t h).line (marked ν A m F) i j = marked ν A t (skip (i+1) F) := by
  have a := f.pad (j+1)
  have e := marked_join ν A (m:=i+1) (n:=m+(j+1)) (by omega) (by omega)
    (by omega) (one_local t _) a
  rw [show i+1+(m+(j+1))=t by omega,← skip_eq,marked_one ν A (by omega) (by omega),
    marked_after ν A hm (by omega) (by omega) f] at e
  exact e.symm

def variation (h i : ℕ) (F : Observable G t) (U : Loop G t) :=
  F (advance (i+1:ℕ) (translate h U)) - F (advance (i+1:ℕ) U)

theorem reading {i j : ℕ} (h : ℕ) (hm : 0 < m) (len : i+j+m+2=t)
    {F : Observable G t} (f : Local m F) :
    (stack ν A t h).reading t (marked ν A m F) i j =
      mean ν A (fun U => variation h i F U * variation h i F (back 0 U)) := by
  have l : Local t (skip (i+1) F) := by
    rw [skip_eq]
    have a : Local (i+1+(m+(j+1))) (join (i+1) 1 F) := (one_local t _).join (f.pad _)
    rw [show i+1+(m+(j+1))=t by omega] at a
    exact a
  rw [Stack.reading,total_stack,placed_line ν A h hm len f,marked_subtract,
    marked_square ν A (subtract_local h l)]
  rfl

end YMMassGap.Shift.Cycle
