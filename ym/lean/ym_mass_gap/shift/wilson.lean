module

public import ym_mass_gap.shift.kernel
public import ym_mass_gap.shift.trajectory
public import ym_mass_gap.torus.spectrum

/-! # The translation test on the actual product Haar integral -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Real Filter
open Gromov.Quantum.ThermalScale Gromov.Quantum.Thermal
open YMMassGap.RigidityStep YMMassGap.Torus

namespace YMMassGap.Shift

/-- Move a whole spatial slice in the first direction by h links. -/
def roll (a b c h : ℕ) : Equiv.Perm (Cube a b c) :=
  ((finRotate a)^h).prodCongr (Equiv.refl _)

theorem roll_commute (a b c h : ℕ) (i : Fin 3) (p : Cube a b c) :
    roll a b c h (shift₃ a b c i p) = shift₃ a b c i (roll a b c h p) := by
  fin_cases i
  · have eq := DFunLike.congr_fun (Commute.pow_left (Commute.refl (finRotate a)) h).eq p.1
    exact Prod.ext eq rfl
  · rfl
  · rfl

section Coordinate
variable {G V : Type} [Fintype V] (e : Equiv.Perm V)

def move (x : Slice G V) : Slice G V := fun j => x (e.symm j.1, j.2)

omit [Fintype V] in
theorem move_cont [TopologicalSpace G] : Continuous (move (G:=G) e) :=
  continuous_pi fun _ => continuous_apply _

theorem move_preserving [MeasurableSpace G] {ν : Measure G} [IsProbabilityMeasure ν] :
    MeasurePreserving (move e) (links ν (V × Fin 3)) (links ν _) :=
  measurePreserving_arrowCongr' (fun _ : V × Fin 3 => ν) (fun _ : V × Fin 3 => ν)
    (e.prodCongr (Equiv.refl _)) (MeasurableEquiv.refl G) fun _ => MeasurePreserving.id ν

variable [Group G] [TopologicalSpace G] {s : Fin 3 → V → V}
    (comm : ∀ i p, e (s i p) = s i (e p)) (A : Action G)

include comm in
theorem vertical_move (x y : Slice G V) (g : Verticals G V) :
    vertical A s (move e x) (move e y) (fun p => g (e.symm p)) =
      vertical A s x y g := by
  unfold vertical move
  rw [← Equiv.sum_comp e]
  simp only [← comm, Equiv.symm_apply_apply]

variable [MeasurableSpace G] {ν : Measure G} [IsProbabilityMeasure ν]

include comm in
theorem kern_move (x y : Slice G V) :
    kern A s ν (move e x) (move e y) = kern A s ν x y := by
  have eq (z : Slice G V) : energy A s (move e z) = energy A s z :=
    energy_congr A e (Equiv.refl _) comm z
  have b := (measurePreserving_arrowCongr' (fun _ : V => ν) (fun _ : V => ν)
    e (MeasurableEquiv.refl G) fun _ => MeasurePreserving.id ν).integral_comp'
    (fun g => exp (-(stepEnergy A s (move e x) (move e y) g)))
  unfold kern links
  rw [← b]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  change exp (-(stepEnergy A s (move e x) (move e y) (fun p => g (e.symm p)))) = _
  rw [stepEnergy, vertical_move e comm, eq, eq]
  rfl

variable [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]

include comm in
theorem slab_move (t : ℕ) (x y : Slice G V) :
    slab A ν s t (move e x) (move e y) = slab A ν s t x y := by
  let μ := links ν (V × Fin 3)
  let K := kern A s ν
  have kc := kern_cont (ν:=ν) A s
  suffices h : ∀ n : ℕ, ∀ x y, iter μ K n (move e x) (move e y) = iter μ K n x y from
    h (t-1) x y
  intro n
  induction n with
  | zero => exact kern_move e comm A
  | succ n ih =>
    intro u v
    have c := (row_cont kc (move e u)).mul
      ((iter_cont (μ:=μ) kc n).comp (continuous_id.prodMk (continuous_const (y:=move e v))))
    simp only [iter]
    erw [← subst_integral (move_preserving (ν:=ν) e) c]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      change kern A s ν (move e u) (move e z) * iter μ K n (move e z) (move e v) = _
      rw [kern_move e comm, ih])

end Coordinate

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
  (A : Action G)

/-- All four sides have 2t links. h is a number of spatial links. -/
def defect (ν : Measure G) (t h : ℕ) :=
  drift (links ν _) (slab A ν (shift₃ (2*t) (2*t) (2*t)) t)
    (move (roll (2*t) (2*t) (2*t) h))

def shiftedZ (ν : Measure G) (t h : ℕ) :=
  ∫ x, slab A ν (shift₃ (2*t) (2*t) (2*t)) (2*t) x
    (move (roll (2*t) (2*t) (2*t) h) x) ∂links ν _

theorem defect_ratio {t : ℕ} (ht : 0 < t) (h : ℕ) :
    defect A ν t h = 2 * (1 - shiftedZ A ν t h / torus A ν (2*t) (2*t) (2*t) (2*t)) := by
  have g := slab_gluing (ν:=ν) A (shift₃ (2*t) (2*t) (2*t))
  obtain ⟨_,_,_,d⟩ := g.levels
  have a := d t ht
  unfold defect shiftedZ
  rw [torus_cyl, part_hs A _ ht, drift_eq a.cont ((pow_pos a.lp 2).trans_le a.lower)
    (move_cont _) (move_preserving _), twisted_eq g _ ht]

/-- Comparison on the main torus with its very own top-normalized
trace. The spatial shift is arbitrary, even cutoff-dependent. -/
theorem defect_bound (H : Tori (table A ν)) {t : ℕ} (ht : 3 ≤ t) (h : ℕ) :
    defect A ν t h ≤ 4 * (exp (table A ν t t t t - t * H.c t t t) - 1) := by
  have g := slab_gluing (ν:=ν) A (shift₃ (2*t) (2*t) (2*t))
  obtain ⟨u,l,hl,d⟩ := g.levels
  have eq (j : ℕ) (hj : 3 ≤ j) := table_hs (ν:=ν) A t t t (t:=j) (by omega)
  have line : Line (table A ν t t t) (H.c t t t) :=
    ⟨fun j hj => (H.box.first t t ht ht).pos t j ht hj,
     fun j k hj hjk => (H.box.first t t ht ht).anti t j k ht hj hjk,
     fun j hj => H.box.square t j ht hj⟩
  have ec := line.unique (g.line hl d eq)
  have tp : 0 < t := by omega
  rw [ec,Gluing.scaled hl d tp (eq t ht)]
  exact drift_excess (d t tp) (move_cont _) (move_preserving _)
    (slab_move _ (roll_commute _ _ _ h) A t)

end YMMassGap.Shift
