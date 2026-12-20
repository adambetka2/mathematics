module

public import ym_mass_gap.shift.run
public import ym_mass_gap.torus.factors

/-!
# Disintegrating marked periodic slabs on the original product space

Each time index holds a spatial state X and outgoing links Y. Only
the spatial state is pinned when splitting a slab. The outgoing links
at the cut belong to the second slab. All dummy coordinates retain
their probability laws.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter
open Gromov.Quantum.ThermalScale YMMassGap.Torus YMMassGap.RigidityStep

namespace YMMassGap.Shift.Cycle

abbrev Tape (L : ℕ) (X Y : Type) := ZMod L → X × Y

variable {L m n : ℕ} {X Y : Type}

def advance (d : ZMod L) (U : Tape L X Y) : Tape L X Y := fun i => U (d+i)

def write (i : ZMod L) (x : X) (U : Tape L X Y) : Tape L X Y :=
  fun j => (if j=i then x else (U j).1,(U j).2)

def pin (n : ℕ) (x y : X) (U : Tape L X Y) : Tape L X Y := write 0 x (write n y U)

/-- A slab of n links sees exactly the layers [0,n) and the spatial
part of layer n. Dependence on a smaller set is allowed. -/
def Local (n : ℕ) {R : Type*} (F : Tape L X Y → R) :=
  ∀ U V, (∀ j : ℕ, j < n → U j = V j) → (U n).1 = (V n).1 → F U = F V

theorem Local.mul {R : Type*} [Mul R] {F G : Tape L X Y → R}
    (h : Local n F) (k : Local n G) : Local n (fun u => F u * G u) :=
  fun U V a b => congrArg₂ (· * ·) (h U V a b) (k U V a b)

theorem Local.sub {R : Type*} [Sub R] {F G : Tape L X Y → R}
    (h : Local n F) (k : Local n G) : Local n (fun u => F u - G u) :=
  fun U V a b => congrArg₂ (· - ·) (h U V a b) (k U V a b)

theorem Local.join {R : Type*} [Mul R] {F G : Tape L X Y → R}
    (h : Local m F) (k : Local n G) : Local (m+n) (fun u => F u * G (advance m u)) := by
  intro U V a b
  refine congrArg₂ (· * ·) (h U V (fun _ hj => a _ (by omega)) ?_) (k _ _ ?_ ?_)
  · by_cases hn : n=0
    · simpa [hn] using b
    exact congrArg Prod.fst (a _ (by omega))
  · intro j hj
    unfold advance
    rw [← Nat.cast_add]
    exact a _ (by omega)
  · simpa [advance] using b

variable [TopologicalSpace X] [TopologicalSpace Y]

abbrev Mark (L : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :=
  C(Tape L X Y,ℝ)

theorem advance_cont (d : ZMod L) : Continuous (advance (X:=X) (Y:=Y) d) :=
  continuous_pi fun _ => continuous_apply _

theorem write_cont {Z : Type*} [TopologicalSpace Z] {x : Z → X} {U : Z → Tape L X Y}
    (i : ZMod L) (hx : Continuous x) (hU : Continuous U) :
    Continuous (fun z => write i (x z) (U z)) := by
  refine continuous_pi fun j => Continuous.prodMk ?_ ((continuous_apply j).comp hU).snd
  by_cases h : j=i
  · simpa [h] using hx
  simpa [h] using ((continuous_apply j).comp hU).fst

theorem pin_cont {Z : Type*} [TopologicalSpace Z] {x y : Z → X} {U : Z → Tape L X Y}
    (n : ℕ) (hx : Continuous x) (hy : Continuous y) (hU : Continuous U) :
    Continuous (fun z => pin n (x z) (y z) (U z)) :=
  write_cont 0 hx (write_cont _ hy hU)

def join (m : ℕ) (F G : Mark L X Y) : Mark L X Y :=
  ⟨fun u => F u * G (advance m u),F.continuous.mul (G.continuous.comp (advance_cont _))⟩

variable [NeZero L] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

abbrev prior (L : ℕ) [NeZero L] := Measure.pi (fun _ : ZMod L => μ.prod ν)

theorem advance_pres (d : ZMod L) :
    MeasurePreserving (advance d) (prior μ ν L) (prior μ ν L) :=
  measurePreserving_arrowCongr' (fun _ : ZMod L => μ.prod ν) (fun _ => μ.prod ν)
    (Equiv.addLeft d).symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)

theorem spatial_pres (i : ZMod L) :
    MeasurePreserving (fun u : Tape L X Y => (u i).1) (prior μ ν L) μ :=
  measurePreserving_fst.comp (measurePreserving_eval _ i)

theorem outgoing_pres (i : ZMod L) :
    MeasurePreserving (fun u : Tape L X Y => (u i).2) (prior μ ν L) ν :=
  measurePreserving_snd.comp (measurePreserving_eval _ i)

/-- A fresh spatial layer is taken from the first tape, all other
coordinates including its outgoing links from the second. -/
theorem fresh (i : ZMod L) :
    MeasurePreserving (fun p : Tape L X Y × Tape L X Y => write i (p.1 i).1 p.2)
      ((prior μ ν L).prod (prior μ ν L)) (prior μ ν L) := by
  let f (j : ZMod L) (p : (X × Y) × X × Y) :=
    (if j=i then p.1.1 else p.2.1,p.2.2)
  have pres (j) : MeasurePreserving (f j) ((μ.prod ν).prod (μ.prod ν)) (μ.prod ν) := by
    by_cases h : j=i
    · simp only [f,h,ite_true]
      exact measurePreserving_fst.prod measurePreserving_snd
    · simp only [f,h,ite_false,Prod.mk.eta]
      exact measurePreserving_snd
  let e := measurePreserving_arrowProdEquivProdArrow (X × Y) (X × Y) (ZMod L)
    (fun _ => μ.prod ν) (fun _ => μ.prod ν)
  have p := (measurePreserving_pi _ _ (f:=f) pres).comp e.symm
  have eq : (fun p : Tape L X Y × Tape L X Y => write i (p.1 i).1 p.2) =
      fun p : Tape L X Y × Tape L X Y => fun j => f j (p.1 j,p.2 j) := by
    funext p j
    by_cases h : j=i <;> simp [write,f,h]
  rw [eq]
  exact p

variable [CompactSpace X] [CompactSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]
    [BorelSpace X] [BorelSpace Y]

theorem subst {W Z : Type} [MeasurableSpace W] [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] [SecondCountableTopology Z]
    {α : Measure W} {β : Measure Z} {k : W → Z} (p : MeasurePreserving k α β)
    {f : Z → ℝ} (c : Continuous f) : (∫ w, f (k w) ∂α) = ∫ z, f z ∂β := by
  rw [← p.map_eq,integral_map p.measurable.aemeasurable c.aestronglyMeasurable]

def sheet (m : ℕ) (F : Mark L X Y) : Sheet X :=
  ⟨fun p => ∫ u, F (pin m p.1 p.2 u) ∂prior μ ν L,
    cp (F.continuous.comp (pin_cont m continuous_fst.fst continuous_fst.snd continuous_snd))⟩

theorem resample (i : ZMod L) (F : Mark L X Y) :
    (∫ u, F u ∂prior μ ν L) = ∫ x, ∫ u, F (write i x u) ∂prior μ ν L ∂μ := by
  rw [← subst (fresh μ ν i) F.continuous,integral_prod]
  · have c : Continuous (fun x => ∫ u, F (write i x u) ∂prior μ ν L) :=
      cp (F.continuous.comp (write_cont i continuous_fst continuous_snd))
    exact subst (spatial_pres μ ν i) c
  · exact ci (F.continuous.comp (write_cont i
      (((continuous_apply i).comp continuous_fst).fst) continuous_snd))

theorem close (F : Mark L X Y) :
    (∫ x, sheet μ ν L F (x,x) ∂μ) = ∫ u, F u ∂prior μ ν L := by
  rw [resample μ ν 0 F]
  have e (x : X) (u : Tape L X Y) : pin L x x u = write 0 x u := by
    funext i
    by_cases h : i=0 <;> simp [pin,write,h]
  simp only [sheet,ContinuousMap.coe_mk,e]

end YMMassGap.Shift.Cycle
