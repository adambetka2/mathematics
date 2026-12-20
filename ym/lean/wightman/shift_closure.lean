import ShiftEdge
import ShiftStress
import WightmanGap
import ym_mass_gap.continuum_target.assembly.su2_gauge

/-!
# What must be supplied for the Wilson proof?

Separate the pinned existence statement, the two alternative estimates
on that same run and the conversion to the local reference tables.
No assumption of a positive spectral threshold is made in the conversion.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set
open YMMassGap.ContinuumTarget Gromov.Quantum.WilsonInterface
open scoped Topology

namespace YMMassGap.Shift.OpenAI.Closure
open TubeWave Ward

variable {g : GaugeGroup} {B : Maxwell.Reference g} {run : Construction g}

/-- The exact lattice and a lift of the stress label must refer to the
continuum limit on the tested refinement. -/
def StressEstimate (run : Construction g) (B : Maxwell.Reference g) : Prop :=
  ∃ (p : ℕ → ℕ) (h : StrictMono p),
    let R := run.refine p h
    ∃ (D : WilsonData B run.family) (F : PeriodPointTable run.family),
      FixedPointReturns run.family F ∧ ContinuumLimit D F (p ∘ R.indices) R.hierarchy ∧
      ∃ (v : Fin 1 → run.family.Token),
        (originPin (T:=R.hierarchy) (label R.hierarchy)).lifts v ∧
        ∃ γ : ℝ, 0 < γ ∧ FiniteDrops γ (stressPair R.hierarchy D (h.comp R.increasing) v)

/-- Alternative dynamical inputs. The first is independent of every insertion. -/
def Estimate (run : Construction g) (B : Maxwell.Reference g) : Prop :=
  (∃ γ : ℝ, 0 < γ ∧ Test run.family γ) ∨ StressEstimate run B

def Gapped (run : Construction g) : Prop :=
  ∃ (p : ℕ → ℕ) (h : StrictMono p),
    let T := (run.refine p h).hierarchy
    T.theory.Axioms ∧ ∃ δ : ℝ, 0 < δ ∧ Edge T δ

theorem on_run (r : run.Realizes B) (estimate : Estimate run B) : Gapped run := by
  rcases estimate with ⟨γ,hγ,t⟩ | ⟨p,h,D,F,fixed,lim,v,hv,γ,hγ,t⟩
  · obtain ⟨p,h,ax,edge⟩ := seam_edge r hγ t
    exact ⟨p,h,ax,γ,hγ,edge⟩
  · exact ⟨p,h,lim.reconstruction.axioms,γ/2,half_pos hγ,
      finite_stress_edge (h.comp (run.refine p h).increasing) fixed lim hγ v hv t⟩

/-- The extra conjunct after Realizes is absent from jointExistence.
The group determines the run, refinement and rate. -/
theorem all_pinned
    (input : ∀ g : GaugeGroup, g.IsSimple →
      ∃ (B : Maxwell.Reference g) (run : Construction g), run.Realizes B ∧ Estimate run B) :
    ∀ g : GaugeGroup, g.IsSimple →
      ∃ (B : Maxwell.Reference g) (run : Construction g), run.Realizes B ∧ Gapped run := by
  intro g hg
  obtain ⟨B,run,r,e⟩ := input g hg
  exact ⟨B,run,r,on_run r e⟩

/-- Density is required only on the receiving side for the lower bound. -/
def Receives {a : Gauge} {R : Reference a} (Q : Theory R)
    {C : WilsonFamily g} (T : Hierarchy C) : Prop :=
  ∃ P : Set Q.H, Dense (Submodule.span ℂ P : Set Q.H) ∧
    ∀ x ∈ P, ∃ y : T.H.carrier, ∀ t : ℝ,
      inner ℂ x (Q.sector.U (YMMassGap.AxisContinuum.time t) x) =
      inner ℂ y (T.theory.translations.operator (EuclideanSpace.single timeAxis t) y)

theorem receive {a : Gauge} {R : Reference a} (Q : Theory R)
    {C : WilsonFamily g} {T : Hierarchy C} (w : T.theory.W0)
    (link : Receives Q T) {δ : ℝ} (hd : 0 < δ) (e : Edge T δ) :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m := by
  obtain ⟨P,dense,h⟩ := link
  apply Final.lower_bound Q
  apply (Q.sector.openGap_iff_bands dense).mpr
  refine ⟨hd,?_⟩
  intro x hx k
  obtain ⟨y,hy⟩ := h x hx
  have hl : Continuous (fun p : X => p 0) := continuous_apply 0
  have eq := congrArg (fun μ : Measure ℝ => μ (Ioo 0 δ))
    (energy_law Q.sector T.theory w hy)
  rw [Measure.map_apply hl.measurable measurableSet_Ioo,
    Measure.map_apply Ward.ct.measurable measurableSet_Ioo,
    (Ward.meas_kill T.theory (measurableSet_Ioo.preimage Ward.ct.measurable) y).mpr
      (by rw [e.1]; rfl)] at eq
  apply measure_mono_null _ eq
  change energyBand δ k ⊆ {p : X | 0 < p 0 ∧ p 0 < δ}
  rw [energyBand_cover]
  exact subset_iUnion (energyBand δ) k

/-- Conditional end-to-end check of the repo's literal local goal.
The additional translation into a local Theory is explicit. -/
theorem local_problem (tables : (a : Gauge) → Reference a)
    (input : ∀ a : Gauge, ∃ (g : GaugeGroup) (B : Maxwell.Reference g)
      (run : Construction g), g.IsSimple ∧ run.Realizes B ∧ Estimate run B ∧
      ∀ p h, ∃ Q : Theory (tables a), Receives Q (run.refine p h).hierarchy) :
    Final.Problem tables ∧ AllGroups tables := by
  suffices result : Final.Problem tables from ⟨result,(Final.exact_target tables).mp result⟩
  refine ⟨YMMassGap.ContinuumTarget.Assembly.nonempty_gauge,fun a => ?_⟩
  obtain ⟨g,B,run,_,r,e,matchQ⟩ := input a
  obtain ⟨p,h,ax,δ,hd,edge⟩ := on_run r e
  obtain ⟨Q,link⟩ := matchQ p h
  obtain ⟨m,hm,_⟩ := receive Q ax.w0 link hd edge
  exact ⟨Q,m,hm,fun _ h' => ((Final.sharp_iff Q).mp h').2.unique
    ((Final.sharp_iff Q).mp hm).2⟩

end YMMassGap.Shift.OpenAI.Closure

#print axioms YMMassGap.Shift.OpenAI.Closure.on_run
#print axioms YMMassGap.Shift.OpenAI.Closure.all_pinned
#print axioms YMMassGap.Shift.OpenAI.Closure.receive
#print axioms YMMassGap.Shift.OpenAI.Closure.local_problem
