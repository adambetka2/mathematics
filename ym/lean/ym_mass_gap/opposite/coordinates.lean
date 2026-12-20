module

public import ym_mass_gap.opposite.switches
public import ym_mass_gap.torus.limit

/-! Exchange the same spatial link at both ends between independent
copies. The compact product group makes each such permutation Haar preserving. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite
open Torus
open scoped Classical
variable {G J : Type} [Group G] [TopologicalSpace G] [Fintype J]

abbrev Ends (G J : Type) := (J → G) × (J → G)

def replaceOn (s : Finset J) (x y : J → G) (j : J) := if j ∈ s then y j else x j

def flip (s : Finset J) (p : Ends G J × Ends G J) : Ends G J × Ends G J :=
  ((replaceOn s p.1.1 p.2.1,replaceOn s p.1.2 p.2.2),
   (replaceOn s p.2.1 p.1.1,replaceOn s p.2.2 p.1.2))

omit [Group G] [Fintype J] in
theorem flip_cont (s : Finset J) : Continuous (flip (G := G) s) := by
  unfold flip replaceOn
  refine Continuous.prodMk (Continuous.prodMk ?_ ?_) (Continuous.prodMk ?_ ?_) <;>
    apply continuous_pi <;> intro i <;> by_cases h : i ∈ s <;> simp only [h,↓reduceIte] <;> fun_prop

omit [Group G] [TopologicalSpace G] [Fintype J] in
theorem flip_twice (s : Finset J) (p : Ends G J × Ends G J) : flip s (flip s p) = p := by
  ext i <;> by_cases h : i ∈ s <;> simp [flip,replaceOn,h]

variable [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [SecondCountableTopology G]
  [IsTopologicalGroup G] (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

def linkSwitches (J : Type) [Fintype J] :
    Switches ((links ν J).prod (links ν J)) J where
  turn := flip
  cont := flip_cont
  inv := by
    intro s f cf
    let μ := (links ν J).prod (links ν J)
    let L : (Ends G J × Ends G J) →ₙ* (Ends G J × Ends G J) :=
      ⟨flip s,by
        intro a b
        ext i <;> by_cases h : i ∈ s <;> simp [flip,replaceOn,h]⟩
    have m : Measurable L := (flip_cont s).measurable
    have p : IsProbabilityMeasure (Measure.map L (μ.prod μ)) := map_prob _ m
    have ll : (links ν J).IsMulLeftInvariant := by unfold links; infer_instance
    have lm : μ.IsMulLeftInvariant := by unfold μ; infer_instance
    have u : (Measure.map L (μ.prod μ)).IsMulLeftInvariant :=
      isMulLeftInvariant_map L m (fun x => ⟨flip s x,flip_twice s x⟩)
    have e : Measure.map L (μ.prod μ) = μ.prod μ :=
      (haar_unique _ _).symm.trans (haar_unique _ _)
    change (∫ x, f (L x) ∂μ.prod μ) = _
    rw [← integral_map m.aemeasurable cf.aestronglyMeasurable,e]
  empty := by intro p; ext i <;> simp [flip,replaceOn]
  full := by intro p; ext i <;> simp [flip,replaceOn]
  add := by
    intro j s h p
    ext i <;> by_cases a : i = j <;> by_cases b : i ∈ s <;> simp_all [flip,replaceOn]
  cancel := by
    intro j s h p
    ext i <;> by_cases a : i = j <;> by_cases b : i ∈ s <;> simp_all [flip,replaceOn]

end YMMassGap.Opposite
