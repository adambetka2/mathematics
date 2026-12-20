import OpenAIContinuumAdapter
import ym_mass_gap.shift.run

/-!
# Relabeling the pinned Wilson family for the shifted trace

Check the faithful plaquette, the Haar law and the two-link convention.
The group can be disconnected, and no quotient by the center is taken.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills MeasureTheory Real Filter Set
open scoped Matrix.Norms.Frobenius
open YMMassGap.QuantumRigidity.ThermalVacuumBridge
open YMMassGap.QuantumRigidity.StrippedContinuumCore
open YMMassGap.Torus

namespace YMMassGap.Shift.OpenAI

variable (g : GaugeGroup)

scoped instance compact : CompactSpace g.image := by
  let : ProperSpace (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := FiniteDimensional.proper ℝ _
  let : CompactSpace (UnitaryRepresentation g.n) := by
    refine isCompact_iff_compactSpace.mp
      ((isCompact_closedBall 0 (√((g.n+1:ℕ):ℝ))).of_isClosed_subset isClosed_unitary ?_)
    intro A h
    have e := hsNormSq_eq_trace_re A
    rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp h, Matrix.trace_one, Fintype.card_fin,
      Complex.natCast_re] at e
    rw [Metric.mem_closedBall, dist_zero_right, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp_rw [Real.rpow_two]
    exact (congrArg Real.sqrt e).le
  exact isCompact_iff_compactSpace.mp g.imageClosed.isCompact

scoped instance countableSpace : SecondCountableTopology g.image := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ))
  have : SecondCountableTopology (UnitaryRepresentation g.n) :=
    inferInstanceAs (SecondCountableTopology
      ↥(UnitaryRepresentation g.n : Set (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ)))
  exact inferInstanceAs (SecondCountableTopology ↥(g.image : Set (UnitaryRepresentation g.n)))

def action (β : ℝ) : Action g.image where
  E U := β * (1 - U.val.val.trace.re / ((g.n+1:ℕ):ℝ))
  cont := by
    have h : Continuous (fun U : g.image => U.val.val) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    exact continuous_const.mul (continuous_const.sub (h.matrix_trace.re.div_const _))
  cyc a b := by
    change β*(1 - (a.val.val * b.val.val).trace.re / _) =
      β*(1 - (b.val.val * a.val.val).trace.re / _)
    rw [Matrix.trace_mul_comm]
  inv a := by
    change β*(1 - (a.val.val.conjTranspose).trace.re / _) = _
    rw [Matrix.trace_conjTranspose]
    rfl
  one := by
    change β*(1 - (1 : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ).trace.re / _) = 0
    rw [Matrix.trace_one, Fintype.card_fin, Complex.natCast_re, div_self (by positivity)]
    ring

variable {g}
scoped instance haarProb (C : WilsonFamily g) : IsProbabilityMeasure C.haar := C.probability
scoped instance haarInv (C : WilsonFamily g) : C.haar.IsHaarMeasure := C.invariantHaar

/-- Normalized Haar on a compact image is also invariant by inversion. -/
scoped instance haarReverse (C : WilsonFamily g) : C.haar.IsInvInvariant := by
  let K : TopologicalSpace.PositiveCompacts g.image :=
    ⟨⟨univ, isCompact_univ⟩, by simp⟩
  have eq : Measure.haarMeasure K = C.haar := (Measure.haarMeasure_eq_iff K _).mpr C.probability.measure_univ
  have : C.haar.IsMulRightInvariant := by
    constructor
    intro x
    refine Eq.trans ?_ eq
    apply Eq.symm
    apply (Measure.haarMeasure_eq_iff K _).mpr
    change Measure.map (fun y => y*x) C.haar univ = 1
    rw [Measure.map_apply (measurable_mul_const x) MeasurableSet.univ]
    simp
  constructor
  refine Eq.trans ?_ eq
  apply Eq.symm
  apply (Measure.haarMeasure_eq_iff K _).mpr
  change Measure.map Inv.inv C.haar univ = 1
  rw [Measure.map_apply measurable_inv MeasurableSet.univ]
  simp

/-- A symmetric ordered sum with zero diagonal counts each direction
in the external convention exactly twice. -/
theorem axes (f : Axis → Axis → ℝ) (sym : ∀ i j, f i j = f j i)
    (diag : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) / 2 = ∑ p : Directions, f p.val.1 p.val.2 := by
  let a := fun i j => if i < j then f i j else 0
  have split (i j : Axis) : f i j = a i j + a j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [a,h,not_lt.mpr h.le]
    · subst j; simp [a,diag]
    · simp [a,h,not_lt.mpr h.le,sym i j]
  have sub : ∑ i, ∑ j, a i j = ∑ p : Directions, f p.val.1 p.val.2 := by
    rw [← Fintype.sum_prod_type' a]
    unfold a
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) (fun p : Axis × Axis => f p.1 p.2)
  calc
    _ = (∑ i, ∑ j, (a i j + a j i)) / 2 := by simp_rw [← split]
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f:=fun i j => a j i), sub]
      ring

def siteEquiv (l : ℕ+) : Sites l l l l ≃ Site l where
  toFun p := ![ZMod.finEquiv l p.1, ZMod.finEquiv l p.2.1, ZMod.finEquiv l p.2.2.1,
    ZMod.finEquiv l p.2.2.2]
  invFun x := ((ZMod.finEquiv l).symm (x 0), (ZMod.finEquiv l).symm (x 1),
    (ZMod.finEquiv l).symm (x 2), (ZMod.finEquiv l).symm (x 3))
  left_inv p := by simp
  right_inv x := by ext i; fin_cases i <;> simp

theorem site_shift (l : ℕ+) (i : Axis) (p : Sites l l l l) :
    siteEquiv l (Torus.shift l l l l i p) = siteEquiv l p + Pi.single i 1 := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [siteEquiv, Torus.shift, finRotate_apply]

def shifts (l : ℕ+) (i : Axis) (p : Site l) := p + Pi.single i 1

theorem energy_eq {l : ℕ+} (U : Configuration g l) (β : ℝ) :
    energy (action g β) (shifts l) U = β * wilsonEnergy U := by
  let A := action g β
  let f := fun (x : Site l) i j => A.E (hol (shifts l) U x i j)
  have he (x : Site l) := axes (f x)
    (fun i j => by unfold f; rw [← hol_inv (shifts l) U x j i,A.inv])
    (fun i => by unfold f; rw [hol_one,A.one])
  unfold energy wilsonEnergy
  simp only [show ∀ x, (action g β).link x = 0 from fun _ => rfl,
    Finset.sum_const_zero,add_zero]
  rw [Fintype.sum_prod_type, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  erw [he x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : hol (shifts l) U x p.val.1 p.val.2 = plaquette U x p.val.1 p.val.2 := by
    simp [hol,plaquette,shifts,mul_assoc]
  unfold f
  rw [h]
  rfl

def ordinaryZ (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image) :=
  ∫ U : Configuration g l, exp (-β * wilsonEnergy U) ∂(links haar _)

theorem ordinary_eq (C : WilsonFamily g) (l : ℕ+) (β : ℝ) :
    torus (action g β) C.haar l l l l = ordinaryZ g l β C.haar := by
  unfold torus
  rw [part_congr (u':=shifts l) (action g β) (siteEquiv l) (Equiv.refl _) (site_shift l)]
  exact integral_congr_ae (Eventually.of_forall fun U => by
    change exp (-energy (action g β) (shifts l) U) = exp (-β * wilsonEnergy U)
    rw [energy_eq,neg_mul])

/-- The extra parity follows from divisibility by four in the published
cutoff schedule. This weaker divisibility is all the argument uses. -/
def EvenPeriods (C : WilsonFamily g) := ∀ p, 2 ∣ (C.period p).val

variable (C : WilsonFamily g)

def half (p N : ℕ) := ((C.period p * C.denominator N).val / 2)

theorem twice (he : EvenPeriods C) (p N : ℕ) :
    2 * half C p N = (C.period p * C.denominator N).val :=
  Nat.mul_div_cancel' (dvd_mul_of_dvd_left (he p) _)

/-- The time and space lengths are the actual published lengths.
The step along x has physical length one, exactly D_N links.
beta takes the cutoff index first, the volume index second. -/
def model (he : EvenPeriods C) (q : ℕ → ℕ) : Run g.image where
  R p := (C.period (q p)).val
  t p N := half C (q p) N
  shift _ N := (C.denominator N).val
  action p N := action g (C.beta N (q p))
  tp p N := by
    have := twice C he (q p) N
    have := (C.period (q p) * C.denominator N).pos
    omega

/-- Two gluing conditions on the same links, at the same coupling.
The denominator is the exact normalizer from wilsonLaw. -/
def relative (p N : ℕ) :=
  2 * (1 - shiftedZ (action g (C.beta N p)) C.haar (half C p N) (C.denominator N).val /
    ordinaryZ g (C.period p * C.denominator N) (C.beta N p) C.haar)

theorem cost_eq (he : EvenPeriods C) (q : ℕ → ℕ) (p N : ℕ) :
    (model C he q).cost C.haar p N = relative C (q p) N := by
  have t := (model C he q).tp p N
  change 0 < half C (q p) N at t
  change defect (action g (C.beta N (q p))) C.haar (half C (q p) N)
    (C.denominator N).val = _
  rw [defect_ratio _ t, twice _ he, ordinary_eq C]
  rfl

/-- The only proposed estimate involving a rate. -/
def Test (γ : ℝ) := Pass (fun p => (C.period p).val) (relative C) γ

theorem select {γ : ℝ} (he : EvenPeriods C) (h : Test C γ) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∀ r : ℕ → ℕ,
      Pass (model C he (q ∘ r)).R ((model C he (q ∘ r)).cost C.haar) γ := by
  obtain ⟨q,hq,b⟩ := Pass.select h
  refine ⟨q,hq,fun r => ?_⟩
  rw [show (model C he (q ∘ r)).cost C.haar = relative C ∘ q ∘ r from
    funext fun p => funext (cost_eq C he (q ∘ r) p)]
  exact b r

end YMMassGap.Shift.OpenAI
