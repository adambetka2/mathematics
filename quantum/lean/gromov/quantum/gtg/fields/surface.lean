module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ENNReal Topology
open Set Real MeasureTheory Measure
namespace Gromov.Quantum.GTG.Fields

set_option linter.unusedSectionVars false

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- Law of the parallel transport around a disc in the plane, indexed by physical area.
Gluing discs multiplies independent transports. Centrality is gauge invariance. -/
structure Surface (G : Type*) [Group G] [MeasurableSpace G] where
  law : ℝ → Measure G
  prob : ∀ t, 0 ≤ t → IsProbabilityMeasure (law t)
  zero : law 0 = dirac 1
  glue : ∀ s t, 0 ≤ s → 0 ≤ t → law (s+t) = law s ∗ₘ law t
  central : ∀ t, 0 ≤ t → ∀ g, (law t).map (fun h => g*h*g⁻¹) = law t

namespace Surface
variable (F : Surface G)

/-- Transfer across a strip of area t. -/
def move (t : ℝ) (f : G → ℝ) (g : G) : ℝ := ∫ h, f (g*h) ∂F.law t

/-- At area a a fraction c of the law is already uniform on the group. -/
def Spreads (H : Measure G) (a c : ℝ) : Prop :=
  0 < a ∧ 0 < c ∧ c ≤ 1 ∧ ∃ ν : Measure G, F.law a = ENNReal.ofReal c • H + ν

theorem integrable {μ : Measure G} [IsFiniteMeasure μ] {f : G → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  rw [← integrableOn_univ]
  exact hf.continuousOn.integrableOn_compact isCompact_univ

theorem move_cont {t : ℝ} (ht : 0 ≤ t) {f : G → ℝ} (hf : Continuous f) : Continuous (F.move t f) := by
  have := F.prob t ht
  have h := continuous_parametric_integral_of_continuous (μ := F.law t)
    (f := fun g h => f (g*h)) (hf.comp continuous_mul) isCompact_univ
  rw [restrict_univ] at h
  exact h

theorem move_zero {f : G → ℝ} (hf : Continuous f) (g : G) : F.move 0 f g = f g := by
  have hg : Continuous fun h => f (g*h) := hf.comp (continuous_const_mul g)
  unfold move
  rw [F.zero, integral_dirac' _ _ hg.stronglyMeasurable, mul_one]

theorem move_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {f : G → ℝ} (hf : Continuous f) (g : G) :
    F.move (s+t) f g = F.move s (F.move t f) g := by
  have := F.prob s hs
  have := F.prob t ht
  have hg : Continuous fun h => f (g*h) := hf.comp (continuous_const_mul g)
  unfold move
  rw [F.glue s t hs ht, integral_mconv (integrable hg)]
  simp only [mul_assoc]

/-- Any subdivision into smaller areas gives the same theory. The regulator can be
removed without changing a single expectation. -/
theorem subdivide (l : List ℝ) (hl : ∀ s ∈ l, 0 ≤ s) {f : G → ℝ} (hf : Continuous f) :
    Continuous (l.foldr F.move f) ∧ l.foldr F.move f = F.move l.sum f := by
  induction l with
  | nil => exact ⟨hf,(funext (F.move_zero hf)).symm⟩
  | cons s l ih =>
    obtain ⟨hc,he⟩ := ih fun r hr => hl r (List.mem_cons_of_mem _ hr)
    have hs := hl s List.mem_cons_self
    have hsum : 0 ≤ l.sum := List.sum_nonneg fun r hr => hl r (List.mem_cons_of_mem _ hr)
    refine ⟨F.move_cont hs hc,?_⟩
    rw [List.foldr_cons, he, List.sum_cons]
    funext g
    exact (F.move_add hs hsum hf g).symm

theorem gauge {t : ℝ} (ht : 0 ≤ t) {f : G → ℝ} (hf : Continuous f)
    (cl : ∀ g h, f (g*h*g⁻¹) = f h) (g h : G) : F.move t f (g*h*g⁻¹) = F.move t f h := by
  have hm : Continuous fun x : G => g*x*g⁻¹ := by fun_prop
  unfold move
  conv_lhs => rw [← F.central t ht g]
  rw [integral_map hm.aemeasurable (by
    exact (hf.comp (continuous_const_mul _)).aestronglyMeasurable)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change f (g*h*g⁻¹*(g*x*g⁻¹)) = f (h*x)
  rw [← cl g (h*x)]
  congr 1
  group

section Haar
variable {H : Measure G} [IsProbabilityMeasure H] [H.IsMulLeftInvariant] [H.IsMulRightInvariant]

/-- The uniform law is stationary. -/
theorem stationary {t : ℝ} (ht : 0 ≤ t) {f : G → ℝ} (hf : Continuous f) :
    ∫ g, F.move t f g ∂H = ∫ g, f g ∂H := by
  have := F.prob t ht
  unfold move
  rw [integral_integral_swap (f := fun g h => f (g*h)) (by
    rw [← integrableOn_univ]
    exact (hf.comp continuous_mul).continuousOn.integrableOn_compact isCompact_univ)]
  simp only [integral_mul_right_eq_self (μ := H) f]
  simp

theorem contract {a c : ℝ} (hs : F.Spreads H a c) {f : G → ℝ} (hf : Continuous f) {B : ℝ}
    (hB : ∀ g, |f g-∫ x, f x ∂H| ≤ B) (g : G) :
    |F.move a f g-∫ x, f x ∂H| ≤ (1-c)*B := by
  obtain ⟨ha,hc,hc1,ν,hν⟩ := hs
  have := F.prob a ha.le
  have mass : ENNReal.ofReal c + ν univ = 1 := by
    have h : F.law a univ = 1 := measure_univ
    rw [hν] at h
    simpa using h
  have : IsFiniteMeasure ν :=
    ⟨lt_of_le_of_lt (le_add_self.trans_eq mass) ENNReal.one_lt_top⟩
  have hr : ν.real univ = 1-c := by
    have h := congrArg ENNReal.toReal mass
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.toReal_ofReal hc.le, ENNReal.toReal_one] at h
    change (ν univ).toReal = _
    linarith
  let m := ∫ x, f x ∂H
  have hg : Continuous fun h => f (g*h) := hf.comp (continuous_const_mul g)
  have ig (μ : Measure G) [IsFiniteMeasure μ] : Integrable (fun h => f (g*h)) μ := integrable hg
  have e : F.move a f g-m = ∫ h, (f (g*h)-m) ∂ν := by
    have : IsFiniteMeasure (ENNReal.ofReal c • H) := H.smul_finite ENNReal.ofReal_ne_top
    unfold move
    rw [hν, integral_add_measure (ig _) (ig ν), integral_smul_measure,
      integral_mul_left_eq_self f g, ENNReal.toReal_ofReal hc.le,
      integral_sub (ig ν) (integrable_const m), integral_const, hr]
    simp only [smul_eq_mul]
    change c*m+_-m = _
    ring
  rw [e]
  have h := norm_integral_le_of_norm_le_const (μ := ν) (C := B)
    (Filter.Eventually.of_forall fun h => (Real.norm_eq_abs _).trans_le (hB (g*h)))
  rw [hr] at h
  exact h.trans_eq (mul_comm _ _)

/-- One smoothing area gives exponential mixing in physical units. -/
theorem mixing {a c : ℝ} (hs : F.Spreads H a c) (n : ℕ) {s : ℝ} (h0 : 0 ≤ s)
    {f : G → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ g, |f g-∫ x, f x ∂H| ≤ B) (g : G) :
    |F.move (n*a+s) f g-∫ x, f x ∂H| ≤ (1-c)^n*B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1)
  induction n generalizing g with
  | zero =>
    have := F.prob s h0
    simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul]
    have hg : Continuous fun h => f (g*h) := hf.comp (continuous_const_mul g)
    have e : F.move s f g-∫ x, f x ∂H = ∫ h, (f (g*h)-∫ x, f x ∂H) ∂F.law s := by
      rw [integral_sub (integrable hg) (integrable_const _)]
      simp [move]
    rw [e]
    have h := norm_integral_le_of_norm_le_const (μ := F.law s) (C := B)
      (Filter.Eventually.of_forall fun h => (Real.norm_eq_abs _).trans_le (hB (g*h)))
    simpa using h
  | succ n ih =>
    have hp : 0 ≤ n*a+s := add_nonneg (mul_nonneg n.cast_nonneg hs.1.le) h0
    have e : ((n+1 : ℕ):ℝ)*a+s = a+(n*a+s) := by push_cast; ring
    rw [e, F.move_add hs.1.le hp hf, pow_succ', mul_assoc]
    have st := F.stationary (H := H) hp hf
    have h := F.contract hs (F.move_cont hp hf) (B := (1-c)^n*B)
      (fun x => by rw [st]; exact ih x) g
    rwa [st] at h

/-- The same bound for every regulator. Only the total area enters. -/
theorem uniform {a c : ℝ} (hs : F.Spreads H a c) (l : List ℝ) (hl : ∀ r ∈ l, 0 ≤ r)
    {f : G → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ g, |f g-∫ x, f x ∂H| ≤ B) (g : G) :
    |l.foldr F.move f g-∫ x, f x ∂H| ≤ (1-c)^⌊l.sum/a⌋₊*B := by
  have hp : 0 ≤ l.sum := List.sum_nonneg hl
  rw [(F.subdivide l hl hf).2]
  have hfl : (⌊l.sum/a⌋₊:ℝ)*a ≤ l.sum :=
    (le_div_iff₀ hs.1).mp (Nat.floor_le (div_nonneg hp hs.1.le))
  have h := F.mixing hs ⌊l.sum/a⌋₊ (sub_nonneg.mpr hfl) hf hB g
  rwa [add_sub_cancel] at h

end Haar

end Surface

end Gromov.Quantum.GTG.Fields
