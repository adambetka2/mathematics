module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Weighted integration by parts on compact link groups

The group can itself be the product over links. Each direction acts by
left multiplication and has continuous directional derivatives. The
density is exp(-V), so the Haar divergence has the negative sign.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Real
open scoped ComplexConjugate Topology
namespace YMMassGap.StressHaar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [Measure.IsMulLeftInvariant μ]

theorem haar_zero (g : ℝ → G) (hg : g 0 = 1) (f df : G → ℂ)
    (hf : Continuous f) (hd : Continuous df)
    (der : ∀ x t, HasDerivAt (fun s => f (g s * x)) (df (g t * x)) t) :
    ∫ x, df x ∂μ = 0 := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hd.continuousOn
  have shift (t : ℝ) : Continuous (fun x => g t * x) := continuous_const.mul continuous_id
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun t x => f (g t * x)) (F' := fun t x => df (g t * x))
    (bound := fun _ => C) (Metric.ball_mem_nhds (0:ℝ) one_pos)
    (Eventually.of_forall fun t => (hf.comp (shift t)).aestronglyMeasurable)
    ((hf.comp (shift 0)).integrable_of_hasCompactSupport (.of_compactSpace _))
    (hd.comp (shift 0)).aestronglyMeasurable
    (Eventually.of_forall fun x t _ => hC (g t * x) (Set.mem_univ _))
    (integrable_const C) (Eventually.of_forall fun x t _ => der x t)
  have hc : HasDerivAt (fun t => ∫ x, f (g t * x) ∂μ) 0 (0:ℝ) := by
    simp_rw [integral_mul_left_eq_self f]
    exact hasDerivAt_const _ _
  simpa only [hg,one_mul] using h.2.unique hc

variable (V : G → ℝ)

structure Axis where
  g : ℝ → G
  zero : g 0 = 1
  u : G → ℝ
  du : G → ℝ
  dV : G → ℝ
  cu : Continuous u
  cdu : Continuous du
  cdV : Continuous dV
  field : ∀ x t, HasDerivAt (fun s => u (g s * x)) (du (g t * x)) t
  action : ∀ x t, HasDerivAt (fun s => V (g s * x)) (dV (g t * x)) t

def component (a : Axis V) (x : G) := -a.du x + a.dV x * a.u x

theorem ibp (hv : Continuous V) (a : Axis V) (f df : G → ℂ)
    (hf : Continuous f) (hd : Continuous df)
    (der : ∀ x t, HasDerivAt (fun s => f (a.g s * x)) (df (a.g t * x)) t) :
    (∫ x, f x * (component V a x : ℂ) * (exp (-V x) : ℂ) ∂μ) =
      ∫ x, df x * (a.u x : ℂ) * (exp (-V x) : ℂ) ∂μ := by
  let L (x : G) := f x * (component V a x : ℂ) * (exp (-V x) : ℂ)
  let R (x : G) := df x * (a.u x : ℂ) * (exp (-V x) : ℂ)
  let H (x : G) := f x * (a.u x : ℂ) * (exp (-V x) : ℂ)
  have cu := a.cu
  have cd := a.cdu
  have cv := a.cdV
  have cl : Continuous L := by unfold L component; fun_prop
  have cr : Continuous R := by unfold R; fun_prop
  have ch : Continuous H := by unfold H; fun_prop
  have h : (∫ x, R x - L x ∂μ) = 0 := by
    apply haar_zero μ a.g a.zero H _ ch (cr.sub cl)
    intro x t
    have d := ((der x t).mul (a.field x t).ofReal_comp).mul
      ((a.action x t).neg.exp.ofReal_comp)
    convert d using 1
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,L,R,component,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg]
    ring
  rw [integral_sub (cr.integrable_of_hasCompactSupport (.of_compactSpace _))
    (cl.integrable_of_hasCompactSupport (.of_compactSpace _)),sub_eq_zero] at h
  exact h.symm

def pair (A : G → ℂ) (z : G → ℝ) :=
  (∫ x, conj (A x) * (z x : ℂ) * (exp (-V x) : ℂ) ∂μ) /
    ((∫ x, exp (-V x) ∂μ) : ℂ)

variable {n : ℕ}

def divergence (U : Fin n → Axis V) (x : G) := ∑ i, component V (U i) x

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_divergence (U : Fin n → Axis V) : Continuous (divergence V U) := by
  apply continuous_finsetSum
  intro i _
  exact (U i).cdu.neg.add ((U i).cdV.mul (U i).cu)

def Away (U : Fin n → Axis V) (A : G → ℂ) :=
  ∀ i x t, A ((U i).g t * x) = A x

/-- A mark independent of the active links pairs to zero with the entire
weighted divergence. In particular it can be a second patch divergence. -/
theorem away (hv : Continuous V) (U : Fin n → Axis V) (A : G → ℂ)
    (ha : Continuous A) (sep : Away V U A) :
    pair μ V A (divergence V U) = 0 := by
  have h (i : Fin n) : (∫ x, conj (A x) * (component V (U i) x : ℂ) *
      (exp (-V x) : ℂ) ∂μ) = 0 := by
    have t := ibp μ V hv (U i) (fun x => conj (A x)) (fun _ => 0)
      (by fun_prop) continuous_const (by
        intro x t
        simp_rw [sep i x]
        exact hasDerivAt_const _ _)
    simpa using t
  unfold pair divergence
  simp_rw [Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
  rw [integral_finsetSum]
  · simp only [h,Finset.sum_const_zero,zero_div]
  · intro i _
    have ci : Continuous (component V (U i)) :=
      (U i).cdu.neg.add ((U i).cdV.mul (U i).cu)
    apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    fun_prop

theorem disjoint (hv : Continuous V) (U : Fin n → Axis V) {m : ℕ} (T : Fin m → Axis V)
    (sep : Away V U (fun x => divergence V T x)) :
    pair μ V (fun x => divergence V T x) (divergence V U) = 0 := by
  exact away μ V hv U _ (Complex.continuous_ofReal.comp (continuous_divergence V T)) sep

omit [Group G] [IsTopologicalGroup G] [Measure.IsMulLeftInvariant μ] in
theorem pair_add (hv : Continuous V) (A : G → ℂ) (ha : Continuous A)
    {z w : G → ℝ} (hz : Continuous z) (hw : Continuous w) :
    pair μ V A (z+w) = pair μ V A z + pair μ V A w := by
  unfold pair
  simp only [Pi.add_apply,Complex.ofReal_add,mul_add,add_mul]
  rw [integral_add,add_div]
  all_goals
    apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    fun_prop

omit [Group G] [IsTopologicalGroup G] [Measure.IsMulLeftInvariant μ] in
theorem pair_sub (hv : Continuous V) (A : G → ℂ) (ha : Continuous A)
    {z w : G → ℝ} (hz : Continuous z) (hw : Continuous w) :
    pair μ V A (z-w) = pair μ V A z - pair μ V A w := by
  unfold pair
  simp only [Pi.sub_apply,Complex.ofReal_sub,mul_sub,sub_mul]
  rw [integral_sub,sub_div]
  all_goals
    apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    fun_prop

end YMMassGap.StressHaar
