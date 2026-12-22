import MassGap.Torus.Scaling

noncomputable section
open MeasureTheory Real
set_option autoImplicit false
namespace YMMassGap.Torus.Transport

structure Trial (u v ε : ℝ) where
  X : Type
  [measurable : MeasurableSpace X]
  μ : @Measure X measurable
  p : X → ℝ
  q : X → ℝ
  work : X → ℝ
  pos : ∀ x, 0 ≤ p x
  ratio : ∀ x, q x = p x * exp (-work x)
  ip : Integrable p μ
  iq : Integrable q μ
  iw : Integrable (fun x => p x * work x) μ
  src : (∫ x, p x ∂μ) = exp u
  dst : (∫ x, q x ∂μ) = exp v
  cost : (∫ x, p x * work x ∂μ) ≤ ε * exp u

theorem Trial.bound {u v ε : ℝ} (T : Trial u v ε) : u - v ≤ ε := by
  let _ := T.measurable
  have cmp : (∫ x, (ε+1) * T.p x - T.p x * T.work x ∂T.μ) ≤
      ∫ x, exp ε * T.q x ∂T.μ := by
    refine integral_mono (((T.ip.const_mul _).sub T.iw)) (T.iq.const_mul _) fun x => ?_
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (ε + -T.work x)) (T.pos x)
    rw [T.ratio]
    rw [Real.exp_add] at h
    linarith only [h]
  rw [integral_sub (T.ip.const_mul _) T.iw, integral_const_mul, integral_const_mul,
    T.src, T.dst, ← Real.exp_add] at cmp
  have h : exp u ≤ exp (ε + v) := by linarith only [cmp,T.cost]
  linarith only [Real.exp_le_exp.mp h]

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν]

def short (A : Action G) (ν : Measure G) [IsProbabilityMeasure ν] (t : ℕ) :=
  table A ν (3*t) (3*t) (3*t) t
def long (A : Action G) (ν : Measure G) [IsProbabilityMeasure ν] (t : ℕ) :=
  table A ν (3*t) (3*t) (3*t) (2*t)

def Pair (A B : Action G) (ν : Measure G) [IsProbabilityMeasure ν] (s t : ℕ) (ε : ℝ) :=
  Trial (2 * short B ν t + long A ν s) (long B ν t + 2 * short A ν s) ε

theorem compare {A B : Action G} {s t : ℕ} {ε : ℝ} (T : Pair A B ν s t ε) :
    number B ν t ≤ number A ν s + ε := by
  have h := Trial.bound T
  unfold short long at h
  unfold number ThermalBridge.defect
  linarith only [h]

variable [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]
def refinement (A : ℕ → Action G) (t : ℕ) (ht : 3 ≤ t) (ε : ℕ → ℝ)
    (steps : ∀ k, Pair (A k) (A (k+1)) ν (2^k*t) (2^(k+1)*t) (ε k))
    (budget : ∀ m, number (A 0) ν t + ∑ k ∈ Finset.range m, ε k ≤ 1/1000) :
    Refinement ν where
  A := A
  t := t
  ht := ht
  ε := ε
  compare k := compare (steps k)
  budget := budget

#print axioms Trial.bound
#print axioms compare
#print axioms refinement
end YMMassGap.Torus.Transport
