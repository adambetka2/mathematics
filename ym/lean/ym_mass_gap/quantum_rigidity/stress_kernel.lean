module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
The transfer-kernel calculation in stress-innovation.md §4, equation (5).
A, B and C stand for the powers s, T-s and T of the normalized transfer.
D is the (2T-s) power and E the diagonal of the 2T power. The integration
order in triples is x, y, z (initial pin, far pin, end of marked interval).
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open MeasureTheory Real
namespace YMMassGap.StressKernel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]

structure Bridge (μ : Measure X) where
  A : X × X → ℝ
  B : X × X → ℝ
  C : X × X → ℝ
  D : X × X → ℝ
  E : X → ℝ
  ψ : X → ℝ
  ca : Continuous A
  cb : Continuous B
  cc : Continuous C
  cd : Continuous D
  ce : Continuous E
  cp : Continuous ψ
  pa : ∀ t, 0 < A t
  pb : ∀ t, 0 < B t
  pc : ∀ t, 0 < C t
  pd : ∀ t, 0 < D t
  pe : ∀ x, 0 < E x
  pp : ∀ x, 0 < ψ x
  sym : ∀ x z, A (x,z) = A (z,x)
  perron : ∀ x, (∫ z, A (x,z) * ψ z ∂μ) = ψ x
  join : ∀ x y, (∫ z, A (x,z) * B (z,y) ∂μ) = C (x,y)
  long : ∀ x z, (∫ y, C (x,y) * B (z,y) ∂μ) = D (x,z)
  close : ∀ x, (∫ y, C (x,y)^2 ∂μ) = E x

attribute [local fun_prop] Bridge.ca Bridge.cb Bridge.cc Bridge.cd Bridge.ce Bridge.cp

private theorem pos {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {f : Y → ℝ} (c : Continuous f) (p : ∀ t, 0 < f t) : 0 < ∫ t, f t ∂ν := by
  rw [integral_pos_iff_support_of_nonneg (fun t => (p t).le)
    (c.integrable_of_hasCompactSupport (.of_compactSpace _))]
  have e : Function.support f = Set.univ := Set.eq_univ_of_forall (fun t => (p t).ne')
  simp [e]

namespace Bridge
variable (L : Bridge μ)

def Z := ∫ x, L.E x ∂μ
def short := ∫ t, L.B t ^ 2 ∂μ.prod μ
def full (x y z : X) := L.A (x,z) * L.B (z,y) / L.C (x,y)
def near (x z : X) := L.A (x,z) * L.D (x,z) / L.E x
def w (t : X × X × X) := L.A (t.1,t.2.2) * L.B (t.2.2,t.2.1) * L.C (t.1,t.2.1)
def f (t : X × X × X) := L.B (t.2.2,t.2.1) * L.ψ t.1 / (L.C (t.1,t.2.1) * L.ψ t.2.2)
def g (t : X × X × X) := L.E t.1 * L.ψ t.2.2 / (L.D (t.1,t.2.2) * L.ψ t.1)

theorem Z_pos : 0 < L.Z := pos L.ce L.pe
theorem short_pos : 0 < L.short := pos (by fun_prop) (fun t => pow_pos (L.pb t) 2)

theorem full_norm (x y : X) : (∫ z, L.full x y z ∂μ) = 1 := by
  unfold full
  rw [integral_div, L.join, div_self (L.pc _).ne']

theorem near_norm (x : X) : (∫ z, L.near x z ∂μ) = 1 := by
  unfold near
  rw [integral_div]
  have s (z : X) : L.A (x,z)*L.D (x,z) =
      ∫ y, L.C (x,y) * (L.A (x,z)*L.B (z,y)) ∂μ := by
    rw [← L.long, ← integral_const_mul]
    simp_rw [mul_left_comm (L.A (x,z))]
  simp_rw [s]
  rw [integral_integral_swap]
  · simp_rw [integral_const_mul, L.join, ← sq]
    rw [L.close, div_self (L.pe _).ne']
  · apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    unfold Function.uncurry
    fun_prop

theorem ratio (x y z : X) :
    L.full x y z / L.near x z = L.f (x,y,z) * L.g (x,y,z) := by
  have ha := L.pa (x,z)
  have hc := L.pc (x,y)
  have hd := L.pd (x,z)
  have he := L.pe x
  have hx := L.pp x
  have hz := L.pp z
  simp only [full,near,f,g]
  field_simp

theorem cw : Continuous L.w := by unfold w; fun_prop
theorem cf : Continuous L.f := by
  unfold f
  exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => mul_ne_zero (L.pc _).ne' (L.pp _).ne')
theorem cg : Continuous L.g := by
  unfold g
  exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => mul_ne_zero (L.pd _).ne' (L.pp _).ne')

theorem total : (∫ t, L.w t ∂μ.prod (μ.prod μ)) = L.Z := by
  rw [integral_prod _ (L.cw.integrable_of_hasCompactSupport (.of_compactSpace _))]
  unfold Z
  apply integral_congr_ae
  filter_upwards with x
  rw [integral_prod (fun y => L.w (x,y)) ((L.cw.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (.of_compactSpace _))]
  simp only [w, integral_mul_const, L.join, ← sq, L.close]

theorem first : (∫ t, L.w t * L.f t ∂μ.prod (μ.prod μ)) = L.short := by
  rw [integral_prod_symm (fun t => L.w t * L.f t) ((L.cw.mul L.cf).integrable_of_hasCompactSupport (.of_compactSpace _))]
  unfold short
  rw [← integral_prod_swap (μ := μ) (ν := μ) (fun t => L.B t ^ 2)]
  apply integral_congr_ae
  filter_upwards with t
  have e (x : X) : L.w (x,t) * L.f (x,t) =
      L.A (t.2,x) * L.ψ x * (L.B (t.2,t.1)^2 / L.ψ t.2) := by
    have hc := L.pc (x,t.1)
    have hz := L.pp t.2
    simp only [w,f,L.sym x t.2]
    field_simp
  simp_rw [e]
  rw [integral_mul_const, L.perron]
  change _ = L.B (t.2,t.1)^2
  field_simp [(L.pp t.2).ne']

theorem second : (∫ t, L.w t * L.g t ∂μ.prod (μ.prod μ)) = L.Z := by
  have c := L.cw.mul L.cg
  rw [integral_prod (fun t => L.w t * L.g t) (c.integrable_of_hasCompactSupport (.of_compactSpace _))]
  unfold Z
  apply integral_congr_ae
  filter_upwards with x
  have i : Continuous (fun t : X × X => L.w (x,t) * L.g (x,t)) :=
    c.comp (continuous_const.prodMk continuous_id)
  rw [integral_prod_symm _ (i.integrable_of_hasCompactSupport (.of_compactSpace _))]
  have e (z y : X) : L.w (x,y,z) * L.g (x,y,z) =
      L.C (x,y) * L.B (z,y) * (L.A (x,z)*L.E x*L.ψ z/(L.D (x,z)*L.ψ x)) := by
    simp only [w,g]
    ring
  have h (z : X) : L.D (x,z) * (L.A (x,z)*L.E x*L.ψ z/(L.D (x,z)*L.ψ x)) =
      L.A (x,z)*L.ψ z * (L.E x/L.ψ x) := by
    field_simp [(L.pd (x,z)).ne', (L.pp x).ne']
  simp_rw [e, integral_mul_const, L.long, h]
  rw [integral_mul_const, L.perron]
  field_simp [(L.pp x).ne']

def info := (∫ t, L.w t * log (L.f t * L.g t) ∂μ.prod (μ.prod μ)) / L.Z

theorem pw (t : X × X × X) : 0 < L.w t :=
  mul_pos (mul_pos (L.pa _) (L.pb _)) (L.pc _)
theorem pf (t : X × X × X) : 0 < L.f t :=
  div_pos (mul_pos (L.pb _) (L.pp _)) (mul_pos (L.pc _) (L.pp _))
theorem pg (t : X × X × X) : 0 < L.g t :=
  div_pos (mul_pos (L.pe _) (L.pp _)) (mul_pos (L.pd _) (L.pp _))

private theorem jensen (h : X × X × X → ℝ) (c : Continuous h) (p : ∀ t, 0 < h t)
    {r : ℝ} (hr : 0 < r) (avg : (∫ t, L.w t * h t ∂μ.prod (μ.prod μ)) = L.Z*r) :
    (∫ t, L.w t * log (h t) ∂μ.prod (μ.prod μ)) ≤ L.Z * log r := by
  let ν := μ.prod (μ.prod μ)
  have i : Integrable L.w ν := L.cw.integrable_of_hasCompactSupport (.of_compactSpace _)
  have j : Integrable (fun t => L.w t * h t) ν :=
    (L.cw.mul c).integrable_of_hasCompactSupport (.of_compactSpace _)
  have k : Integrable (fun t => L.w t * log (h t)) ν :=
    (L.cw.mul (c.log (fun t => (p t).ne'))).integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ ≤ ∫ t, L.w t * h t / r + L.w t * (log r - 1) ∂μ.prod (μ.prod μ) := by
      apply integral_mono k ((j.div_const r).add (i.mul_const _))
      intro t
      have l := log_le_sub_one_of_pos (div_pos (p t) hr)
      rw [log_div (p t).ne' hr.ne'] at l
      change L.w t * log (h t) ≤ L.w t * h t / r + L.w t * (log r - 1)
      rw [mul_div_assoc]
      linarith only [mul_le_mul_of_nonneg_left l (L.pw t).le]
    _ = _ := by
      rw [integral_add (j.div_const r) (i.mul_const (log r - 1)), integral_div,
        integral_mul_const, avg, L.total, mul_div_cancel_right₀ _ hr.ne']
      ring

theorem information : L.info ≤ log (L.short/L.Z) := by
  have i := L.jensen L.f L.cf L.pf (div_pos L.short_pos L.Z_pos)
    (by rw [L.first, mul_div_cancel₀ _ L.Z_pos.ne'])
  have j := L.jensen L.g L.cg L.pg one_pos (by rw [L.second, mul_one])
  rw [log_one, mul_zero] at j
  unfold info
  apply (div_le_iff₀ L.Z_pos).mpr
  simp_rw [fun t => log_mul (L.pf t).ne' (L.pg t).ne', mul_add]
  rw [integral_add]
  · linarith only [i,j]
  · exact (L.cw.mul (L.cf.log (fun t => (L.pf t).ne'))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · exact (L.cw.mul (L.cg.log (fun t => (L.pg t).ne'))).integrable_of_hasCompactSupport
      (.of_compactSpace _)

end Bridge
end YMMassGap.StressKernel
