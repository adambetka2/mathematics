module

public import gromov.quantum.gtg.evolution.balance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Topology NNReal
open Set Real MeasureTheory
namespace Gromov.Quantum.GTG.Fields

open Evolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Strongly continuous linear evolution for nonnegative times. Its generator
may be unbounded. The rate may have either sign. -/
structure Linear (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  map : ℝ → E →L[ℝ] E
  rate : ℝ
  zero : ∀ x, map 0 x = x
  add : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ x, map (s+t) x = map s (map t x)
  bound : ∀ t, 0 ≤ t → ∀ x, ‖map t x‖ ≤ exp (-rate*t) * ‖x‖
  cont : ∀ x, ContinuousOn (fun t => map t x) (Ici 0)

/-- Duhamel's formula. No spatial derivative of the solution is assumed. -/
def Mild (S : Linear E) (N : E → E) (a : E) (u : ℝ → E) : Prop :=
  ContinuousOn u (Ici 0) ∧
    ∀ t, 0 ≤ t → u t = S.map t a + ∫ s in (0:ℝ)..t, S.map (t-s) (N (u s))

namespace Linear
variable (S : Linear E)

theorem joint : Continuous (fun p : ℝ × E => S.map (max p.1 0) p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,x⟩
  have hx : Continuous (fun r : ℝ => S.map (max r 0) x) :=
    (S.cont x).comp_continuous (continuous_id.max continuous_const) fun r => le_max_right r 0
  have hg : Continuous (fun p : ℝ × E =>
      exp (-S.rate*max p.1 0) * ‖p.2-x‖ + ‖S.map (max p.1 0) x - S.map (max t 0) x‖) := by
    have h1 : Continuous (fun p : ℝ × E => S.map (max p.1 0) x) := hx.comp continuous_fst
    fun_prop
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (g := fun p : ℝ × E =>
      exp (-S.rate*max p.1 0) * ‖p.2-x‖ + ‖S.map (max p.1 0) x - S.map (max t 0) x‖)
    (fun p => by positivity) (fun p => ?_) ?_)
  · calc
      _ = ‖S.map (max p.1 0) (p.2-x) + (S.map (max p.1 0) x - S.map (max t 0) x)‖ := by
        rw [map_sub]; congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans
        (add_le_add_left (S.bound _ (le_max_right _ _) _) _)
  · simpa using hg.tendsto (t,x)

theorem along {f : ℝ → E} (hf : Continuous f) (t : ℝ) :
    Continuous (fun s => S.map (max (t-s) 0) (f s)) :=
  S.joint.comp ((continuous_const.sub continuous_id).prodMk hf)

theorem replace {t : ℝ} (ht : 0 ≤ t) (f g : ℝ → E) (he : ∀ s ∈ Icc 0 t, f s = g s) :
    (∫ s in (0:ℝ)..t, S.map (t-s) (f s)) = ∫ s in (0:ℝ)..t, S.map (max (t-s) 0) (g s) := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  change S.map (t-s) (f s) = S.map (max (t-s) 0) (g s)
  rw [max_eq_left (sub_nonneg.mpr hs.2), he s hs]

end Linear

theorem exp_window {q T : ℝ} (hq : 0 < q) :
    (∫ s in (0:ℝ)..T, exp (-q*(T-s))) ≤ 1/q := by
  have hd (s : ℝ) : HasDerivAt (fun s => exp (-q*(T-s))/q) (exp (-q*(T-s))) s := by
    have h : HasDerivAt (fun s => -q*(T-s)) q s := by
      simpa using ((hasDerivAt_id' s).const_sub T).const_mul (-q)
    convert h.exp.div_const q using 1
    field_simp
  have hc : Continuous fun s => exp (-q*(T-s)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable _ _), sub_self, mul_zero, exp_zero]
  exact sub_le_self _ (by positivity)

/-- Integral form of the energy balance. The source is the loss allowance. -/
theorem integral_bound {f : ℝ → ℝ} {δ K : ℝ} (hf : ContinuousOn f (Ici 0)) (hK : 0 ≤ K)
    (h : ∀ t, 0 ≤ t → f t ≤ δ + K * ∫ s in (0:ℝ)..t, f s) {t : ℝ} (ht : 0 ≤ t) :
    f t ≤ exp (K*t) * δ := by
  let g := fun s : ℝ => f (max s 0)
  have hg : Continuous g := hf.comp_continuous (continuous_id.max continuous_const)
    fun s => le_max_right s 0
  let P := fun r : ℝ => δ + K * ∫ s in (0:ℝ)..r, g s
  have hP (r : ℝ) (hr : 0 ≤ r) : f r ≤ P r := by
    refine (h r hr).trans_eq ?_
    unfold P
    congr 2
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hr] at hs
    exact congrArg f (max_eq_left hs.1).symm
  have hd (r : ℝ) : HasDerivAt P (K * g r) r :=
    ((intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_mul K).const_add δ
  obtain ⟨l,hl,hs⟩ := Flow.window (E := P) (D := fun r => K*(P r-g r)) (g := K) (k := 0) ht
    (fun r _ => by
      unfold Flow
      convert hd r using 1
      ring)
    (fun r hr => by
      rw [zero_mul]
      refine mul_nonneg hK (sub_nonneg.mpr ?_)
      change f (max r 0) ≤ _
      rw [max_eq_left hr.1]
      exact hP r hr.1)
  unfold Step at hs
  rw [sub_zero, sub_zero] at hs
  have h0 : P 0 = δ := by simp [P]
  rw [h0] at hs
  exact (hP t ht).trans ((le_add_of_nonneg_right hl).trans_eq hs)

/-- The linear damping rate competes with the Lipschitz size of the nonlinearity.
Dimension, volume and the size of the generator do not enter. -/
theorem separation {S : Linear E} {N : E → E} {K : ℝ≥0} (hN : LipschitzWith K N)
    {a b : E} {u v : ℝ → E} (hu : Mild S N a u) (hv : Mild S N b v) {t : ℝ} (ht : 0 ≤ t) :
    ‖u t-v t‖ ≤ exp ((K-S.rate)*t) * ‖a-b‖ := by
  let e := fun s => u s-v s
  have ce : ContinuousOn e (Ici 0) := hu.1.sub hv.1
  let f := fun s => exp (S.rate*s) * ‖e s‖
  have cf : ContinuousOn f (Ici 0) :=
    ((continuous_const.mul continuous_id).rexp).continuousOn.mul ce.norm
  have key (r : ℝ) (hr : 0 ≤ r) : f r ≤ ‖a-b‖ + K * ∫ s in (0:ℝ)..r, f s := by
    let U := fun s => u (max s 0)
    let V := fun s => v (max s 0)
    have cU : Continuous U := hu.1.comp_continuous (continuous_id.max continuous_const)
      fun s => le_max_right s 0
    have cV : Continuous V := hv.1.comp_continuous (continuous_id.max continuous_const)
      fun s => le_max_right s 0
    have iu : IntervalIntegrable (fun s => S.map (max (r-s) 0) (N (U s))) volume 0 r :=
      (S.along (hN.continuous.comp cU) r).intervalIntegrable 0 r
    have iv : IntervalIntegrable (fun s => S.map (max (r-s) 0) (N (V s))) volume 0 r :=
      (S.along (hN.continuous.comp cV) r).intervalIntegrable 0 r
    have eq : e r = S.map r (a-b) + ∫ s in (0:ℝ)..r,
        (S.map (max (r-s) 0) (N (U s)) - S.map (max (r-s) 0) (N (V s))) := by
      rw [intervalIntegral.integral_sub iu iv, map_sub]
      change u r-v r = _
      rw [hu.2 r hr, hv.2 r hr, S.replace hr (fun s => N (u s)) (fun s => N (U s))
        (fun s hs => by simp [U, max_eq_left hs.1]),
        S.replace hr (fun s => N (v s)) (fun s => N (V s))
        (fun s hs => by simp [V, max_eq_left hs.1])]
      abel
    have cg : Continuous fun s => exp (-S.rate*(r-s)) * (K*‖U s-V s‖) := by fun_prop
    have hi : ‖∫ s in (0:ℝ)..r,
        (S.map (max (r-s) 0) (N (U s)) - S.map (max (r-s) 0) (N (V s)))‖ ≤
        ∫ s in (0:ℝ)..r, exp (-S.rate*(r-s)) * (K*‖U s-V s‖) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hr (ae_of_all _ fun s hs => ?_)
        (cg.intervalIntegrable _ _)
      rw [← map_sub, max_eq_left (sub_nonneg.mpr hs.2)]
      refine (S.bound _ (sub_nonneg.mpr hs.2) _).trans
        (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
      simpa [dist_eq_norm] using hN.dist_le_mul (U s) (V s)
    have hb := S.bound r hr (a-b)
    have ex : exp (S.rate*r) * (∫ s in (0:ℝ)..r, exp (-S.rate*(r-s)) * (K*‖U s-V s‖)) =
        K * ∫ s in (0:ℝ)..r, f s := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hr] at hs
      simp only [f, e, U, V, max_eq_left hs.1]
      rw [show S.rate*s = S.rate*r + -S.rate*(r-s) by ring, exp_add]
      ring
    have one : exp (S.rate*r) * (exp (-S.rate*r) * ‖a-b‖) = ‖a-b‖ := by
      rw [← mul_assoc, ← exp_add]
      simp
    calc
      f r = exp (S.rate*r) * ‖e r‖ := rfl
      _ ≤ exp (S.rate*r) * (exp (-S.rate*r) * ‖a-b‖ +
          ∫ s in (0:ℝ)..r, exp (-S.rate*(r-s)) * (K*‖U s-V s‖)) := by
        rw [eq]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hb hi)) (exp_pos _).le
      _ = _ := by rw [mul_add, one, ex]
  have h := integral_bound cf K.coe_nonneg key ht
  have hm := mul_le_mul_of_nonneg_left h (exp_pos (-S.rate*t)).le
  change exp (-S.rate*t) * (exp (S.rate*t) * ‖u t-v t‖) ≤ _ at hm
  rw [← mul_assoc, ← exp_add, ← mul_assoc, ← exp_add] at hm
  rw [show (K-S.rate)*t = -S.rate*t + K*t by ring]
  simpa using hm

theorem unique {S : Linear E} {N : E → E} {K : ℝ≥0} (hN : LipschitzWith K N)
    {a : E} {u v : ℝ → E} (hu : Mild S N a u) (hv : Mild S N a v) {t : ℝ} (ht : 0 ≤ t) :
    u t = v t := by
  have h := separation hN hu hv ht
  rw [sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- Damping beyond the nonlinear gain returns every datum to a common equilibrium. -/
theorem decay {S : Linear E} {N : E → E} {K : ℝ≥0} (hN : LipschitzWith K N) (h0 : N 0 = 0)
    {a : E} {u : ℝ → E} (hu : Mild S N a u) {t : ℝ} (ht : 0 ≤ t) :
    ‖u t‖ ≤ exp ((K-S.rate)*t) * ‖a‖ := by
  have hz : Mild S N 0 (fun _ => 0) := ⟨continuousOn_const, fun r _ => by simp [h0]⟩
  simpa using separation hN hu hz ht

end Gromov.Quantum.GTG.Fields
