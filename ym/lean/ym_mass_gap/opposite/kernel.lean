module

public import ym_mass_gap.torus.spectrum
public import ym_mass_gap.thermal_bridge.pressure

/-! The two opposite slices of a periodic torus have density proportional
to the square of the slab kernel. Relate their Hellinger affinity with
the product of the marginals to the *whole* excited transfer trace. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale Gromov.Quantum.Thermal
open YMMassGap.RigidityStep

namespace YMMassGap.Opposite

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {K : X → X → ℝ} {w : X → ℝ} {l : ℝ}

/-- Square root of an unnormalized marginal. -/
def root (μ : Measure X) (K : X → X → ℝ) (x : X) := √(dot μ (K x) (K x))

/-- Affinity with the product law, before subtracting from one. -/
def affinity (μ : Measure X) (K : X → X → ℝ) :=
  dot μ (root μ K) (act μ K (root μ K)) / (hs μ K * √(hs μ K))

theorem root_cont (hc : Continuous (fun p : X × X => K p.1 p.2)) :
    Continuous (root μ K) := (hs_cont hc).sqrt

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] [IsProbabilityMeasure μ] in
theorem root_norm : dot μ (root μ K) (root μ K) = hs μ K := by
  unfold hs
  change (∫ x, root μ K x * root μ K x ∂μ) = _
  simp only [root, ← sq, Real.sq_sqrt (dot_nn _ _)]

variable [SecondCountableTopology X] [μ.IsOpenPosMeasure] [Nonempty X]

theorem affinity_upper (d : Level μ K w l) :
    affinity μ K ≤ l / √(hs μ K) := by
  have hp := (pow_pos d.lp 2).trans_le d.lower
  have c := root_cont (μ := μ) d.cont
  have b := d.upper c
  rw [weight_act, root_norm] at b
  have u := schwarz (μ := μ) c (act_cont (μ := μ) d.cont c)
  rw [root_norm] at u
  have v := u.trans (mul_le_mul_of_nonneg_left b hp.le)
  unfold affinity
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc l]
  have h : dot μ (root μ K) (act μ K (root μ K)) ≤ l * hs μ K := by
    have := d.lp
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [v]
  exact mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)

omit [SecondCountableTopology X] in
theorem affinity_lower (d : Level μ K w l) :
    (l / √(hs μ K))^3 ≤ affinity μ K := by
  have hp := (pow_pos d.lp 2).trans_le d.lower
  have c := root_cont (μ := μ) d.cont
  let r := √(dot μ w w)
  have rp : 0 < r := Real.sqrt_pos.mpr d.wp
  have lpos := d.lp
  have low (x : X) : l * w x ≤ r * root μ K x := by
    have e : dot μ (K x) w = l * w x := congrFun d.eig x
    have a := schwarz (μ := μ) (row_cont d.cont x) d.state.cont
    rw [e] at a
    apply le_of_sq_le_sq _ (mul_nonneg rp.le (Real.sqrt_nonneg _))
    rw [mul_pow r,show r^2 = dot μ w w from Real.sq_sqrt d.wp.le,
      Real.sq_sqrt (dot_nn _ _),mul_comm (dot μ w w)]
    exact a
  have step (x : X) : l^2 * w x ≤ r * act μ K (root μ K) x := by
    have eq : act μ K w x = l * w x := congrFun d.eig x
    rw [sq, mul_assoc, ← eq]
    unfold act
    rw [← integral_const_mul, ← integral_const_mul]
    apply integral_mono (ci (((row_cont d.cont x).mul d.state.cont).const_mul l))
      (ci (((row_cont d.cont x).mul c).const_mul r))
    intro y
    dsimp
    rw [mul_left_comm l, mul_left_comm r]
    exact mul_le_mul_of_nonneg_left (low y) (d.pos x y).le
  have cmp : l^3 * dot μ w w ≤ r^2 * dot μ (root μ K) (act μ K (root μ K)) := by
    unfold dot
    rw [← integral_const_mul, ← integral_const_mul]
    apply integral_mono (ci ((d.state.cont.mul d.state.cont).const_mul _))
      (ci ((c.mul (act_cont (μ := μ) d.cont c)).const_mul _))
    intro x
    dsimp
    have a := d.state.pos x
    have b : 0 ≤ root μ K x := Real.sqrt_nonneg _
    have i := mul_le_mul (low x) (step x) (by positivity) (by positivity)
    linarith only [i]
  rw [show r^2 = dot μ w w from Real.sq_sqrt d.wp.le, mul_comm (dot μ w w)] at cmp
  unfold affinity
  rw [div_pow, pow_succ (√(hs μ K)) 2, Real.sq_sqrt hp.le]
  exact div_le_div_of_nonneg_right (le_of_mul_le_mul_right cmp d.wp) (by positivity)

end YMMassGap.Opposite
