module

public import MassGap.RigidityStep.Decay
public import Gromov.Quantum.ThermalScale

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale

namespace YMMassGap.RigidityStep

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {H K : X → X → ℝ} {w u v : X → ℝ} {l : ℝ}

def signal (μ : Measure X) (K : X → X → ℝ) (l : ℝ) (u : X → ℝ) (k : ℕ) :=
  dot μ (evolve μ K l u k) (evolve μ K l u k)

def Growth (s : ℕ → ℝ) (d : ℝ) :=
  ∀ j k : ℕ, (d^k)^2 * s (j+k) ≤ s j

theorem grow_of_step {s : ℕ → ℝ} {d : ℝ} (h : ∀ j, d^2 * s (j+1) ≤ s j) : Growth s d := by
  intro j k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ d, mul_pow, mul_assoc, ← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left (h _) (sq_nonneg _)).trans ih

theorem Growth.price {s : ℕ → ℝ} {d : ℝ} (g : Growth s d) (j k : ℕ)
    (hj : 0 < s j) (hk : 0 < s (j+k)) : (d^k)^2 * (s j)⁻¹ ≤ (s (j+k))⁻¹ := by
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hj hk, one_mul]
  exact g j k

namespace Vacuum
variable [SecondCountableTopology X] (d : Vacuum μ H w l)
include d

theorem invariant (hu : Continuous u) (ho : dot μ w u = 0) (k : ℕ) :
    Continuous (evolve μ (block μ H) l u k) ∧ dot μ w (evolve μ (block μ H) l u k) = 0 := by
  induction k with
  | zero => exact ⟨hu,ho⟩
  | succ k ih =>
    rw [evolve]
    refine ⟨continuous_const.smul (act_cont (block_cont d.cont) ih.1),?_⟩
    rw [homogeneous,d.centered ih.1 ih.2,mul_zero]

theorem sustained [μ.IsOpenPosMeasure] (hu : Continuous u) (ho : dot μ w u = 0) :
    Growth (signal μ (block μ H) l u) 999 := by
  apply grow_of_step
  intro j
  obtain ⟨hj,oj⟩ := d.invariant hu ho j
  exact d.contract hj oj

end Vacuum

attribute [local instance] haar_open

def wilson (n r : ℕ) [NeZero n] (b : ℝ) :=
  block (outside n) (half (inside n r) (action r) b)

theorem wilson_of_test (n r : ℕ) [NeZero n] (b : ℝ)
    (test : (999/1000) * Z n r b ^ 2 ≤ Z₂ n r b) :
    ∃ w l, Vacuum (outside n) (half (inside n r) (action r) b) w l ∧
      ∀ u, Continuous u → dot (outside n) w u = 0 →
        Growth (signal (outside n) (wilson n r b) l u) 999 := by
  have p := pow_pos (partition_pos n r b) 2
  obtain ⟨w,l,d⟩ := of_ratio (action_cont (n := n) r)
    (μ := outside n) (ν := inside n r) (b := b) (q := Z₂ n r b / Z n r b ^ 2)
    (div_mul_cancel₀ _ p.ne').symm ((le_div_iff₀ p).mpr test)
  exact ⟨w,l,d,fun _ hu ho => d.sustained hu ho⟩

theorem calibrated (r : ℕ) :
    ∃ b > 0, defect r b = 1/1000 ∧
      ∃ w l, Vacuum (outside (side r)) (half (inside (side r) r) (action r) b) w l ∧
      ∀ u, Continuous u → pairing r w u = 0 →
        Growth (signal (outside (side r)) (wilson (side r) r b) l u) 999 := by
  have hp := add_one_le_exp (-(1/1000))
  obtain ⟨b,hb,hq⟩ := wilson_tune (side r) r (q := exp (-(1/1000)))
    (by linarith only [hp]) (exp_lt_one_iff.mpr (by norm_num))
  refine ⟨b,hb,?_,wilson_of_test _ r b ?_⟩
  · have hz := partition_pos (side r) r b
    rw [defect,hq,log_mul (exp_pos _).ne' (pow_pos hz _).ne',log_exp,log_pow]
    push_cast
    ring
  · rw [hq]
    exact mul_le_mul_of_nonneg_right (by linarith only [hp]) (sq_nonneg _)

end YMMassGap.RigidityStep
