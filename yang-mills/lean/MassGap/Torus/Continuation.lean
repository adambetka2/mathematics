module

public import MassGap.Torus.Sector

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Topology Filter Metric
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Torus

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

structure Family (ν : Measure G) where
  A : ℝ → Action G
  φ : ℝ → ℝ
  F : ℕ → ℂ → ℂ
  value : ∀ k (x : ℝ), F k x = (exp (remainder (A x) ν (φ x) (rung k)) - 1 : ℝ)
  t : ℕ
  ht : 3 ≤ t
  a : ℝ
  ha : 0 < a
  start : ∀ x, 0 ≤ x → x ≤ a →
    Test (table (A x) ν) t ∧ Tendsto (remainder (A x) ν (φ x)) atTop (𝓝 0)

theorem rung_pos (k : ℕ) : (0:ℝ) < rung k := by
  exact_mod_cast (show 0 < rung k by have := rung_ge k; omega)

theorem rung_one (k : ℕ) : (1:ℝ) ≤ rung k := by
  exact_mod_cast (show 1 ≤ rung k by have := rung_ge k; omega)

theorem rung_nat : Tendsto rung atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) tendsto_id
  exact (Nat.lt_pow_self (by norm_num : 1 < 3)).le.trans (Nat.le_mul_of_pos_left _ (by norm_num))

theorem rung_limit : Tendsto (fun k => (rung k:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp rung_nat

variable {ν : Measure G}

variable [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] [T2Space G]

theorem settled {t : ℕ} (ht : 3 ≤ t) : ∃ k₁, ∀ k ≥ k₁, ∀ (A : Action G) (e : ℝ),
    Test (table A ν) t → Tendsto (remainder A ν e) atTop (𝓝 0) →
      |exp (remainder A ν e (rung k)) - 1| ≤ 27 * ThermalBridge.fade t (rung k) := by
  have thin := ((ThermalBridge.fade_limit ht).comp rung_nat).const_mul (27/2)
  rw [mul_zero] at thin
  obtain ⟨k₁,far⟩ := ((thin.eventually (ge_mem_nhds one_pos)).and
    (rung_nat.eventually_ge_atTop (3*t))).exists_forall_of_atTop
  refine ⟨k₁,fun k hk A e pass lim => ?_⟩
  obtain ⟨one,long⟩ := far k hk
  have b := remainder_bound A ht pass lim long
  have e := Real.abs_exp_sub_one_le (b.trans one)
  linarith only [e,b]

omit [ν.IsInvInvariant] [ν.IsOpenPosMeasure] [T2Space G] in
theorem partition_value (A D : Action G) {f g : ℂ → ℂ} {φ γ : ℝ → ℝ} (hg : ∀ x : ℝ, g x = γ x)
    (hf : ∀ x : ℝ, f x = φ x) (n : ℕ) (x : ℝ) :
    partition A D ν n (g x) * Complex.exp (-(f x * (n:ℂ)^4)) - 1 =
      (exp (remainder (A.along D (γ x)) ν (φ x) n) - 1 : ℝ) := by
  rw [hg, partition_real, hf]
  unfold remainder
  rw [exp_sub, exp_log (torus_pos _ _ _ _ _), div_eq_mul_inv, ← Real.exp_neg]
  push_cast
  rfl

def running (A D : Action G) (f g : ℂ → ℂ) (φ γ : ℝ → ℝ) (hg : ∀ x : ℝ, g x = γ x)
    (hf : ∀ x : ℝ, f x = φ x) {t : ℕ} (ht : 3 ≤ t) {a : ℝ} (ha : 0 < a)
    (start : ∀ x, 0 ≤ x → x ≤ a → Test (table (A.along D (γ x)) ν) t ∧
      Tendsto (remainder (A.along D (γ x)) ν (φ x)) atTop (𝓝 0)) : Family ν where
  A x := A.along D (γ x)
  φ := φ
  F k z := partition A D ν (rung k) (g z) * Complex.exp (-(f z * (rung k:ℂ)^4)) - 1
  value k x := partition_value A D hg hf (rung k) x
  t := t
  ht := ht
  a := a
  ha := ha
  start := start

theorem linear_start (A D : Action G) {φ : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (start : ∀ x, 0 ≤ x → x ≤ a → Tendsto (remainder (A.along D x) ν (φ x)) atTop (𝓝 0)) :
    ∃ t : ℕ, 3 ≤ t ∧ ∃ b > 0, ∀ x, 0 ≤ x → x ≤ b → Test (table (A.along D x) ν) t ∧
      Tendsto (remainder (A.along D x) ν (φ x)) atTop (𝓝 0) := by
  obtain ⟨t,ht,pass⟩ := (rigid_iff (A.along D 0)).mpr ⟨_,start 0 le_rfl ha.le⟩
  obtain ⟨M,M1,hM⟩ := D.bounded
  have M0 : 0 < M := one_pos.trans_le M1
  have t0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  refine ⟨4*t,by omega,min a (1/10^12 / (M * (t:ℝ)^4)),lt_min ha (by positivity),
    fun x x₀ hx => ⟨?_,start x x₀ (hx.trans (min_le_left _ _))⟩⟩
  refine persists (ν := ν) A D hM (x := 0) (y := x) ht pass ?_
  rw [sub_zero, abs_of_nonneg x₀]
  exact (le_div_iff₀ (by positivity)).mp (hx.trans (min_le_right _ _))

end YMMassGap.Torus
