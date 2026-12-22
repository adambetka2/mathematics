module

public import MassGap.RigidityStep.Excess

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

structure Gluing (μ : Measure X) (F : ℕ → X → X → ℝ) : Prop where
  cont : ∀ t, 0 < t → Continuous (fun p : X × X => F t p.1 p.2)
  pos : ∀ t, 0 < t → ∀ x y, 0 < F t x y
  sym : ∀ t, 0 < t → ∀ x y, F t x y = F t y x
  join : ∀ s t, 0 < s → 0 < t → ∀ x, F (s+t) x = act μ (F t) (F s x)

variable {F : ℕ → X → X → ℝ} [SecondCountableTopology X] [μ.IsOpenPosMeasure] [Nonempty X]

structure Line (A : ℕ → ℝ) (c : ℝ) : Prop where
  pos : ∀ t, 3 ≤ t → 0 ≤ A t - t * c
  anti : ∀ t s, 3 ≤ t → t ≤ s → A s - s * c ≤ A t - t * c
  square : ∀ t, 3 ≤ t → exp (A (2*t) - (↑(2*t : ℕ) : ℝ) * c) - 1 ≤
    (exp (A t - t * c) - 1)^2

theorem Line.unique {A : ℕ → ℝ} {a b : ℝ} (h : Line A a) (g : Line A b) : a = b := by
  suffices hh : ∀ x y, Line A x → Line A y → y ≤ x from le_antisymm (hh _ _ g h) (hh _ _ h g)
  intro x y hx hy
  by_contra! hlt
  obtain ⟨n,hn⟩ := exists_nat_gt ((A 3 - 3*x) / (y-x))
  have p := sub_pos.mpr hlt
  rw [div_lt_iff₀ p] at hn
  have h₁ := hx.anti 3 (n+3) le_rfl (by omega)
  have h₂ := hy.pos (n+3) (by omega)
  push_cast at h₁ h₂
  linarith only [h₁,h₂,hn,hlt]

namespace Gluing
variable (h : Gluing μ F)
include h

omit [SecondCountableTopology X] [μ.IsOpenPosMeasure] [Nonempty X] [CompactSpace X]
    [OpensMeasurableSpace X] [IsProbabilityMeasure μ] in
theorem double {t : ℕ} (ht : 0 < t) : F (2*t) = block μ (F t) := by
  rw [two_mul]
  funext x y
  rw [h.join t t ht ht x]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [h.sym t ht x z, h.sym t ht y z, mul_comm]

omit [μ.IsOpenPosMeasure] in
theorem levels : ∃ w l, 0 < l ∧ ∀ t, 0 < t → Level μ (F t) w (l^t) := by
  obtain ⟨v,hv,m,hm,he⟩ := ground μ (h.cont 1 (by decide)) (h.pos 1 (by decide))
  have ev : act μ (F 1) v = m • v := funext he
  refine ⟨v,m,hm,fun t ht => ⟨h.cont t ht,h.pos t ht,h.sym t ht,hv,pow_pos hm t,?_⟩⟩
  induction t, ht using Nat.le_induction with
  | base => simpa only [pow_one] using ev
  | succ t ht ih =>
    funext x
    change dot μ (F (t+1) x) v = _
    rw [h.join _ _ ht (by decide), ← adjoint (h.cont 1 (by decide)) (h.sym 1 (by decide))
      (row_cont (h.cont t ht) x) hv.cont,ev,homogeneous]
    change m * act μ (F t) v x = _
    rw [ih,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,pow_succ]
    ring

variable (hl : 0 < l) (d : ∀ t, 0 < t → Level μ (F t) w (l^t))
include d hl

omit h [SecondCountableTopology X] in
theorem scaled {A : ℕ → ℝ} {t : ℕ} (ht : 0 < t) (eq : A t = log (hs μ (F t))) :
    exp (A t - t * log (l^2)) = hs μ (F t) / (l^t)^2 := by
  have hp := (pow_pos (pow_pos hl t) 2).trans_le (d t ht).lower
  rw [eq,exp_sub,exp_log hp,Real.exp_natCast_mul,exp_log (by positivity),← pow_mul,
    ← pow_mul,mul_comm 2 t]

theorem line {A : ℕ → ℝ} (eq : ∀ t, 3 ≤ t → A t = log (hs μ (F t))) :
    Line A (log (l^2)) := by
  have sc (t : ℕ) (ht : 3 ≤ t) := scaled hl d (by omega : 0 < t) (eq t ht)
  refine ⟨fun t ht => ?_,fun t s ht hs₀ => ?_,fun t ht => ?_⟩
  · rw [← Real.one_le_exp_iff,sc t ht]
    exact (one_le_div (by positivity)).mpr (d t (by omega)).lower
  · induction s, hs₀ using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      apply le_trans _ ih
      rw [← exp_le_exp,sc (k+1) (by omega),sc k (by omega)]
      have b := d 1 (by decide)
      have hd := d k (by omega)
      have ineq (x : X) : dot μ (F (k+1) x) (F (k+1) x) ≤ l^2 * dot μ (F k x) (F k x) := by
        rw [h.join _ _ (by omega) (by decide),← weight_act]
        simpa only [pow_one] using b.upper (row_cont hd.cont x)
      have i := integral_mono (μ := μ) (ci (hs_cont (μ := μ) (d (k+1) (by omega)).cont))
        (ci (continuous_const.mul (hs_cont (μ := μ) hd.cont))) ineq
      change hs μ (F (k+1)) ≤ ∫ x, l^2 * dot μ (F k x) (F k x) ∂μ at i
      rw [integral_const_mul] at i
      change hs μ (F (k+1)) ≤ l^2 * hs μ (F k) at i
      rw [pow_succ l k,mul_pow,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right i (sq_nonneg (l^k))]
  · rw [sc (2*t) (by omega),sc t ht,h.double (by omega : 0 < t),mul_comm 2 t,pow_mul]
    have b := (d t (by omega)).doubling
    field_simp
    linarith only [b]

end Gluing
end YMMassGap.RigidityStep
