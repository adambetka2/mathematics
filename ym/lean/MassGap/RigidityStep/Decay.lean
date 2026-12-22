module

public import MassGap.RigidityStep.Operator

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

omit [CompactSpace X] [TopologicalSpace X] [OpensMeasurableSpace X] [IsProbabilityMeasure μ] in
theorem dot_nn (μ : Measure X) (u : X → ℝ) : 0 ≤ dot μ u u :=
  integral_nonneg fun x => mul_self_nonneg (u x)

omit [CompactSpace X] [TopologicalSpace X] [OpensMeasurableSpace X] [IsProbabilityMeasure μ] in
theorem weight_nn (μ : Measure X) (H : X → X → ℝ) (u : X → ℝ) : 0 ≤ weight μ H u :=
  integral_nonneg fun _ => sq_nonneg _

theorem schwarz [μ.IsOpenPosMeasure] (hu : Continuous u) (hv : Continuous v) :
    dot μ u v ^ 2 ≤ dot μ u u * dot μ v v := by
  by_cases h : ∀ x, u x = 0
  · simp [dot,h]
  push Not at h
  obtain ⟨x,hx⟩ := h
  exact gram_bound hu hv (cp_pos (a := x) (hu.mul hu)
    (fun z => mul_self_nonneg (u z)) (mul_self_pos.mpr hx))

def evolve (μ : Measure X) (K : X → X → ℝ) (l : ℝ) (u : X → ℝ) : ℕ → X → ℝ
  | 0 => u
  | n+1 => l⁻¹ • act μ K (evolve μ K l u n)

structure Vacuum (μ : Measure X) (H : X → X → ℝ) (w : X → ℝ) (l : ℝ) : Prop where
  cont : Continuous (fun p : X × X => H p.1 p.2)
  state : Density μ w
  pos : 0 < l
  eig : act μ (block μ H) w = l • w
  bound : ∀ u, Continuous u → dot μ w u = 0 → 999 * weight μ H u ≤ l * dot μ u u

variable [SecondCountableTopology X] [μ.IsOpenPosMeasure]

theorem of_ratio [Nonempty X] {U : Type} [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [MeasurableSpace U] [OpensMeasurableSpace U] {ν : Measure U} [IsProbabilityMeasure ν]
    [ν.IsOpenPosMeasure] {E : X → X → U → ℝ} (h : Regular E) {b q : ℝ}
    (ratio : long μ ν E b = q * short μ ν E b ^ 2) (hq : 999/1000 ≤ q) :
    ∃ w l, Vacuum μ (half ν E b) w l := by
  let F := half ν E b
  have hc : Continuous (fun p : X × X => F p.1 p.2) :=
    h.half_cont continuous_const continuous_fst continuous_snd
  obtain ⟨v,hv,m,hm,he⟩ := ground μ (block_cont (μ := μ) hc)
    (block_pos (μ := μ) hc (h.half_pos b))
  have ev : act μ (block μ F) v = m • v := funext he
  obtain ⟨f,hf,pf,high,_⟩ := band h ratio
  have low : q * short μ ν E b ≤ m :=
    le_of_mul_le_mul_right (high.trans (maximal hc (h.half_pos b) hv ev hf)) pf
  have vp : 0 < dot μ v v := cp_pos (a := Classical.arbitrary X) (hv.cont.mul hv.cont)
    (fun x => mul_self_nonneg (v x)) (mul_self_pos.mpr (hv.pos _).ne')
  have vw : q * short μ ν E b * dot μ v v ≤ weight μ F v := by
    rw [← quadratic hc hv.cont, ev, homogeneous]
    exact mul_le_mul_of_nonneg_right low vp.le
  refine ⟨v,m,hc,hv,hm,ev,fun g cg og => ?_⟩
  have hr := rescale (μ := μ) (H := F) v (B := 1) (l := (1-q)*short μ ν E b)
    (fun z cz pz oz => by
      rw [one_mul]
      exact orthogonal_bound h v hv.cont vp vw z cz pz oz) g cg og
  rw [one_mul] at hr
  have hl : 999 * ((1-q)*short μ ν E b) ≤ m := by
    apply le_trans _ low
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hq]) (h.short_pos b).le
  linarith only [hr, mul_le_mul_of_nonneg_right hl (dot_nn μ g)]

namespace Vacuum

variable (d : Vacuum μ H w l)
include d

omit [μ.IsOpenPosMeasure] in
theorem centered (hu : Continuous u) (ho : dot μ w u = 0) :
    dot μ w (act μ (block μ H) u) = 0 := by
  rw [symmetric d.cont d.state.cont hu, d.eig, homogeneous, swap, ho, mul_zero]

theorem contract (hu : Continuous u) (ho : dot μ w u = 0) :
    let v := l⁻¹ • act μ (block μ H) u
    999^2 * dot μ v v ≤ dot μ u u := by
  let y := act μ (block μ H) u
  have cy : Continuous y := act_cont (block_cont d.cont) hu
  have oy := d.centered hu ho
  have hs : dot μ y y ^ 2 ≤ weight μ H y * weight μ H u := by
    have e : dot μ y y = dot μ (act μ H y) (act μ H u) := energy d.cont cy hu
    rw [e, ← quadratic d.cont cy, ← quadratic d.cont hu, energy d.cont cy cy, energy d.cont hu hu]
    exact schwarz (act_cont d.cont cy) (act_cont d.cont hu)
  have hl := d.pos
  have hh : 999^2 * dot μ y y ≤ l^2 * dot μ u u := by
    rcases (dot_nn μ y).eq_or_lt with hz | hz
    · rw [← hz, mul_zero]
      exact mul_nonneg (sq_nonneg _) (dot_nn μ u)
    apply le_of_mul_le_mul_right _ hz
    have p := mul_le_mul (d.bound y cy oy) (d.bound u hu ho)
      (mul_nonneg (by norm_num) (weight_nn μ H u)) (mul_nonneg hl.le hz.le)
    linarith only [p,hs]
  intro v
  have he : dot μ v v = l⁻¹ * (l⁻¹ * dot μ y y) := by
    change dot μ (l⁻¹ • y) (l⁻¹ • y) = _
    rw [homogeneous, swap, homogeneous]
  rw [he]
  field_simp
  linarith only [hh]

end Vacuum
end YMMassGap.RigidityStep
