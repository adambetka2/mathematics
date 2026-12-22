module

public import Gromov.Quantum.ThermalScale.Band
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale

namespace YMMassGap.RigidityStep

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {K : X → X → ℝ} {a b : ℝ}

def act (μ : Measure X) (K : X → X → ℝ) (u : X → ℝ) (x : X) :=
  ∫ y, K x y * u y ∂μ

theorem act_cont (hc : Continuous (fun p : X × X => K p.1 p.2))
    {u : X → ℝ} (hu : Continuous u) : Continuous (act μ K u) :=
  cp (hc.mul (hu.comp continuous_snd))

omit [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem row_cont (hc : Continuous (fun p : X × X => K p.1 p.2)) (x : X) :
    Continuous (K x) := hc.comp (continuous_const.prodMk continuous_id)

structure Bounds (K : X → X → ℝ) (a b : ℝ) : Prop where
  cont : Continuous (fun p : X × X => K p.1 p.2)
  pos : 0 < a
  order : a ≤ b
  range : ∀ x y, a ≤ K x y ∧ K x y ≤ b

structure Density (μ : Measure X) (u : X → ℝ) : Prop where
  cont : Continuous u
  pos : ∀ x, 0 < u x
  mass : ∫ x, u x ∂μ = 1

def total (μ : Measure X) (K : X → X → ℝ) (u : X → ℝ) :=
  ∫ x, act μ K u x ∂μ

def advance (μ : Measure X) (K : X → X → ℝ) (u : X → ℝ) (x : X) :=
  act μ K u x / total μ K u

def stages (μ : Measure X) (K : X → X → ℝ) : ℕ → X → ℝ
  | 0 => fun _ => 1
  | n+1 => advance μ K (stages μ K n)

variable (d : Bounds K a b) {u v : X → ℝ}
namespace Bounds
include d

omit [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem top : 0 < b := d.pos.trans_le d.order

theorem kernel (h : Density μ u) (x : X) :
    a ≤ act μ K u x ∧ act μ K u x ≤ b := by
  have it := ci (μ := μ) ((row_cont d.cont x).mul h.cont)
  have hlo := integral_mono (ci (continuous_const.mul h.cont)) it
    (fun y => mul_le_mul_of_nonneg_right (d.range x y).1 (h.pos y).le)
  have hhi := integral_mono it (ci (continuous_const.mul h.cont))
    (fun y => mul_le_mul_of_nonneg_right (d.range x y).2 (h.pos y).le)
  simp only [Pi.mul_apply] at hlo hhi
  rw [integral_const_mul, h.mass, mul_one] at hlo hhi
  exact ⟨hlo,hhi⟩

theorem limits (h : Density μ u) : a ≤ total μ K u ∧ total μ K u ≤ b := by
  have it := ci (μ := μ) (act_cont (μ := μ) d.cont h.cont)
  exact ⟨by simpa [total] using integral_mono (integrable_const a) it fun x => (d.kernel h x).1,
    by simpa [total] using integral_mono it (integrable_const b) fun x => (d.kernel h x).2⟩

theorem tp (h : Density μ u) : 0 < total μ K u := d.pos.trans_le (d.limits h).1

theorem nextD (h : Density μ u) : Density μ (advance μ K u) := by
  refine ⟨(act_cont d.cont h.cont).div_const _, fun x =>
    div_pos (d.pos.trans_le (d.kernel h x).1) (d.tp h), ?_⟩
  unfold advance
  rw [integral_div]
  exact div_self (d.tp h).ne'

theorem valid (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) :
    Density μ (stages μ K n) := by
  induction n with
  | zero => exact ⟨continuous_const,fun _ => one_pos,by simp [stages]⟩
  | succ n ih => exact d.nextD ih

theorem bounded (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) (x : X) :
    a/b ≤ stages μ K n x ∧ stages μ K n x ≤ b/a := by
  cases n with
  | zero =>
    exact ⟨(div_le_one d.top).mpr d.order,(one_le_div d.pos).mpr d.order⟩
  | succ n =>
    have h := d.valid μ n
    exact ⟨div_le_div₀ (d.pos.le.trans (d.kernel h x).1) (d.kernel h x).1 (d.tp h) (d.limits h).2,
      div_le_div₀ d.top.le (d.kernel h x).2 d.pos (d.limits h).1⟩

omit d in
theorem scaled {k : X → ℝ} (ck : Continuous k) {s c : ℝ} (h : Density μ u) :
    (∫ y, (k y - c) * (s * u y) ∂μ) = s * ((∫ y, k y*u y ∂μ) - c) := by
  have := h.cont
  simp only [mul_left_comm (k _ - c) s, sub_mul]
  rw [integral_const_mul, integral_sub (ci (by fun_prop)) (ci (by fun_prop)),
    integral_const_mul, h.mass, mul_one]

omit d in
theorem compare (hu : Density μ u) (hv : Density μ v) {s t : ℝ}
    (h : ∀ x, s * v x ≤ t * u x) :
    s ≤ t := by
  have hh : (∫ x, s * v x ∂μ) ≤ ∫ x, t * u x ∂μ :=
    integral_mono (ci (by have := hv.cont; fun_prop)) (ci (by have := hu.cont; fun_prop)) h
  simpa only [integral_const_mul,hu.mass,hv.mass,mul_one] using hh

theorem transfer (hu : Density μ u) (hv : Density μ v) {s t : ℝ}
    (h : ∀ y, s * v y ≤ t * u y) (x : X) (c : ℝ) (hc : c ≤ a) :
    s*(act μ K v x-c) ≤ t*(act μ K u x-c) := by
  unfold act
  have hk := row_cont d.cont x
  rw [← scaled hk hv, ← scaled hk hu]
  have := hu.cont
  have cv := hv.cont
  exact integral_mono (ci (by fun_prop)) (ci (by fun_prop)) (fun y =>
    mul_le_mul_of_nonneg_left (h y) (sub_nonneg.mpr (hc.trans (d.range x y).1)))

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] [IsProbabilityMeasure μ]
    d in
def Close (u v : X → ℝ) (e : ℝ) := ∃ s > 0, ∀ x, s*v x ≤ u x ∧ u x ≤ s*(1+e)*v x

theorem shrink (hu : Density μ u) (hv : Density μ v) {e : ℝ} (he : 0 ≤ e)
    (huv : Close u v e) :
    Close (advance μ K u) (advance μ K v) (e*(1-a/b)) := by
  obtain ⟨s,hs,hh⟩ := huv
  have hn := d.tp hu
  have hm := d.tp hv
  have hp := div_pos d.pos d.top
  have hq := sub_nonneg.mpr ((div_le_one d.top).mpr d.order)
  let t := (1-a/b)*s+a/b
  have ht : 0 < t := add_pos_of_nonneg_of_pos (mul_nonneg hq hs.le) hp
  refine ⟨t*total μ K v / total μ K u, div_pos (mul_pos ht hm) hn, fun x => ?_⟩
  have hx := d.pos.trans_le (d.kernel hv x).1
  have ha : a/b*act μ K v x ≤ a := by
    refine le_trans (mul_le_mul_of_nonneg_left (d.kernel hv x).2 hp.le) ?_
    rw [div_mul_cancel₀ _ d.top.ne']
  have lo := d.transfer hu hv (s := s) (t := 1) (fun y => by simpa using (hh y).1)
    x _ ha
  have hi := d.transfer hv hu (s := 1) (t := s*(1+e)) (fun y => by simpa using (hh y).2)
    x _ ha
  have hs₁ : s ≤ 1 := compare hu hv (fun y => by simpa using (hh y).1)
  have st : s ≤ t := by
    unfold t
    linarith only [mul_nonneg hp.le (sub_nonneg.mpr hs₁)]
  have l : t * act μ K v x ≤ act μ K u x := by unfold t; linarith only [lo]
  have r : act μ K u x ≤ t*(1+e*(1-a/b))*act μ K v x := by
    have pr := mul_le_mul_of_nonneg_right st (mul_nonneg (mul_nonneg he hq) hx.le)
    unfold t at *
    linarith only [hi,pr]
  unfold advance
  constructor
  · convert div_le_div_of_nonneg_right l hn.le using 1
    field_simp
  · convert div_le_div_of_nonneg_right r hn.le using 1
    field_simp

theorem converges (μ : Measure X) [IsProbabilityMeasure μ] :
    ∃ w : C(X,ℝ), ∀ x, Tendsto (fun n => stages μ K n x) atTop (𝓝 (w x)) := by
  let seq : ℕ → C(X,ℝ) := fun n => ⟨stages μ K n,(d.valid μ n).cont⟩
  let q := 1-a/b
  let B := b/a
  have hp := d.pos
  have hb := d.top
  have hB : 0 < B := div_pos hb hp
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one hb).mpr d.order)
  have hc : ∀ n : ℕ, Close (stages μ K (n+1)) (stages μ K n) (B^2*q^n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨a/b,div_pos hp hb,fun x => ?_⟩
      have hh := d.bounded μ 1 x
      rw [show stages μ K 0 x = 1 from rfl, mul_one, mul_one, pow_zero, mul_one]
      refine ⟨hh.1, hh.2.trans ?_⟩
      have he : a/b*B^2=B := by unfold B; field_simp
      linarith only [he, (div_pos hp hb)]
    | succ n ih =>
      rw [pow_succ q,← mul_assoc]
      exact d.shrink (d.valid μ _) (d.valid μ _) (by positivity) ih
  have hca : CauchySeq seq := by
    apply cauchySeq_of_le_geometric q (B^2 * B) (by unfold q; linarith [div_pos hp hb])
    intro n
    rw [ContinuousMap.dist_le (by positivity)]
    obtain ⟨s,hs,hh⟩ := hc n
    let e := B^2 * q^n
    have hu := d.valid μ (n+1)
    have hv := d.valid μ n
    have hs₁ : s ≤ 1 := compare hu hv (fun x => by simpa using (hh x).1)
    have hs₂ : 1 ≤ s*(1+e) := compare hv hu (fun x => by simpa using (hh x).2)
    intro x
    have h₁ := (d.bounded μ n x).2
    have he : 0 ≤ e := by unfold e; positivity
    have h₂ : e * stages μ K n x ≤ e * B := mul_le_mul_of_nonneg_left h₁ he
    have h₃ : s * e * stages μ K n x ≤ e * B := by
      rw [mul_assoc]
      exact le_trans (mul_le_of_le_one_left (mul_nonneg he (hv.pos x).le) hs₁) h₂
    have h₄ := mul_le_mul_of_nonneg_right hs₁ (hv.pos x).le
    have h₅ := mul_le_mul_of_nonneg_right hs₂ (hv.pos x).le
    have hhx : s * stages μ K n x ≤ stages μ K (n+1) x ∧
        stages μ K (n+1) x ≤ s*(1+e)*stages μ K n x := hh x
    rw [show B^2*B*q^n = e*B by unfold e; ring]
    change dist (stages μ K n x) (stages μ K (n+1) x) ≤ e*B
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith only [hhx.1,hhx.2,h₃,h₄,h₅]
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hca
  exact ⟨w, fun x => (ContinuousMap.tendsto_iff_tendstoUniformly.mp hw).tendsto_at x⟩

theorem ground (μ : Measure X) [IsProbabilityMeasure μ] :
    ∃ w : X → ℝ, Density μ w ∧ ∃ l : ℝ, 0 < l ∧ ∀ x, act μ K w x = l*w x := by
  obtain ⟨w,hw⟩ := d.converges μ
  have hp := d.pos
  have hb := d.top
  have hm : Density μ w := by
    refine ⟨w.continuous,fun x => (div_pos hp hb).trans_le
      (ge_of_tendsto (hw x) (Eventually.of_forall fun n => (d.bounded μ n x).1)),?_⟩
    have lim := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := stages μ K) (f := ⇑w) (fun _ => b/a)
      (fun i => (d.valid μ i).cont.aestronglyMeasurable) (integrable_const _)
      (fun i => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_pos ((d.valid μ i).pos x)]
        exact (d.bounded μ i x).2)
      (Eventually.of_forall hw)
    exact tendsto_nhds_unique lim (by simp_rw [fun i => (d.valid μ i).mass]; exact tendsto_const_nhds)
  have hf (n : ℕ) := (d.valid μ n).cont
  have hact (x : X) : Tendsto (fun n => act μ K (stages μ K n) x) atTop (𝓝 (act μ K w x)) := by
    have hx := row_cont d.cont x
    apply tendsto_integral_of_dominated_convergence (fun _ => b * (b/a))
    · exact fun n => (hx.mul (hf n)).aestronglyMeasurable
    · exact integrable_const _
    · refine fun n => Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs,abs_of_pos (mul_pos (hp.trans_le (d.range x y).1) ((d.valid μ n).pos y))]
      exact mul_le_mul (d.range x y).2 (d.bounded μ n y).2 ((d.valid μ n).pos y).le hb.le
    · exact Eventually.of_forall fun y => tendsto_const_nhds.mul (hw y)
  have htot : Tendsto (fun n => total μ K (stages μ K n)) atTop (𝓝 (total μ K w)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => b)
    · exact fun n => (act_cont d.cont (hf n)).aestronglyMeasurable
    · exact integrable_const _
    · refine fun n => Eventually.of_forall fun x => ?_
      have ht := d.kernel (d.valid μ n) x
      rw [Real.norm_eq_abs,abs_of_pos (hp.trans_le ht.1)]
      exact ht.2
    · exact Eventually.of_forall hact
  refine ⟨w,hm,_,d.tp hm,fun x => ?_⟩
  have hshift := (hw x).comp (tendsto_add_atTop_nat 1)
  have e : act μ K w x / total μ K w = w x :=
    tendsto_nhds_unique ((hact x).div htot (d.tp hm).ne') hshift
  rw [mul_comm]
  exact (div_eq_iff (d.tp hm).ne').mp e

end Bounds

theorem ground [Nonempty X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hc : Continuous (fun p : X × X => K p.1 p.2)) (hp : ∀ x y, 0 < K x y) :
    ∃ w : X → ℝ, Density μ w ∧ ∃ l : ℝ, 0 < l ∧ ∀ x, act μ K w x = l*w x := by
  obtain ⟨p,_,lo⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  obtain ⟨q,_,hi⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  have h : Bounds K (K p.1 p.2) (K q.1 q.2) :=
    ⟨hc,hp _ _,lo (mem_univ q),fun x y => ⟨lo (mem_univ (x,y)),hi (mem_univ (x,y))⟩⟩
  exact h.ground μ

end YMMassGap.RigidityStep
