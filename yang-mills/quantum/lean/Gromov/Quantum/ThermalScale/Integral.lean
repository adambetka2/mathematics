module

public import MassGap.Lattice.Wilson4D

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open YMMassGap MeasureTheory Filter Topology Set
namespace Gromov.Quantum.ThermalScale

open Real

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]

theorem ci {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem cp {Y : Type} [TopologicalSpace Y] {f : Y → X → ℝ}
    (hf : Continuous (fun p : Y × X => f p.1 p.2)) :
    Continuous (fun y => ∫ x, f y x ∂μ) :=
  continuousOn_univ.mp (continuousOn_integral_of_compact_support (f := f)
    isCompact_univ hf.continuousOn (by simp))

theorem cp_pos [μ.IsOpenPosMeasure] {f : X → ℝ} {a : X}
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) (hp : 0 < f a) :
    0 < ∫ x, f x ∂μ :=
  integral_pos_of_integrable_nonneg_ne_zero hf (ci hf) hn hp.ne'

omit [CompactSpace X] [IsProbabilityMeasure μ] in
theorem subst_integral {g : X → X} (hg : MeasurePreserving g μ μ) {f : X → ℝ}
    (hf : Continuous f) : (∫ x, f (g x) ∂μ) = ∫ x, f x ∂μ := by
  rw [← integral_map hg.measurable.aemeasurable hf.aestronglyMeasurable, hg.map_eq]

theorem gram_bound {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (pos : 0 < ∫ x, f x * f x ∂μ) :
    (∫ x, f x * g x ∂μ)^2 ≤ (∫ x, f x * f x ∂μ) * (∫ x, g x * g x ∂μ) := by
  let a := ∫ x, f x * f x ∂μ
  let b := ∫ x, f x * g x ∂μ
  let c := ∫ x, g x * g x ∂μ
  have hh : 0 ≤ ∫ x, b^2 * (f x*f x) - 2*a*b * (f x*g x) + a^2 * (g x*g x) ∂μ := by
    refine integral_nonneg fun x => ?_
    change (0:ℝ) ≤ _
    nlinarith only [sq_nonneg (b*f x-a*g x)]
  rw [integral_add (ci (by fun_prop)) (ci (by fun_prop)),
      integral_sub (ci (by fun_prop)) (ci (by fun_prop)), integral_const_mul, integral_const_mul,
      integral_const_mul] at hh
  change 0 ≤ b^2*a - 2*a*b*b + a^2*c at hh
  apply (mul_le_mul_iff_right₀ pos).mp
  change a*b^2 ≤ a*(a*c)
  linarith only [hh]

theorem prod_bound {f g : X → ℝ} {M : ℝ} (hf : Continuous f) (hg : Continuous g)
    (bound : ∀ x y, f x*g y ≤ M) :
    (∫ x, f x ∂μ) * (∫ y, g y ∂μ) ≤ M := by
  rw [← integral_mul_const]
  refine (integral_mono (ci (hf.mul continuous_const)) (integrable_const M) ?_).trans (by simp)
  intro x
  change f x * (∫ y, g y ∂μ) ≤ M
  rw [← integral_const_mul]
  exact (integral_mono (ci (continuous_const.mul hg)) (integrable_const M)
    (bound x)).trans (by simp)

variable {U : Type} [TopologicalSpace U] [CompactSpace U]
  [MeasurableSpace U] [OpensMeasurableSpace U]
  {ν : Measure U} [IsProbabilityMeasure ν]

def half (ν : Measure U) (E : X → X → U → ℝ) (b : ℝ) (x z : X) :=
  ∫ u, exp (-b * E x z u) ∂ν

def gram (μ : Measure X) (ν : Measure U) (E : X → X → U → ℝ) (b : ℝ) (x y : X) :=
  ∫ z, half ν E b x z * half ν E b y z ∂μ

def short (μ : Measure X) (ν : Measure U) (E : X → X → U → ℝ) (b : ℝ) :=
  ∫ x, gram μ ν E b x x ∂μ

def long (μ : Measure X) (ν : Measure U) (E : X → X → U → ℝ) (b : ℝ) :=
  ∫ x, ∫ y, gram μ ν E b x y ^ 2 ∂μ ∂μ

def Regular (E : X → X → U → ℝ) :=
  Continuous (fun p : X × X × U => E p.1 p.2.1 p.2.2)

variable {E : X → X → U → ℝ} (h : Regular E)

include h

omit [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [CompactSpace U] [MeasurableSpace U] [OpensMeasurableSpace U] in
theorem Regular.cost {Y : Type} [TopologicalSpace Y] {x z : Y → X} {u : Y → U}
    (hx : Continuous x) (hz : Continuous z) (hu : Continuous u) :
    Continuous (fun t => E (x t) (z t) (u t)) :=
  Continuous.comp h (hx.prodMk (hz.prodMk hu))

omit [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem Regular.half_cont {Y : Type} [TopologicalSpace Y] {b : Y → ℝ} {x z : Y → X}
    (hb : Continuous b) (hx : Continuous x) (hz : Continuous z) :
    Continuous (fun p => half ν E (b p) (x p) (z p)) := by
  apply cp
  exact ((hb.comp continuous_fst).neg.mul
    (h.cost (hx.comp continuous_fst) (hz.comp continuous_fst) continuous_snd)).rexp

theorem Regular.gram_cont {Y : Type} [TopologicalSpace Y] {b : Y → ℝ} {x y : Y → X}
    (hb : Continuous b) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun p => gram μ ν E (b p) (x p) (y p)) := by
  apply cp
  exact (h.half_cont (hb.comp continuous_fst) (hx.comp continuous_fst) continuous_snd).mul
    (h.half_cont (hb.comp continuous_fst) (hy.comp continuous_fst) continuous_snd)

theorem Regular.short_cont : Continuous (short μ ν E) := by
  apply cp
  exact h.gram_cont continuous_fst continuous_snd continuous_snd

theorem Regular.long_cont : Continuous (long μ ν E) := by
  apply cp
  apply cp
  exact (h.gram_cont (continuous_fst.comp continuous_fst)
    (continuous_snd.comp continuous_fst) continuous_snd).pow 2

variable [ν.IsOpenPosMeasure] [Nonempty U]

omit [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem Regular.half_pos (b : ℝ) (x z : X) : 0 < half ν E b x z := by
  apply cp_pos (a := Classical.arbitrary U)
  · exact (continuous_const.mul (h.cost continuous_const continuous_const continuous_id)).rexp
  · exact fun _ => (exp_pos _).le
  · exact exp_pos _

variable [μ.IsOpenPosMeasure]

theorem Regular.gram_pos (b : ℝ) (x y : X) : 0 < gram μ ν E b x y :=
  cp_pos (a := x) ((h.half_cont continuous_const continuous_const continuous_id).mul
    (h.half_cont continuous_const continuous_const continuous_id))
    (fun _ => mul_nonneg (h.half_pos _ _ _).le (h.half_pos _ _ _).le)
    (mul_pos (h.half_pos _ _ _) (h.half_pos _ _ _))

theorem Regular.cs (b : ℝ) (x y : X) :
    gram μ ν E b x y ^ 2 ≤ gram μ ν E b x x * gram μ ν E b y y :=
  gram_bound (h.half_cont continuous_const continuous_const continuous_id)
    (h.half_cont continuous_const continuous_const continuous_id) (h.gram_pos b x x)

theorem Regular.short_pos [Nonempty X] (b : ℝ) : 0 < short μ ν E b :=
  cp_pos (a := Classical.arbitrary X) (h.gram_cont continuous_const continuous_id continuous_id)
    (fun x => (h.gram_pos b x x).le) (h.gram_pos _ _ _)

omit [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure] [Nonempty U] in
theorem Regular.decay {b δ : ℝ} (hb : 0 ≤ b) (x y : X)
    (test : ∀ z u v, δ ≤ E x z u + E y z v) :
    gram μ ν E b x y ≤ exp (-b*δ) := by
  refine (integral_mono (ci ((h.half_cont continuous_const continuous_const continuous_id).mul
    (h.half_cont continuous_const continuous_const continuous_id))) (integrable_const (exp (-b*δ))) ?_).trans (by simp)
  intro z
  change half ν E b x z * half ν E b y z ≤ exp (-b*δ)
  apply prod_bound
  · exact (continuous_const.mul (h.cost continuous_const continuous_const continuous_id)).rexp
  · exact (continuous_const.mul (h.cost continuous_const continuous_const continuous_id)).rexp
  intro u v
  rw [← Real.exp_add, ← mul_add, Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left (test _ _ _) (by linarith)

omit [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure] [Nonempty U] [CompactSpace X] [IsProbabilityMeasure μ] in
theorem Regular.flip (b : ℝ) {F : X → X} {G : U → U}
    (m : MeasurePreserving F μ μ) (k : MeasurePreserving G ν ν)
    (action : ∀ x y u, E (F x) (F y) (G u) = E x y u) (x : X) :
    gram μ ν E b (F x) (F x) = gram μ ν E b x x := by
  have eq (z : X) : half ν E b (F x) (F z) = half ν E b x z := by
    unfold half
    rw [← subst_integral k (f := fun u => exp (-b * E (F x) (F z) u))
      (continuous_const.mul (h.cost continuous_const continuous_const continuous_id)).rexp]
    simp_rw [action]
  unfold gram
  rw [← subst_integral m (f := fun z => half ν E b (F x) z * half ν E b (F x) z)
    ((h.half_cont continuous_const continuous_const continuous_id).mul
     (h.half_cont continuous_const continuous_const continuous_id))]
  simp_rw [eq]

end Gromov.Quantum.ThermalScale
