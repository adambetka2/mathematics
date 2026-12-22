module

public import Gromov.Quantum.ThermalScale.Wilson

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open YMMassGap MeasureTheory Filter Topology Set
namespace Gromov.Quantum.ThermalScale

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]

def dot (μ : Measure X) (f g : X → ℝ) := ∫ z, f z * g z ∂μ

def weight (μ : Measure X) (H : X → X → ℝ) (f : X → ℝ) :=
  ∫ x, dot μ (H x) f ^ 2 ∂μ

omit [CompactSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    [IsProbabilityMeasure μ] in
theorem swap (f g : X → ℝ) : dot μ f g = dot μ g f := by
  unfold dot
  simp_rw [mul_comm (f _) (g _)]

theorem residual {a f g : X → ℝ} (ha : Continuous a) (hf : Continuous f)
    (hg : Continuous g) (c : ℝ) :
    dot μ (fun z => a z - c*f z) g = dot μ a g - c*dot μ f g := by
  unfold dot
  simp only [sub_mul,mul_assoc]
  rw [integral_sub (ci (by fun_prop)) (ci (by fun_prop)),integral_const_mul]

theorem two {a f g : X → ℝ} (ha : Continuous a) (hf : Continuous f)
    (hg : Continuous g) (pf : 0 < dot μ f f) (pg : dot μ g g = 1)
    (orth : dot μ f g = 0) :
    dot μ a f ^ 2 / dot μ f f + dot μ a g ^ 2 ≤ dot μ a a := by
  let c := dot μ a f / dot μ f f
  let w z := a z - c*f z
  have hw : Continuous w := by unfold w; fun_prop
  have h : dot μ g w ^ 2 ≤ dot μ g g * dot μ w w :=
    gram_bound hg hw (by change 0 < dot μ g g; rw [pg]; norm_num)
  rw [pg, one_mul, swap g w, residual ha hf hg, orth,mul_zero,sub_zero,
    residual ha hf hw,swap a w,swap f w,residual ha hf ha,residual ha hf hf,swap f a] at h
  have car : c*dot μ f f = dot μ a f := div_mul_cancel₀ _ pf.ne'
  rw [car, sub_self, mul_zero, sub_zero, show c * dot μ a f =
    dot μ a f ^ 2 / dot μ f f by unfold c; ring] at h
  linarith

variable {U : Type} [TopologicalSpace U] [CompactSpace U] [Nonempty U]
  [MeasurableSpace U] [OpensMeasurableSpace U] {ν : Measure U} [IsProbabilityMeasure ν]
  [ν.IsOpenPosMeasure] [μ.IsOpenPosMeasure]
  {E : X → X → U → ℝ} (h : Regular E)

include h

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] [IsProbabilityMeasure μ]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U] [OpensMeasurableSpace U]
    [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure] [μ.IsOpenPosMeasure] h in
theorem g_weight (b : ℝ) (x : X) :
    weight μ (half ν E b) (half ν E b x) =
    ∫ y, gram μ ν E b x y ^ 2 ∂μ := by
  unfold weight
  apply integral_congr_ae
  filter_upwards with y
  rw [swap]
  rfl

omit [Nonempty U] [ν.IsOpenPosMeasure] in
theorem witness [Nonempty X] {b q : ℝ} (eq : long μ ν E b = q * short μ ν E b ^ 2) :
    ∃ x, q * short μ ν E b * gram μ ν E b x x ≤ weight μ (half ν E b) (half ν E b x) := by
  have hc : Continuous (fun x => gram μ ν E b x x) :=
    h.gram_cont continuous_const continuous_id continuous_id
  have hd : Continuous (fun x => ∫ y, gram μ ν E b x y ^ 2 ∂μ) :=
    cp ((h.gram_cont continuous_const continuous_fst continuous_snd).pow 2)
  by_contra! contra
  have ht (x : X) : (∫ y, gram μ ν E b x y ^ 2 ∂μ) < q * short μ ν E b * gram μ ν E b x x :=
    (g_weight (μ := μ) (ν := ν) (E := E) b x).symm.trans_lt (contra x)
  have he := cp_pos (μ := μ) (a := Classical.arbitrary X)
    (f := fun x => q*short μ ν E b*gram μ ν E b x x - ∫ y, gram μ ν E b x y ^ 2 ∂μ)
    ((continuous_const.mul hc).sub hd) (fun x => sub_nonneg.mpr (ht x).le)
    (sub_pos.mpr (ht _))
  erw [integral_sub (ci (continuous_const.mul hc)) (ci hd), integral_const_mul] at he
  change 0 < q*short μ ν E b * short μ ν E b - long μ ν E b at he
  linarith only [he,eq]

omit [Nonempty U] [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure] in
theorem orthogonal_bound {b q : ℝ} (f : X → ℝ) (cf₀ : Continuous f) (pf : 0 < dot μ f f)
    (hx : q * short μ ν E b * dot μ f f ≤ weight μ (half ν E b) f)
    (g : X → ℝ) (hg : Continuous g) (pg : dot μ g g = 1) (orth : dot μ f g = 0) :
    weight μ (half ν E b) g ≤ (1-q) * short μ ν E b := by
  let H := half ν E b
  have hc (z) : Continuous (H z) := h.half_cont continuous_const continuous_const continuous_id
  have c (w : X → ℝ) (hw : Continuous w) : Continuous (fun z => dot μ (H z) w ^ 2) := by
    refine Continuous.pow (cp ?_) _
    exact (h.half_cont continuous_const continuous_fst continuous_snd).mul (hw.comp continuous_snd)
  have cf := (c f cf₀).div_const (dot μ f f)
  have cg := c g hg
  have s (z) := two (hc z) cf₀ hg pf pg orth
  have d : Continuous (fun z => dot μ (H z) (H z)) :=
    h.gram_cont continuous_const continuous_id continuous_id
  have he := integral_mono (μ := μ) (ci (cf.add cg)) (ci d) s
  erw [integral_add (ci cf) (ci cg),integral_div] at he
  change weight μ H f / dot μ f f + weight μ H g ≤ short μ ν E b at he
  have low : q * short μ ν E b ≤ weight μ H f / dot μ f f := (le_div_iff₀ pf).mpr hx
  change weight μ H g ≤ _
  linarith only [he,low]

theorem band [Nonempty X] {b q : ℝ} (eq : long μ ν E b = q * short μ ν E b ^ 2) :
    ∃ f : X → ℝ, Continuous f ∧ 0 < dot μ f f ∧
      q * short μ ν E b * dot μ f f ≤ weight μ (half ν E b) f ∧
      ∀ g : X → ℝ, Continuous g → dot μ g g = 1 → dot μ f g = 0 →
        weight μ (half ν E b) g ≤ (1-q) * short μ ν E b := by
  obtain ⟨x,hx⟩ := witness h eq
  let H := half ν E b
  let f := H x
  have hc (z) : Continuous (H z) := h.half_cont continuous_const continuous_const continuous_id
  have pf : 0 < dot μ f f := h.gram_pos _ _ _
  exact ⟨f,hc x,pf,hx,orthogonal_bound h f (hc x) pf hx⟩

end Gromov.Quantum.ThermalScale
