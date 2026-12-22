module

public import MassGap.Final.Boxes
public import MassGap.ContinuumBridge.OSInput

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false

open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep YMMassGap.ContinuumTarget YMMassGap.Torus

namespace YMMassGap.ContinuumBridge

def mkSymmetricPlan (M t step s : ℕ) (ht : 3 ≤ t) (hstep : t ≤ step) (hs : 0 < s)
    (hfit : s + 2 * step < M) : Torus.Plan where
  N := 2 * M
  t := t
  step := step
  s := s
  E := 2 * M - s
  ht := ht
  hn := by omega
  long := hstep
  gap := hs
  outside := by omega
  fits := by omega
  a k := M - s - k * step
  half k hk := by
    have hks : k * step ≤ 2 * step := Nat.mul_le_mul_right step hk
    constructor <;> omega

theorem eventually_symmetric_plan {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    {a : ℕ → ℝ} {M t : ℕ → ℕ}
    (ha_pos : ∀ i, 0 < a i)
    (ha_zero : Tendsto a atTop (𝓝 0))
    (ht : ∀ i, 3 ≤ t i)
    (ht_le : ∀ᶠ i in atTop, 2 * a i * (t i : ℝ) ≤ h)
    (hL_inf : Tendsto (fun i => 2 * a i * (M i : ℝ)) atTop atTop)
    (hsize : Tendsto (fun i => ((2 * M i : ℕ) : ℝ) / (6 * (t i : ℝ))) atTop atTop) :
    ∃ (i₀ : ℕ) (p : ℕ → Torus.Plan),
      (∀ i, (p i).N = 2 * M (i + i₀) ∧ (p i).t = t (i + i₀)) ∧
      Tendsto (fun i => ((p i).N : ℝ) / (6 * ((p i).t : ℝ))) atTop atTop ∧
      Tendsto (fun i => 2 * a (i + i₀) * ((p i).step : ℝ)) atTop (𝓝 h) ∧
      Tendsto (fun i => 2 * a (i + i₀) * ((p i).s : ℝ)) atTop (𝓝 s) := by
  let stepN : ℕ → ℕ := fun i => ⌈h / (2 * a i)⌉₊
  let sN : ℕ → ℕ := fun i => max 1 ⌈s / (2 * a i)⌉₊
  have h2a_pos (i : ℕ) : 0 < 2 * a i := by linarith [ha_pos i]
  have h2a_zero : Tendsto (fun i => 2 * a i) atTop (𝓝 0) := by
    simpa [mul_zero] using ha_zero.const_mul (2 : ℝ)
  have hstep_ge : ∀ᶠ i in atTop, t i ≤ stepN i := by
    filter_upwards [ht_le] with i hi
    have hdiv : (t i : ℝ) ≤ h / (2 * a i) := (le_div_iff₀ (h2a_pos i)).mpr (by linarith)
    exact Nat.le_ceil _ |> fun hceil => by exact_mod_cast hdiv.trans hceil
  have hstep_lim : Tendsto (fun i => 2 * a i * (stepN i : ℝ)) atTop (𝓝 h) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [add_zero] using h2a_zero.const_add h) ?_ ?_
    · intro i
      have hceil : h / (2 * a i) ≤ (stepN i : ℝ) := Nat.le_ceil _
      have := mul_le_mul_of_nonneg_left hceil (h2a_pos i).le
      rwa [mul_div_cancel₀ _ (h2a_pos i).ne'] at this
    · intro i
      have hceil : (stepN i : ℝ) < h / (2 * a i) + 1 :=
        Nat.ceil_lt_add_one (div_nonneg hh.le (h2a_pos i).le)
      have := mul_le_mul_of_nonneg_left hceil.le (h2a_pos i).le
      rw [mul_add, mul_div_cancel₀ _ (h2a_pos i).ne', mul_one] at this
      exact this
  have hs_lim : Tendsto (fun i => 2 * a i * (sN i : ℝ)) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [add_zero] using h2a_zero.const_add s) ?_ ?_
    · intro i
      have hceil : s / (2 * a i) ≤ (sN i : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
      have := mul_le_mul_of_nonneg_left hceil (h2a_pos i).le
      rwa [mul_div_cancel₀ _ (h2a_pos i).ne'] at this
    · intro i
      have h1 : (sN i : ℝ) ≤ max 1 (s / (2 * a i) + 1) := by
        simp only [sN, Nat.cast_max, Nat.cast_one]
        exact max_le_max_left 1 (Nat.ceil_lt_add_one (div_nonneg hs (h2a_pos i).le)).le
      have hmax : max (1 : ℝ) (s / (2 * a i) + 1) = s / (2 * a i) + 1 :=
        max_eq_right (by linarith [div_nonneg hs (h2a_pos i).le])
      rw [hmax] at h1
      have := mul_le_mul_of_nonneg_left h1 (h2a_pos i).le
      rw [mul_add, mul_div_cancel₀ _ (h2a_pos i).ne', mul_one] at this
      exact this
  have hfit_ev : ∀ᶠ i in atTop, sN i + 2 * stepN i < M i := by
    have hsum_lim : Tendsto (fun i => 2 * a i * ((sN i + 2 * stepN i : ℕ) : ℝ))
        atTop (𝓝 (s + 2 * h)) := by
      have hc := hs_lim.add (hstep_lim.const_mul (2 : ℝ))
      refine hc.congr fun i => ?_
      push_cast
      ring
    have hbound : ∀ᶠ i in atTop, 2 * a i * ((sN i + 2 * stepN i : ℕ) : ℝ) < s + 2 * h + 1 :=
      hsum_lim.eventually (gt_mem_nhds (by linarith))
    have hbig : ∀ᶠ i in atTop, s + 2 * h + 1 < 2 * a i * (M i : ℝ) :=
      hL_inf.eventually (eventually_gt_atTop (s + 2 * h + 1))
    filter_upwards [hbound, hbig] with i h1 h2
    have hlt : 2 * a i * ((sN i + 2 * stepN i : ℕ) : ℝ) < 2 * a i * (M i : ℝ) := h1.trans h2
    have hcast : ((sN i + 2 * stepN i : ℕ) : ℝ) < (M i : ℝ) :=
      lt_of_mul_lt_mul_left hlt (h2a_pos i).le
    exact_mod_cast hcast
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp (hstep_ge.and hfit_ev)
  let p : ℕ → Torus.Plan := fun i =>
    mkSymmetricPlan (M (i + i₀)) (t (i + i₀)) (stepN (i + i₀)) (sN (i + i₀))
      (ht (i + i₀)) (hi₀ (i + i₀) (Nat.le_add_left i₀ i)).1 (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
      (hi₀ (i + i₀) (Nat.le_add_left i₀ i)).2
  refine ⟨i₀, p, fun i => ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · simpa [p, mkSymmetricPlan, Function.comp_def] using hsize.comp (tendsto_add_atTop_nat i₀)
  · simpa [p, mkSymmetricPlan, Function.comp_def] using hstep_lim.comp (tendsto_add_atTop_nat i₀)
  · simpa [p, mkSymmetricPlan, Function.comp_def] using hs_lim.comp (tendsto_add_atTop_nat i₀)

section AbstractKernel

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsProbabilityMeasure μ]

def hsInner (μ : Measure Y) (A B : Y → Y → ℝ) : ℝ :=
  ∫ x, dot μ (A x) (B x) ∂μ

lemma hsInner_self (A : Y → Y → ℝ) : hsInner μ A A = hs μ A := rfl

lemma hsInner_symm (A B : Y → Y → ℝ) : hsInner μ A B = hsInner μ B A := by
  unfold hsInner dot
  refine integral_congr_ae (Eventually.of_forall fun x => integral_congr_ae
    (Eventually.of_forall fun y => mul_comm _ _))

lemma hsInner_zero_left (B : Y → Y → ℝ) : hsInner μ (fun _ _ => 0) B = 0 := by
  simp [hsInner, dot]

lemma hsInner_zero_right (A : Y → Y → ℝ) : hsInner μ A (fun _ _ => 0) = 0 := by
  simp [hsInner, dot]

lemma dot_cont_pair {A B : Y → Y → ℝ} (ha : Regular₂ A) (hb : Regular₂ B) :
    Continuous (fun x => dot μ (A x) (B x)) :=
  cp (ha.mul hb)

lemma hsInner_add_left {A₁ A₂ B : Y → Y → ℝ}
    (h1 : Regular₂ A₁) (h2 : Regular₂ A₂) (hb : Regular₂ B) :
    hsInner μ (fun x y => A₁ x y + A₂ x y) B = hsInner μ A₁ B + hsInner μ A₂ B := by
  unfold hsInner
  rw [← integral_add (ci (dot_cont_pair h1 hb)) (ci (dot_cont_pair h2 hb))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [dot]
  have hi1 : Integrable (fun z => A₁ x z * B x z) μ :=
    ci (continuous_mul.comp ((Torus.row_cont h1 x).prodMk (Torus.row_cont hb x)))
  have hi2 : Integrable (fun z => A₂ x z * B x z) μ :=
    ci (continuous_mul.comp ((Torus.row_cont h2 x).prodMk (Torus.row_cont hb x)))
  rw [← integral_add hi1 hi2]
  refine integral_congr_ae (Eventually.of_forall fun y => add_mul _ _ _)

lemma hsInner_add_right {A B₁ B₂ : Y → Y → ℝ}
    (ha : Regular₂ A) (h1 : Regular₂ B₁) (h2 : Regular₂ B₂) :
    hsInner μ A (fun x y => B₁ x y + B₂ x y) = hsInner μ A B₁ + hsInner μ A B₂ := by
  rw [hsInner_symm, hsInner_add_left h1 h2 ha, hsInner_symm B₁, hsInner_symm B₂]

lemma hsInner_smul_left (c : ℝ) (A B : Y → Y → ℝ) :
    hsInner μ (fun x y => c * A x y) B = c * hsInner μ A B := by
  unfold hsInner dot
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => mul_assoc c (A x y) (B x y))

lemma hsInner_smul_right (c : ℝ) (A B : Y → Y → ℝ) :
    hsInner μ A (fun x y => c * B x y) = c * hsInner μ A B := by
  rw [hsInner_symm, hsInner_smul_left, hsInner_symm]

lemma hs_nonneg (A : Y → Y → ℝ) : 0 ≤ hs μ A :=
  integral_nonneg fun x => integral_nonneg fun y => mul_self_nonneg (A x y)

lemma hs_add {A B : Y → Y → ℝ} (ha : Regular₂ A) (hb : Regular₂ B) :
    hs μ (fun x y => A x y + B x y) = hs μ A + 2 * hsInner μ A B + hs μ B := by
  rw [← hsInner_self, hsInner_add_left ha hb (ha.add hb),
    hsInner_add_right ha ha hb, hsInner_add_right hb ha hb,
    hsInner_symm B A, hsInner_self, hsInner_self]
  ring

lemma hs_two_add_le {A B : Y → Y → ℝ} (ha : Regular₂ A) (hb : Regular₂ B) :
    hs μ (fun x y => 2 * A x y + 2 * B x y) ≤ 8 * hs μ A + 8 * hs μ B := by
  have h1 : Integrable (fun x => dot μ (fun y => 2 * A x y + 2 * B x y)
      (fun y => 2 * A x y + 2 * B x y)) μ :=
    ci (dot_cont_pair ((continuous_const.mul ha).add (continuous_const.mul hb))
      ((continuous_const.mul ha).add (continuous_const.mul hb)))
  have h2 : Integrable (fun x => 8 * dot μ (A x) (A x) + 8 * dot μ (B x) (B x)) μ :=
    ((ci (dot_cont_pair ha ha)).const_mul 8).add ((ci (dot_cont_pair hb hb)).const_mul 8)
  have hrhs : 8 * hs μ A + 8 * hs μ B = ∫ x, (8 * dot μ (A x) (A x) + 8 * dot μ (B x) (B x)) ∂μ := by
    unfold hs
    rw [integral_add ((ci (dot_cont_pair ha ha)).const_mul 8)
      ((ci (dot_cont_pair hb hb)).const_mul 8), integral_const_mul, integral_const_mul]
  rw [hrhs]
  refine integral_mono h1 h2 fun x => ?_
  dsimp only [dot]
  have hia : Integrable (fun z => 8 * (A x z * A x z)) μ :=
    (ci (continuous_mul.comp ((Torus.row_cont ha x).prodMk (Torus.row_cont ha x)))).const_mul 8
  have hib : Integrable (fun z => 8 * (B x z * B x z)) μ :=
    (ci (continuous_mul.comp ((Torus.row_cont hb x).prodMk (Torus.row_cont hb x)))).const_mul 8
  have hil : Integrable (fun z => (2 * A x z + 2 * B x z) * (2 * A x z + 2 * B x z)) μ := by
    have hc : Continuous (fun z => 2 * A x z + 2 * B x z) :=
      (continuous_mul.comp (continuous_const.prodMk (Torus.row_cont ha x))).add
        (continuous_mul.comp (continuous_const.prodMk (Torus.row_cont hb x)))
    exact ci (continuous_mul.comp (hc.prodMk hc))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hia hib]
  refine integral_mono hil (hia.add hib) fun y => ?_
  dsimp only
  nlinarith [sq_nonneg (A x y - B x y)]

lemma compose_add_left {A₁ A₂ B : Y → Y → ℝ}
    (h1 : Regular₂ A₁) (h2 : Regular₂ A₂) (hb : Regular₂ B) (x y : Y) :
    compose μ (fun u v => A₁ u v + A₂ u v) B x y = compose μ A₁ B x y + compose μ A₂ B x y := by
  unfold compose
  have hi1 : Integrable (fun z => A₁ x z * B z y) μ :=
    ci (continuous_mul.comp ((Torus.row_cont h1 x).prodMk
      (hb.comp (continuous_id.prodMk continuous_const))))
  have hi2 : Integrable (fun z => A₂ x z * B z y) μ :=
    ci (continuous_mul.comp ((Torus.row_cont h2 x).prodMk
      (hb.comp (continuous_id.prodMk continuous_const))))
  rw [← integral_add hi1 hi2]
  refine integral_congr_ae (Eventually.of_forall fun z => add_mul _ _ _)

lemma compose_add_right {A B₁ B₂ : Y → Y → ℝ}
    (ha : Regular₂ A) (h1 : Regular₂ B₁) (h2 : Regular₂ B₂) (x y : Y) :
    compose μ A (fun u v => B₁ u v + B₂ u v) x y = compose μ A B₁ x y + compose μ A B₂ x y := by
  unfold compose
  have hi1 : Integrable (fun z => A x z * B₁ z y) μ :=
    ci (continuous_mul.comp ((Torus.row_cont ha x).prodMk
      (h1.comp (continuous_id.prodMk continuous_const))))
  have hi2 : Integrable (fun z => A x z * B₂ z y) μ :=
    ci (continuous_mul.comp ((Torus.row_cont ha x).prodMk
      (h2.comp (continuous_id.prodMk continuous_const))))
  rw [← integral_add hi1 hi2]
  refine integral_congr_ae (Eventually.of_forall fun z => mul_add _ _ _)

lemma compose_smul_left (c : ℝ) (A B : Y → Y → ℝ) (x y : Y) :
    compose μ (fun u v => c * A u v) B x y = c * compose μ A B x y := by
  unfold compose
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => mul_assoc _ _ _)

lemma compose_smul_right (c : ℝ) (A B : Y → Y → ℝ) (x y : Y) :
    compose μ A (fun u v => c * B u v) x y = c * compose μ A B x y := by
  unfold compose
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => by dsimp only; ring)

lemma compose_transpose (A B : Y → Y → ℝ) :
    (fun x y => compose μ A B y x) = compose μ (fun x y => B y x) (fun x y => A y x) := by
  funext x y
  unfold compose
  refine integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)

lemma compose_assoc {A B C : Y → Y → ℝ}
    (ha : Regular₂ A) (hb : Regular₂ B) (hc : Regular₂ C) (x y : Y) :
    compose μ (compose μ A B) C x y = compose μ A (compose μ B C) x y := by
  unfold compose
  have hcont : Continuous (fun p : Y × Y => A x p.1 * (B p.1 p.2 * C p.2 y)) :=
    (ha.comp (continuous_const.prodMk continuous_fst)).mul
      (hb.mul (hc.comp (continuous_snd.prodMk continuous_const)))
  calc
    (∫ z, (∫ w, A x w * B w z ∂μ) * C z y ∂μ)
      = ∫ z, ∫ w, A x w * (B w z * C z y) ∂μ ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          dsimp only
          rw [← integral_mul_const]
          refine integral_congr_ae (Eventually.of_forall fun w => mul_assoc _ _ _)
    _ = ∫ w, ∫ z, A x w * (B w z * C z y) ∂μ ∂μ :=
          (integral_integral_swap (f := fun w z => A x w * (B w z * C z y)) (ci hcont)).symm
    _ = ∫ w, A x w * ∫ z, B w z * C z y ∂μ ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun w => integral_const_mul _ _)

lemma compose_assoc_fun {A B C : Y → Y → ℝ}
    (ha : Regular₂ A) (hb : Regular₂ B) (hc : Regular₂ C) :
    compose μ (compose μ A B) C = compose μ A (compose μ B C) :=
  funext fun x => funext fun y => compose_assoc ha hb hc x y

def gramKernel (μ : Measure Y) (U : Y → Y → ℝ) (x y : Y) : ℝ :=
  ∫ z, U z x * U z y ∂μ

lemma gramKernel_regular {U : Y → Y → ℝ} (hu : Regular₂ U) : Regular₂ (gramKernel μ U) :=
  cp ((hu.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).mul
    (hu.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))

theorem hsInner_gramKernel_nonneg {U V : Y → Y → ℝ} (hu : Regular₂ U) (hv : Regular₂ V) :
    0 ≤ hsInner μ (gramKernel μ U) (gramKernel μ V) := by
  have hstep1 (x y : Y) :
      gramKernel μ U x y * gramKernel μ V x y =
        ∫ z, ∫ w, (U z x * V w x) * (U z y * V w y) ∂μ ∂μ := by
    unfold gramKernel
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => by dsimp only; ring)
  have hF_cont : Continuous (fun p : (Y × Y) × (Y × Y) =>
      (U p.2.1 p.1.1 * V p.2.2 p.1.1) * (U p.2.1 p.1.2 * V p.2.2 p.1.2)) :=
    ((hu.comp ((continuous_fst.comp continuous_snd).prodMk (continuous_fst.comp continuous_fst))).mul
      (hv.comp ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_fst)))).mul
    ((hu.comp ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst))).mul
      (hv.comp ((continuous_snd.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst))))
  have hprod_eq :
      hsInner μ (gramKernel μ U) (gramKernel μ V) =
        ∫ q : Y × Y, (∫ x, U q.1 x * V q.2 x ∂μ) ^ 2 ∂(μ.prod μ) := by
    have h1 : hsInner μ (gramKernel μ U) (gramKernel μ V) =
        ∫ p : Y × Y, gramKernel μ U p.1 p.2 * gramKernel μ V p.1 p.2 ∂(μ.prod μ) := by
      unfold hsInner dot
      exact (integral_prod (fun p : Y × Y => gramKernel μ U p.1 p.2 * gramKernel μ V p.1 p.2)
        (ci ((gramKernel_regular hu).mul (gramKernel_regular hv)))).symm
    rw [h1]
    have h2 :
        (∫ p : Y × Y, gramKernel μ U p.1 p.2 * gramKernel μ V p.1 p.2 ∂(μ.prod μ)) =
          ∫ p : Y × Y, ∫ q : Y × Y,
            (U q.1 p.1 * V q.2 p.1) * (U q.1 p.2 * V q.2 p.2) ∂(μ.prod μ) ∂(μ.prod μ) := by
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      rw [hstep1 p.1 p.2]
      have hsub : Continuous (fun q : Y × Y =>
          (U q.1 p.1 * V q.2 p.1) * (U q.1 p.2 * V q.2 p.2)) :=
        hF_cont.comp (continuous_const.prodMk continuous_id)
      exact (integral_prod _ (ci hsub)).symm
    rw [h2, integral_integral_swap (ci hF_cont)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    have hq : Continuous (fun p : Y × Y =>
        (U q.1 p.1 * V q.2 p.1) * (U q.1 p.2 * V q.2 p.2)) :=
      hF_cont.comp (continuous_id.prodMk continuous_const)
    rw [integral_prod _ (ci hq)]
    simp_rw [integral_const_mul, integral_mul_const, sq]
  rw [hprod_eq]
  exact integral_nonneg fun _ => sq_nonneg _

lemma sandwich_gram_eq {S_s S_a C : Y → Y → ℝ}
    (hs : Regular₂ S_s) (hss : ∀ x y, S_s x y = S_s y x)
    (ha : Regular₂ S_a) (has : ∀ x y, S_a x y = S_a y x) (hc : Regular₂ C) :
    compose μ S_a
      (compose μ (compose μ (fun x y => C y x) (compose μ (compose μ S_s S_s) C)) S_a) =
      gramKernel μ (compose μ (compose μ S_s C) S_a) := by
  let U := compose μ (compose μ S_s C) S_a
  have hSC : Regular₂ (compose μ S_s C) := compose_cont (μ := μ) hs hc
  have hCT : Regular₂ (fun x y => C y x) := transpose_cont hc
  have hSa_T : (fun x y => S_a y x) = S_a := funext fun x => funext fun y => (has x y).symm
  have hSs_T : (fun x y => S_s y x) = S_s := funext fun x => funext fun y => (hss x y).symm
  have hUT : (fun x y => U y x) = compose μ S_a (compose μ (fun x y => C y x) S_s) := by
    unfold U
    rw [compose_transpose, compose_transpose, hSa_T, hSs_T]
  have h1 : compose μ (fun x y => C y x) (compose μ (compose μ S_s S_s) C) =
      compose μ (compose μ (fun x y => C y x) S_s) (compose μ S_s C) := by
    rw [compose_assoc_fun (μ := μ) hs hs hc,
      ← compose_assoc_fun (μ := μ) hCT hs hSC]
  rw [h1,
    compose_assoc_fun (μ := μ) (compose_cont (μ := μ) hCT hs) hSC ha,
    ← compose_assoc_fun (μ := μ) ha (compose_cont (μ := μ) hCT hs) (compose_cont (μ := μ) hSC ha),
    ← hUT]
  rfl

def sandwichPair (μ : Measure Y) (K : Y → Y → ℝ) (B : Y → Y → ℝ) (s e : ℕ) : Y → Y → ℝ :=
  compose μ (chain μ K s) (compose μ B (chain μ K e))

lemma sandwichPair_regular {K B : Y → Y → ℝ} (hk : Regular₂ K) (hb : Regular₂ B) (s e : ℕ) :
    Regular₂ (sandwichPair μ K B s e) :=
  compose_cont (μ := μ) (iter_cont hk _) (compose_cont (μ := μ) hb (iter_cont hk _))

def pair₂ (μ : Measure Y) (K B₁ B₂ : Y → Y → ℝ) (s e : ℕ) : ℝ :=
  hsInner μ (sandwichPair μ K B₁ s e) (sandwichPair μ K B₂ s e)

lemma pair₂_self (K B : Y → Y → ℝ) (s e : ℕ) :
    pair₂ μ K B B s e = Torus.pair μ K B s e := rfl

lemma pair₂_symm (K B₁ B₂ : Y → Y → ℝ) (s e : ℕ) :
    pair₂ μ K B₁ B₂ s e = pair₂ μ K B₂ B₁ s e :=
  hsInner_symm _ _

lemma pair₂_zero_left (K B : Y → Y → ℝ) (s e : ℕ) :
    pair₂ μ K (fun _ _ => 0) B s e = 0 := by
  have hz : sandwichPair μ K (fun _ _ => 0) s e = fun _ _ => 0 := by
    funext x y; simp [sandwichPair, compose]
  rw [pair₂, hz, hsInner_zero_left]

lemma pair₂_zero_right (K B : Y → Y → ℝ) (s e : ℕ) :
    pair₂ μ K B (fun _ _ => 0) s e = 0 := by
  rw [pair₂_symm, pair₂_zero_left]

lemma pair₂_add_left {K B₁ B₂ C : Y → Y → ℝ}
    (hk : Regular₂ K) (h1 : Regular₂ B₁) (h2 : Regular₂ B₂) (hc : Regular₂ C) (s e : ℕ) :
    pair₂ μ K (fun x y => B₁ x y + B₂ x y) C s e = pair₂ μ K B₁ C s e + pair₂ μ K B₂ C s e := by
  have hs_eq : sandwichPair μ K (fun x y => B₁ x y + B₂ x y) s e =
      fun x y => sandwichPair μ K B₁ s e x y + sandwichPair μ K B₂ s e x y := by
    funext x y
    unfold sandwichPair
    have hinner : compose μ (fun x y => B₁ x y + B₂ x y) (chain μ K e) =
        fun u v => compose μ B₁ (chain μ K e) u v + compose μ B₂ (chain μ K e) u v :=
      funext fun u => funext fun v => compose_add_left h1 h2 (iter_cont hk _) u v
    rw [hinner]
    exact compose_add_right (iter_cont hk _) (compose_cont (μ := μ) h1 (iter_cont hk _))
      (compose_cont (μ := μ) h2 (iter_cont hk _)) x y
  rw [pair₂, hs_eq]
  exact hsInner_add_left (sandwichPair_regular hk h1 s e) (sandwichPair_regular hk h2 s e)
    (sandwichPair_regular hk hc s e)

lemma pair₂_add_right {K B C₁ C₂ : Y → Y → ℝ}
    (hk : Regular₂ K) (hb : Regular₂ B) (h1 : Regular₂ C₁) (h2 : Regular₂ C₂) (s e : ℕ) :
    pair₂ μ K B (fun x y => C₁ x y + C₂ x y) s e = pair₂ μ K B C₁ s e + pair₂ μ K B C₂ s e := by
  rw [pair₂_symm, pair₂_add_left hk h1 h2 hb, pair₂_symm K C₁ B, pair₂_symm K C₂ B]

lemma pair₂_smul_left (K : Y → Y → ℝ) (c : ℝ) (B C : Y → Y → ℝ) (s e : ℕ) :
    pair₂ μ K (fun x y => c * B x y) C s e = c * pair₂ μ K B C s e := by
  have hs_eq : sandwichPair μ K (fun x y => c * B x y) s e =
      fun x y => c * sandwichPair μ K B s e x y := by
    funext x y
    unfold sandwichPair
    have hinner : compose μ (fun x y => c * B x y) (chain μ K e) =
        fun u v => c * compose μ B (chain μ K e) u v :=
      funext fun u => funext fun v => compose_smul_left c B (chain μ K e) u v
    rw [hinner]
    exact compose_smul_right c (chain μ K s) (compose μ B (chain μ K e)) x y
  rw [pair₂, hs_eq, hsInner_smul_left]
  rfl

lemma pair₂_smul_right (K : Y → Y → ℝ) (c : ℝ) (B C : Y → Y → ℝ) (s e : ℕ) :
    pair₂ μ K B (fun x y => c * C x y) s e = c * pair₂ μ K B C s e := by
  rw [pair₂_symm, pair₂_smul_left, pair₂_symm]

lemma evolve_cont_of_cont {K : Y → Y → ℝ} (hk : Regular₂ K) (l : ℝ) {u : Y → ℝ}
    (hu : Continuous u) (j : ℕ) : Continuous (evolve μ K l u j) := by
  induction j with
  | zero => exact hu
  | succ k ih => exact continuous_const.mul (RigidityStep.act_cont hk ih)

lemma evolve_zero (K : Y → Y → ℝ) (l : ℝ) (j : ℕ) :
    evolve μ K l (fun _ => 0) j = fun _ => 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext x
    simp [evolve, ih, RigidityStep.act]

lemma evolve_add {K : Y → Y → ℝ} (hk : Regular₂ K) (l : ℝ) {u v : Y → ℝ}
    (hu : Continuous u) (hv : Continuous v) (j : ℕ) :
    evolve μ K l (fun x => u x + v x) j =
      fun x => evolve μ K l u j x + evolve μ K l v j x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hc_u := evolve_cont_of_cont (μ := μ) hk l hu j
    have hc_v := evolve_cont_of_cont (μ := μ) hk l hv j
    funext x
    simp only [evolve, ih, Pi.smul_apply, smul_eq_mul, RigidityStep.act]
    have hi1 : Integrable (fun y => K x y * evolve μ K l u j y) μ :=
      ci (continuous_mul.comp ((Torus.row_cont hk x).prodMk hc_u))
    have hi2 : Integrable (fun y => K x y * evolve μ K l v j y) μ :=
      ci (continuous_mul.comp ((Torus.row_cont hk x).prodMk hc_v))
    rw [← mul_add, ← integral_add hi1 hi2]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => mul_add _ _ _)

lemma evolve_smul (K : Y → Y → ℝ) (l c : ℝ) (u : Y → ℝ) (j : ℕ) :
    evolve μ K l (fun x => c * u x) j = fun x => c * evolve μ K l u j x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext x
    simp only [evolve, ih, Pi.smul_apply, smul_eq_mul, RigidityStep.act]
    have hint : (∫ y, K x y * (c * evolve μ K l u j y) ∂μ) =
        c * ∫ y, K x y * evolve μ K l u j y ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => by dsimp only; ring)
    rw [hint]
    ring

end AbstractKernel

section TorusInsertions

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

def Insertion.zero (G : Type) [TopologicalSpace G] (N : ℕ) : Torus.Insertion G N where
  re _ _ := 0
  im _ _ := 0
  rc := continuous_const
  ic := continuous_const

def Insertion.add {N : ℕ} (B₁ B₂ : Torus.Insertion G N) : Torus.Insertion G N where
  re x y := B₁.re x y + B₂.re x y
  im x y := B₁.im x y + B₂.im x y
  rc := B₁.rc.add B₂.rc
  ic := B₁.ic.add B₂.ic

def Insertion.sub {N : ℕ} (B₁ B₂ : Torus.Insertion G N) : Torus.Insertion G N where
  re x y := B₁.re x y - B₂.re x y
  im x y := B₁.im x y - B₂.im x y
  rc := B₁.rc.sub B₂.rc
  ic := B₁.ic.sub B₂.ic

def Insertion.smul {N : ℕ} (c : ℂ) (B : Torus.Insertion G N) : Torus.Insertion G N where
  re x y := c.re * B.re x y - c.im * B.im x y
  im x y := c.im * B.re x y + c.re * B.im x y
  rc := (continuous_const.mul B.rc).sub (continuous_const.mul B.ic)
  ic := (continuous_const.mul B.rc).add (continuous_const.mul B.ic)

def Insertion.raw₂ {N : ℕ} (ν : Measure G) (A : Torus.Action G)
    (B₁ B₂ : Torus.Insertion G N) (s e : ℕ) : ℂ :=
  ⟨pair₂ (spaceLaw ν N N N) (boxStep A ν N N N) B₁.re B₂.re s e +
   pair₂ (spaceLaw ν N N N) (boxStep A ν N N N) B₁.im B₂.im s e,
   pair₂ (spaceLaw ν N N N) (boxStep A ν N N N) B₁.re B₂.im s e -
   pair₂ (spaceLaw ν N N N) (boxStep A ν N N N) B₁.im B₂.re s e⟩

def Insertion.reading₂ {N : ℕ} (ν : Measure G) (A : Torus.Action G)
    (B₁ B₂ : Torus.Insertion G N) (s e : ℕ) : ℂ :=
  Insertion.raw₂ ν A B₁ B₂ s e / (Torus.torus A ν (2 * N) (2 * N) (2 * N) (2 * N) : ℂ)

lemma Insertion.reading₂_self_re {N : ℕ} (A : Torus.Action G)
    (B : Torus.Insertion G N) (s e : ℕ) :
    (Insertion.reading₂ ν A B B s e).re = B.reading ν A s e := by
  unfold Insertion.reading₂ Insertion.raw₂ Torus.Insertion.reading Torus.Insertion.raw
  rw [Complex.div_ofReal_re]
  rfl

lemma Insertion.reading₂_zero_left {N : ℕ} (A : Torus.Action G)
    (B : Torus.Insertion G N) (s e : ℕ) :
    Insertion.reading₂ ν A (Insertion.zero G N) B s e = 0 := by
  have hraw : Insertion.raw₂ ν A (Insertion.zero G N) B s e = 0 := by
    apply Complex.ext <;> simp [Insertion.raw₂, Insertion.zero, pair₂_zero_left]
  simp [Insertion.reading₂, hraw]

lemma Insertion.reading₂_zero_right {N : ℕ} (A : Torus.Action G)
    (B : Torus.Insertion G N) (s e : ℕ) :
    Insertion.reading₂ ν A B (Insertion.zero G N) s e = 0 := by
  have hraw : Insertion.raw₂ ν A B (Insertion.zero G N) s e = 0 := by
    apply Complex.ext <;> simp [Insertion.raw₂, Insertion.zero, pair₂_zero_right]
  simp [Insertion.reading₂, hraw]

lemma Insertion.reading₂_add_left {N : ℕ} (A : Torus.Action G)
    (B₁ B₂ C : Torus.Insertion G N) (s e : ℕ) :
    Insertion.reading₂ ν A (Insertion.add B₁ B₂) C s e =
      Insertion.reading₂ ν A B₁ C s e + Insertion.reading₂ ν A B₂ C s e := by
  have hk := kern_cont (ν := ν) A (shift₃ (2 * N) (2 * N) (2 * N))
  unfold Insertion.reading₂
  rw [← add_div]
  congr 1
  apply Complex.ext
  · change pair₂ _ _ (fun x y => B₁.re x y + B₂.re x y) C.re s e +
        pair₂ _ _ (fun x y => B₁.im x y + B₂.im x y) C.im s e = _
    rw [pair₂_add_left hk B₁.rc B₂.rc C.rc, pair₂_add_left hk B₁.ic B₂.ic C.ic]
    simp only [Insertion.raw₂, Complex.add_re]
    ring
  · change pair₂ _ _ (fun x y => B₁.re x y + B₂.re x y) C.im s e -
        pair₂ _ _ (fun x y => B₁.im x y + B₂.im x y) C.re s e = _
    rw [pair₂_add_left hk B₁.rc B₂.rc C.ic, pair₂_add_left hk B₁.ic B₂.ic C.rc]
    simp only [Insertion.raw₂, Complex.add_im]
    ring

lemma Insertion.reading₂_add_right {N : ℕ} (A : Torus.Action G)
    (B C₁ C₂ : Torus.Insertion G N) (s e : ℕ) :
    Insertion.reading₂ ν A B (Insertion.add C₁ C₂) s e =
      Insertion.reading₂ ν A B C₁ s e + Insertion.reading₂ ν A B C₂ s e := by
  have hk := kern_cont (ν := ν) A (shift₃ (2 * N) (2 * N) (2 * N))
  unfold Insertion.reading₂
  rw [← add_div]
  congr 1
  apply Complex.ext
  · change pair₂ _ _ B.re (fun x y => C₁.re x y + C₂.re x y) s e +
        pair₂ _ _ B.im (fun x y => C₁.im x y + C₂.im x y) s e = _
    rw [pair₂_add_right hk B.rc C₁.rc C₂.rc, pair₂_add_right hk B.ic C₁.ic C₂.ic]
    simp only [Insertion.raw₂, Complex.add_re]
    ring
  · change pair₂ _ _ B.re (fun x y => C₁.im x y + C₂.im x y) s e -
        pair₂ _ _ B.im (fun x y => C₁.re x y + C₂.re x y) s e = _
    rw [pair₂_add_right hk B.rc C₁.ic C₂.ic, pair₂_add_right hk B.ic C₁.rc C₂.rc]
    simp only [Insertion.raw₂, Complex.add_im]
    ring

lemma Insertion.reading₂_smul_left {N : ℕ} (A : Torus.Action G) (c : ℂ)
    (B C : Torus.Insertion G N) (s e : ℕ) :
    Insertion.reading₂ ν A (Insertion.smul c B) C s e =
      starRingEnd ℂ c * Insertion.reading₂ ν A B C s e := by
  have hk := kern_cont (ν := ν) A (shift₃ (2 * N) (2 * N) (2 * N))
  unfold Insertion.reading₂
  rw [mul_div_assoc']
  congr 1
  have hre : (Insertion.smul c B).re = fun x y => c.re * B.re x y + (-c.im) * B.im x y := by
    funext x y; simp [Insertion.smul]; ring
  have him : (Insertion.smul c B).im = fun x y => c.im * B.re x y + c.re * B.im x y := rfl
  apply Complex.ext
  · change pair₂ _ _ (Insertion.smul c B).re C.re s e +
        pair₂ _ _ (Insertion.smul c B).im C.im s e = _
    rw [hre, him,
      pair₂_add_left hk (continuous_const.mul B.rc) (continuous_const.mul B.ic) C.rc,
      pair₂_add_left hk (continuous_const.mul B.rc) (continuous_const.mul B.ic) C.ic,
      pair₂_smul_left, pair₂_smul_left, pair₂_smul_left, pair₂_smul_left]
    simp only [Insertion.raw₂, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  · change pair₂ _ _ (Insertion.smul c B).re C.im s e -
        pair₂ _ _ (Insertion.smul c B).im C.re s e = _
    rw [hre, him,
      pair₂_add_left hk (continuous_const.mul B.rc) (continuous_const.mul B.ic) C.ic,
      pair₂_add_left hk (continuous_const.mul B.rc) (continuous_const.mul B.ic) C.rc,
      pair₂_smul_left, pair₂_smul_left, pair₂_smul_left, pair₂_smul_left]
    simp only [Insertion.raw₂, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring

lemma Insertion.reading₂_smul_right {N : ℕ} (A : Torus.Action G) (c : ℂ)
    (B C : Torus.Insertion G N) (s e : ℕ) :
    Insertion.reading₂ ν A B (Insertion.smul c C) s e =
      c * Insertion.reading₂ ν A B C s e := by
  have hk := kern_cont (ν := ν) A (shift₃ (2 * N) (2 * N) (2 * N))
  unfold Insertion.reading₂
  rw [mul_div_assoc']
  congr 1
  have hre : (Insertion.smul c C).re = fun x y => c.re * C.re x y + (-c.im) * C.im x y := by
    funext x y; simp [Insertion.smul]; ring
  have him : (Insertion.smul c C).im = fun x y => c.im * C.re x y + c.re * C.im x y := rfl
  apply Complex.ext
  · change pair₂ _ _ B.re (Insertion.smul c C).re s e +
        pair₂ _ _ B.im (Insertion.smul c C).im s e = _
    rw [hre, him,
      pair₂_add_right hk B.rc (continuous_const.mul C.rc) (continuous_const.mul C.ic),
      pair₂_add_right hk B.ic (continuous_const.mul C.rc) (continuous_const.mul C.ic),
      pair₂_smul_right, pair₂_smul_right, pair₂_smul_right, pair₂_smul_right]
    simp only [Insertion.raw₂, Complex.mul_re]
    ring
  · change pair₂ _ _ B.re (Insertion.smul c C).im s e -
        pair₂ _ _ B.im (Insertion.smul c C).re s e = _
    rw [hre, him,
      pair₂_add_right hk B.rc (continuous_const.mul C.rc) (continuous_const.mul C.ic),
      pair₂_add_right hk B.ic (continuous_const.mul C.rc) (continuous_const.mul C.ic),
      pair₂_smul_right, pair₂_smul_right, pair₂_smul_right, pair₂_smul_right]
    simp only [Insertion.raw₂, Complex.mul_im]
    ring

theorem Insertion.fourfold_zero {N : ℕ} (A : Torus.Action G) (s a : ℕ) :
    (Insertion.zero G N).fourfold ν A s a = 0 := by
  have hsq : (Insertion.zero G N).square ν A s = fun _ _ => 0 := by
    funext x y
    simp [Torus.Insertion.square, Insertion.zero, compose]
  unfold Torus.Insertion.fourfold
  rw [hsq, ← pair₂_self, pair₂_zero_left, zero_div]

theorem Insertion.fourfold_smul {N : ℕ} (A : Torus.Action G) (c : ℂ)
    (B : Torus.Insertion G N) (s a : ℕ) :
    (Insertion.smul c B).fourfold ν A s a = ‖c‖ ^ 4 * B.fourfold ν A s a := by
  have hk := kern_cont (ν := ν) A (shift₃ (2 * N) (2 * N) (2 * N))
  have hc2 := chain_regular (ν := ν) A (N := N) (2 * s)
  have hnorm : c.re ^ 2 + c.im ^ 2 = ‖c‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsq : (Insertion.smul c B).square ν A s = fun x y => ‖c‖ ^ 2 * B.square ν A s x y := by
    funext x y
    unfold Torus.Insertion.square
    have hre : (Insertion.smul c B).re = fun u v => c.re * B.re u v + (-c.im) * B.im u v := by
      funext u v; simp [Insertion.smul]; ring
    have him : (Insertion.smul c B).im = fun u v => c.im * B.re u v + c.re * B.im u v := rfl
    have hreT : (fun u v => (Insertion.smul c B).re v u) =
        fun u v => c.re * B.re v u + (-c.im) * B.im v u := by
      funext u v; simp [Insertion.smul]; ring
    have himT : (fun u v => (Insertion.smul c B).im v u) =
        fun u v => c.im * B.re v u + c.re * B.im v u := rfl
    rw [hreT, himT, hre, him]
    have c1 := compose_cont (μ := spaceLaw ν N N N) hc2 B.rc
    have c2 := compose_cont (μ := spaceLaw ν N N N) hc2 B.ic
    have h1 : compose (spaceLaw ν N N N) (chain (spaceLaw ν N N N) (boxStep A ν N N N) (2 * s))
        (fun u v => c.re * B.re u v + (-c.im) * B.im u v) =
        fun u v => c.re * compose (spaceLaw ν N N N) (chain (spaceLaw ν N N N) (boxStep A ν N N N) (2 * s)) B.re u v +
          (-c.im) * compose (spaceLaw ν N N N) (chain (spaceLaw ν N N N) (boxStep A ν N N N) (2 * s)) B.im u v := by
      funext u v
      rw [compose_add_right hc2 (continuous_const.mul B.rc) (continuous_const.mul B.ic),
        compose_smul_right, compose_smul_right]
    have h2 : compose (spaceLaw ν N N N) (chain (spaceLaw ν N N N) (boxStep A ν N N N) (2 * s))
        (fun u v => c.im * B.re u v + c.re * B.im u v) =
        fun u v => c.im * compose (spaceLaw ν N N N) (chain (spaceLaw ν N N N) (boxStep A ν N N N) (2 * s)) B.re u v +
          c.re * compose (spaceLaw ν N N N) (chain (spaceLaw ν N N N) (boxStep A ν N N N) (2 * s)) B.im u v := by
      funext u v
      rw [compose_add_right hc2 (continuous_const.mul B.rc) (continuous_const.mul B.ic),
        compose_smul_right, compose_smul_right]
    rw [h1, h2,
      compose_add_left (continuous_const.mul (transpose_cont B.rc))
        (continuous_const.mul (transpose_cont B.ic))
        ((continuous_const.mul c1).add (continuous_const.mul c2)),
      compose_add_left (continuous_const.mul (transpose_cont B.rc))
        (continuous_const.mul (transpose_cont B.ic))
        ((continuous_const.mul c1).add (continuous_const.mul c2)),
      compose_add_right (continuous_const.mul (transpose_cont B.rc))
        (continuous_const.mul c1) (continuous_const.mul c2),
      compose_add_right (continuous_const.mul (transpose_cont B.ic))
        (continuous_const.mul c1) (continuous_const.mul c2),
      compose_add_right (continuous_const.mul (transpose_cont B.rc))
        (continuous_const.mul c1) (continuous_const.mul c2),
      compose_add_right (continuous_const.mul (transpose_cont B.ic))
        (continuous_const.mul c1) (continuous_const.mul c2)]
    simp only [compose_smul_left, compose_smul_right]
    rw [← hnorm]
    ring
  unfold Torus.Insertion.fourfold
  rw [hsq, ← pair₂_self, pair₂_smul_left, pair₂_smul_right, pair₂_self, ← mul_assoc, mul_div_assoc]
  congr 1
  ring

theorem Insertion.fourfold_add_le {N : ℕ} (A : Torus.Action G)
    (B₁ B₂ : Torus.Insertion G N) {s : ℕ} (hs_pos : 0 < s) (a : ℕ) :
    (Insertion.add B₁ B₂).fourfold ν A s a ≤
      8 * B₁.fourfold ν A s a + 8 * B₂.fourfold ν A s a := by
  let μ := spaceLaw ν N N N
  let K := boxStep A ν N N N
  have hk : Regular₂ K := kern_cont (ν := ν) A (shift₃ (2 * N) (2 * N) (2 * N))
  have hsym : ∀ x y, K x y = K y x := kern_sym (ν := ν) A (shift₃ (2 * N) (2 * N) (2 * N))
  have hSs : Regular₂ (chain μ K s) := iter_cont hk _
  have hSs_sym : ∀ x y, chain μ K s x y = chain μ K s y x := iter_sym hk hsym _
  have hSa : Regular₂ (chain μ K a) := iter_cont hk _
  have hSa_sym : ∀ x y, chain μ K a x y = chain μ K a y x := iter_sym hk hsym _
  have hchain2 : chain μ K (2 * s) = compose μ (chain μ K s) (chain μ K s) := by
    funext x y
    unfold chain
    rw [show 2 * s - 1 = (s - 1) + (s - 1) + 1 by omega, iter_add hk]
    rfl

  have hgram (B : Torus.Insertion G N) :
      sandwichPair μ K (B.square ν A s) a a =
        fun x y =>
          gramKernel μ (compose μ (compose μ (chain μ K s) B.re) (chain μ K a)) x y +
          gramKernel μ (compose μ (compose μ (chain μ K s) B.im) (chain μ K a)) x y := by
    have hp1 := product_regular (ν := ν) A B.rc s
    have hp2 := product_regular (ν := ν) A B.ic s
    have hsplit : sandwichPair μ K (B.square ν A s) a a =
        fun x y =>
          sandwichPair μ K (compose μ (fun u v => B.re v u) (compose μ (chain μ K (2 * s)) B.re)) a a x y +
          sandwichPair μ K (compose μ (fun u v => B.im v u) (compose μ (chain μ K (2 * s)) B.im)) a a x y := by
      funext x y
      unfold sandwichPair Torus.Insertion.square
      have h1 : compose μ (fun u v =>
            compose μ (fun p q => B.re q p) (compose μ (chain μ K (2 * s)) B.re) u v +
            compose μ (fun p q => B.im q p) (compose μ (chain μ K (2 * s)) B.im) u v) (chain μ K a) =
          fun u v =>
            compose μ (compose μ (fun p q => B.re q p) (compose μ (chain μ K (2 * s)) B.re)) (chain μ K a) u v +
            compose μ (compose μ (fun p q => B.im q p) (compose μ (chain μ K (2 * s)) B.im)) (chain μ K a) u v :=
        funext fun u => funext fun v => compose_add_left hp1 hp2 hSa u v
      rw [h1]
      exact compose_add_right hSa (compose_cont (μ := μ) hp1 hSa) (compose_cont (μ := μ) hp2 hSa) x y
    rw [hsplit]
    funext x y
    have g1 := congrFun (congrFun (sandwich_gram_eq (μ := μ) hSs hSs_sym hSa hSa_sym B.rc) x) y
    have g2 := congrFun (congrFun (sandwich_gram_eq (μ := μ) hSs hSs_sym hSa hSa_sym B.ic) x) y
    unfold sandwichPair
    rw [hchain2, g1, g2]

  have hpara :
      ∀ x y,
        (Insertion.add B₁ B₂).square ν A s x y + (Insertion.sub B₁ B₂).square ν A s x y =
          2 * B₁.square ν A s x y + 2 * B₂.square ν A s x y := by
    intro x y
    have hc2 := chain_regular (ν := ν) A (N := N) (2 * s)
    have hcomp_para (C₁ C₂ : Slice G (Cube (2 * N) (2 * N) (2 * N)) →
        Slice G (Cube (2 * N) (2 * N) (2 * N)) → ℝ) (h1 : Regular₂ C₁) (h2 : Regular₂ C₂) :
        compose μ (fun u v => C₁ v u + C₂ v u) (compose μ (chain μ K (2 * s)) (fun u v => C₁ u v + C₂ u v)) x y +
        compose μ (fun u v => C₁ v u - C₂ v u) (compose μ (chain μ K (2 * s)) (fun u v => C₁ u v - C₂ u v)) x y =
          2 * compose μ (fun u v => C₁ v u) (compose μ (chain μ K (2 * s)) C₁) x y +
          2 * compose μ (fun u v => C₂ v u) (compose μ (chain μ K (2 * s)) C₂) x y := by
      have hsub1 : (fun u v => C₁ u v - C₂ u v) = fun u v => C₁ u v + (-1 : ℝ) * C₂ u v := by
        funext u v; ring
      have hsub2 : (fun u v => C₁ v u - C₂ v u) = fun u v => C₁ v u + (-1 : ℝ) * C₂ v u := by
        funext u v; ring
      rw [hsub1, hsub2]
      have p1 := compose_cont (μ := μ) hc2 h1
      have p2 := compose_cont (μ := μ) hc2 h2
      have ha_r : compose μ (chain μ K (2 * s)) (fun u v => C₁ u v + C₂ u v) =
          fun u v => compose μ (chain μ K (2 * s)) C₁ u v + compose μ (chain μ K (2 * s)) C₂ u v :=
        funext fun u => funext fun v => compose_add_right hc2 h1 h2 u v
      have hs_r : compose μ (chain μ K (2 * s)) (fun u v => C₁ u v + (-1 : ℝ) * C₂ u v) =
          fun u v => compose μ (chain μ K (2 * s)) C₁ u v + (-1 : ℝ) * compose μ (chain μ K (2 * s)) C₂ u v := by
        funext u v
        rw [compose_add_right hc2 h1 (continuous_const.mul h2), compose_smul_right]
      rw [ha_r, hs_r,
        compose_add_left (transpose_cont h1) (transpose_cont h2) (p1.add p2),
        compose_add_right (transpose_cont h1) p1 p2,
        compose_add_right (transpose_cont h2) p1 p2,
        compose_add_left (transpose_cont h1) (continuous_const.mul (transpose_cont h2))
          (p1.add (continuous_const.mul p2)),
        compose_add_right (transpose_cont h1) p1 (continuous_const.mul p2),
        compose_add_right (continuous_const.mul (transpose_cont h2)) p1 (continuous_const.mul p2)]
      simp only [compose_smul_left, compose_smul_right]
      ring
    unfold Torus.Insertion.square Insertion.add Insertion.sub
    have hr := hcomp_para B₁.re B₂.re B₁.rc B₂.rc
    have hi := hcomp_para B₁.im B₂.im B₁.ic B₂.ic
    linarith only [hr, hi]
  let P := sandwichPair μ K ((Insertion.add B₁ B₂).square ν A s) a a
  let Q := sandwichPair μ K ((Insertion.sub B₁ B₂).square ν A s) a a
  let R₁ := sandwichPair μ K (B₁.square ν A s) a a
  let R₂ := sandwichPair μ K (B₂.square ν A s) a a
  have hP_reg : Regular₂ P := sandwichPair_regular hk (square_regular (ν := ν) A _ s) a a
  have hQ_reg : Regular₂ Q := sandwichPair_regular hk (square_regular (ν := ν) A _ s) a a
  have hR1_reg : Regular₂ R₁ := sandwichPair_regular hk (square_regular (ν := ν) A _ s) a a
  have hR2_reg : Regular₂ R₂ := sandwichPair_regular hk (square_regular (ν := ν) A _ s) a a
  have hPQ_eq : (fun x y => P x y + Q x y) = fun x y => 2 * R₁ x y + 2 * R₂ x y := by
    have hsq_eq : (fun x y => (Insertion.add B₁ B₂).square ν A s x y +
          (Insertion.sub B₁ B₂).square ν A s x y) =
        fun x y => 2 * B₁.square ν A s x y + 2 * B₂.square ν A s x y :=
      funext fun x => funext fun y => hpara x y
    have hL : sandwichPair μ K (fun x y => (Insertion.add B₁ B₂).square ν A s x y +
        (Insertion.sub B₁ B₂).square ν A s x y) a a = fun x y => P x y + Q x y := by
      funext x y
      unfold P Q sandwichPair
      have h1 : compose μ (fun u v => (Insertion.add B₁ B₂).square ν A s u v +
            (Insertion.sub B₁ B₂).square ν A s u v) (chain μ K a) =
          fun u v => compose μ ((Insertion.add B₁ B₂).square ν A s) (chain μ K a) u v +
            compose μ ((Insertion.sub B₁ B₂).square ν A s) (chain μ K a) u v :=
        funext fun u => funext fun v =>
          compose_add_left (square_regular (ν := ν) A _ s) (square_regular (ν := ν) A _ s) hSa u v
      rw [h1]
      exact compose_add_right hSa (compose_cont (μ := μ) (square_regular (ν := ν) A _ s) hSa)
        (compose_cont (μ := μ) (square_regular (ν := ν) A _ s) hSa) x y
    have hR : sandwichPair μ K (fun x y => 2 * B₁.square ν A s x y +
        2 * B₂.square ν A s x y) a a = fun x y => 2 * R₁ x y + 2 * R₂ x y := by
      funext x y
      unfold R₁ R₂ sandwichPair
      have h1 : compose μ (fun u v => 2 * B₁.square ν A s u v + 2 * B₂.square ν A s u v) (chain μ K a) =
          fun u v => 2 * compose μ (B₁.square ν A s) (chain μ K a) u v +
            2 * compose μ (B₂.square ν A s) (chain μ K a) u v := by
        funext u v
        rw [compose_add_left (continuous_const.mul (square_regular (ν := ν) A _ s))
          (continuous_const.mul (square_regular (ν := ν) A _ s)) hSa,
          compose_smul_left, compose_smul_left]
      rw [h1, compose_add_right hSa
        (continuous_const.mul (compose_cont (μ := μ) (square_regular (ν := ν) A _ s) hSa))
        (continuous_const.mul (compose_cont (μ := μ) (square_regular (ν := ν) A _ s) hSa)),
        compose_smul_right, compose_smul_right]
    rw [← hL, hsq_eq, hR]
  have hinner_nn : 0 ≤ hsInner μ P Q := by
    have hP_g := hgram (Insertion.add B₁ B₂)
    have hQ_g := hgram (Insertion.sub B₁ B₂)
    change 0 ≤ hsInner μ P Q
    rw [show P = _ from hP_g, show Q = _ from hQ_g]
    have hU1 := compose_cont (μ := μ) (compose_cont (μ := μ) hSs (Insertion.add B₁ B₂).rc) hSa
    have hU2 := compose_cont (μ := μ) (compose_cont (μ := μ) hSs (Insertion.add B₁ B₂).ic) hSa
    have hV1 := compose_cont (μ := μ) (compose_cont (μ := μ) hSs (Insertion.sub B₁ B₂).rc) hSa
    have hV2 := compose_cont (μ := μ) (compose_cont (μ := μ) hSs (Insertion.sub B₁ B₂).ic) hSa
    rw [hsInner_add_left (gramKernel_regular hU1) (gramKernel_regular hU2)
        ((gramKernel_regular hV1).add (gramKernel_regular hV2)),
      hsInner_add_right (gramKernel_regular hU1) (gramKernel_regular hV1) (gramKernel_regular hV2),
      hsInner_add_right (gramKernel_regular hU2) (gramKernel_regular hV1) (gramKernel_regular hV2)]
    linarith only [hsInner_gramKernel_nonneg (μ := μ) hU1 hV1,
      hsInner_gramKernel_nonneg (μ := μ) hU1 hV2,
      hsInner_gramKernel_nonneg (μ := μ) hU2 hV1,
      hsInner_gramKernel_nonneg (μ := μ) hU2 hV2]
  have hhs_le : hs μ P ≤ 8 * hs μ R₁ + 8 * hs μ R₂ := by
    have h1 := hs_add (μ := μ) hP_reg hQ_reg
    have h2 : hs μ P ≤ hs μ (fun x y => P x y + Q x y) := by
      linarith only [h1, hinner_nn, hs_nonneg (μ := μ) Q]
    rw [hPQ_eq] at h2
    exact h2.trans (hs_two_add_le hR1_reg hR2_reg)
  have htp : 0 < Torus.torus A ν (2 * N) (2 * N) (2 * N) (2 * N) :=
    Torus.torus_pos (ν := ν) A (2 * N) (2 * N) (2 * N) (2 * N)
  unfold Torus.Insertion.fourfold
  rw [show 8 * (Torus.pair μ K (B₁.square ν A s) a a / Torus.torus A ν (2 * N) (2 * N) (2 * N) (2 * N)) +
      8 * (Torus.pair μ K (B₂.square ν A s) a a / Torus.torus A ν (2 * N) (2 * N) (2 * N) (2 * N)) =
      (8 * hs μ R₁ + 8 * hs μ R₂) / Torus.torus A ν (2 * N) (2 * N) (2 * N) (2 * N) by
    unfold R₁ R₂ sandwichPair Torus.pair; ring]
  exact div_le_div_of_nonneg_right hhs_le htp.le

def Probe.zero (C : Torus.Cutoff ν) : C.Probe where
  re _ _ := 0
  im _ _ := 0
  rc := continuous_const
  ic := continuous_const

def Probe.add {C : Torus.Cutoff ν} (P₁ P₂ : C.Probe) : C.Probe where
  re x y := P₁.re x y + P₂.re x y
  im x y := P₁.im x y + P₂.im x y
  rc := P₁.rc.add P₂.rc
  ic := P₁.ic.add P₂.ic

def Probe.smul {C : Torus.Cutoff ν} (c : ℂ) (P : C.Probe) : C.Probe where
  re x y := c.re * P.re x y - c.im * P.im x y
  im x y := c.im * P.re x y + c.re * P.im x y
  rc := (continuous_const.mul P.rc).sub (continuous_const.mul P.ic)
  ic := (continuous_const.mul P.rc).add (continuous_const.mul P.ic)

def cutoffSquare₂ (C : Torus.Cutoff ν) (K₁ K₂ : C.Kernel) (j : ℕ) : ℝ :=
  ∫ x, dot C.law (evolve C.law C.block C.rate (K₁ x) j)
    (evolve C.law C.block C.rate (K₂ x) j) ∂C.law

lemma cutoffSquare₂_self (C : Torus.Cutoff ν) (K : C.Kernel) (j : ℕ) :
    cutoffSquare₂ C K K j = C.square K j := rfl

lemma cutoffSquare₂_symm (C : Torus.Cutoff ν) (K₁ K₂ : C.Kernel) (j : ℕ) :
    cutoffSquare₂ C K₁ K₂ j = cutoffSquare₂ C K₂ K₁ j := by
  unfold cutoffSquare₂ dot
  refine integral_congr_ae (Eventually.of_forall fun x => integral_congr_ae
    (Eventually.of_forall fun y => mul_comm _ _))

lemma cutoffSquare₂_zero_left (C : Torus.Cutoff ν) (K : C.Kernel) (j : ℕ) :
    cutoffSquare₂ C (fun _ _ => 0) K j = 0 := by
  simp [cutoffSquare₂, evolve_zero, dot]

lemma cutoffSquare₂_zero_right (C : Torus.Cutoff ν) (K : C.Kernel) (j : ℕ) :
    cutoffSquare₂ C K (fun _ _ => 0) j = 0 := by
  rw [cutoffSquare₂_symm, cutoffSquare₂_zero_left]

lemma cutoffEvolveJointCont (C : Torus.Cutoff ν) {K : C.Kernel} (hc : C.regular K) (j : ℕ) :
    Continuous (fun p : Torus.Cutoff.Field G C.n × Torus.Cutoff.Field G C.n =>
      evolve C.law C.block C.rate (K p.1) j p.2) := by
  induction j with
  | zero => exact hc
  | succ j ih =>
    have hact : Continuous (fun p : Torus.Cutoff.Field G C.n × Torus.Cutoff.Field G C.n =>
        RigidityStep.act C.law C.block (evolve C.law C.block C.rate (K p.1) j) p.2) :=
      cp ((C.level.cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).mul
        (ih.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
    exact continuous_const.mul hact

lemma cutoffSquare₂_add_left (C : Torus.Cutoff ν) {K₁ K₂ L : C.Kernel}
    (h1 : C.regular K₁) (h2 : C.regular K₂) (hl : C.regular L) (j : ℕ) :
    cutoffSquare₂ C (fun x y => K₁ x y + K₂ x y) L j =
      cutoffSquare₂ C K₁ L j + cutoffSquare₂ C K₂ L j := by
  have he1 := cutoffEvolveJointCont C h1 j
  have he2 := cutoffEvolveJointCont C h2 j
  have hel := cutoffEvolveJointCont C hl j
  have ho1 : Integrable (fun x => dot C.law (evolve C.law C.block C.rate (K₁ x) j)
      (evolve C.law C.block C.rate (L x) j)) C.law :=
    ci (cp (continuous_mul.comp (he1.prodMk hel)))
  have ho2 : Integrable (fun x => dot C.law (evolve C.law C.block C.rate (K₂ x) j)
      (evolve C.law C.block C.rate (L x) j)) C.law :=
    ci (cp (continuous_mul.comp (he2.prodMk hel)))
  unfold cutoffSquare₂
  rw [← integral_add ho1 ho2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [evolve_add C.level.cont C.rate (Torus.row_cont h1 x) (Torus.row_cont h2 x) j]
  unfold dot
  have hi1 : Integrable (fun y => evolve C.law C.block C.rate (K₁ x) j y *
      evolve C.law C.block C.rate (L x) j y) C.law :=
    ci (continuous_mul.comp ((evolve_cont_of_cont C.level.cont C.rate (Torus.row_cont h1 x) j).prodMk
      (evolve_cont_of_cont C.level.cont C.rate (Torus.row_cont hl x) j)))
  have hi2 : Integrable (fun y => evolve C.law C.block C.rate (K₂ x) j y *
      evolve C.law C.block C.rate (L x) j y) C.law :=
    ci (continuous_mul.comp ((evolve_cont_of_cont C.level.cont C.rate (Torus.row_cont h2 x) j).prodMk
      (evolve_cont_of_cont C.level.cont C.rate (Torus.row_cont hl x) j)))
  rw [← integral_add hi1 hi2]
  refine integral_congr_ae (Eventually.of_forall fun y => add_mul _ _ _)

lemma cutoffSquare₂_add_right (C : Torus.Cutoff ν) {K L₁ L₂ : C.Kernel}
    (hk : C.regular K) (h1 : C.regular L₁) (h2 : C.regular L₂) (j : ℕ) :
    cutoffSquare₂ C K (fun x y => L₁ x y + L₂ x y) j =
      cutoffSquare₂ C K L₁ j + cutoffSquare₂ C K L₂ j := by
  rw [cutoffSquare₂_symm, cutoffSquare₂_add_left C h1 h2 hk,
    cutoffSquare₂_symm C L₁ K, cutoffSquare₂_symm C L₂ K]

lemma cutoffSquare₂_smul_left (C : Torus.Cutoff ν) (c : ℝ) (K L : C.Kernel) (j : ℕ) :
    cutoffSquare₂ C (fun x y => c * K x y) L j = c * cutoffSquare₂ C K L j := by
  unfold cutoffSquare₂
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [evolve_smul C.block C.rate c (K x) j]
  unfold dot
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => mul_assoc _ _ _)

lemma cutoffSquare₂_smul_right (C : Torus.Cutoff ν) (c : ℝ) (K L : C.Kernel) (j : ℕ) :
    cutoffSquare₂ C K (fun x y => c * L x y) j = c * cutoffSquare₂ C K L j := by
  rw [cutoffSquare₂_symm, cutoffSquare₂_smul_left, cutoffSquare₂_symm]

def Probe.read₂ {C : Torus.Cutoff ν} (P₁ P₂ : C.Probe) (j : ℕ) : ℂ :=
  ⟨cutoffSquare₂ C P₁.re P₂.re j + cutoffSquare₂ C P₁.im P₂.im j,
   cutoffSquare₂ C P₁.re P₂.im j - cutoffSquare₂ C P₁.im P₂.re j⟩

lemma Probe.read₂_self_re {C : Torus.Cutoff ν} (P : C.Probe) (j : ℕ) :
    (Probe.read₂ P P j).re = P.read j := rfl

lemma Probe.read₂_zero_left {C : Torus.Cutoff ν} (P : C.Probe) (j : ℕ) :
    Probe.read₂ (Probe.zero C) P j = 0 := by
  apply Complex.ext <;> simp [Probe.read₂, Probe.zero, cutoffSquare₂_zero_left]

lemma Probe.read₂_zero_right {C : Torus.Cutoff ν} (P : C.Probe) (j : ℕ) :
    Probe.read₂ P (Probe.zero C) j = 0 := by
  apply Complex.ext <;> simp [Probe.read₂, Probe.zero, cutoffSquare₂_zero_right]

lemma Probe.read₂_add_left {C : Torus.Cutoff ν} (P₁ P₂ Q : C.Probe) (j : ℕ) :
    Probe.read₂ (Probe.add P₁ P₂) Q j = Probe.read₂ P₁ Q j + Probe.read₂ P₂ Q j := by
  apply Complex.ext
  · change cutoffSquare₂ C (fun x y => P₁.re x y + P₂.re x y) Q.re j +
        cutoffSquare₂ C (fun x y => P₁.im x y + P₂.im x y) Q.im j = _
    rw [cutoffSquare₂_add_left C P₁.rc P₂.rc Q.rc, cutoffSquare₂_add_left C P₁.ic P₂.ic Q.ic]
    simp only [Probe.read₂, Complex.add_re]; ring
  · change cutoffSquare₂ C (fun x y => P₁.re x y + P₂.re x y) Q.im j -
        cutoffSquare₂ C (fun x y => P₁.im x y + P₂.im x y) Q.re j = _
    rw [cutoffSquare₂_add_left C P₁.rc P₂.rc Q.ic, cutoffSquare₂_add_left C P₁.ic P₂.ic Q.rc]
    simp only [Probe.read₂, Complex.add_im]; ring

lemma Probe.read₂_add_right {C : Torus.Cutoff ν} (P Q₁ Q₂ : C.Probe) (j : ℕ) :
    Probe.read₂ P (Probe.add Q₁ Q₂) j = Probe.read₂ P Q₁ j + Probe.read₂ P Q₂ j := by
  apply Complex.ext
  · change cutoffSquare₂ C P.re (fun x y => Q₁.re x y + Q₂.re x y) j +
        cutoffSquare₂ C P.im (fun x y => Q₁.im x y + Q₂.im x y) j = _
    rw [cutoffSquare₂_add_right C P.rc Q₁.rc Q₂.rc, cutoffSquare₂_add_right C P.ic Q₁.ic Q₂.ic]
    simp only [Probe.read₂, Complex.add_re]; ring
  · change cutoffSquare₂ C P.re (fun x y => Q₁.im x y + Q₂.im x y) j -
        cutoffSquare₂ C P.im (fun x y => Q₁.re x y + Q₂.re x y) j = _
    rw [cutoffSquare₂_add_right C P.rc Q₁.ic Q₂.ic, cutoffSquare₂_add_right C P.ic Q₁.rc Q₂.rc]
    simp only [Probe.read₂, Complex.add_im]; ring

private lemma regular_const_mul (C : Torus.Cutoff ν) (a : ℝ) {K : C.Kernel} (hc : C.regular K) :
    C.regular (fun x y => a * K x y) :=
  continuous_mul.comp (continuous_const.prodMk hc)

lemma Probe.read₂_smul_left {C : Torus.Cutoff ν} (c : ℂ) (P Q : C.Probe) (j : ℕ) :
    Probe.read₂ (Probe.smul c P) Q j = starRingEnd ℂ c * Probe.read₂ P Q j := by
  have hre : (Probe.smul c P).re = fun x y => c.re * P.re x y + (-c.im) * P.im x y := by
    funext x y; simp [Probe.smul]; ring
  have him : (Probe.smul c P).im = fun x y => c.im * P.re x y + c.re * P.im x y := rfl
  apply Complex.ext
  · change cutoffSquare₂ C (Probe.smul c P).re Q.re j +
        cutoffSquare₂ C (Probe.smul c P).im Q.im j = _
    rw [hre, him,
      cutoffSquare₂_add_left C (regular_const_mul C c.re P.rc) (regular_const_mul C (-c.im) P.ic) Q.rc,
      cutoffSquare₂_add_left C (regular_const_mul C c.im P.rc) (regular_const_mul C c.re P.ic) Q.ic,
      cutoffSquare₂_smul_left, cutoffSquare₂_smul_left,
      cutoffSquare₂_smul_left, cutoffSquare₂_smul_left]
    simp only [Probe.read₂, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  · change cutoffSquare₂ C (Probe.smul c P).re Q.im j -
        cutoffSquare₂ C (Probe.smul c P).im Q.re j = _
    rw [hre, him,
      cutoffSquare₂_add_left C (regular_const_mul C c.re P.rc) (regular_const_mul C (-c.im) P.ic) Q.ic,
      cutoffSquare₂_add_left C (regular_const_mul C c.im P.rc) (regular_const_mul C c.re P.ic) Q.rc,
      cutoffSquare₂_smul_left, cutoffSquare₂_smul_left,
      cutoffSquare₂_smul_left, cutoffSquare₂_smul_left]
    simp only [Probe.read₂, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

lemma Probe.read₂_smul_right {C : Torus.Cutoff ν} (c : ℂ) (P Q : C.Probe) (j : ℕ) :
    Probe.read₂ P (Probe.smul c Q) j = c * Probe.read₂ P Q j := by
  have hre : (Probe.smul c Q).re = fun x y => c.re * Q.re x y + (-c.im) * Q.im x y := by
    funext x y; simp [Probe.smul]; ring
  have him : (Probe.smul c Q).im = fun x y => c.im * Q.re x y + c.re * Q.im x y := rfl
  apply Complex.ext
  · change cutoffSquare₂ C P.re (Probe.smul c Q).re j +
        cutoffSquare₂ C P.im (Probe.smul c Q).im j = _
    rw [hre, him,
      cutoffSquare₂_add_right C P.rc (regular_const_mul C c.re Q.rc) (regular_const_mul C (-c.im) Q.ic),
      cutoffSquare₂_add_right C P.ic (regular_const_mul C c.im Q.rc) (regular_const_mul C c.re Q.ic),
      cutoffSquare₂_smul_right, cutoffSquare₂_smul_right,
      cutoffSquare₂_smul_right, cutoffSquare₂_smul_right]
    simp only [Probe.read₂, Complex.mul_re]; ring
  · change cutoffSquare₂ C P.re (Probe.smul c Q).im j -
        cutoffSquare₂ C P.im (Probe.smul c Q).re j = _
    rw [hre, him,
      cutoffSquare₂_add_right C P.rc (regular_const_mul C c.im Q.rc) (regular_const_mul C c.re Q.ic),
      cutoffSquare₂_add_right C P.ic (regular_const_mul C c.re Q.rc) (regular_const_mul C (-c.im) Q.ic),
      cutoffSquare₂_smul_right, cutoffSquare₂_smul_right,
      cutoffSquare₂_smul_right, cutoffSquare₂_smul_right]
    simp only [Probe.read₂, Complex.mul_im]; ring

def Insertion.toProbe (C : Torus.Cutoff ν) (B : Torus.Insertion G C.n) (s₀ e₀ : ℕ) : C.Probe where
  re x y := sandwichPair (spaceLaw ν C.n C.n C.n) (boxStep C.A ν C.n C.n C.n) B.re s₀ e₀ y x
  im x y := sandwichPair (spaceLaw ν C.n C.n C.n) (boxStep C.A ν C.n C.n C.n) B.im s₀ e₀ y x
  rc := transpose_cont (sandwichPair_regular (kern_cont (ν := ν) C.A _) B.rc s₀ e₀)
  ic := transpose_cont (sandwichPair_regular (kern_cont (ν := ν) C.A _) B.ic s₀ e₀)

theorem Insertion.toProbe_read (C : Torus.Cutoff ν) (B : Torus.Insertion G C.n)
    {s₀ : ℕ} (hs₀ : 0 < s₀) (e₀ j : ℕ) :
    (Insertion.toProbe C B s₀ e₀).read j =
      ((C.rate ^ j) ^ 2)⁻¹ * B.raw ν C.A (s₀ + 2 * j * C.t) e₀ := by
  let μ := spaceLaw ν C.n C.n C.n
  let K := boxStep C.A ν C.n C.n C.n
  have hk : Regular₂ K := kern_cont (ν := ν) C.A (shift₃ (2 * C.n) (2 * C.n) (2 * C.n))
  have hcomp (M : Slice G (Cube (2 * C.n) (2 * C.n) (2 * C.n)) →
      Slice G (Cube (2 * C.n) (2 * C.n) (2 * C.n)) → ℝ) (hm : Regular₂ M) :
      C.square (fun x y => sandwichPair μ K M s₀ e₀ y x) j =
        ((C.rate ^ j) ^ 2)⁻¹ * Torus.pair μ K M (s₀ + 2 * j * C.t) e₀ := by
    have hev (x : Slice G (Cube (2 * C.n) (2 * C.n) (2 * C.n))) :
        evolve μ C.block C.rate (fun y => sandwichPair μ K M s₀ e₀ y x) j =
          fun y => (C.rate ^ j)⁻¹ * sandwichPair μ K M (s₀ + 2 * j * C.t) e₀ y x := by
      induction j with
      | zero =>
        funext y
        simp [evolve]
      | succ k ih =>
        funext y
        simp only [evolve, ih, Pi.smul_apply, smul_eq_mul, RigidityStep.act]
        have hstep :
            (∫ z, C.block y z * ((C.rate ^ k)⁻¹ * sandwichPair μ K M (s₀ + 2 * k * C.t) e₀ z x) ∂μ) =
              (C.rate ^ k)⁻¹ * compose μ C.block (sandwichPair μ K M (s₀ + 2 * k * C.t) e₀) y x := by
          unfold compose
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun z => by dsimp only; ring)
        rw [hstep]
        have hchain : compose μ C.block (iter μ K (s₀ + 2 * k * C.t - 1)) =
            iter μ K (s₀ + 2 * (k + 1) * C.t - 1) := by
          funext u v
          change compose μ (iter μ K (2 * C.t - 1)) (iter μ K (s₀ + 2 * k * C.t - 1)) u v = _
          have hmul : 2 * (k + 1) * C.t = 2 * k * C.t + 2 * C.t := by ring
          have hidx : 2 * C.t - 1 + (s₀ + 2 * k * C.t - 1) + 1 = s₀ + 2 * (k + 1) * C.t - 1 := by
            have := C.ht; omega
          rw [← hidx]
          exact (iter_add hk (2 * C.t - 1) (s₀ + 2 * k * C.t - 1) u v).symm
        have hassoc : compose μ C.block (sandwichPair μ K M (s₀ + 2 * k * C.t) e₀) y x =
            sandwichPair μ K M (s₀ + 2 * (k + 1) * C.t) e₀ y x := by
          unfold sandwichPair chain
          rw [← compose_assoc C.level.cont (iter_cont hk _) (compose_cont (μ := μ) hm (iter_cont hk _)),
            hchain]
        rw [hassoc, pow_succ', mul_inv]
        ring
    change (∫ x, dot μ (evolve μ C.block C.rate (fun y => sandwichPair μ K M s₀ e₀ y x) j)
      (evolve μ C.block C.rate (fun y => sandwichPair μ K M s₀ e₀ y x) j) ∂μ) = _
    simp_rw [hev]
    have hrhs : ((C.rate ^ j) ^ 2)⁻¹ * Torus.pair μ K M (s₀ + 2 * j * C.t) e₀ =
        ((C.rate ^ j) ^ 2)⁻¹ * hs μ (fun x y => sandwichPair μ K M (s₀ + 2 * j * C.t) e₀ y x) := by
      rw [hs_transpose (sandwichPair_regular hk hm _ _)]
      rfl
    rw [hrhs]
    unfold hs dot
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← inv_pow]
    ring
  unfold Torus.Cutoff.Probe.read Insertion.toProbe Torus.Insertion.raw
  rw [hcomp B.re B.rc, hcomp B.im B.ic, ← mul_add]

section LinearCombinations

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def evalVec (terms : List (ℂ × H)) : H :=
  match terms with
  | [] => 0
  | (c, w) :: rest => c • w + evalVec rest

lemma evalVec_append (l₁ l₂ : List (ℂ × H)) :
    evalVec (l₁ ++ l₂) = evalVec l₁ + evalVec l₂ := by
  induction l₁ with
  | nil => simp [evalVec]
  | cons p rest ih =>
    simp [evalVec, ih, add_assoc]

lemma evalVec_smul (c : ℂ) (l : List (ℂ × H)) :
    evalVec (l.map fun p => (c * p.1, p.2)) = c • evalVec l := by
  induction l with
  | nil => simp [evalVec]
  | cons p rest ih =>
    simp [evalVec, ih, smul_add, mul_smul]

lemma exists_list_of_mem_span {P₀ : Set H} {y : H} (hy : y ∈ Submodule.span ℂ P₀) :
    ∃ terms : List (ℂ × H), (∀ p ∈ terms, p.2 ∈ P₀) ∧ evalVec terms = y := by
  refine Submodule.span_induction (p := fun v _ =>
      ∃ terms : List (ℂ × H), (∀ p ∈ terms, p.2 ∈ P₀) ∧ evalVec terms = v)
    ?_ ?_ ?_ ?_ hy
  · intro w hw
    exact ⟨[(1, w)], fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact hw,
      by simp [evalVec]⟩
  · exact ⟨[], fun _ h => absurd h (List.not_mem_nil), rfl⟩
  · intro a b _ _ ⟨l₁, h₁, e₁⟩ ⟨l₂, h₂, e₂⟩
    refine ⟨l₁ ++ l₂, fun p hp => ?_, by rw [evalVec_append, e₁, e₂]⟩
    rcases List.mem_append.mp hp with h | h
    · exact h₁ p h
    · exact h₂ p h
  · intro c a _ ⟨l, hl, e⟩
    refine ⟨l.map fun p => (c * p.1, p.2), fun p hp => ?_, by rw [evalVec_smul, e]⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hl q hq

def evalInsertion {N : ℕ} (B₀ : H → Torus.Insertion G N) : List (ℂ × H) → Torus.Insertion G N
  | [] => Insertion.zero G N
  | (c, w) :: rest => Insertion.add (Insertion.smul c (B₀ w)) (evalInsertion B₀ rest)

def evalProbe {C : Torus.Cutoff ν} (P₀ : H → C.Probe) : List (ℂ × H) → C.Probe
  | [] => Probe.zero C
  | (c, w) :: rest => Probe.add (Probe.smul c (P₀ w)) (evalProbe P₀ rest)

theorem evalInsertion_fourfold_bound {P₀ : Set H}
    {A : ℕ → Torus.Action G} {p : ℕ → Torus.Plan}
    (B₀ : H → ∀ i, Torus.Insertion G (p i).N)
    (hfour : ∀ w ∈ P₀, ∃ M : ℝ, ∀ i k, k ≤ 2 →
      (B₀ w i).fourfold ν (A i) ((p i).s + k * (p i).step) ((p i).a k) ≤ M)
    (terms : List (ℂ × H)) (hterms : ∀ q ∈ terms, q.2 ∈ P₀) :
    ∃ M : ℝ, ∀ i k, k ≤ 2 →
      (evalInsertion (fun w => B₀ w i) terms).fourfold ν (A i)
        ((p i).s + k * (p i).step) ((p i).a k) ≤ M := by
  induction terms with
  | nil =>
    refine ⟨0, fun i k _ => ?_⟩
    simp [evalInsertion, Insertion.fourfold_zero]
  | cons q rest ih =>
    obtain ⟨M₁, hM₁⟩ := hfour q.2 (hterms q (List.mem_cons_self ..))
    obtain ⟨M₂, hM₂⟩ := ih (fun r hr => hterms r (List.mem_cons_of_mem _ hr))
    refine ⟨8 * ‖q.1‖ ^ 4 * M₁ + 8 * M₂, fun i k hk => ?_⟩
    have hpos : 0 < (p i).s + k * (p i).step := by have := (p i).gap; omega
    calc
      (evalInsertion (fun w => B₀ w i) (q :: rest)).fourfold ν (A i)
          ((p i).s + k * (p i).step) ((p i).a k)
        ≤ 8 * (Insertion.smul q.1 (B₀ q.2 i)).fourfold ν (A i)
              ((p i).s + k * (p i).step) ((p i).a k) +
          8 * (evalInsertion (fun w => B₀ w i) rest).fourfold ν (A i)
              ((p i).s + k * (p i).step) ((p i).a k) :=
          Insertion.fourfold_add_le (A i) _ _ hpos _
      _ = 8 * ‖q.1‖ ^ 4 * (B₀ q.2 i).fourfold ν (A i)
              ((p i).s + k * (p i).step) ((p i).a k) +
          8 * (evalInsertion (fun w => B₀ w i) rest).fourfold ν (A i)
              ((p i).s + k * (p i).step) ((p i).a k) := by
          rw [Insertion.fourfold_smul, mul_assoc]
      _ ≤ 8 * ‖q.1‖ ^ 4 * M₁ + 8 * M₂ := by
          gcongr
          · exact hM₁ i k hk
          · exact hM₂ i k hk

theorem evalInsertion_reading₂_tendsto {S : Sector H} {P₀ : Set H}
    {A : ℕ → Torus.Action G} {p : ℕ → Torus.Plan}
    (B₀ : H → ∀ i, Torus.Insertion G (p i).N)
    {t : ℝ} {k : ℕ}
    (hconv : ∀ w₁ ∈ P₀, ∀ w₂ ∈ P₀,
      Tendsto (fun i => Insertion.reading₂ ν (A i) (B₀ w₁ i) (B₀ w₂ i)
        ((p i).s + k * (p i).step) ((p i).E - k * (p i).step))
        atTop (𝓝 (inner ℂ w₁ (S.T t w₂))))
    (l₁ l₂ : List (ℂ × H)) (h₁ : ∀ q ∈ l₁, q.2 ∈ P₀) (h₂ : ∀ q ∈ l₂, q.2 ∈ P₀) :
    Tendsto (fun i => Insertion.reading₂ ν (A i)
      (evalInsertion (fun w => B₀ w i) l₁) (evalInsertion (fun w => B₀ w i) l₂)
      ((p i).s + k * (p i).step) ((p i).E - k * (p i).step))
      atTop (𝓝 (inner ℂ (evalVec l₁) (S.T t (evalVec l₂)))) := by
  induction l₁ with
  | nil =>
    simp only [evalInsertion, evalVec, Insertion.reading₂_zero_left, inner_zero_left]
    exact tendsto_const_nhds
  | cons q rest ih =>
    have hrest := ih (fun r hr => h₁ r (List.mem_cons_of_mem _ hr))
    have hq : q.2 ∈ P₀ := h₁ q (List.mem_cons_self ..)
    have hhead : Tendsto (fun i => Insertion.reading₂ ν (A i)
        (B₀ q.2 i) (evalInsertion (fun w => B₀ w i) l₂)
        ((p i).s + k * (p i).step) ((p i).E - k * (p i).step))
        atTop (𝓝 (inner ℂ q.2 (S.T t (evalVec l₂)))) := by
      clear hrest ih h₁ rest
      induction l₂ with
      | nil =>
        simp only [evalInsertion, evalVec, Insertion.reading₂_zero_right, map_zero, inner_zero_right]
        exact tendsto_const_nhds
      | cons r tail iht =>
        have htail := iht (fun u hu => h₂ u (List.mem_cons_of_mem _ hu))
        have hr := hconv q.2 hq r.2 (h₂ r (List.mem_cons_self ..))
        simp only [evalInsertion, evalVec, Insertion.reading₂_add_right,
          Insertion.reading₂_smul_right, map_add, map_smul, inner_add_right, inner_smul_right]
        exact (hr.const_mul r.1).add htail
    simp only [evalInsertion, evalVec, Insertion.reading₂_add_left,
      Insertion.reading₂_smul_left, inner_add_left, inner_smul_left]
    exact (hhead.const_mul (starRingEnd ℂ q.1)).add hrest

theorem evalProbe_read₂_tendsto {S : Sector H} {P₀ : Set H}
    {C : ℕ → Torus.Cutoff ν}
    (B₀ : H → ∀ i, (C i).Probe) {t : ℝ} {j : ℕ}
    (hconv : ∀ w₁ ∈ P₀, ∀ w₂ ∈ P₀,
      Tendsto (fun i => Probe.read₂ (B₀ w₁ i) (B₀ w₂ i) j)
        atTop (𝓝 (inner ℂ w₁ (S.T t w₂))))
    (l₁ l₂ : List (ℂ × H)) (h₁ : ∀ q ∈ l₁, q.2 ∈ P₀) (h₂ : ∀ q ∈ l₂, q.2 ∈ P₀) :
    Tendsto (fun i => Probe.read₂
      (evalProbe (fun w => B₀ w i) l₁) (evalProbe (fun w => B₀ w i) l₂) j)
      atTop (𝓝 (inner ℂ (evalVec l₁) (S.T t (evalVec l₂)))) := by
  induction l₁ with
  | nil =>
    simp only [evalProbe, evalVec, Probe.read₂_zero_left, inner_zero_left]
    exact tendsto_const_nhds
  | cons q rest ih =>
    have hrest := ih (fun r hr => h₁ r (List.mem_cons_of_mem _ hr))
    have hq : q.2 ∈ P₀ := h₁ q (List.mem_cons_self ..)
    have hhead : Tendsto (fun i => Probe.read₂
        (B₀ q.2 i) (evalProbe (fun w => B₀ w i) l₂) j)
        atTop (𝓝 (inner ℂ q.2 (S.T t (evalVec l₂)))) := by
      clear hrest ih h₁ rest
      induction l₂ with
      | nil =>
        simp only [evalProbe, evalVec, Probe.read₂_zero_right, map_zero, inner_zero_right]
        exact tendsto_const_nhds
      | cons r tail iht =>
        have htail := iht (fun u hu => h₂ u (List.mem_cons_of_mem _ hu))
        have hr := hconv q.2 hq r.2 (h₂ r (List.mem_cons_self ..))
        simp only [evalProbe, evalVec, Probe.read₂_add_right,
          Probe.read₂_smul_right, map_add, map_smul, inner_add_right, inner_smul_right]
        exact (hr.const_mul r.1).add htail
    simp only [evalProbe, evalVec, Probe.read₂_add_left,
      Probe.read₂_smul_left, inner_add_left, inner_smul_left]
    exact (hhead.const_mul (starRingEnd ℂ q.1)).add hrest

theorem cubes_on_span_of_word_convergence {S : Sector H} {P₀ : Set H}
    {s h : ℝ}
    (A : ℕ → Torus.Action G) (p : ℕ → Torus.Plan)
    (test : ∀ i, Test (Torus.table (A i) ν) (p i).t)
    (large : Tendsto (fun i => ((p i).N : ℝ) / (6 * ((p i).t : ℝ))) atTop atTop)
    (B₀ : H → ∀ i, Torus.Insertion G (p i).N)
    (hfour : ∀ w ∈ P₀, ∃ M : ℝ, ∀ i k, k ≤ 2 →
      (B₀ w i).fourfold ν (A i) ((p i).s + k * (p i).step) ((p i).a k) ≤ M)
    (hconv : ∀ k : ℕ, k ≤ 2 → ∀ w₁ ∈ P₀, ∀ w₂ ∈ P₀,
      Tendsto (fun i => Insertion.reading₂ ν (A i) (B₀ w₁ i) (B₀ w₂ i)
        ((p i).s + k * (p i).step) ((p i).E - k * (p i).step))
        atTop (𝓝 (inner ℂ w₁ (S.T (s + (k : ℝ) * h) w₂)))) :
    ∀ y ∈ (Submodule.span ℂ P₀ : Set H),
      Nonempty (Torus.Cubes ν (Periods.loss S y h s) (Periods.loss S y h (s + h))) := by
  intro y hy
  obtain ⟨terms, hterms, heval⟩ := exists_list_of_mem_span hy
  obtain ⟨M, hM⟩ := evalInsertion_fourfold_bound B₀ hfour terms hterms
  let By : ∀ i, Torus.Insertion G (p i).N := fun i => evalInsertion (fun w => B₀ w i) terms
  have hdiag (k : ℕ) (hk : k ≤ 2) :
      Tendsto (fun i => (By i).reading ν (A i)
        ((p i).s + k * (p i).step) ((p i).E - k * (p i).step))
        atTop (𝓝 (SelfRotor.diag S y (s + (k : ℝ) * h))) := by
    have hc := evalInsertion_reading₂_tendsto B₀ (hconv k hk) terms terms hterms hterms
    rw [heval] at hc
    have hre := (Complex.continuous_re.tendsto _).comp hc
    refine hre.congr fun i => ?_
    exact Insertion.reading₂_self_re (A i) (By i) _ _
  have h0 := hdiag 0 (by decide)
  have h1 := hdiag 1 (by decide)
  have h2 := hdiag 2 (by decide)
  simp only [zero_mul, add_zero, Nat.sub_zero, Nat.cast_zero, one_mul, Nat.cast_one,
    Nat.cast_ofNat] at h0 h1 h2
  refine ⟨{
    A := A
    p := p
    B := By
    test := test
    large := large
    bound := M
    fourfold := hM
    first := by
      simpa only [Periods.loss] using h0.sub h1
    second := by
      have h2' : Tendsto (fun i => (By i).reading ν (A i)
          ((p i).s + 2 * (p i).step) ((p i).E - 2 * (p i).step))
          atTop (𝓝 (SelfRotor.diag S y (s + h + h))) := by
        simpa only [show s + 2 * h = s + h + h by ring] using h2
      simpa only [Periods.loss] using h1.sub h2'
  }⟩

open Classical in

def match_on_span_of_word_convergence {S : Sector H} {P₀ : Set H}
    (C : ℕ → Torus.Cutoff ν) {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ)
    (hdur : Tendsto (fun i => (C i).a * (2 * ((C i).t : ℝ))) atTop (𝓝 τ))
    (B₀ : H → ∀ i, (C i).Probe)
    (hconv : ∀ j : ℕ, j ≤ 2 → ∀ w₁ ∈ P₀, ∀ w₂ ∈ P₀,
      Tendsto (fun i => Probe.read₂ (B₀ w₁ i) (B₀ w₂ i) j)
        atTop (𝓝 (inner ℂ w₁ (S.T (s + (j : ℝ) * (2 * τ)) w₂)))) :
    Torus.Match S (Submodule.span ℂ P₀ : Set H) C s τ where
  start := hs
  time := hτ
  duration := hdur
  probe y i :=
    if hy : y ∈ (Submodule.span ℂ P₀ : Set H) then
      evalProbe (fun w => B₀ w i) (Classical.choose (exists_list_of_mem_span hy))
    else
      Probe.zero (C i)
  first y hy := by
    let terms := Classical.choose (exists_list_of_mem_span hy)
    have hterms : ∀ q ∈ terms, q.2 ∈ P₀ := (Classical.choose_spec (exists_list_of_mem_span hy)).1
    have heval : evalVec terms = y := (Classical.choose_spec (exists_list_of_mem_span hy)).2
    have hdiag (j : ℕ) (hj : j ≤ 2) :
        Tendsto (fun i => (evalProbe (fun w => B₀ w i) terms).read j)
          atTop (𝓝 (SelfRotor.diag S y (s + (j : ℝ) * (2 * τ)))) := by
      have hc := evalProbe_read₂_tendsto B₀ (hconv j hj) terms terms hterms hterms
      rw [heval] at hc
      exact (Complex.continuous_re.tendsto _).comp hc
    have h0 := hdiag 0 (by decide)
    have h1 := hdiag 1 (by decide)
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at h0 h1
    have hd : Tendsto (fun i => (evalProbe (fun w => B₀ w i) terms).diff 0)
        atTop (𝓝 (Periods.loss S y (2 * τ) s)) := by
      simpa only [Torus.Cutoff.Probe.diff, Periods.loss] using h0.sub h1
    refine hd.congr fun i => ?_
    simp [hy, terms]
  second y hy := by
    let terms := Classical.choose (exists_list_of_mem_span hy)
    have hterms : ∀ q ∈ terms, q.2 ∈ P₀ := (Classical.choose_spec (exists_list_of_mem_span hy)).1
    have heval : evalVec terms = y := (Classical.choose_spec (exists_list_of_mem_span hy)).2
    have hdiag (j : ℕ) (hj : j ≤ 2) :
        Tendsto (fun i => (evalProbe (fun w => B₀ w i) terms).read j)
          atTop (𝓝 (SelfRotor.diag S y (s + (j : ℝ) * (2 * τ)))) := by
      have hc := evalProbe_read₂_tendsto B₀ (hconv j hj) terms terms hterms hterms
      rw [heval] at hc
      exact (Complex.continuous_re.tendsto _).comp hc
    have h1 := hdiag 1 (by decide)
    have h2 := hdiag 2 (by decide)
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at h1 h2
    have h2' : Tendsto (fun i => (evalProbe (fun w => B₀ w i) terms).read 2)
        atTop (𝓝 (SelfRotor.diag S y (s + 2 * τ + 2 * τ))) := by
      simpa only [show s + 2 * (2 * τ) = s + 2 * τ + 2 * τ by ring] using h2
    have hd : Tendsto (fun i => (evalProbe (fun w => B₀ w i) terms).diff 1)
        atTop (𝓝 (Periods.loss S y (2 * τ) (s + 2 * τ))) := by
      simpa only [Torus.Cutoff.Probe.diff, Periods.loss] using h1.sub h2'
    refine hd.congr fun i => ?_
    simp [hy, terms]

end LinearCombinations

end TorusInsertions

section FinalCorollaries

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group

local instance borelGaugeBridge (g : Gauge) : MeasurableSpace g.G := borel g.G
local instance borelSpaceBridge (g : Gauge) : BorelSpace g.G := ⟨rfl⟩

theorem from_word_schwinger_cubes {g : Gauge} {R : Reference g} (Q : Theory R)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    (A : ℕ → Torus.Action g.G) (p : ℕ → Torus.Plan)
    (test : ∀ i, Test (Torus.table (A i) (Torus.haar g.G)) (p i).t)
    (large : Tendsto (fun i => ((p i).N : ℝ) / (6 * ((p i).t : ℝ))) atTop atTop)
    (B₀ : Q.H → ∀ i, Torus.Insertion g.G (p i).N)
    (hfour : ∀ w ∈ AxisContinuum.compactStates Q.fields, ∃ M : ℝ, ∀ i k, k ≤ 2 →
      (B₀ w i).fourfold (Torus.haar g.G) (A i) ((p i).s + k * (p i).step) ((p i).a k) ≤ M)
    (hconv : ∀ k : ℕ, k ≤ 2 →
      ∀ w₁ ∈ AxisContinuum.compactStates Q.fields, ∀ w₂ ∈ AxisContinuum.compactStates Q.fields,
        Tendsto (fun i => Insertion.reading₂ (Torus.haar g.G) (A i) (B₀ w₁ i) (B₀ w₂ i)
          ((p i).s + k * (p i).step) ((p i).E - k * (p i).step))
          atTop (𝓝 (inner ℂ w₁ (Q.sector.T (s + (k : ℝ) * h) w₂)))) :
    ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ Real.log (125 / 98) / h ≤ m :=
  YMMassGap.Final.from_cubes Q hs hh
    (cubes_on_span_of_word_convergence A p test large B₀ hfour hconv)

theorem from_word_schwinger_boxes {g : Gauge} {R : Reference g} (Q : Theory R)
    (C : ℕ → Torus.Cutoff (Torus.haar g.G)) {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ)
    (hdur : Tendsto (fun i => (C i).a * (2 * ((C i).t : ℝ))) atTop (𝓝 τ))
    (B₀ : Q.H → ∀ i, (C i).Probe)
    (hconv : ∀ j : ℕ, j ≤ 2 →
      ∀ w₁ ∈ AxisContinuum.compactStates Q.fields, ∀ w₂ ∈ AxisContinuum.compactStates Q.fields,
        Tendsto (fun i => Probe.read₂ (B₀ w₁ i) (B₀ w₂ i) j)
          atTop (𝓝 (inner ℂ w₁ (Q.sector.T (s + (j : ℝ) * (2 * τ)) w₂)))) :
    ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ Real.log (125 / 98) / τ ≤ m :=
  YMMassGap.Final.from_boxes Q
    (match_on_span_of_word_convergence C hs hτ hdur B₀ hconv)

end FinalCorollaries

end YMMassGap.ContinuumBridge
