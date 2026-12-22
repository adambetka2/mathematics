module

public import MassGap.Torus.Chain
public import Gromov.Quantum.LocalSweep.Poincare
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Real Topology Filter Metric
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep YMMassGap.Torus

namespace YMMassGap.MasterAssembly

def HasProjDiam {α β : Type*} (K : α → β → ℝ) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ x x' : α, ∀ y y' : β, K x y * K x' y' ≤ Real.exp D * (K x y' * K x' y)

lemma tanh_div_four_eq (D : ℝ) :
    Real.tanh (D / 4) = (Real.exp (D / 2) - 1) / (Real.exp (D / 2) + 1) := by
  have h := Gromov.Quantum.LocalSweep.tanh_half_eq (D / 2)
  simpa only [show D / 2 / 2 = D / 4 by ring] using h

lemma tanh_div_four_nonneg {D : ℝ} (hD : 0 ≤ D) : 0 ≤ Real.tanh (D / 4) := by
  rw [tanh_div_four_eq]
  have h1 : 1 ≤ Real.exp (D / 2) := Real.one_le_exp (by linarith)
  exact div_nonneg (by linarith) (by positivity)

lemma tanh_div_four_lt_one (D : ℝ) : Real.tanh (D / 4) < 1 := by
  rw [tanh_div_four_eq, div_lt_one (by positivity)]
  linarith

lemma HasProjDiam.mono {α β : Type*} {K : α → β → ℝ} {D₁ D₂ : ℝ}
    (hK : ∀ x y, 0 ≤ K x y) (h : HasProjDiam K D₁) (hle : D₁ ≤ D₂) :
    HasProjDiam K D₂ :=
  ⟨h.1.trans hle, fun x x' y y' =>
    (h.2 x x' y y').trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) (mul_nonneg (hK x y') (hK x' y)))⟩

lemma HasProjDiam.transpose {α β : Type*} {K : α → β → ℝ} {D : ℝ}
    (h : HasProjDiam K D) : HasProjDiam (fun y x => K x y) D :=
  ⟨h.1, fun y y' x x' => by
    have := h.2 x x' y y'
    linarith only [this]⟩

theorem HasProjDiam.scale_invariant {α β : Type*} {K : α → β → ℝ} {r : α → ℝ} {c : β → ℝ}
    {D : ℝ} (hr : ∀ x, 0 < r x) (hc : ∀ y, 0 < c y) :
    HasProjDiam (fun x y => r x * K x y * c y) D ↔ HasProjDiam K D := by
  constructor
  · rintro ⟨hD, h⟩
    refine ⟨hD, fun x x' y y' => ?_⟩
    have h1 := h x x' y y'
    have hpos : 0 < r x * r x' * c y * c y' :=
      mul_pos (mul_pos (mul_pos (hr x) (hr x')) (hc y)) (hc y')
    have hlhs : (r x * K x y * c y) * (r x' * K x' y' * c y') =
        (r x * r x' * c y * c y') * (K x y * K x' y') := by ring
    have hrhs : Real.exp D * ((r x * K x y' * c y') * (r x' * K x' y * c y)) =
        (r x * r x' * c y * c y') * (Real.exp D * (K x y' * K x' y)) := by ring
    rw [hlhs, hrhs] at h1
    exact le_of_mul_le_mul_left h1 hpos
  · rintro ⟨hD, h⟩
    refine ⟨hD, fun x x' y y' => ?_⟩
    have hpos : 0 < r x * r x' * c y * c y' :=
      mul_pos (mul_pos (mul_pos (hr x) (hr x')) (hc y)) (hc y')
    have h1 := mul_le_mul_of_nonneg_left (h x x' y y') hpos.le
    calc (r x * K x y * c y) * (r x' * K x' y' * c y')
        = (r x * r x' * c y * c y') * (K x y * K x' y') := by ring
      _ ≤ (r x * r x' * c y * c y') * (Real.exp D * (K x y' * K x' y)) := h1
      _ = Real.exp D * ((r x * K x y' * c y') * (r x' * K x' y * c y)) := by ring

theorem HasProjDiam.rank_one {α β : Type*} (r : α → ℝ) (c : β → ℝ) :
    HasProjDiam (fun x y => r x * c y) 0 :=
  ⟨le_rfl, fun x x' y y' => by rw [Real.exp_zero, one_mul]; exact le_of_eq (by ring)⟩

theorem hasProjDiam_integral {α β Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {w : α → β → Ω → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hint : ∀ x y, Integrable (w x y) ρ)
    (hw : ∀ x x' y y' g g', w x y g * w x' y' g' ≤ Real.exp D * (w x y' g * w x' y g')) :
    HasProjDiam (fun x y => ∫ g, w x y g ∂ρ) D := by
  refine ⟨hD, fun x x' y y' => ?_⟩
  have hinner : ∀ g, w x y g * (∫ g', w x' y' g' ∂ρ) ≤
      Real.exp D * (w x y' g * (∫ g', w x' y g' ∂ρ)) := fun g => by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono ((hint x' y').const_mul (w x y g))
      (((hint x' y).const_mul (w x y' g)).const_mul (Real.exp D)) fun g' => ?_
    simpa only [mul_assoc] using hw x x' y y' g g'
  rw [← integral_mul_const, ← integral_mul_const, ← integral_const_mul]
  refine integral_mono ((hint x y).mul_const _) (((hint x y').mul_const _).const_mul (Real.exp D))
    fun g => ?_
  simpa only [mul_assoc] using hinner g

def kComp {X Y Z : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (A : X → Y → ℝ) (B : Y → Z → ℝ) (x : X) (z : Z) : ℝ :=
  ∫ y, A x y * B y z ∂μ

lemma kComp_cont {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace Z] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ]
    {A : X → Y → ℝ} {B : Y → Z → ℝ}
    (hA : Continuous (fun p : X × Y => A p.1 p.2))
    (hB : Continuous (fun p : Y × Z => B p.1 p.2)) :
    Continuous (fun p : X × Z => kComp μ A B p.1 p.2) :=
  cp ((hA.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
    (hB.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))

lemma kComp_pos {X Y Z : Type} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {A : X → Y → ℝ} {B : Y → Z → ℝ}
    (hA_cont : ∀ x, Continuous (A x)) (hB_cont : ∀ z, Continuous (fun y => B y z))
    (hA_pos : ∀ x y, 0 < A x y) (hB_pos : ∀ y z, 0 < B y z) (x : X) (z : Z) :
    0 < kComp μ A B x z := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact cp_pos (a := y₀) ((hA_cont x).mul (hB_cont z))
    (fun y => (mul_pos (hA_pos x y) (hB_pos y z)).le) (mul_pos (hA_pos x y₀) (hB_pos y₀ z))

private lemma exists_abs_bound_compact {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [Nonempty Y] {g : Y → ℝ} (hg : Continuous g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |g y| ≤ M := by
  obtain ⟨y₀, _, hy₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.abs.continuousOn
  exact ⟨|g y₀|, abs_nonneg _, fun y => hy₀ (Set.mem_univ y)⟩

private lemma hasDerivAt_tilted_integral {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [Nonempty Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ]
    {f u : Y → ℝ} (hf : Continuous f) (hu : Continuous u) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ y, Real.exp (t * f y) * u y ∂μ)
      (∫ y, f y * (Real.exp (t₀ * f y) * u y) ∂μ) t₀ := by
  obtain ⟨Mf, hMf, hfb⟩ := exists_abs_bound_compact hf
  obtain ⟨Mu, hMu, hub⟩ := exists_abs_bound_compact hu
  let F : ℝ → Y → ℝ := fun t y => Real.exp (t * f y) * u y
  let F' : ℝ → Y → ℝ := fun t y => f y * (Real.exp (t * f y) * u y)
  let B : ℝ := Mf * Real.exp ((|t₀| + 1) * Mf) * Mu
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := F') (s := Metric.ball t₀ 1)
    (Metric.ball_mem_nhds t₀ one_pos)
    (Eventually.of_forall fun t =>
      ((Real.continuous_exp.comp (continuous_const.mul hf)).mul hu).aestronglyMeasurable)
    (ci ((Real.continuous_exp.comp (continuous_const.mul hf)).mul hu))
    (hf.mul ((Real.continuous_exp.comp (continuous_const.mul hf)).mul hu)).aestronglyMeasurable
    (bound := fun _ => B)
    (Eventually.of_forall fun y t ht => by
      have htb : |t| ≤ |t₀| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have := abs_sub_abs_le_abs_sub t t₀
        linarith
      have htf : t * f y ≤ (|t₀| + 1) * Mf := by
        calc t * f y ≤ |t * f y| := le_abs_self _
          _ = |t| * |f y| := abs_mul t (f y)
          _ ≤ (|t₀| + 1) * Mf := mul_le_mul htb (hfb y) (abs_nonneg _) (by positivity)
      rw [Real.norm_eq_abs]
      dsimp only [F']
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |f y| * Real.exp (t * f y) ≤ Mf * Real.exp ((|t₀| + 1) * Mf) :=
        mul_le_mul (hfb y) (Real.exp_le_exp.mpr htf) (Real.exp_pos _).le hMf
      have h2 : |f y| * (Real.exp (t * f y) * |u y|) = (|f y| * Real.exp (t * f y)) * |u y| := by
        ring
      rw [h2]
      exact mul_le_mul h1 (hub y) (abs_nonneg _) (by positivity))
    (integrable_const B)
    (Eventually.of_forall fun y t _ => by
      have hd := (((hasDerivAt_id' t).mul_const (f y)).exp).mul_const (u y)
      convert hd using 1
      dsimp only [F']; ring)
  exact hi.2

theorem birkhoff_measure_contraction {X Y Z : Type}
    [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {A : X → Y → ℝ} {B : Y → Z → ℝ} {D_A D_B : ℝ}
    (hA_cont : ∀ x, Continuous (A x)) (hB_cont : ∀ z, Continuous (fun y => B y z))
    (hA_pos : ∀ x y, 0 < A x y) (hB_pos : ∀ y z, 0 < B y z)
    (hDA : HasProjDiam A D_A) (hDB : HasProjDiam B D_B) :
    HasProjDiam (kComp μ A B) (D_A * Real.tanh (D_B / 4)) := by
  refine ⟨mul_nonneg hDA.1 (tanh_div_four_nonneg hDB.1), fun x x' z z' => ?_⟩
  let f : Y → ℝ := fun y => Real.log (A x y / A x' y)
  have hf_cont : Continuous f :=
    ((hA_cont x).div (hA_cont x') fun y => (hA_pos x' y).ne').log fun y =>
      (div_pos (hA_pos x y) (hA_pos x' y)).ne'
  have hf_osc : ∀ y y' : Y, |f y - f y'| ≤ D_A := by
    intro y y'
    have hdiff : ∀ a b : Y, f a - f b ≤ D_A := fun a b => by
      dsimp only [f]
      rw [← Real.log_div (div_pos (hA_pos x a) (hA_pos x' a)).ne'
        (div_pos (hA_pos x b) (hA_pos x' b)).ne']
      have hdiv : (A x a / A x' a) / (A x b / A x' b) = (A x a * A x' b) / (A x b * A x' a) := by
        field_simp [(hA_pos x' a).ne', (hA_pos x b).ne', (hA_pos x' b).ne']
      rw [hdiv, Real.log_le_iff_le_exp
        (div_pos (mul_pos (hA_pos x a) (hA_pos x' b)) (mul_pos (hA_pos x b) (hA_pos x' a))),
        div_le_iff₀ (mul_pos (hA_pos x b) (hA_pos x' a))]
      simpa only [mul_comm (A x b) (A x' a)] using hDA.2 x x' a b
    rw [abs_le]
    exact ⟨by linarith [hdiff y' y], hdiff y y'⟩
  let u : Y → ℝ := fun y => A x' y * B y z
  let v : Y → ℝ := fun y => A x' y * B y z'
  have hu_cont : Continuous u := (hA_cont x').mul (hB_cont z)
  have hv_cont : Continuous v := (hA_cont x').mul (hB_cont z')
  have hu_pos : ∀ y, 0 < u y := fun y => mul_pos (hA_pos x' y) (hB_pos y z)
  have hv_pos : ∀ y, 0 < v y := fun y => mul_pos (hA_pos x' y) (hB_pos y z')
  let Iu : ℝ → ℝ := fun t => ∫ y, Real.exp (t * f y) * u y ∂μ
  let Iv : ℝ → ℝ := fun t => ∫ y, Real.exp (t * f y) * v y ∂μ
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hIu_pos : ∀ t, 0 < Iu t := fun t =>
    cp_pos (a := y₀) ((Real.continuous_exp.comp (continuous_const.mul hf_cont)).mul hu_cont)
      (fun y => (mul_pos (Real.exp_pos _) (hu_pos y)).le) (mul_pos (Real.exp_pos _) (hu_pos y₀))
  have hIv_pos : ∀ t, 0 < Iv t := fun t =>
    cp_pos (a := y₀) ((Real.continuous_exp.comp (continuous_const.mul hf_cont)).mul hv_cont)
      (fun y => (mul_pos (Real.exp_pos _) (hv_pos y)).le) (mul_pos (Real.exp_pos _) (hv_pos y₀))
  let F : ℝ → ℝ := fun t => Real.log (Iu t) - Real.log (Iv t)
  let F' : ℝ → ℝ := fun t =>
    (∫ y, f y * (Real.exp (t * f y) * u y) ∂μ) / Iu t -
    (∫ y, f y * (Real.exp (t * f y) * v y) ∂μ) / Iv t
  have hF_deriv : ∀ t, HasDerivAt F (F' t) t := fun t =>
    ((hasDerivAt_tilted_integral hf_cont hu_cont t).log (hIu_pos t).ne').sub
      ((hasDerivAt_tilted_integral hf_cont hv_cont t).log (hIv_pos t).ne')
  have hF_contOn : ContinuousOn F (Set.Icc 0 1) :=
    (fun t _ => (hF_deriv t).continuousAt.continuousWithinAt)
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope F F' zero_lt_one hF_contOn
    (fun t _ => hF_deriv t)

  let p : Y → ℝ := fun y => Real.exp (c * f y) * u y / Iu c
  let q : Y → ℝ := fun y => Real.exp (c * f y) * v y / Iv c
  have hp_cont : Continuous p :=
    ((Real.continuous_exp.comp (continuous_const.mul hf_cont)).mul hu_cont).div_const (Iu c)
  have hq_cont : Continuous q :=
    ((Real.continuous_exp.comp (continuous_const.mul hf_cont)).mul hv_cont).div_const (Iv c)
  have hp_sum : ∫ y, p y ∂μ = 1 := by
    dsimp only [p]; rw [integral_div]; exact div_self (hIu_pos c).ne'
  have hq_sum : ∫ y, q y ∂μ = 1 := by
    dsimp only [q]; rw [integral_div]; exact div_self (hIv_pos c).ne'
  have hpq_osc : ∀ y y', p y * q y' ≤ Real.exp D_B * (p y' * q y) := fun y y' => by
    dsimp only [p, q, u, v]
    have hpos : 0 < Real.exp (c * f y) * Real.exp (c * f y') * A x' y * A x' y' / (Iu c * Iv c) :=
      div_pos (mul_pos (mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (hA_pos x' y))
        (hA_pos x' y')) (mul_pos (hIu_pos c) (hIv_pos c))
    have hB_ineq := mul_le_mul_of_nonneg_left (hDB.2 y y' z z') hpos.le
    have hlhs : (Real.exp (c * f y) * (A x' y * B y z) / Iu c) *
        (Real.exp (c * f y') * (A x' y' * B y' z') / Iv c) =
        (Real.exp (c * f y) * Real.exp (c * f y') * A x' y * A x' y' / (Iu c * Iv c)) *
          (B y z * B y' z') := by ring
    have hrhs : Real.exp D_B * ((Real.exp (c * f y') * (A x' y' * B y' z) / Iu c) *
        (Real.exp (c * f y) * (A x' y * B y z') / Iv c)) =
        (Real.exp (c * f y) * Real.exp (c * f y') * A x' y * A x' y' / (Iu c * Iv c)) *
          (Real.exp D_B * (B y z' * B y' z)) := by ring
    rw [hlhs, hrhs]; exact hB_ineq
  have htv := Gromov.Quantum.LocalSweep.tv_le_tanh_of_log_osc (μ := μ) (v := D_A) (d := D_B)
    hDB.1 (ci hp_cont) (ci hq_cont)
    (fun y => div_nonneg (mul_nonneg (Real.exp_pos _).le (hu_pos y).le) (hIu_pos c).le)
    (fun y => div_nonneg (mul_nonneg (Real.exp_pos _).le (hv_pos y).le) (hIv_pos c).le)
    hp_sum hq_sum hpq_osc (ci (hf_cont.mul hp_cont)) (ci (hf_cont.mul hq_cont)) hf_osc
  have hF'_eq : F' c = (∫ y, f y * p y ∂μ) - (∫ y, f y * q y ∂μ) := by
    dsimp only [F', p, q]
    have h1 : (∫ y, f y * (Real.exp (c * f y) * u y / Iu c) ∂μ) =
        (∫ y, f y * (Real.exp (c * f y) * u y) ∂μ) / Iu c := by
      rw [show (fun y => f y * (Real.exp (c * f y) * u y / Iu c)) =
        (fun y => (f y * (Real.exp (c * f y) * u y)) / Iu c) by funext y; ring, integral_div]
    have h2 : (∫ y, f y * (Real.exp (c * f y) * v y / Iv c) ∂μ) =
        (∫ y, f y * (Real.exp (c * f y) * v y) ∂μ) / Iv c := by
      rw [show (fun y => f y * (Real.exp (c * f y) * v y / Iv c)) =
        (fun y => (f y * (Real.exp (c * f y) * v y)) / Iv c) by funext y; ring, integral_div]
    rw [h1, h2]
  have hslope : F 1 - F 0 ≤ D_A * Real.tanh (D_B / 4) := by
    have h1 : F 1 - F 0 = F' c := by linarith [hc]
    rw [h1, hF'_eq]
    calc (∫ y, f y * p y ∂μ) - (∫ y, f y * q y ∂μ)
        ≤ |(∫ y, f y * p y ∂μ) - (∫ y, f y * q y ∂μ)| := le_abs_self _
      _ ≤ Real.tanh (D_B / 4) * D_A := htv
      _ = D_A * Real.tanh (D_B / 4) := mul_comm _ _

  have hIu0 : Iu 0 = kComp μ A B x' z := by simp [Iu, u, kComp]
  have hIv0 : Iv 0 = kComp μ A B x' z' := by simp [Iv, v, kComp]
  have hIu1 : Iu 1 = kComp μ A B x z := by
    dsimp only [Iu, u, kComp, f]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [one_mul, Real.exp_log (div_pos (hA_pos x y) (hA_pos x' y))]
    field_simp [(hA_pos x' y).ne']
  have hIv1 : Iv 1 = kComp μ A B x z' := by
    dsimp only [Iv, v, kComp, f]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [one_mul, Real.exp_log (div_pos (hA_pos x y) (hA_pos x' y))]
    field_simp [(hA_pos x' y).ne']
  have hpos_xz : 0 < kComp μ A B x z := kComp_pos hA_cont hB_cont hA_pos hB_pos x z
  have hpos_xz' : 0 < kComp μ A B x z' := kComp_pos hA_cont hB_cont hA_pos hB_pos x z'
  have hpos_x'z : 0 < kComp μ A B x' z := kComp_pos hA_cont hB_cont hA_pos hB_pos x' z
  have hpos_x'z' : 0 < kComp μ A B x' z' := kComp_pos hA_cont hB_cont hA_pos hB_pos x' z'
  have hF_diff : F 1 - F 0 =
      Real.log ((kComp μ A B x z * kComp μ A B x' z') / (kComp μ A B x z' * kComp μ A B x' z)) := by
    dsimp only [F]
    rw [hIu1, hIv1, hIu0, hIv0]
    rw [Real.log_div (mul_pos hpos_xz hpos_x'z').ne' (mul_pos hpos_xz' hpos_x'z).ne',
      Real.log_mul hpos_xz.ne' hpos_x'z'.ne', Real.log_mul hpos_xz'.ne' hpos_x'z.ne']
    ring
  rw [hF_diff, Real.log_le_iff_le_exp
    (div_pos (mul_pos hpos_xz hpos_x'z') (mul_pos hpos_xz' hpos_x'z)),
    div_le_iff₀ (mul_pos hpos_xz' hpos_x'z)] at hslope
  exact hslope

theorem birkhoff_measure_contraction_right {X Y Z : Type}
    [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {A : X → Y → ℝ} {B : Y → Z → ℝ} {D_A D_B : ℝ}
    (hA_cont : ∀ x, Continuous (A x)) (hB_cont : ∀ z, Continuous (fun y => B y z))
    (hA_pos : ∀ x y, 0 < A x y) (hB_pos : ∀ y z, 0 < B y z)
    (hDA : HasProjDiam A D_A) (hDB : HasProjDiam B D_B) :
    HasProjDiam (kComp μ A B) (D_B * Real.tanh (D_A / 4)) := by
  have h := birkhoff_measure_contraction (μ := μ)
    (A := fun z y => B y z) (B := fun y x => A x y)
    hB_cont hA_cont (fun z y => hB_pos y z) (fun y x => hA_pos x y)
    hDB.transpose hDA.transpose
  have htr : (fun x z => kComp μ (fun z y => B y z) (fun y x => A x y) z x) = kComp μ A B := by
    funext x z
    unfold kComp
    exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  rw [← htr]
  exact h.transpose

theorem birkhoff_iter_contraction {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {K : X → X → ℝ} {D : ℝ}
    (hK_cont : Continuous (fun p : X × X => K p.1 p.2))
    (hK_pos : ∀ x y, 0 < K x y)
    (hD : HasProjDiam K D) (n : ℕ) :
    HasProjDiam (Torus.iter μ K n) (D * (Real.tanh (D / 4)) ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, mul_one, Torus.iter] using hD
  | succ n ih =>
    have hK_x : ∀ x, Continuous (K x) := fun x =>
      hK_cont.comp (continuous_const.prodMk continuous_id)
    have hIter_cont := Torus.iter_cont (μ := μ) hK_cont n
    have hIter_z : ∀ z, Continuous (fun y => Torus.iter μ K n y z) := fun z =>
      hIter_cont.comp (continuous_id.prodMk continuous_const)
    have hIter_pos : ∀ y z, 0 < Torus.iter μ K n y z := Torus.iter_pos hK_cont hK_pos n
    have hstep := birkhoff_measure_contraction_right (μ := μ) hK_x hIter_z hK_pos hIter_pos hD ih
    have heq : D * (Real.tanh (D / 4)) ^ n * Real.tanh (D / 4) =
        D * (Real.tanh (D / 4)) ^ (n + 1) := by rw [pow_succ, mul_assoc]
    rw [heq] at hstep
    exact hstep

theorem birkhoff_chain_contraction {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {K : X → X → ℝ} {D : ℝ}
    (hK_cont : Continuous (fun p : X × X => K p.1 p.2))
    (hK_pos : ∀ x y, 0 < K x y)
    (hD : HasProjDiam K D) (t : ℕ) :
    HasProjDiam (Torus.chain μ K t) (D * (Real.tanh (D / 4)) ^ (t - 1)) :=
  birkhoff_iter_contraction hK_cont hK_pos hD (t - 1)

theorem chain_mul_eq {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {K : X → X → ℝ} (hK_cont : Continuous (fun p : X × X => K p.1 p.2))
    {k t₀ : ℕ} (hk : 1 ≤ k) (ht₀ : 1 ≤ t₀) :
    Torus.chain μ K (k * t₀) = Torus.chain μ (Torus.chain μ K t₀) k := by
  induction k, hk using Nat.le_induction with
  | base => simp [Torus.chain, Torus.iter]
  | succ k hk ih =>
    funext x y
    change Torus.iter μ K ((k + 1) * t₀ - 1) x y =
      Torus.iter μ (Torus.chain μ K t₀) k x y
    have hidx : (k + 1) * t₀ - 1 = (t₀ - 1) + (k * t₀ - 1) + 1 := by
      have hk1 : 1 ≤ k * t₀ := Nat.mul_pos (by omega) (by omega)
      rw [Nat.add_mul, one_mul]
      omega
    rw [hidx, Torus.iter_add hK_cont]
    have hsucc : Torus.iter μ (Torus.chain μ K t₀) k x y =
        ∫ z, Torus.chain μ K t₀ x z * Torus.iter μ (Torus.chain μ K t₀) (k - 1) z y ∂μ := by
      cases k with
      | zero => omega
      | succ j => rfl
    rw [hsucc]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    have hih : Torus.iter μ K (k * t₀ - 1) z y =
        Torus.iter μ (Torus.chain μ K t₀) (k - 1) z y := congrFun (congrFun ih z) y
    rw [hih]; rfl

theorem birkhoff_subslab_contraction {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {K : X → X → ℝ} {t₀ k : ℕ} {D₀ : ℝ}
    (ht₀ : 1 ≤ t₀) (hk : 1 ≤ k)
    (hK_cont : Continuous (fun p : X × X => K p.1 p.2))
    (hK_pos : ∀ x y, 0 < K x y)
    (hD₀ : HasProjDiam (Torus.chain μ K t₀) D₀) :
    HasProjDiam (Torus.chain μ K (k * t₀)) (D₀ * (Real.tanh (D₀ / 4)) ^ (k - 1)) := by
  rw [chain_mul_eq hK_cont hk ht₀]
  exact birkhoff_chain_contraction (Torus.iter_cont hK_cont (t₀ - 1))
    (Torus.iter_pos hK_cont hK_pos (t₀ - 1)) hD₀ k

theorem hs_sq_le_exp_mul_hs_block {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {S : X → X → ℝ} {D : ℝ}
    (hS_cont : Continuous (fun p : X × X => S p.1 p.2))
    (hS_pos : ∀ x y, 0 < S x y)
    (hS_sym : ∀ x y, S x y = S y x)
    (hD : HasProjDiam S D) :
    (RigidityStep.hs μ S) ^ 2 ≤ Real.exp D * RigidityStep.hs μ (RigidityStep.block μ S) := by

  have hS_row : ∀ x, Continuous (S x) := fun x =>
    hS_cont.comp (continuous_const.prodMk continuous_id)
  have hhs_cont : Continuous (fun x => ∫ y, S x y * S x y ∂μ) :=
    cp ((hS_cont.comp (continuous_fst.prodMk continuous_snd)).mul
      (hS_cont.comp (continuous_fst.prodMk continuous_snd)))

  have hinner : ∀ x u : X,
      (∫ y, S x y * S x y ∂μ) * (∫ v, S u v * S u v ∂μ) ≤
        Real.exp D * (RigidityStep.block μ S x u * RigidityStep.block μ S x u) := by
    intro x u
    have hpt : ∀ y v : X,
        (S x y * S x y) * (S u v * S u v) ≤
          Real.exp D * ((S x y * S u y) * (S x v * S u v)) := fun y v => by
      have h1 := mul_le_mul_of_nonneg_left (hD.2 x u y v)
        (mul_pos (hS_pos x y) (hS_pos u v)).le
      calc (S x y * S x y) * (S u v * S u v)
          = (S x y * S u v) * (S x y * S u v) := by ring
        _ ≤ (S x y * S u v) * (Real.exp D * (S x v * S u y)) := h1
        _ = Real.exp D * ((S x y * S u y) * (S x v * S u v)) := by ring
    have hbl_eq : RigidityStep.block μ S x u = ∫ y, S x y * S u y ∂μ := by
      unfold RigidityStep.block
      exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [hS_sym y x, hS_sym y u])
    rw [hbl_eq]
    have hint_xy : Integrable (fun y => S x y * S x y) μ := ci ((hS_row x).mul (hS_row x))
    have hint_uv : Integrable (fun v => S u v * S u v) μ := ci ((hS_row u).mul (hS_row u))
    have hint_xu : Integrable (fun y => S x y * S u y) μ := ci ((hS_row x).mul (hS_row u))
    have hstep_v : ∀ y : X,
        (S x y * S x y) * (∫ v, S u v * S u v ∂μ) ≤
          Real.exp D * ((S x y * S u y) * (∫ v, S x v * S u v ∂μ)) := fun y => by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      refine integral_mono (hint_uv.const_mul _) ((hint_xu.const_mul _).const_mul _) fun v => ?_
      simpa only [mul_assoc] using hpt y v
    rw [← integral_mul_const, ← integral_mul_const, ← integral_const_mul]
    refine integral_mono (hint_xy.mul_const _) ((hint_xu.mul_const _).const_mul _) fun y => ?_
    simpa only [mul_assoc] using hstep_v y

  have hbl_cont := RigidityStep.block_cont (μ := μ) hS_cont
  have hbl_sq_cont : Continuous (fun x => ∫ u, RigidityStep.block μ S x u * RigidityStep.block μ S x u ∂μ) :=
    cp ((hbl_cont.comp (continuous_fst.prodMk continuous_snd)).mul
      (hbl_cont.comp (continuous_fst.prodMk continuous_snd)))
  have hstep_u : ∀ x : X,
      (∫ y, S x y * S x y ∂μ) * RigidityStep.hs μ S ≤
        Real.exp D * (∫ u, RigidityStep.block μ S x u * RigidityStep.block μ S x u ∂μ) := fun x => by
    change (∫ y, S x y * S x y ∂μ) * (∫ u, ∫ v, S u v * S u v ∂μ ∂μ) ≤ _
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono ((ci hhs_cont).const_mul _)
      ((ci ((hbl_cont.comp (continuous_const.prodMk continuous_id)).mul
        (hbl_cont.comp (continuous_const.prodMk continuous_id)))).const_mul _)
      fun u => hinner x u
  have hfinal : RigidityStep.hs μ S * RigidityStep.hs μ S ≤
      Real.exp D * RigidityStep.hs μ (RigidityStep.block μ S) := by
    change (∫ x, ∫ y, S x y * S x y ∂μ ∂μ) * RigidityStep.hs μ S ≤
      Real.exp D * (∫ x, ∫ u, RigidityStep.block μ S x u * RigidityStep.block μ S x u ∂μ ∂μ)
    rw [← integral_mul_const, ← integral_const_mul]
    exact integral_mono ((ci hhs_cont).mul_const _) ((ci hbl_sq_cont).const_mul _) hstep_u
  simpa only [sq] using hfinal

theorem two_box_defect_le_projDiam {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {S : X → X → ℝ} {D : ℝ}
    (hS_cont : Continuous (fun p : X × X => S p.1 p.2))
    (hS_pos : ∀ x y, 0 < S x y)
    (hS_sym : ∀ x y, S x y = S y x)
    (hD : HasProjDiam S D) :
    2 * Real.log (RigidityStep.hs μ S) - Real.log (RigidityStep.hs μ (RigidityStep.block μ S)) ≤ D := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hhs_pos : 0 < RigidityStep.hs μ S := by
    have hrow : ∀ x, 0 < ∫ y, S x y * S x y ∂μ := fun x =>
      cp_pos (a := x₀) ((hS_cont.comp (continuous_const.prodMk continuous_id)).mul
        (hS_cont.comp (continuous_const.prodMk continuous_id)))
        (fun y => mul_nonneg (hS_pos x y).le (hS_pos x y).le) (mul_pos (hS_pos x x₀) (hS_pos x x₀))
    have hcont : Continuous (fun x => ∫ y, S x y * S x y ∂μ) :=
      cp ((hS_cont.comp (continuous_fst.prodMk continuous_snd)).mul
        (hS_cont.comp (continuous_fst.prodMk continuous_snd)))
    exact cp_pos (a := x₀) hcont (fun x => (hrow x).le) (hrow x₀)
  have hbl_cont := RigidityStep.block_cont (μ := μ) hS_cont
  have hbl_pos := RigidityStep.block_pos (μ := μ) hS_cont hS_pos
  have hhs_bl_pos : 0 < RigidityStep.hs μ (RigidityStep.block μ S) := by
    have hrow : ∀ x, 0 < ∫ y, RigidityStep.block μ S x y * RigidityStep.block μ S x y ∂μ := fun x =>
      cp_pos (a := x₀) ((hbl_cont.comp (continuous_const.prodMk continuous_id)).mul
        (hbl_cont.comp (continuous_const.prodMk continuous_id)))
        (fun y => mul_nonneg (hbl_pos x y).le (hbl_pos x y).le) (mul_pos (hbl_pos x x₀) (hbl_pos x x₀))
    have hcont : Continuous (fun x => ∫ y, RigidityStep.block μ S x y * RigidityStep.block μ S x y ∂μ) :=
      cp ((hbl_cont.comp (continuous_fst.prodMk continuous_snd)).mul
        (hbl_cont.comp (continuous_fst.prodMk continuous_snd)))
    exact cp_pos (a := x₀) hcont (fun x => (hrow x).le) (hrow x₀)
  have hineq := hs_sq_le_exp_mul_hs_block (μ := μ) hS_cont hS_pos hS_sym hD
  have hlog := Real.log_le_log (sq_pos_of_pos hhs_pos) hineq
  rw [Real.log_pow, Real.log_mul (Real.exp_pos D).ne' hhs_bl_pos.ne', Real.log_exp] at hlog
  push_cast at hlog
  linarith

private lemma sq_sub_le_tanh_sq_mul_sq_add {a b D : ℝ}
    (ha : 0 < a) (hb : 0 < b) (_hD : 0 ≤ D)
    (hab : a ^ 2 ≤ Real.exp D * b ^ 2) (hba : b ^ 2 ≤ Real.exp D * a ^ 2) :
    (a - b) ^ 2 ≤ (Real.tanh (D / 4)) ^ 2 * (a + b) ^ 2 := by
  have hexp_sq : (Real.exp (D / 2)) ^ 2 = Real.exp D := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h1 : a ≤ Real.exp (D / 2) * b := by
    have hs : a ^ 2 ≤ (Real.exp (D / 2) * b) ^ 2 := by rw [mul_pow, hexp_sq]; exact hab
    have hpos : 0 < Real.exp (D / 2) * b + a := add_pos (mul_pos (Real.exp_pos _) hb) ha
    nlinarith
  have h2 : b ≤ Real.exp (D / 2) * a := by
    have hs : b ^ 2 ≤ (Real.exp (D / 2) * a) ^ 2 := by rw [mul_pow, hexp_sq]; exact hba
    have hpos : 0 < Real.exp (D / 2) * a + b := add_pos (mul_pos (Real.exp_pos _) ha) hb
    nlinarith
  have hlin : |a - b| ≤ Real.tanh (D / 4) * (a + b) := by
    rw [tanh_div_four_eq, div_mul_eq_mul_div, abs_le]
    have hden : 0 < Real.exp (D / 2) + 1 := by positivity
    constructor
    · rw [← neg_div, div_le_iff₀ hden]; nlinarith
    · rw [le_div_iff₀ hden]; nlinarith
  have hsq : |a - b| ^ 2 ≤ (Real.tanh (D / 4) * (a + b)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hlin 2
  rw [sq_abs, mul_pow] at hsq
  exact hsq

theorem symm_involution_flux_ratio_le_tanh_sq {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {S : X → X → ℝ} {D : ℝ} {σ : X → X}
    (hS_cont : Continuous (fun p : X × X => S p.1 p.2))
    (hS_pos : ∀ x y, 0 < S x y)
    (hσ_cont : Continuous σ)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hS_inv : ∀ x y, S (σ x) (σ y) = S x y)
    (hD : HasProjDiam S D) :
    (∫ x, ∫ y, (S x y - S (σ x) y) ^ 2 ∂μ ∂μ) ≤
      (Real.tanh (D / 4)) ^ 2 * (∫ x, ∫ y, (S x y + S (σ x) y) ^ 2 ∂μ ∂μ) := by
  have hpt : ∀ x y : X, (S x y - S (σ x) y) ^ 2 ≤
      (Real.tanh (D / 4)) ^ 2 * (S x y + S (σ x) y) ^ 2 := fun x y => by
    have hflip : S x (σ y) = S (σ x) y := by
      have h0 := hS_inv x (σ y)
      rw [hσ_inv y] at h0
      exact h0.symm
    have hab : (S x y) ^ 2 ≤ Real.exp D * (S (σ x) y) ^ 2 := by
      have h1 := hD.2 x (σ x) y (σ y)
      rw [hS_inv x y, hflip] at h1
      simpa only [sq] using h1
    have hba : (S (σ x) y) ^ 2 ≤ Real.exp D * (S x y) ^ 2 := by
      have h1 := hD.2 (σ x) x y (σ y)
      rw [hS_inv x y, hflip] at h1
      simpa only [sq] using h1
    exact sq_sub_le_tanh_sq_mul_sq_add (hS_pos x y) (hS_pos (σ x) y) hD.1 hab hba
  have hSσ : Continuous (fun p : X × X => S (σ p.1) p.2) :=
    hS_cont.comp ((hσ_cont.comp continuous_fst).prodMk continuous_snd)
  have hsub_cont : Continuous (fun x => ∫ y, (S x y - S (σ x) y) ^ 2 ∂μ) :=
    cp ((hS_cont.sub hSσ).pow 2)
  have hadd_cont : Continuous (fun x => ∫ y, (S x y + S (σ x) y) ^ 2 ∂μ) :=
    cp ((hS_cont.add hSσ).pow 2)
  rw [← integral_const_mul]
  refine integral_mono (ci hsub_cont) ((ci hadd_cont).const_mul _) fun x => ?_
  rw [← integral_const_mul]
  have hsub_x : Continuous (fun y => (S x y - S (σ x) y) ^ 2) :=
    ((hS_cont.comp (continuous_const.prodMk continuous_id)).sub
      (hS_cont.comp (continuous_const.prodMk continuous_id))).pow 2
  have hadd_x : Continuous (fun y => (S x y + S (σ x) y) ^ 2) :=
    ((hS_cont.comp (continuous_const.prodMk continuous_id)).add
      (hS_cont.comp (continuous_const.prodMk continuous_id))).pow 2
  exact integral_mono (ci hsub_x) ((ci hadd_x).const_mul _) fun y => hpt x y

theorem birkhoff_eigenvalue_contraction {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {S : X → X → ℝ} {w u : X → ℝ} {l lam D : ℝ}
    (hL : RigidityStep.Level μ S w l)
    (hD : HasProjDiam S D)
    (hu_cont : Continuous u)
    (hu_orth : dot μ w u = 0)
    (hu_eig : RigidityStep.act μ S u = lam • u)
    (hu_ne : ∃ x₀ : X, u x₀ ≠ 0) :
    |lam| ≤ Real.tanh (D / 4) * l := by
  let f : X → ℝ := fun x => u x / w x
  have hf_cont : Continuous f := hu_cont.div hL.state.cont fun x => (hL.state.pos x).ne'
  obtain ⟨x_min, _, hx_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  obtain ⟨x_max, _, hx_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf_cont.continuousOn
  let osc : ℝ := f x_max - f x_min
  have hosc_bound : ∀ y y', |f y - f y'| ≤ osc := fun y y' => by
    have h1 : f x_min ≤ f y := hx_min (Set.mem_univ y)
    have h2 : f y ≤ f x_max := hx_max (Set.mem_univ y)
    have h3 : f x_min ≤ f y' := hx_min (Set.mem_univ y')
    have h4 : f y' ≤ f x_max := hx_max (Set.mem_univ y')
    rw [abs_le]; constructor <;> linarith

  have hosc_pos : 0 < osc := by
    have hle : f x_min ≤ f x_max := hx_min (Set.mem_univ x_max)
    by_contra hnot
    have heq : f x_max = f x_min := by linarith
    have hf_const : ∀ x, f x = f x_min := fun x => by
      have hlo : f x_min ≤ f x := hx_min (Set.mem_univ x)
      have hhi : f x ≤ f x_max := hx_max (Set.mem_univ x)
      linarith
    have hdot_eq : dot μ w u = f x_min * dot μ w w := by
      unfold dot
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hx : u x = f x_min * w x := by
        have := hf_const x
        dsimp only [f] at this
        rw [div_eq_iff (hL.state.pos x).ne'] at this
        exact this
      dsimp only
      rw [hx]; ring
    rw [hu_orth] at hdot_eq
    have hf0 : f x_min = 0 := by
      rcases mul_eq_zero.mp hdot_eq.symm with h | h
      · exact h
      · exact absurd h hL.wp.ne'
    obtain ⟨x₀, hx₀⟩ := hu_ne
    have hfx₀ : f x₀ = 0 := (hf_const x₀).trans hf0
    dsimp only [f] at hfx₀
    exact hx₀ ((div_eq_zero_iff.mp hfx₀).resolve_right (hL.state.pos x₀).ne')

  let P : X → X → ℝ := fun x y => S x y * w y / (l * w x)
  have hP_cont : ∀ x, Continuous (P x) := fun x =>
    ((hL.cont.comp (continuous_const.prodMk continuous_id)).mul hL.state.cont).div_const _
  have hP_nn : ∀ x y, 0 ≤ P x y := fun x y =>
    div_nonneg (mul_nonneg (hL.pos x y).le (hL.state.pos y).le) (mul_pos hL.lp (hL.state.pos x)).le
  have hP_sum : ∀ x, ∫ y, P x y ∂μ = 1 := fun x => by
    dsimp only [P]
    rw [integral_div]
    have heig : ∫ y, S x y * w y ∂μ = l * w x := by
      have := congrFun hL.eig x
      simpa only [RigidityStep.act, dot, Pi.smul_apply, smul_eq_mul] using this
    rw [heig, div_self (mul_pos hL.lp (hL.state.pos x)).ne']
  have hP_osc : ∀ x x' y y', P x y * P x' y' ≤ Real.exp D * (P x y' * P x' y) := fun x x' y y' => by
    have hsc := (HasProjDiam.scale_invariant (K := S)
      (r := fun a => (l * w a)⁻¹) (c := w) (D := D)
      (fun a => inv_pos.mpr (mul_pos hL.lp (hL.state.pos a))) hL.state.pos).mpr hD
    have h1 := hsc.2 x x' y y'
    have heq : ∀ a b, (l * w a)⁻¹ * S a b * w b = P a b := fun a b => by
      dsimp only [P]; ring
    simpa only [heq] using h1
  have hPf : ∀ x, ∫ y, f y * P x y ∂μ = (lam / l) * f x := fun x => by
    have hint : ∀ y, f y * P x y = (S x y * u y) / (l * w x) := fun y => by
      dsimp only [f, P]
      field_simp [(hL.state.pos y).ne', hL.lp.ne', (hL.state.pos x).ne']
    simp_rw [hint, integral_div]
    have heig : ∫ y, S x y * u y ∂μ = lam * u x := by
      have := congrFun hu_eig x
      simpa only [RigidityStep.act, dot, Pi.smul_apply, smul_eq_mul] using this
    rw [heig]
    dsimp only [f]
    field_simp [hL.lp.ne', (hL.state.pos x).ne']
  have htv := Gromov.Quantum.LocalSweep.tv_le_tanh_of_log_osc (μ := μ) (v := osc) (d := D)
    hD.1 (ci (hP_cont x_max)) (ci (hP_cont x_min))
    (hP_nn x_max) (hP_nn x_min) (hP_sum x_max) (hP_sum x_min)
    (fun y y' => hP_osc x_max x_min y y')
    (ci (hf_cont.mul (hP_cont x_max))) (ci (hf_cont.mul (hP_cont x_min))) hosc_bound
  rw [hPf x_max, hPf x_min, ← mul_sub, abs_mul, abs_of_pos hosc_pos] at htv
  have hdiv : |lam / l| ≤ Real.tanh (D / 4) := le_of_mul_le_mul_right htv hosc_pos
  rw [abs_div, abs_of_pos hL.lp, div_le_iff₀ hL.lp] at hdiv
  exact hdiv

end YMMassGap.MasterAssembly
