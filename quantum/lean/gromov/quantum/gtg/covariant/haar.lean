module

public import gromov.quantum.gtg.evolution.balance
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real
namespace Gromov.Quantum.GTG.Covariant

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {B : X → X → ℝ} {α : ℝ}

/-- One Euclidean time layer over a probability space of slices. -/
def layer (μ : Measure X) (B : X → X → ℝ) (f : X → ℝ) (x : X) := ∫ y, B x y * f y ∂μ

theorem mass_pos {h : X → ℝ} (ih : Integrable h μ) (hp : ∀ y, 0 < h y) : 0 < ∫ y, h y ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun y => (hp y).le) ih]
  have : Function.support h = Set.univ := Set.eq_univ_of_forall fun y => (hp y).ne'
  simp [this]

omit [IsProbabilityMeasure μ] in
theorem layer_int (mB : Measurable (Function.uncurry B)) (lo : ∀ x y, α ≤ B x y)
    (hi : ∀ x y, B x y ≤ 1) (ha : 0 ≤ α) {f : X → ℝ} (hf : Integrable f μ) (x : X) :
    Integrable (fun y => B x y * f y) μ := by
  refine hf.mono ((mB.of_uncurry_left (x := x)).aestronglyMeasurable.mul hf.1)
    (ae_of_all _ fun y => ?_)
  rw [norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Real.norm_of_nonneg (ha.trans (lo x y))]
  exact hi x y

/-- The part of the kernel common to all boundary slices moves the lower end of
the interval toward one shared average. -/
theorem layer_lower (mB : Measurable (Function.uncurry B)) (lo : ∀ x y, α ≤ B x y)
    (hi : ∀ x y, B x y ≤ 1) (ha : 0 ≤ α) {h f : X → ℝ} (ih : Integrable h μ)
    (jf : Integrable f μ) (hp : ∀ y, 0 < h y) (a : ℝ) (le : ∀ y, a*h y ≤ f y) (x : X) :
    ((1-α)*a + α*((∫ y, f y ∂μ)/(∫ y, h y ∂μ))) * layer μ B h x ≤ layer μ B f x := by
  have hH := mass_pos ih hp
  have bh := layer_int mB lo hi ha ih x
  have bf := layer_int mB lo hi ha jf x
  have he : a*(∫ y, h y ∂μ) ≤ ∫ y, f y ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (ih.const_mul a) jf le
  have hh : layer μ B h x ≤ ∫ y, h y ∂μ :=
    integral_mono bh ih fun y => mul_le_of_le_one_left (hp y).le (hi x y)
  have hmix : α*((∫ y, f y ∂μ)-a*(∫ y, h y ∂μ)) ≤ layer μ B f x-a*layer μ B h x := by
    unfold layer
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub jf (ih.const_mul a),
      ← integral_sub bf (bh.const_mul a), ← integral_const_mul]
    refine integral_mono ((jf.sub (ih.const_mul a)).const_mul α) (bf.sub (bh.const_mul a))
      fun y => ?_
    exact (mul_le_mul_of_nonneg_right (lo x y) (sub_nonneg.mpr (le y))).trans_eq (by ring)
  have ht := mul_le_mul_of_nonneg_left hh
    (mul_nonneg ha (sub_nonneg.mpr ((le_div_iff₀ hH).mpr he)))
  have eq : α*((∫ y, f y ∂μ)/(∫ y, h y ∂μ)-a)*(∫ y, h y ∂μ) =
      α*((∫ y, f y ∂μ)-a*(∫ y, h y ∂μ)) := by
    rw [mul_assoc,sub_mul,div_mul_cancel₀ _ hH.ne']
  rw [eq] at ht
  linarith only [hmix,ht]

/-- Bounded measurable readings. -/
def Tame (f : X → ℝ) : Prop := Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C

theorem Tame.int {f : X → ℝ} (hf : Tame f) : Integrable f μ := by
  obtain ⟨m,C,hC⟩ := hf
  exact Integrable.of_bound m.aestronglyMeasurable C (ae_of_all _ hC)

omit [MeasurableSpace X] in
theorem bound_mul {f g : X → ℝ} {C D : ℝ} (hf : ∀ x, |f x| ≤ C) (hg : ∀ x, |g x| ≤ D) (x : X) :
    |f x * g x| ≤ C*D := by
  rw [abs_mul]
  exact mul_le_mul (hf x) (hg x) (abs_nonneg _) ((abs_nonneg _).trans (hf x))

theorem Tame.mul {f g : X → ℝ} (hf : Tame f) (hg : Tame g) : Tame (fun x => f x * g x) := by
  obtain ⟨m,C,hC⟩ := hf
  obtain ⟨k,D,hD⟩ := hg
  exact ⟨m.mul k,C*D,bound_mul hC hD⟩

theorem Tame.layer (mB : Measurable (Function.uncurry B)) (lo : ∀ x y, α ≤ B x y)
    (hi : ∀ x y, B x y ≤ 1) (ha : 0 ≤ α) {f : X → ℝ} (hf : Tame f) : Tame (layer μ B f) := by
  obtain ⟨m,C,hC⟩ := hf
  have mp : Measurable (Function.uncurry fun x y => B x y * f y) :=
    mB.mul (m.comp measurable_snd)
  refine ⟨mp.stronglyMeasurable.integral_prod_right.measurable,C,fun x => ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => B x y * f y) (C := C)
    (ae_of_all _ fun y => by
      rw [norm_mul, Real.norm_of_nonneg (ha.trans (lo x y))]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hi x y)).trans (hC y))
  simpa [Covariant.layer] using h

/-- Symmetric transfer step with spatial weight d on both slices. -/
def transfer (μ : Measure X) (d : X → ℝ) (B : X → X → ℝ) (f : X → ℝ) (x : X) :=
  d x * layer μ B (fun y => d y * f y) x

/-- The oscillation of normalized readings contracts at a rate that does not
see the spatial weight. -/
theorem transfer_squeeze (mB : Measurable (Function.uncurry B)) (lo : ∀ x y, α ≤ B x y)
    (hi : ∀ x y, B x y ≤ 1) (ha : 0 < α) {d h f : X → ℝ} (td : Tame d) (hd : ∀ x, 0 < d x)
    (th : Tame h) (hp : ∀ y, 0 < h y) (tf : Tame f) {a b : ℝ}
    (init : ∀ y, a*h y ≤ f y ∧ f y ≤ b*h y) (n : ℕ) :
    Tame ((transfer μ d B)^[n] h) ∧ Tame ((transfer μ d B)^[n] f) ∧
    (∀ y, 0 < (transfer μ d B)^[n] h y) ∧
    ∃ l r : ℝ, r-l = (1-α)^n * (b-a) ∧
      ∀ y, l * (transfer μ d B)^[n] h y ≤ (transfer μ d B)^[n] f y ∧
        (transfer μ d B)^[n] f y ≤ r * (transfer μ d B)^[n] h y := by
  induction n with
  | zero => exact ⟨th,tf,hp,a,b,by simp,init⟩
  | succ n ih =>
    obtain ⟨tH,tF,ph,l,r,he,hr⟩ := ih
    simp only [Function.iterate_succ_apply']
    generalize (transfer μ d B)^[n] h = H at tH ph hr ⊢
    generalize (transfer μ d B)^[n] f = F at tF hr ⊢
    let U := fun z => d z * H z
    let V := fun z => d z * F z
    have tU : Tame U := td.mul tH
    have tV : Tame V := td.mul tF
    have pu (z : X) : 0 < U z := mul_pos (hd z) (ph z)
    have pl (x : X) : 0 < layer μ B U x :=
      (mul_pos ha (mass_pos (μ := μ) tU.int pu)).trans_le (by
        unfold layer
        rw [← integral_const_mul]
        exact integral_mono ((tU.int (μ := μ)).const_mul α)
          (layer_int mB lo hi ha.le (tU.int (μ := μ)) x)
          fun y => mul_le_mul_of_nonneg_right (lo x y) (pu y).le)
    let m := (∫ y, V y ∂μ)/(∫ y, U y ∂μ)
    refine ⟨td.mul (tU.layer mB lo hi ha.le),td.mul (tV.layer mB lo hi ha.le),
      fun y => mul_pos (hd y) (pl y),(1-α)*l+α*m,(1-α)*r+α*m,?_,fun x => ⟨?_,?_⟩⟩
    · rw [pow_succ', mul_assoc, ← he]
      ring
    · change _ * (d x * layer μ B U x) ≤ d x * layer μ B V x
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hd x).le
      exact layer_lower (μ := μ) mB lo hi ha.le tU.int tV.int pu l (fun y => by
        change l * (d y * H y) ≤ d y * F y
        rw [mul_left_comm l]
        exact mul_le_mul_of_nonneg_left (hr y).1 (hd y).le) x
    · change d x * layer μ B V x ≤ _ * (d x * layer μ B U x)
      rw [mul_left_comm ((1-α)*r+α*m)]
      refine mul_le_mul_of_nonneg_left ?_ (hd x).le
      have hu := layer_lower (μ := μ) mB lo hi ha.le tU.int (tV.int (μ := μ)).neg pu (-r) (fun y => by
        change -r * (d y * H y) ≤ -(d y * F y)
        rw [neg_mul, neg_le_neg_iff, mul_left_comm r]
        exact mul_le_mul_of_nonneg_left (hr y).2 (hd y).le) x
      have neg : layer μ B (-V) x = -layer μ B V x := by
        simp only [layer, Pi.neg_apply, mul_neg, integral_neg]
      have ni : (∫ y, (-V) y ∂μ) = -∫ y, V y ∂μ := by
        simp only [Pi.neg_apply, integral_neg]
      rw [neg, ni, neg_div] at hu
      unfold m
      linarith only [hu]

omit [IsProbabilityMeasure μ] in
/-- A symmetry of the measure, the temporal kernel and the weight commutes with transfer. -/
theorem transfer_symm {d : X → ℝ} {φ : X → X} (hφ : MeasurePreserving φ μ μ)
    (eφ : MeasurableEmbedding φ) (sB : ∀ x y, B (φ x) (φ y) = B x y)
    (sd : ∀ x, d (φ x) = d x) (f : X → ℝ) (x : X) :
    transfer μ d B (fun y => f (φ y)) x = transfer μ d B f (φ x) := by
  unfold transfer layer
  rw [sd, ← hφ.integral_comp eφ (fun y => B (φ x) y * (d y * f y))]
  simp only [sB, sd]

section Gauge
variable {ι V G : Type*} [Fintype ι] [Group G]

/-- Temporal action in the gauge where time links equal one. -/
def temporal (s : G → ℝ) (β : ℝ) (U W : ι → G) : ℝ := exp (-(β * ∑ l, s (U l * (W l)⁻¹)))

/-- A gauge transformation on oriented links with the given ends. -/
def act (src tgt : ι → V) (g : V → G) (U : ι → G) (l : ι) : G :=
  g (src l) * U l * (g (tgt l))⁻¹

theorem temporal_gauge {s : G → ℝ} (cls : ∀ g u, s (g*u*g⁻¹) = s u) (β : ℝ)
    (src tgt : ι → V) (g : V → G) (U W : ι → G) :
    temporal s β (act src tgt g U) (act src tgt g W) = temporal s β U W := by
  unfold temporal act
  congr 3
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← cls (g (src l)) (U l * (W l)⁻¹)]
  congr 1
  group

theorem temporal_bounds {s : G → ℝ} {S β : ℝ} (hβ : 0 ≤ β) (s0 : ∀ u, 0 ≤ s u)
    (s1 : ∀ u, s u ≤ S) (U W : ι → G) :
    exp (-(β*S*Fintype.card ι)) ≤ temporal s β U W ∧ temporal s β U W ≤ 1 := by
  constructor
  · refine exp_le_exp.mpr (neg_le_neg ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun l _ => s1 _).trans_eq ?_) hβ
    simp [mul_comm]
  · refine exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ (Finset.sum_nonneg fun l _ => s0 _)))

variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Loss of boundary influence for a compact gauge group. The spatial weight is
arbitrary, so every magnetic coupling is allowed. The rate does depend on the
temporal coupling and on the number of links, and tends to one in either limit. -/
theorem gauge_mixing (ν : Measure G) [IsProbabilityMeasure ν] {s : G → ℝ} (cs : Continuous s)
    {S β : ℝ} (hβ : 0 ≤ β) (s0 : ∀ u, 0 ≤ s u) (s1 : ∀ u, s u ≤ S)
    {d h f : (ι → G) → ℝ} (td : Tame d) (hd : ∀ x, 0 < d x) (th : Tame h) (hp : ∀ y, 0 < h y)
    (tf : Tame f) {a b : ℝ} (hf : ∀ y, a ≤ f y ∧ f y ≤ b) (n : ℕ) (x y : ι → G) :
    let T := transfer (Measure.pi fun _ : ι => ν) d (temporal s β)
    |T^[n] (fun z => f z * h z) x / T^[n] h x - T^[n] (fun z => f z * h z) y / T^[n] h y| ≤
      (1-exp (-(β*S*Fintype.card ι)))^n * (b-a) := by
  intro T
  have mB : Measurable (Function.uncurry (temporal (ι := ι) s β)) := by
    have : Continuous (Function.uncurry (temporal (ι := ι) s β)) := by
      unfold temporal Function.uncurry
      fun_prop
    exact this.measurable
  obtain ⟨_,_,ph,l,r,he,hr⟩ := transfer_squeeze (μ := Measure.pi fun _ : ι => ν) mB
    (fun U W => (temporal_bounds hβ s0 s1 U W).1) (fun U W => (temporal_bounds hβ s0 s1 U W).2)
    (exp_pos _) td hd th hp (tf.mul th) (a := a) (b := b)
    (fun z => ⟨mul_le_mul_of_nonneg_right (hf z).1 (hp z).le,
      mul_le_mul_of_nonneg_right (hf z).2 (hp z).le⟩) n
  have box (z : ι → G) : l ≤ T^[n] (fun z => f z * h z) z / T^[n] h z ∧
      T^[n] (fun z => f z * h z) z / T^[n] h z ≤ r :=
    ⟨(le_div_iff₀ (ph z)).mpr (hr z).1,(div_le_iff₀ (ph z)).mpr (hr z).2⟩
  rw [← he]
  exact abs_le.mpr ⟨by linarith only [(box x).1,(box y).2],by linarith only [(box x).2,(box y).1]⟩

end Gauge

end Gromov.Quantum.GTG.Covariant
