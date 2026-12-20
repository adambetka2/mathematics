import ShiftEdge
import Mathlib.MeasureTheory.Integral.Pi

/-!
A single fair bit chooses between ordinary opposite slices and a translation
of the first slice. The same bit is used for every independent sample.
The overlap is the sum of the two optimal conditional error probabilities.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep YMMassGap.Torus
namespace YMMassGap.Shift.OpenAI.Bits

section Experiment
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {K : X → X → ℝ} {S : X → X}

def amp (K : X → X → ℝ) (m : ℕ) (z : Fin m → X × X) :=
  ∏ i, K (z i).1 (z i).2

def overlap (μ : Measure X) (K : X → X → ℝ) (S : X → X) (m : ℕ) :=
  (∫ z, min (amp K m z ^ 2) (amp (K ∘ S) m z ^ 2)
    ∂Measure.pi (fun _ => μ.prod μ)) / (hs μ K)^m

variable [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [BorelSpace X] [IsProbabilityMeasure μ]

/-- A deterministic decoder reports the shifted law on the measurable event E.
Its sum of errors is minimized by comparing the two joint likelihoods. -/
theorem optimal (m : ℕ) (c : Continuous (fun z : X × X => K z.1 z.2))
    (sc : Continuous S) :
    IsLeast {q : ℝ | ∃ E : Set (Fin m → X × X), MeasurableSet E ∧
      q = (∫ z, E.indicator (fun w => amp K m w ^ 2) z +
        Eᶜ.indicator (fun w => amp (K ∘ S) m w ^ 2) z
        ∂Measure.pi (fun _ => μ.prod μ)) / (hs μ K)^m} (overlap μ K S m) := by
  classical
  have d : Continuous (fun z : X × X => (K ∘ S) z.1 z.2) :=
    c.comp ((sc.comp continuous_fst).prodMk continuous_snd)
  let a := fun z => amp K m z ^ 2
  let b := fun z => amp (K ∘ S) m z ^ 2
  have ac : Continuous a :=
    (show Continuous (amp K m) from continuous_finsetProd _ fun i _ =>
      c.comp (continuous_apply i)).pow 2
  have bc : Continuous b :=
    (show Continuous (amp (K ∘ S) m) from continuous_finsetProd _ fun i _ =>
      d.comp (continuous_apply i)).pow 2
  constructor
  · let E := {z | a z ≤ b z}
    refine ⟨E,measurableSet_le ac.measurable bc.measurable,?_⟩
    unfold overlap
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change min (a z) (b z) = E.indicator a z + Eᶜ.indicator b z
    by_cases h : a z ≤ b z
    · simp [E,h]
    · simp [E,h,min_eq_right (not_le.mp h).le]
  · rintro q ⟨E,hE,rfl⟩
    have hn : 0 ≤ hs μ K := integral_nonneg fun _ => dot_nn _ _
    apply div_le_div_of_nonneg_right _ (pow_nonneg hn m)
    refine integral_mono (ci (ac.min bc))
      (((ci ac).indicator hE).add ((ci bc).indicator hE.compl)) fun z => ?_
    change min (a z) (b z) ≤ E.indicator a z + Eᶜ.indicator b z
    by_cases h : z ∈ E <;> simp [h]

private theorem tensor (m : ℕ) {L : X → X → ℝ}
    (c : Continuous (fun z : X × X => K z.1 z.2))
    (d : Continuous (fun z : X × X => L z.1 z.2)) :
    (∫ z, amp K m z * amp L m z ∂Measure.pi (fun _ => μ.prod μ)) =
      (∫ x, dot μ (K x) (L x) ∂μ)^m := by
  unfold amp
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_pow (ι:=Fin m) (fun z : X × X => K z.1 z.2 * L z.1 z.2),
    Fintype.card_fin, integral_prod (fun z : X × X => K z.1 z.2 * L z.1 z.2) (ci (c.mul d))]
  rfl

theorem bounds (m : ℕ) (c : Continuous (fun z : X × X => K z.1 z.2))
    (pos : ∀ x y, 0 < K x y) (hp : 0 < hs μ K)
    (sc : Continuous S) (sp : MeasurePreserving S μ μ) :
    1 / 2 - m * drift μ K S / 2 ≤ overlap μ K S m ∧
    overlap μ K S m ≤ exp (-(m * drift μ K S / 2)) := by
  let L := K ∘ S
  have d : Continuous (fun z : X × X => L z.1 z.2) :=
    c.comp ((sc.comp continuous_fst).prodMk continuous_snd)
  let ν := Measure.pi (fun _ : Fin m => μ.prod μ)
  let a := amp K m
  let b := amp L m
  have ac : Continuous a := continuous_finsetProd _ fun i _ => c.comp (continuous_apply i)
  have bc : Continuous b := continuous_finsetProd _ fun i _ => d.comp (continuous_apply i)
  have mc := (ac.pow 2).min (bc.pow 2)
  have aa : (∫ z, a z ^ 2 ∂ν) = (hs μ K)^m := by
    simp_rw [sq]
    exact tensor m c c
  have bb : (∫ z, b z ^ 2 ∂ν) = (hs μ K)^m := by
    simp_rw [sq]
    exact (tensor (μ:=μ) m d d).trans (congrArg (· ^ m) (shifted_hs c sp))
  have ab : (∫ z, a z * b z ∂ν) = (twisted μ K S)^m := tensor m c d
  have lo : (∫ z, a z * b z - (a z ^ 2 + b z ^ 2) / 4 ∂ν) ≤
      ∫ z, min (a z ^ 2) (b z ^ 2) ∂ν := by
    refine integral_mono (ci ((ac.mul bc).sub (((ac.pow 2).add (bc.pow 2)).div_const _)))
      (ci mc) fun z => le_min ?_ ?_
    · nlinarith [sq_nonneg (2*a z - b z), sq_nonneg (a z)]
    · nlinarith [sq_nonneg (2*b z - a z), sq_nonneg (b z)]
  erw [integral_sub (ci (ac.mul bc)) (ci (((ac.pow 2).add (bc.pow 2)).div_const _)),
    integral_div, integral_add (ci (ac.pow 2)) (ci (bc.pow 2))] at lo
  simp only [Pi.mul_apply, Pi.pow_apply, aa, bb, ab] at lo
  have hi : (∫ z, min (a z ^ 2) (b z ^ 2) ∂ν) ≤ ∫ z, a z * b z ∂ν := by
    refine integral_mono (ci mc) (ci (ac.mul bc)) fun z => ?_
    have ha : 0 ≤ a z := Finset.prod_nonneg fun _ _ => (pos _ _).le
    have hb : 0 ≤ b z := Finset.prod_nonneg fun _ _ => (pos _ _).le
    rcases le_total (a z) (b z) with h|h
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  rw [ab] at hi
  have h := pow_pos hp m
  have l := div_le_div_of_nonneg_right lo h.le
  have u := div_le_div_of_nonneg_right hi h.le
  rw [sub_div, ← div_pow, show ((hs μ K)^m + (hs μ K)^m) / 4 / (hs μ K)^m = 1/2 by
    field_simp; ring] at l
  rw [← div_pow] at u
  have e : twisted μ K S / hs μ K = 1 + -(drift μ K S / 2) := by
    rw [drift_eq c hp sc sp]; ring
  have t : 0 ≤ twisted μ K S / hs μ K := div_nonneg
    (integral_nonneg fun _ => integral_nonneg fun _ => mul_nonneg (pos _ _).le (pos _ _).le) hp.le
  rw [e] at l u t
  constructor
  · refine le_trans ?_ l
    linarith only [one_add_mul_le_pow (show -2 ≤ -(drift μ K S / 2) by linarith) m]
  · refine u.trans ?_
    rw [show -(m * drift μ K S / 2) = m * -(drift μ K S / 2) by ring, exp_natCast_mul]
    exact pow_le_pow_left₀ t (by linarith only [add_one_le_exp (-(drift μ K S / 2))]) m

end Experiment

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {run : Construction g} {γ : ℝ}

def risk (C : WilsonFamily g) (p N m : ℕ) :=
  let t := half C p N
  overlap (links C.haar _)
    (slab (action g (C.beta N p)) C.haar (shift₃ (2*t) (2*t) (2*t)) t)
    (move (roll (2*t) (2*t) (2*t) (C.denominator N).val)) m / 2

theorem wilson_bounds (e : EvenPeriods C) (p N m : ℕ) :
    (1 - m * relative C p N) / 4 ≤ risk C p N m ∧
    risk C p N m ≤ exp (-(m * relative C p N / 2)) / 2 := by
  let t := half C p N
  have ht : 0 < t := (model C e id).tp p N
  obtain ⟨_,_,_,d⟩ := (slab_gluing (ν:=C.haar) (action g (C.beta N p))
    (shift₃ (2*t) (2*t) (2*t))).levels
  have a := d t ht
  have f := bounds m a.cont a.pos ((pow_pos a.lp 2).trans_le a.lower)
    (move_cont (roll (2*t) (2*t) (2*t) (C.denominator N).val)) (move_preserving _)
  have ce : (model C e id).cost C.haar p N = relative C p N := cost_eq C e id p N
  rw [← ce]
  rw [show ∀ x : ℝ, (1 - x) / 4 = (1 / 2 - x / 2) / 2 by intro x; ring]
  exact ⟨div_le_div_of_nonneg_right f.1 (by norm_num : (0:ℝ) ≤ 2),
    div_le_div_of_nonneg_right f.2 (by norm_num)⟩

/-- The sample budget depends only on the physical period. -/
def Hard (C : WilsonFamily g) (γ : ℝ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop,
    ∀ m : ℕ, (m:ℝ) ≤ b * exp (γ*(C.period p).val) → 1/8 ≤ risk C p N m

theorem hard_iff (e : EvenPeriods C) (hg : 0 < γ) : Hard C γ ↔ Test C γ := by
  constructor
  · rintro ⟨b,hb,h⟩
    have grow : Tendsto (fun p => b * exp (γ*(C.period p).val)) atTop atTop :=
      (tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop.comp
        C.periodStrict.tendsto_atTop).const_mul_atTop hg)).const_mul_atTop hb
    refine ⟨12/b,(h.and_eventually (grow.eventually (eventually_ge_atTop 2))).mono ?_⟩
    rintro p ⟨pn,hp⟩
    refine pn.mono fun N test => ?_
    let x := exp (γ*(C.period p).val)
    change 2 ≤ b * x at hp
    let m := ⌊b*x⌋₊
    have h₀ : b*x/2 ≤ (m:ℝ) := by
      have u : b*x < (m:ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    have u := (test m (Nat.floor_le (by linarith : 0 ≤ b*x))).trans (wilson_bounds e p N m).2
    have z := add_one_le_exp (m * relative C p N / 2)
    rw [exp_neg] at u
    have v : exp (m * relative C p N / 2) ≤ 4 := by
      have w : 1/4 ≤ 1 / exp (m * relative C p N / 2) := by rw [one_div (exp _)]; linarith
      linarith only [(le_div_iff₀ (exp_pos _)).mp w]
    have nn : 0 ≤ relative C p N :=
      le_trans (show 0 ≤ (model C e id).cost C.haar p N from drift_nonneg) (cost_eq C e id p N).le
    apply (le_div_iff₀ hb).mpr
    change x * relative C p N * b ≤ 12
    linarith only [mul_le_mul_of_nonneg_right h₀ nn, z, v]
  · rintro ⟨A,h⟩
    let b := 1 / (2 * (|A| + 1))
    have hb : 0 < b := by unfold b; positivity
    refine ⟨b,hb,h.mono fun p hp => hp.mono fun N hN m hm => ?_⟩
    have nn : 0 ≤ relative C p N :=
      le_trans (show 0 ≤ (model C e id).cost C.haar p N from drift_nonneg) (cost_eq C e id p N).le
    have h₁ : b * A ≤ 1/2 := by
      unfold b
      rw [one_div, inv_mul_eq_div]
      apply (div_le_iff₀ (by positivity)).mpr
      linarith [le_abs_self A]
    have h₂ : (m:ℝ) * relative C p N ≤ 1/2 := calc
      _ ≤ b * exp (γ*(C.period p).val) * relative C p N := mul_le_mul_of_nonneg_right hm nn
      _ ≤ b * A := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hN hb.le
      _ ≤ _ := h₁
    exact le_trans (by linarith) (wilson_bounds e p N m).1

open TubeWave

theorem bit_edge (r : run.Realizes B) (hg : 0 < γ) (hard : Hard run.family γ) :
    ∃ (p : ℕ → ℕ) (h : StrictMono p), (run.refine p h).hierarchy.theory.Axioms ∧
      Edge (run.refine p h).hierarchy γ :=
  seam_edge r hg ((hard_iff (fun p => dvd_trans (by decide : 2 ∣ 4)
    (r.1.periodFour p)) hg).mp hard)

/-- If every refinement has low energy then even an arbitrarily small
positive prefactor in the exponential sample budget suffices. -/
theorem decode (r : run.Realizes B) (hg : 0 < γ)
    (bad : ∀ (p : ℕ → ℕ) (h : StrictMono p),
      (run.refine p h).hierarchy.theory.energyMomentum.projection (time ⁻¹' Ioo 0 γ) ≠ 0)
    {b : ℝ} (hb : 0 < b) (A : ℝ) :
    ∀ᶠ p in atTop, ∀ᶠ N in atTop,
      risk run.family p N ⌈b * exp (γ*(run.family.period p).val)⌉₊ ≤ exp (-A) / 2 := by
  have e : EvenPeriods run.family :=
    fun p => dvd_trans (by decide : 2 ∣ 4) (r.1.periodFour p)
  refine (seam_witness r hg bad (2*A/b)).mono fun p hp => hp.mono fun N hN => ?_
  refine (wilson_bounds e p N _).2.trans (div_le_div_of_nonneg_right
    (exp_le_exp.mpr ?_) (by norm_num))
  have nn : 0 ≤ relative run.family p N :=
    le_trans (show 0 ≤ (model run.family e id).cost run.family.haar p N from drift_nonneg)
      (cost_eq run.family e id p N).le
  linarith only [(div_lt_iff₀ hb).mp hN, mul_le_mul_of_nonneg_right
    (Nat.le_ceil (b * exp (γ*(run.family.period p).val))) nn]

end YMMassGap.Shift.OpenAI.Bits

#print axioms YMMassGap.Shift.OpenAI.Bits.optimal
#print axioms YMMassGap.Shift.OpenAI.Bits.wilson_bounds
#print axioms YMMassGap.Shift.OpenAI.Bits.hard_iff
#print axioms YMMassGap.Shift.OpenAI.Bits.bit_edge
#print axioms YMMassGap.Shift.OpenAI.Bits.decode
