module

public import ym_mass_gap.opposite.susceptibility

/-! Average over arbitrary couplings of external fields, including singular
ones. No independence or uniformity over the fields is needed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep
open YMMassGap.MasterAssembly.SU2SchwingerDyson

namespace YMMassGap.Opposite.Field

variable {I : Type} [Fintype I]

def price (v w : Vec) :=
  min 2 (7/2*qnormSq (v-w) / max 14 (max (len v) (len w)))

lemma price_bound (M : Observation SU2 I) (v w : Vec) :
    Reveal.dist (reading M v) (reading M w) ≤ price v w := by
  refine le_min (ceiling _ _ _) ?_
  have h : 0 < max (14:ℝ) (max (len v) (len w)) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  rw [le_div_iff₀ h,mul_comm _ (max _ _)]
  rcases max_choice (14:ℝ) (max (len v) (len w)) with a|a
  · rw [a]
    linarith only [crude M v w]
  rw [a]
  rcases max_choice (len v) (len w) with b|b
  · rw [b]
    exact uniform M v w
  rw [b]
  have e : qnormSq (v-w) = qnormSq (w-v) := by
    simp only [qnormSq,qdot,Pi.sub_apply];ring
  have s : Reveal.dist (reading M v) (reading M w) =
      Reveal.dist (reading M w) (reading M v) :=
    Finset.sum_congr rfl fun _ _ => (sub_sq_comm _ _)
  rw [e,s]
  exact uniform M w v

lemma cont_len : Continuous len := by unfold len qnormSq qdot;fun_prop

lemma cont_price : Continuous (fun p : Vec × Vec => price p.1 p.2) := by
  have h (p : Vec × Vec) : max (14:ℝ) (max (len p.1) (len p.2)) ≠ 0 :=
    (lt_of_lt_of_le (by norm_num) (le_max_left _ _)).ne'
  exact continuous_const.min ((show Continuous (fun p : Vec × Vec =>
    7/2*qnormSq (p.1-p.2)) by unfold qnormSq qdot; simp only [Pi.sub_apply];fun_prop).div
      (continuous_const.max ((cont_len.comp continuous_fst).max (cont_len.comp continuous_snd))) h)

lemma cont_x : Continuous (fun p : Vec × SU2 => x p.1 p.2) := by
  have c (i : Fin 4) : Continuous (fun p : Vec × SU2 => p.2.1 i) :=
    (continuous_su2_coord i).comp continuous_snd
  unfold x qdot
  fun_prop

lemma cont_reading (M : Observation SU2 I) (i : I) :
    Continuous (fun v => reading M v i) := by
  have cz : Continuous z := cp (continuous_exp.comp cont_x)
  have f : Continuous (fun p : Vec × SU2 => amp p.1 p.2) :=
    ((continuous_exp.comp cont_x).div (cz.comp continuous_fst) (fun _ => (zp _).ne')).sqrt
  exact cp ((M.cont i |>.comp continuous_snd).mul (f.mul f))

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]

lemma affinity_average {p q : Ω → ℝ} (cp : Continuous p) (cq : Continuous q)
    (a : ∀ i, 0 ≤ p i) (b : ∀ i, 0 ≤ q i) :
    (∫ i, √(p i)*√(q i) ∂ρ) ≤ √(∫ i, p i ∂ρ)*√(∫ i, q i ∂ρ) := by
  rcases (integral_nonneg (μ:=ρ) (f:=p) a).eq_or_lt with h|h
  · have z := (integral_eq_zero_iff_of_nonneg (f:=p) a (ci cp)).mp h.symm
    have e : (∫ i, √(p i)*√(q i) ∂ρ) = 0 := by
      rw [← integral_zero Ω ℝ]
      apply integral_congr_ae
      filter_upwards [z] with i hi
      simp [hi]
    rw [e]
    positivity
  have z := gram_bound (μ:=ρ) cp.sqrt cq.sqrt (by simpa only [Real.mul_self_sqrt (a _)] using h)
  simp only [Real.mul_self_sqrt (a _),Real.mul_self_sqrt (b _)] at z
  rw [← Real.sqrt_mul h.le]
  exact (le_abs_self _).trans (Real.le_sqrt (abs_nonneg _)
    (mul_nonneg h.le (integral_nonneg (f:=q) b)) |>.mpr (by rw [sq_abs];exact z))

def avg (ρ : Measure Ω) (M : Observation SU2 I) (V : Ω → Vec) (i : I) :=
  ∫ u, reading M (V u) i ∂ρ

lemma avg_unit (M : Observation SU2 I) {V : Ω → Vec} (c : Continuous V) :
    ∑ i, avg ρ M V i = 1 := by
  unfold avg
  have hi (i) : Integrable (fun u => reading M (V u) i) ρ := ci ((cont_reading M i).comp c)
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  have e (u : Ω) : ∑ i, reading M (V u) i = 1 := by
    unfold reading
    rw [M.sum_mix _ (ca _) (ca _),norm]
  simp [e]

omit [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] in
lemma avg_nn (ρ : Measure Ω) (M : Observation SU2 I) (V : Ω → Vec) (i : I) :
    0 ≤ avg ρ M V i := integral_nonneg fun _ => M.nn_mix _ _ _


theorem coupling (M : Observation SU2 I) {V W : Ω → Vec}
    (c : Continuous V) (d : Continuous W) :
    Reveal.dist (avg ρ M V) (avg ρ M W) ≤ ∫ u, price (V u) (W u) ∂ρ := by
  let f := fun i u => √(reading M (V u) i)*√(reading M (W u) i)
  have hc (i) : Continuous (fun u => reading M (V u) i) := (cont_reading M i).comp c
  have hd (i) : Continuous (fun u => reading M (W u) i) := (cont_reading M i).comp d
  have hf (i) : Continuous (f i) := (hc i).sqrt.mul (hd i).sqrt
  have h : Continuous (fun u => ∑ i, f i u) := continuous_finsetSum _ fun i _ => hf i
  have q : ∑ i, ∫ u, f i u ∂ρ ≤ ∑ i, √(avg ρ M V i)*√(avg ρ M W i) :=
    Finset.sum_le_sum fun i _ => affinity_average (hc i) (hd i)
      (fun _ => M.nn_mix _ _ _) (fun _ => M.nn_mix _ _ _)
  have a (v) : ∑ i, reading M v i = 1 := by
    unfold reading
    rw [M.sum_mix _ (ca _) (ca _),norm]
  have e (u : Ω) : 2-2*(∑ i, f i u) ≤ price (V u) (W u) := by
    have r := price_bound M (V u) (W u)
    unfold reading at r
    rw [Reveal.sum_dist (M.nn_mix _ _) (M.nn_mix _ _)] at r
    change (∑ i, reading M (V u) i) + (∑ i, reading M (W u) i) - 2*∑ i, f i u ≤ _ at r
    rw [a,a] at r
    linarith
  have upper := integral_mono (μ:=ρ)
    (ci (show Continuous (fun u => 2-2*∑ i, f i u) by fun_prop))
    (ci (show Continuous (fun u => price (V u) (W u)) from cont_price.comp (c.prodMk d))) e
  rw [integral_sub (integrable_const _) ((ci h).const_mul _),integral_const_mul,
    integral_finsetSum _ (fun i _ => ci (hf i)),integral_const] at upper
  simp only [probReal_univ,one_smul] at upper
  rw [Reveal.sum_dist (avg_nn ρ M V) (avg_nn ρ M W),avg_unit M c,avg_unit M d]
  linarith only [q,upper]

end YMMassGap.Opposite.Field
