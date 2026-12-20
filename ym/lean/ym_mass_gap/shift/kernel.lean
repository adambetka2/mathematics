module

public import ym_mass_gap.torus.box

/-!
# Translating just one end of a slab

The normalized square difference is twice the relative partition loss.
On an invariant slab its upper bound in terms of the usual thermal
excess is sharp for a pure sign character. The reverse bound would
incorrectly count translation-invariant states.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open MeasureTheory Real Filter Set
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Shift

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {K : X → X → ℝ} {S : X → X} {w : X → ℝ} {l : ℝ}

def twisted (μ : Measure X) (K : X → X → ℝ) (S : X → X) : ℝ :=
  ∫ x, dot μ (K x) (K (S x)) ∂μ

def drift (μ : Measure X) (K : X → X → ℝ) (S : X → X) : ℝ :=
  hs μ (fun x y => K x y - K (S x) y) / hs μ K

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] [IsProbabilityMeasure μ] in
theorem drift_nonneg : 0 ≤ drift μ K S :=
  div_nonneg (integral_nonneg fun _ => dot_nn _ _) (integral_nonneg fun _ => dot_nn _ _)

omit [CompactSpace X] [OpensMeasurableSpace X] [IsProbabilityMeasure μ] in
/-- The shifted partition is the trace with a changed gluing at one
time boundary. All other transfer steps are left intact. -/
theorem twisted_eq {F : ℕ → X → X → ℝ} (h : Gluing μ F) (S : X → X) {t : ℕ} (ht : 0 < t) :
    twisted μ (F t) S = ∫ x, F (2*t) x (S x) ∂μ := by
  rw [two_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [h.join t t ht ht]
  exact swap _ _

theorem shifted_hs (hc : Continuous (fun p : X × X => K p.1 p.2))
    (sp : MeasurePreserving S μ μ) :
    hs μ (fun x => K (S x)) = hs μ K :=
  subst_integral sp (hs_cont hc)

theorem plus_square (hc : Continuous (fun p : X × X => K p.1 p.2))
    (sc : Continuous S) (sp : MeasurePreserving S μ μ) (b : ℝ) :
    hs μ (fun x y => K x y + b * K (S x) y) =
      hs μ K + 2*b * twisted μ K S + b^2 * hs μ K := by
  have g : Continuous (fun p : X × X => K (S p.1) p.2) :=
    hc.comp ((sc.comp continuous_fst).prodMk continuous_snd)
  have he (x : X) :
      dot μ (fun y => K x y + b * K (S x) y) (fun y => K x y + b * K (S x) y) =
        dot μ (K x) (K x) + 2*b * dot μ (K x) (K (S x)) +
          b^2 * dot μ (K (S x)) (K (S x)) := by
    have e := row_cont hc x
    have f := row_cont hc (S x)
    unfold dot
    erw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (ci (e.mul e)) (ci ((e.mul f).const_mul _)),
      ← integral_add (ci ((e.mul e).add ((e.mul f).const_mul _))) (ci ((f.mul f).const_mul _))]
    exact integral_congr_ae (Eventually.of_forall fun y => by dsimp; ring)
  have a := hs_cont (μ := μ) hc
  have c : Continuous (fun x => dot μ (K x) (K (S x))) := cp (hc.mul g)
  have d := hs_cont (K:=fun x => K (S x)) (μ := μ) g
  unfold hs twisted
  simp_rw [he]
  erw [integral_add (ci (a.add (c.const_mul _))) (ci (d.const_mul _)),
    integral_add (ci a) (ci (c.const_mul _)), integral_const_mul, integral_const_mul]
  rw [show (∫ x, dot μ (K (S x)) (K (S x)) ∂μ) = _ from shifted_hs hc sp]
  rfl

theorem drift_eq (hc : Continuous (fun p : X × X => K p.1 p.2))
    (hp : 0 < hs μ K) (sc : Continuous S) (sp : MeasurePreserving S μ μ) :
    drift μ K S = 2 * (1 - twisted μ K S / hs μ K) := by
  have h := plus_square hc sc sp (-1)
  simp only [neg_one_mul, ← sub_eq_add_neg] at h
  unfold drift
  rw [h]
  field_simp
  ring

theorem drift_le_two (hc : Continuous (fun p : X × X => K p.1 p.2))
    (hk : ∀ x y, 0 < K x y) (hp : 0 < hs μ K)
    (sc : Continuous S) (sp : MeasurePreserving S μ μ) : drift μ K S ≤ 2 := by
  have h : 0 ≤ twisted μ K S :=
    integral_nonneg fun _ => integral_nonneg fun _ => mul_nonneg (hk _ _).le (hk _ _).le
  rw [drift_eq hc hp sc sp]
  linarith only [div_nonneg h hp.le]

variable [μ.IsOpenPosMeasure] [Nonempty X]

/-- At the maximum of the ratio of two positive eigenfunctions, strict
positivity of the kernel forces the ratio to be constant everywhere. -/
theorem fixed_state (d : Level μ K w l)
    (sc : Continuous S) (sp : MeasurePreserving S μ μ)
    (inv : ∀ x y, K (S x) (S y) = K x y) : ∀ x, w (S x) = w x := by
  have c := d.state.cont
  have e := c.comp sc
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (e.div c (fun y => (d.state.pos y).ne')).continuousOn
  let a := w (S x) / w x
  have eq : a * w x = w (S x) := div_mul_cancel₀ _ (d.state.pos x).ne'
  have le (y) : w (S y) ≤ a * w y := (div_le_iff₀ (d.state.pos y)).mp (hx (mem_univ y))
  have same (y) : w (S y) = a * w y := by
    apply (le y).antisymm
    by_contra! h
    have hk := row_cont d.cont x
    have il := cp_pos (μ := μ) (a := y) (hk.mul ((c.const_mul a).sub e))
      (fun z => mul_nonneg (d.pos x z).le (sub_nonneg.mpr (le z)))
      (mul_pos (d.pos x y) (sub_pos.mpr h))
    have ev := subst_integral sp ((row_cont d.cont (S x)).mul c)
    simp only [Pi.mul_apply, inv] at ev
    change 0 < ∫ z, K x z * (a * w z - w (S z)) ∂μ at il
    simp_rw [mul_sub, mul_left_comm (K x _) a] at il
    erw [integral_sub (ci ((hk.mul c).const_mul a)) (ci (hk.mul e)), integral_const_mul, ev] at il
    change 0 < a * act μ K w x - act μ K w (S x) at il
    rw [d.eig, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_left_comm, eq, sub_self] at il
    exact (lt_irrefl _) il
  have mass := subst_integral sp c
  simp_rw [same] at mass
  rw [integral_const_mul, d.state.mass, mul_one] at mass
  intro y
  rw [same, mass, one_mul]

/-- Apply Schwarz to the *sum* of rows. The invariant Perron piece
contributes with its full weight to both summands. -/
theorem drift_bound (d : Level μ K w l)
    (sc : Continuous S) (sp : MeasurePreserving S μ μ)
    (inv : ∀ x y, K (S x) (S y) = K x y) :
    drift μ K S ≤ 4 * (1 - l^2 / hs μ K) := by
  let J := fun x y => K x y + 1 * K (S x) y
  have hc : Continuous (fun p : X × X => J p.1 p.2) :=
    d.cont.add ((d.cont.comp ((sc.comp continuous_fst).prodMk continuous_snd)).const_mul 1)
  have he (x) : dot μ (J x) w = 2 * l * w x := by
    unfold dot J
    simp only [one_mul, add_mul]
    erw [integral_add (ci ((row_cont d.cont x).mul d.state.cont))
      (ci ((row_cont d.cont (S x)).mul d.state.cont))]
    change act μ K w x + act μ K w (S x) = _
    rw [d.eig, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, fixed_state d sc sp inv]
    ring
  have h := integral_mono (μ := μ) (ci ((act_cont hc d.state.cont).pow 2))
    (ci ((hs_cont (μ := μ) hc).mul continuous_const))
    (fun x => schwarz (μ := μ) (row_cont hc x) d.state.cont)
  change (∫ x, dot μ (J x) w ^ 2 ∂μ) ≤ ∫ x, dot μ (J x) (J x) * dot μ w w ∂μ at h
  simp_rw [he, mul_pow (2*l), sq (w _)] at h
  rw [integral_const_mul, integral_mul_const] at h
  have b : (2*l)^2 ≤ hs μ J := le_of_mul_le_mul_right h d.wp
  unfold J at b
  rw [plus_square d.cont sc sp 1] at b
  have hp := (pow_pos d.lp 2).trans_le d.lower
  rw [drift_eq d.cont hp sc sp]
  field_simp
  linarith only [b]

/-- Comparison with the ordinary excited trace. -/
theorem drift_excess (d : Level μ K w l)
    (sc : Continuous S) (sp : MeasurePreserving S μ μ)
    (inv : ∀ x y, K (S x) (S y) = K x y) :
    drift μ K S ≤ 4 * (hs μ K / l^2 - 1) := by
  have h := drift_bound d sc sp inv
  have hl := pow_pos d.lp 2
  have hp := hl.trans_le d.lower
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  rw [show (1:ℝ) - l^2 / hs μ K = (hs μ K - l^2) / hs μ K by field_simp,
    show hs μ K / l^2 - 1 = (hs μ K - l^2) / l^2 by rw [sub_div, div_self hl.ne']]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr d.lower) hl d.lower

end YMMassGap.Shift
