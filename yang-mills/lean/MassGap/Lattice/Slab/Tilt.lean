module

public import MassGap.Lattice.Wilson4D
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

lemma exp_trapezoid {δ : ℝ} (hd : 0 ≤ δ) :
    Real.exp δ - 1 ≤ δ / 2 * (Real.exp δ + 1) := by
  let f : ℝ → ℝ := fun t => (t - 2) * Real.exp t + (t + 2)
  have deriv (t : ℝ) : HasDerivAt f ((t - 1) * Real.exp t + 1) t := by
    have d := (((hasDerivAt_id' t).sub_const 2).mul (Real.hasDerivAt_exp t)).add
      ((hasDerivAt_id' t).add_const 2)
    convert d using 1
    ring
  have hm : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ => (deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (deriv t).hasDerivWithinAt) ?_
    intro t _
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith
  have h := hm (show (0:ℝ) ∈ Ici 0 from le_rfl) (show δ ∈ Ici 0 from hd) hd
  dsimp only [f] at h
  rw [Real.exp_zero] at h
  linarith

lemma odds_bound {v x y δ : ℝ} (hd : 0 ≤ δ)
    (hx : 0 ≤ x) (hxv : x ≤ v) (hy : 0 ≤ y)
    (h : x * (v-y) ≤ (Real.exp δ)^2 * (y*(v-x))) :
    x-y ≤ δ/2*v := by
  have hv := hx.trans hxv
  have hk : 1 ≤ Real.exp δ := Real.one_le_exp hd
  have hs : (v+(x-y))^2 ≤ (Real.exp δ * (v-(x-y)))^2 := by
    have hsq := mul_le_mul_of_nonneg_right (one_le_pow₀ hk (n := 2)) (sq_nonneg (v-x-y))
    nlinarith only [h, hsq]
  have hl := le_of_sq_le_sq hs (mul_nonneg (Real.exp_pos δ).le (by linarith))
  apply le_of_mul_le_mul_left _ (show 0 < Real.exp δ + 1 by linarith)
  linarith only [hl, mul_le_mul_of_nonneg_right (exp_trapezoid hd) hv]

variable {U : Type*} [MeasurableSpace U] {μ : Measure U}

lemma tilt_upper {p q f : U → ℝ} {a b v δ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ δ)
    (hp : Integrable p μ) (hq : Integrable q μ)
    (np : ∀ u, 0 ≤ p u) (nq : ∀ u, 0 ≤ q u)
    (sp : ∫ u, p u ∂μ = 1) (sq : ∫ u, q u ∂μ = 1)
    (pq : ∀ u, a * p u ≤ Real.exp δ * (b * q u))
    (qp : ∀ u, b * q u ≤ Real.exp δ * (a * p u))
    (fp : Integrable (fun u => f u * p u) μ) (fq : Integrable (fun u => f u * q u) μ)
    (hf : ∀ u, 0 ≤ f u) (hfv : ∀ u, f u ≤ v) :
    (∫ u, f u * p u ∂μ) - (∫ u, f u * q u ∂μ) ≤ δ / 2 * v := by
  let x := ∫ u, f u * p u ∂μ
  let y := ∫ u, f u * q u ∂μ
  have hx : 0 ≤ x := integral_nonneg fun u => mul_nonneg (hf u) (np u)
  have hy : 0 ≤ y := integral_nonneg fun u => mul_nonneg (hf u) (nq u)
  have hxv : x ≤ v := by
    have h := integral_mono fp (hp.const_mul v)
      (fun u => mul_le_mul_of_nonneg_right (hfv u) (np u))
    rwa [integral_const_mul, sp, mul_one] at h
  have hyv : y ≤ v := by
    have h := integral_mono fq (hq.const_mul v)
      (fun u => mul_le_mul_of_nonneg_right (hfv u) (nq u))
    rwa [integral_const_mul, sq, mul_one] at h
  have h1 : a*x ≤ Real.exp δ * (b*y) := by
    unfold x y
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono (fp.const_mul a) ((fq.const_mul b).const_mul _) fun u => ?_
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_left (pq u) (hf u)
  have h2 : b*(v-y) ≤ Real.exp δ * (a*(v-x)) := by
    have h := integral_mono (((hq.const_mul v).sub fq).const_mul b)
      ((((hp.const_mul v).sub fp).const_mul a).const_mul (Real.exp δ)) (fun u => by
        dsimp only [Pi.sub_apply]
        linarith only [mul_le_mul_of_nonneg_left (qp u) (sub_nonneg.mpr (hfv u))])
    simp only [Pi.sub_apply, integral_const_mul, integral_sub (hq.const_mul v) fq,
      integral_sub (hp.const_mul v) fp, sq, sp, mul_one] at h
    exact h
  refine odds_bound hd hx hxv hy ?_
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  linarith only [mul_le_mul h1 h2 (mul_nonneg hb.le (sub_nonneg.mpr hyv))
    (mul_nonneg (Real.exp_pos _).le (mul_nonneg hb.le hy))]

theorem density_tilt [Nonempty U] {p q f : U → ℝ} {a b v δ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ δ)
    (hp : Integrable p μ) (hq : Integrable q μ)
    (np : ∀ u, 0 ≤ p u) (nq : ∀ u, 0 ≤ q u)
    (sp : ∫ u, p u ∂μ = 1) (sq : ∫ u, q u ∂μ = 1)
    (pq : ∀ u, a * p u ≤ Real.exp δ * (b * q u))
    (qp : ∀ u, b * q u ≤ Real.exp δ * (a * p u))
    (fp : Integrable (fun u => f u * p u) μ) (fq : Integrable (fun u => f u * q u) μ)
    (osc : ∀ u u', |f u - f u'| ≤ v) :
    |(∫ u, f u * p u ∂μ) - (∫ u, f u * q u ∂μ)| ≤ δ / 2 * v := by
  let c := sInf (range f)
  have bd (u) : f u - v ≤ c :=
    le_csInf (range_nonempty f) (by rintro _ ⟨z,rfl⟩; linarith [(abs_le.mp (osc u z)).2])
  have low (u) : c ≤ f u := by
    refine csInf_le ⟨f u - v, ?_⟩ (mem_range_self u)
    rintro _ ⟨z,rfl⟩
    linarith [(abs_le.mp (osc u z)).2]
  let g := fun u => f u - c
  have g0 (u) : 0 ≤ g u := sub_nonneg.mpr (low u)
  have gv (u) : g u ≤ v := by dsimp [g]; linarith [bd u]
  have sub (r : U → ℝ) : (fun u => g u * r u) =
      fun u => f u * r u - c * r u := by funext u; exact sub_mul _ _ _
  have gp : Integrable (fun u => g u * p u) μ := by rw [sub]; exact fp.sub (hp.const_mul c)
  have gq : Integrable (fun u => g u * q u) μ := by rw [sub]; exact fq.sub (hq.const_mul c)
  have h := tilt_upper ha hb hd hp hq np nq sp sq pq qp gp gq g0 gv
  have k := tilt_upper hb ha hd hq hp nq np sq sp qp pq gq gp g0 gv
  rw [sub, sub, integral_sub fp (hp.const_mul c), integral_sub fq (hq.const_mul c),
    integral_const_mul, integral_const_mul, sp, sq] at h k
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end YMMassGap.Slab
end
