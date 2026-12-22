module

public import Gromov.Physics.Transition.Estimate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Transition
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology

open Scaling Shrinking

theorem secondary {δ : ℝ} (hd : Healthy δ) (ρ : CcInfB ℝ) (j : CcInfB EuclVec) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
      ∃ u v : Test, L t r (test u v) = (r^4*t) • source ρ j ∧
        tsupport u.1 ⊆ support ρ j ∧ tsupport v.1 ⊆ support ρ j ∧
        ‖test u v‖ ≤ C*r := by
  have smooth (e : Channel) : ∀ w ∈ region δ, ContDiffAt ℝ ∞ (result e ρ j) w :=
    fun _ hw => result_smooth hd hw e ρ j
  obtain ⟨A,ha,hA⟩ := sobolev_rate (smooth .inl) (result_zero _ _ _)
  obtain ⟨B,hb,hB⟩ := sobolev_rate (smooth .inr) (result_zero _ _ _)
  refine ⟨max A B,ha.trans (le_max_left _ _),fun t r ht hr hrd => ?_⟩
  have hp : Good hd (t,r) := ⟨abs_le.mp ht,hr.le,hrd⟩
  obtain ⟨u,hu,hs⟩ := result_test hd hp .inl ρ j
  obtain ⟨v,hv,ht'⟩ := result_test hd hp .inr ρ j
  refine ⟨u,v,identity hd hp hr ρ j u v hu hv,hs,ht',?_⟩
  rw [test,Prod.norm_def]
  exact max_le
    ((hA (t,r) ht hr.le hrd u (fun x _ => congrFun hu x)).1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le))
    ((hB (t,r) ht hr.le hrd v (fun x _ => congrFun hv x)).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le))

def mix {E : Type} [AddCommGroup E] [Module ℝ E] (t r : ℝ) (a b : E) :=
  (r^4 * (t^2+r^2))⁻¹ • (t • a + (r^2*r^4) • b)

lemma mix_eq {t r : ℝ} (hr : 0 < r) {a b : X} {f : Y}
    (ha : L t r a = (r^4*t) • f) (hb : L t r b = f) : L t r (mix t r a b) = f := by
  simp only [mix, map_smul, map_add, ha, hb, smul_smul, ← add_smul]
  rw [show t*(r^4*t)+r^2*r^4 = r^4*(t^2+r^2) by ring,inv_mul_cancel₀ (by positivity),one_smul]

lemma mix_bound {t r C : ℝ} (hr : 0 < r) (hc : 0 ≤ C) {a b : X}
    (ha : ‖a‖ ≤ C*r) (hb : r^4*‖b‖ ≤ C) :
    r^3*(|t|+r)*‖mix t r a b‖ ≤ 2*C := by
  have hn : ‖t • a + (r^2*r^4) • b‖ ≤ (|t|+r)*r*C := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs, Real.norm_eq_abs,abs_of_pos (by positivity : 0 < r^2*r^4),
      mul_assoc (r^2)]
    exact (add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg t))
      (mul_le_mul_of_nonneg_left hb (sq_nonneg r))).trans (le_of_eq (by ring))
  have hd : 0 < r^4 * (t^2+r^2) := by positivity
  have he : (|t|+r)^2 ≤ 2*(t^2+r^2) := by nlinarith [sq_nonneg (|t|-r),sq_abs t]
  rw [mix,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)]
  apply le_of_mul_le_mul_left _ hd
  calc
    _ = r^3 * (|t|+r) * ‖t • a + (r^2*r^4) • b‖ := by
      rw [mul_left_comm,← mul_assoc, mul_assoc (r^3*(|t|+r)),mul_inv_cancel_left₀ hd.ne']
    _ ≤ r^3 * (|t|+r) * ((|t|+r)*r*C) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = r^4 * (|t|+r)^2 * C := by ring
    _ ≤ r^4 * (2*(t^2+r^2)) * C := by gcongr
    _ = _ := by ring

lemma mix_test (t r : ℝ) (a b c d : Test) :
    test (mix t r a c) (mix t r b d) = mix t r (test a b) (test c d) := by
  simp [mix,test]

lemma mix_support (t r : ℝ) {a b : Test} {S : Set (Vec 3)} (hs : IsClosed S)
    (ha : tsupport a.1 ⊆ S) (hb : tsupport b.1 ⊆ S) :
    tsupport (mix t r a b).1 ⊆ S := by
  refine closure_minimal (fun x hx => ?_) hs
  by_contra hn
  apply hx
  change mix t r (a.1 x) (b.1 x) = 0
  rw [image_eq_zero_of_notMem_tsupport (fun h => hn (ha h)),
    image_eq_zero_of_notMem_tsupport (fun h => hn (hb h))]
  simp [mix]

end Gromov.Physics.Transition
