module

public import Gromov.Physics.Obstruction.Interpolate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Obstruction
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash Gromov.Physics.Shrinking

variable (r : ℝ) (i j : Fin 3)

theorem tr_linear (Z A : SMat 3) : tr (Z+r • A) = tr Z + r * tr A := by
  simp only [tr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, mul_sum]

theorem tr_scale (Z : SMat 3) : tr (r • Z) = r * tr Z := by
  simp only [tr, Pi.smul_apply, smul_eq_mul, mul_sum]

theorem curvature_scale (K : SMat 3) :
    curvature (r • K) i j = r^2 * curvature K i j := by
  simp only [curvature, tr_scale, Pi.smul_apply, smul_eq_mul, mul_sub, mul_sum]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  · ring

theorem rev_expand (H U : SMat 3) : rev (r^2 • (H+r • U)) i j =
    r^2 * (rev H i j + r*rev U i j) := by
  simp only [rev, tr_scale, tr_linear, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem drift_scale (v : Vec 3) (Z A : SMat 3) (D : DK) :
    drift v (r • Z) (r • A) (r^2 • D) i j = r^2 * drift v Z A D i j := by
  simp only [drift, tr_scale, Pi.smul_apply, smul_eq_mul, mul_sub]
  congr 1
  · congr 1
    · rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · ring
  · rw [← mul_assoc, mul_sum]
    congr 1
    apply sum_congr rfl
    intro m _
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem drift_first (v w : Vec 3) (Z U A : SMat 3) (D : DK) :
    drift (v+r • w) (Z+r • U) A D i j = drift v Z A D i j + r*drift w U A D i j := by
  simp only [drift, tr_linear, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
    mul_assoc, ← mul_sum]
  ring

theorem drift_second (v : Vec 3) (Z K A : SMat 3) (D E : DK) :
    drift v Z (K+r • A) (D+r • E) i j = drift v Z K D i j + r*drift v Z A E i j := by
  simp only [drift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib,
    mul_left_comm _ r, ← mul_sum]
  ring

theorem stress_factor (a : ℝ) (Z K : SMat 3) :
    stress (r^2*a) (r • (rotation + r^2 • Z)) (r • K) i j = r^3*stress a Z K i j := by
  simp only [stress, tr_scale, tr_linear, rigid_trace, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show rotation i j = -rotation j i from eq_neg_of_add_eq_zero_left (rigid_stress i j)]
  ring

def alpha (t r : ℝ) (x : Vec 3) (i j : Fin 3) : ℝ :=
  rev (h1 x) i j + 2*r*n t r x*curvature (bg t r x).1 i j +
    drift (remainder r x) (r • gradient x) (bg t r x).1 (bg t r x).2 i j +
    drift b rotation (dK t r x) (dD t r x) i j

def beta (t r : ℝ) (x : Vec 3) : SMat 3 :=
  stress (n t r x) (gradient x) (bg t r x).1

lemma alpha_zero (t : ℝ) (x : Vec 3) : alpha t 0 x = leadH t x := by
  have hp : (0:ℝ) • x ∈ vacPatch3 := by simp [vacPatch3]
  funext k l
  simp [alpha, leadH, expandK t hp, expandD t hp, zeroK, zeroD, remainder]

lemma beta_zero (t : ℝ) (x : Vec 3) : beta t 0 x = leadK t x := by
  have hp : (0:ℝ) • x ∈ vacPatch3 := by simp [vacPatch3]
  simp [beta, leadK, expandK t hp]

private lemma drift_id (t : ℝ) {x : Vec 3} (hp : r • x ∈ vacPatch3) :
    drift b rotation (bg t r x).1 (bg t r x).2 i j = -rev (h0 t) i j +
      r*drift b rotation (dK t r x) (dD t r x) i j := by
  rw [expandK t hp, expandD t hp, drift_second,
    eq_neg_of_add_eq_zero_right (constant_cancel t i j)]

theorem adjoint_factor (t : ℝ) {x : Vec 3} (hp : r • x ∈ vacPatch3)
    {A : Vec 3 → SMat 3} (ha : A x = r • (bg t r x).1)
    (hd : ∀ a i j, pderiv a (fun y => A y i j) x = r^2*(bg t r x).2 a i j) :
    adjEinstein flatMetric A (lapse t r) (shift r) x =
      r^3 • (alpha t r x, beta t r x) := by
  have hn : ∀ i j, pderiv i (pderiv j (lapse t r)) x =
      (r^2 • (h0 t+r • h1 x)) i j := lapse_second t r x
  have hv : ∀ i j, pderiv i (fun y => shift r y j) x =
      (r • (rotation+r^2 • gradient x)) i j := shift_first r x
  have hd' : ∀ a i j, pderiv a (fun y => A y i j) x =
      (r^2 • (bg t r x).2) a i j := hd
  apply Prod.ext
  · funext k l
    change adjEinsteinH _ _ _ _ x k l = r^3 * alpha t r x k l
    rw [flat_h hn hv hd', ha, curvature_scale, drift_scale, rev_expand]
    have he : rotation+r^2 • gradient x = rotation+r • (r • gradient x) := by
      rw [smul_smul, pow_two]
    rw [shift, he, drift_first, drift_id r k l t hp, lapse, alpha]
    ring
  · funext k l
    change adjEinsteinK _ _ _ _ x k l = r^3 * beta t r x k l
    rw [flat_k _ _ hv, ha, lapse, stress_factor, beta]

theorem actual (t : ℝ) (hr : |r| ≤ 1/2) {x : Vec 3} (hx : x ∈ ball) :
    adjEinstein flatMetric (second t r) (lapse t r) (shift r) x =
      r^3 • (alpha t r x, beta t r x) :=
  adjoint_factor r t (in_chart hr hx) rfl (second_pderiv t hr hx)

end Gromov.Physics.Obstruction
