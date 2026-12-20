module

public import gromov.quantum.gtg.fields.box

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Topology ContDiff
open Set Real Finset
open Gromov.Physics Gromov.Physics.YangMills
namespace Gromov.Quantum.GTG.Fields.Gauge

open Evolution Box

variable {n m d : ℕ} (L : MetricLieAlg d) {A : YMField n d}

theorem curvature_smooth (hA : ContDiff ℝ ∞ A) (i j : Fin n) :
    ContDiff ℝ ∞ (fun x => ymCurvature L A x i j) :=
  ((pderiv_contDiff i (contDiff_pi.mp hA j)).sub (pderiv_contDiff j (contDiff_pi.mp hA i))).add
    (L.bracket_contDiff (contDiff_pi.mp hA i) (contDiff_pi.mp hA j))

theorem curvature_anti (x : Vec n) (i j : Fin n) :
    ymCurvature L A x i j = -ymCurvature L A x j i := by
  unfold ymCurvature
  rw [L.bracket_antisymm (A x i)]
  abel

theorem derivative_anti (x : Vec n) (k i j : Fin n) :
    ymCurvatureDeriv L A x k i j = -ymCurvatureDeriv L A x k j i := by
  unfold ymCurvatureDeriv
  simp_rw [curvature_anti L _ i j]
  rw [pderiv_neg, L.bracket_neg_right, neg_add]

/-- The connection drops out of derivatives of invariant products. -/
theorem inner_rule (A : YMField n d) {u v : Vec n → Vec d} {x : Vec n} (k : Fin n)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    pderiv k (fun y => euclInner (u y) (v y)) x =
      euclInner (ymCovDeriv L A u x k) (v x) + euclInner (u x) (ymCovDeriv L A v x k) := by
  have hp : pderiv k (fun y => euclInner (u y) (v y)) x =
      euclInner (pderiv k u x) (v x) + euclInner (u x) (pderiv k v x) := by
    have du (a : Fin d) : DifferentiableAt ℝ (fun y => u y a * v y a) x :=
      (differentiableAt_pi.mp hu a).mul (differentiableAt_pi.mp hv a)
    unfold euclInner
    rw [pderiv_sum _ _ (fun a _ => du a), ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [pderiv_mul k (differentiableAt_pi.mp hu a) (differentiableAt_pi.mp hv a),
      pderiv_pi_apply k a hu, pderiv_pi_apply k a hv]
  rw [hp]
  unfold ymCovDeriv
  rw [euclInner_add_left, euclInner_add_right]
  linarith [L.ad_invariant (A x k) (u x) (v x)]

theorem derivative_expand (hA : ContDiff ℝ ∞ A) (x : Vec n) (k i j : Fin n) :
    ymCurvatureDeriv L A x k i j =
      pderiv k (pderiv i fun y => A y j) x - pderiv k (pderiv j fun y => A y i) x +
      (L.bracket (pderiv k (fun y => A y i) x) (A x j) +
        L.bracket (A x i) (pderiv k (fun y => A y j) x)) +
      (L.bracket (A x k) (pderiv i (fun y => A y j) x) -
        L.bracket (A x k) (pderiv j (fun y => A y i) x) +
        L.bracket (A x k) (L.bracket (A x i) (A x j))) := by
  have ne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hi := contDiff_pi.mp hA i
  have hj := contDiff_pi.mp hA j
  have di := (pderiv_contDiff i hj).differentiable ne x
  have dj := (pderiv_contDiff j hi).differentiable ne x
  have db := (L.bracket_contDiff hi hj).differentiable ne x
  have ds : DifferentiableAt ℝ
      (fun y => pderiv i (fun y => A y j) y - pderiv j (fun y => A y i) y) x := di.sub dj
  unfold ymCurvatureDeriv ymCurvature
  rw [pderiv_add k ds db, pderiv_sub k di dj,
    L.pderiv_bracket k (hi.differentiable ne x) (hj.differentiable ne x),
    L.bracket_add_right, L.bracket_sub_right]

/-- Bianchi identity, derived from symmetry of second derivatives and Jacobi. -/
theorem bianchi (hA : ContDiff ℝ ∞ A) (x : Vec n) (k i j : Fin n) :
    ymCurvatureDeriv L A x k i j + ymCurvatureDeriv L A x i j k +
      ymCurvatureDeriv L A x j k i = 0 := by
  rw [derivative_expand L hA, derivative_expand L hA, derivative_expand L hA,
    pderiv_comm k i (contDiff_pi.mp hA j).contDiffAt,
    pderiv_comm k j (contDiff_pi.mp hA i).contDiffAt,
    pderiv_comm i j (contDiff_pi.mp hA k).contDiffAt,
    L.bracket_antisymm (pderiv k (fun y => A y i) x),
    L.bracket_antisymm (pderiv i (fun y => A y j) x),
    L.bracket_antisymm (pderiv j (fun y => A y k) x)]
  linear_combination L.bracket_jacobi (A x k) (A x i) (A x j)

/-- Electric plus magnetic energy density. Coordinate zero is time. -/
def density (A : YMField (m+1) d) (x : Vec (m+1)) : ℝ :=
  (∑ i : Fin m, euclInner (ymCurvature L A x 0 i.succ) (ymCurvature L A x 0 i.succ))/2 +
  (∑ i : Fin m, ∑ j : Fin m,
    euclInner (ymCurvature L A x i.succ j.succ) (ymCurvature L A x i.succ j.succ))/4

/-- Non-Abelian Poynting flux. -/
def poynting (A : YMField (m+1) d) (j : Fin m) (x : Vec (m+1)) : ℝ :=
  ∑ i : Fin m, euclInner (ymCurvature L A x 0 i.succ) (ymCurvature L A x j.succ i.succ)

/-- Spatial components of the source-free Yang–Mills equation in signature (-,+,...,+).
The Gauss constraint is not needed for the energy law. -/
def Evolves (A : YMField (m+1) d) (x : Vec (m+1)) : Prop :=
  ∀ i : Fin m, ymCurvatureDeriv L A x 0 0 i.succ = ∑ j : Fin m, ymCurvatureDeriv L A x j.succ j.succ i.succ

/-- Gauss constraint, the time component of the same equation. -/
def Constrained (A : YMField (m+1) d) (x : Vec (m+1)) : Prop :=
  ∑ j : Fin m, ymCurvatureDeriv L A x j.succ j.succ 0 = 0

theorem density_nonneg (A : YMField (m+1) d) (x : Vec (m+1)) : 0 ≤ density L A x :=
  add_nonneg (div_nonneg (sum_nonneg fun _ _ => euclInner_self_nonneg _) (by norm_num))
    (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => euclInner_self_nonneg _) (by norm_num))

theorem inner_smooth {u v : Vec n → Vec d} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x => euclInner (u x) (v x)) :=
  ContDiff.sum fun a _ => (contDiff_pi.mp hu a).mul (contDiff_pi.mp hv a)

theorem density_smooth {A : YMField (m+1) d} (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (density L A) :=
  ((ContDiff.sum fun _ _ => inner_smooth (curvature_smooth L hA _ _)
    (curvature_smooth L hA _ _)).div_const _).add
  ((ContDiff.sum fun _ _ => ContDiff.sum fun _ _ => inner_smooth (curvature_smooth L hA _ _)
    (curvature_smooth L hA _ _)).div_const _)

theorem poynting_smooth {A : YMField (m+1) d} (hA : ContDiff ℝ ∞ A) (j : Fin m) :
    ContDiff ℝ ∞ (poynting L A j) :=
  ContDiff.sum fun _ _ => inner_smooth (curvature_smooth L hA _ _) (curvature_smooth L hA _ _)

/-- Local conservation of energy for every compact gauge algebra and dimension. -/
theorem local_law {A : YMField (m+1) d} (hA : ContDiff ℝ ∞ A) {x : Vec (m+1)}
    (eq : Evolves L A x) :
    pderiv 0 (density L A) x = ∑ j : Fin m, pderiv j.succ (poynting L A j) x := by
  have ne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have dF (i j : Fin (m+1)) := (curvature_smooth L hA i j).differentiable ne x
  have rule (k i j p q : Fin (m+1)) :
      pderiv k (fun y => euclInner (ymCurvature L A y i j) (ymCurvature L A y p q)) x =
        euclInner (ymCurvatureDeriv L A x k i j) (ymCurvature L A x p q) +
          euclInner (ymCurvature L A x i j) (ymCurvatureDeriv L A x k p q) :=
    inner_rule L A k (dF i j) (dF p q)
  have sm (i j p q : Fin (m+1)) : DifferentiableAt ℝ
      (fun y => euclInner (ymCurvature L A y i j) (ymCurvature L A y p q)) x :=
    (inner_smooth (curvature_smooth L hA i j) (curvature_smooth L hA p q)).differentiable ne x
  let E := fun i : Fin m => ymCurvature L A x 0 i.succ
  let B := fun i j : Fin m => ymCurvature L A x i.succ j.succ
  let G := fun j i : Fin m => ymCurvatureDeriv L A x j.succ 0 i.succ
  have time : pderiv 0 (density L A) x =
      ∑ i, euclInner (ymCurvatureDeriv L A x 0 0 i.succ) (E i) +
        (∑ i, ∑ j, euclInner (ymCurvatureDeriv L A x 0 i.succ j.succ) (B i j))/2 := by
    have e1 : density L A = fun y =>
        (1/2:ℝ)*(∑ i : Fin m, euclInner (ymCurvature L A y 0 i.succ) (ymCurvature L A y 0 i.succ)) +
        (1/4:ℝ)*(∑ i : Fin m, ∑ j : Fin m,
          euclInner (ymCurvature L A y i.succ j.succ) (ymCurvature L A y i.succ j.succ)) := by
      funext y
      unfold density
      ring
    have d1 : DifferentiableAt ℝ (fun y => ∑ i : Fin m,
        euclInner (ymCurvature L A y 0 i.succ) (ymCurvature L A y 0 i.succ)) x :=
      DifferentiableAt.fun_sum fun i _ => sm _ _ _ _
    have d2 (i : Fin m) : DifferentiableAt ℝ (fun y => ∑ j : Fin m,
        euclInner (ymCurvature L A y i.succ j.succ) (ymCurvature L A y i.succ j.succ)) x :=
      DifferentiableAt.fun_sum fun j _ => sm _ _ _ _
    have d3 : DifferentiableAt ℝ (fun y => ∑ i : Fin m, ∑ j : Fin m,
        euclInner (ymCurvature L A y i.succ j.succ) (ymCurvature L A y i.succ j.succ)) x :=
      DifferentiableAt.fun_sum fun i _ => d2 i
    rw [e1, pderiv_add 0 (d1.const_mul _) (d3.const_mul _), pderiv_const_mul 0 _ d1,
      pderiv_const_mul 0 _ d3, pderiv_sum _ _ (fun i _ => sm _ _ _ _),
      pderiv_sum _ _ (fun i _ => d2 i), mul_sum, mul_sum, sum_div]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [rule, euclInner_comm (ymCurvature L A x 0 i.succ)]
      ring
    · refine sum_congr rfl fun i _ => ?_
      rw [pderiv_sum _ _ (fun j _ => sm _ _ _ _), mul_sum, sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [rule, euclInner_comm (ymCurvature L A x i.succ j.succ)]
      ring
  have space (j : Fin m) : pderiv j.succ (poynting L A j) x =
      ∑ i, (euclInner (G j i) (B j i) +
        euclInner (E i) (ymCurvatureDeriv L A x j.succ j.succ i.succ)) := by
    unfold poynting
    rw [pderiv_sum _ _ (fun i _ => sm _ _ _ _)]
    exact sum_congr rfl fun i _ => rule _ _ _ _ _
  have mag (i j : Fin m) : ymCurvatureDeriv L A x 0 i.succ j.succ = G i j - G j i := by
    have h := bianchi L hA x 0 i.succ j.succ
    rw [derivative_anti L x i.succ j.succ 0] at h
    unfold G
    linear_combination h
  have swap : ∑ i, ∑ j, euclInner (G i j) (B i j) = -∑ i, ∑ j, euclInner (G j i) (B i j) := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold B
    rw [curvature_anti L x i.succ j.succ, euclInner_neg_right, neg_neg]
  have half : (∑ i, ∑ j, euclInner (ymCurvatureDeriv L A x 0 i.succ j.succ) (B i j))/2 =
      ∑ i, ∑ j, euclInner (G i j) (B i j) := by
    have h : ∑ i, ∑ j, euclInner (ymCurvatureDeriv L A x 0 i.succ j.succ) (B i j) =
        ∑ i, ∑ j, euclInner (G i j) (B i j) - ∑ i, ∑ j, euclInner (G j i) (B i j) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [mag, sub_eq_add_neg, euclInner_add_left, euclInner_neg_left, ← sub_eq_add_neg]
    linarith
  have elec : ∑ j : Fin m, ∑ i : Fin m, euclInner (E i) (ymCurvatureDeriv L A x j.succ j.succ i.succ) =
      ∑ i, euclInner (ymCurvatureDeriv L A x 0 0 i.succ) (E i) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [eq i, euclInner_comm]
    unfold euclInner
    simp only [Finset.sum_apply, mul_sum]
    rw [sum_comm]
  rw [time, half, sum_congr rfl fun j _ => space j]
  simp only [sum_add_distrib]
  rw [elec, add_comm]

theorem curvature_periodic {A : YMField (m+1) d} (per : Periodic A) (i j : Fin (m+1)) :
    Periodic (fun x => ymCurvature L A x i j) := by
  intro k x
  have shift (p q : Fin (m+1)) :
      pderiv p (fun y => A y q) (x + eVec k.succ) = pderiv p (fun y => A y q) x := by
    unfold pderiv
    rw [← fderiv_comp_add_right]
    congr 2
    funext y
    exact congrFun (per k y) q
  change ymCurvature L A (x + eVec k.succ) i j = ymCurvature L A x i j
  unfold ymCurvature
  rw [shift, shift, per k x]

/-- Total energy of a smooth spatially periodic Yang–Mills field is conserved.
Existence of solutions is not part of the statement. -/
theorem energy {A : YMField (m+2) d} (hA : ContDiff ℝ ∞ A) (per : Periodic A)
    (eq : ∀ x, Evolves L A x) (s t : ℝ) :
    total (density L A) s = total (density L A) t := by
  have one : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have flow (r : ℝ) : HasDerivAt (total (density L A)) 0 r := by
    have h := balance (g := 0) (t := r) (D := fun _ => 0)
      ((density_smooth L hA).of_le one) continuous_const
      (fun j => (poynting_smooth L hA j).of_le one)
      (fun j k x => by
        unfold poynting
        simp only [curvature_periodic L per _ _ k x])
      (fun y => by
        rw [zero_mul, sub_zero, add_zero]
        exact local_law L hA (eq _))
    unfold Flow at h
    simpa [total] using h
  exact is_const_of_deriv_eq_zero (fun r => (flow r).differentiableAt)
    (fun r => (flow r).deriv) s t

end Gromov.Quantum.GTG.Fields.Gauge
