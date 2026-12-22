module

public import Gromov.Physics.Core.DiffOp
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix
open Filter Topology Set MeasureTheory
open Gromov.Physics.YangMills

namespace Gromov.Physics.YangMills

variable {n d : ℕ}

theorem ym_compact_right_inverse_implies_irreducible (L : MetricLieAlg d) {U : Set (Vec n)}
    (hU : IsOpen U) {A : YMField n d}
    (hsolve : ∀ ρ : YMGauge n d, ContDiff ℝ ∞ ρ → HasCompactSupport ρ → tsupport ρ ⊆ U →
      ∃ e : YMField n d, ContDiff ℝ ∞ e ∧ HasCompactSupport e ∧ tsupport e ⊆ U ∧
        ∀ x ∈ U, ymGauss L A e x = ρ x) :
    YMIrreducibleOn L U A := by
  intro φ hφ hker x₀ hx₀
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let b : ContDiffBump x₀ := ⟨R / 4, R / 2, by positivity, by linarith⟩
  have htsupp_b : tsupport b ⊆ U := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by linarith : R / 2 < R)).trans hball
  let ρ : YMGauge n d := fun x => b x • φ x
  have hρ_cd : ContDiff ℝ ∞ ρ := b.contDiff.smul hφ
  have hρ_cs : HasCompactSupport ρ := b.hasCompactSupport.smul_right
  have hρ_supp : tsupport ρ ⊆ U := (tsupport_smul_subset_left _ _).trans htsupp_b
  obtain ⟨e, he_cd, he_cs, he_supp, he_eq⟩ := hsolve ρ hρ_cd hρ_cs hρ_supp

  have hpt : (fun x => euclInner (ρ x) (φ x)) =
      fun x => -∑ i : Fin n, pderiv i (fun y => euclInner (e y i) (φ y)) x := by
    funext x
    by_cases hx : x ∈ U
    · rw [← he_eq x hx]
      have hgr := ym_green L (A := A) (e := e) (φ := φ) (x := x)
        (he_cd.contDiffAt.differentiableAt (by simp)) (hφ.contDiffAt.differentiableAt (by simp))
      have h0 : ∑ i : Fin n, euclInner (e x i) (ymCovDeriv L A φ x i) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [euclInner, hker x hx i]
      linarith
    · have hρ0 : ρ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (hρ_supp hm)
      have he_near : e =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport e).isOpen_compl.mem_nhds
          (fun hm => hx (he_supp hm))] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hfi : ∀ i : Fin n, pderiv i (fun y => euclInner (e y i) (φ y)) x = 0 := fun i => by
        have h0 : (fun y => euclInner (e y i) (φ y)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          he_near.mono fun y hy => by simp [euclInner, hy]
        rw [pderiv_congr i h0, pderiv_const]
      simp_rw [hfi]
      simp [hρ0, euclInner]
  have hflux_cd : ∀ i : Fin n, ContDiff ℝ ∞ (fun y => euclInner (e y i) (φ y)) := fun i =>
    ContDiff.sum fun a _ =>
      (contDiff_pi.mp (contDiff_pi.mp he_cd i) a).mul (contDiff_pi.mp hφ a)
  have hflux_cs : ∀ i : Fin n, HasCompactSupport (fun y => euclInner (e y i) (φ y)) := fun i =>
    HasCompactSupport.of_support_subset_isCompact he_cs.isCompact fun x hx => by
      by_contra hnot; exact hx (by simp [euclInner, image_eq_zero_of_notMem_tsupport hnot])
  have hint_zero : ∫ x : Vec n, euclInner (ρ x) (φ x) = 0 := by
    rw [hpt, integral_neg, integral_sum_finset Finset.univ fun i _ =>
      (pderiv_contDiff i (hflux_cd i)).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_pderiv i (hflux_cs i))]
    simp [fun i => integral_pderiv_eq_zero i (hflux_cd i) (hflux_cs i)]
  have hnonneg : ∀ x : Vec n, 0 ≤ euclInner (ρ x) (φ x) := fun x => by
    simp only [ρ, euclInner_smul_left]
    exact mul_nonneg (b.nonneg' x) (euclInner_self_nonneg (φ x))
  have hcont : Continuous (fun x : Vec n => euclInner (ρ x) (φ x)) :=
    (ContDiff.sum fun a _ => (contDiff_pi.mp hρ_cd a).mul (contDiff_pi.mp hφ a)).continuous
  have hint : Integrable (fun x : Vec n => euclInner (ρ x) (φ x)) volume :=
    hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hρ_cs.isCompact fun x hx => by
        by_contra hnot; exact hx (by simp [euclInner, image_eq_zero_of_notMem_tsupport hnot]))
  by_contra hne
  have hpos_x0 : euclInner (ρ x₀) (φ x₀) ≠ 0 := by
    have hb1 : b x₀ = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    simp only [ρ, euclInner_smul_left, hb1, one_mul]
    exact (euclInner_self_pos hne).ne'
  have hpos_int : 0 < ∫ x : Vec n, euclInner (ρ x) (φ x) :=
    integral_pos_of_integrable_nonneg_ne_zero hcont hint hnonneg hpos_x0
  linarith

theorem ym_curv_bracket_identity (L : MetricLieAlg d) {A : YMField n d} {φ : YMGauge n d} {x : Vec n}
    (hA : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ A y) (hφ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y)
    (m k : Fin n) :
    L.bracket (ymCurvature L A x m k) (φ x) =
      pderiv m (fun y => ymCovDeriv L A φ y k) x -
      pderiv k (fun y => ymCovDeriv L A φ y m) x +
      L.bracket (A x m) (ymCovDeriv L A φ x k) -
      L.bracket (A x k) (ymCovDeriv L A φ x m) := by
  have hstep : ∀ a b : Fin n,
      pderiv a (fun y => ymCovDeriv L A φ y b) x =
      pderiv a (pderiv b φ) x +
      L.bracket (pderiv a (fun y => A y b) x) (φ x) +
      L.bracket (A x b) (pderiv a φ x) := fun a b => by
    unfold ymCovDeriv
    have h1 : DifferentiableAt ℝ (pderiv b φ) x :=
      (pderiv_contDiffAt b hφ.self_of_nhds).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (fun y => L.bracket (A y b) (φ y)) x :=
      (L.bracket_contDiffAt (contDiffAt_pi.mp hA.self_of_nhds b) hφ.self_of_nhds).differentiableAt (by simp)
    rw [pderiv_add a h1 h2,
      L.pderiv_bracket a ((contDiffAt_pi.mp hA.self_of_nhds b).differentiableAt (by simp))
        (hφ.self_of_nhds.differentiableAt (by simp))]
    abel
  rw [hstep m k, hstep k m]
  have hcomm : pderiv m (pderiv k φ) x = pderiv k (pderiv m φ) x := pderiv_comm m k hφ.self_of_nhds
  rw [hcomm]
  unfold ymCurvature ymCovDeriv
  rw [L.bracket_add_left, L.bracket_sub_left, L.bracket_add_right, L.bracket_add_right,
    L.bracket_leibniz (A x m) (A x k) (φ x)]
  funext c
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

theorem ym_curvDeriv_bracket_identity (L : MetricLieAlg d) {A : YMField n d} {φ : YMGauge n d} {x : Vec n}
    (hA : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ A y) (hφ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y)
    (r m k : Fin n) :
    L.bracket (ymCurvatureDeriv L A x r m k) (φ x) =
      pderiv r (fun y => L.bracket (ymCurvature L A y m k) (φ y)) x +
      L.bracket (A x r) (L.bracket (ymCurvature L A x m k) (φ x)) -
      L.bracket (ymCurvature L A x m k) (ymCovDeriv L A φ x r) := by
  have hF_cd : ContDiffAt ℝ ∞ (fun y => ymCurvature L A y m k) x := by
    unfold ymCurvature
    exact ((pderiv_contDiffAt m (contDiffAt_pi.mp hA.self_of_nhds k)).sub
      (pderiv_contDiffAt k (contDiffAt_pi.mp hA.self_of_nhds m))).add
      (L.bracket_contDiffAt (contDiffAt_pi.mp hA.self_of_nhds m)
        (contDiffAt_pi.mp hA.self_of_nhds k))
  rw [L.pderiv_bracket r (hF_cd.differentiableAt (by simp)) (hφ.self_of_nhds.differentiableAt (by simp))]
  unfold ymCurvatureDeriv ymCovDeriv
  rw [L.bracket_add_left, L.bracket_add_right, L.bracket_leibniz (A x r) (ymCurvature L A x m k) (φ x)]
  funext c
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

def ymFlat (E : YMField n d) (x : Vec n) (p : Fin n × Fin d) : ℝ := E x p.1 p.2

def ymUnflat (u : Vec n → (Fin n × Fin d → ℝ)) (x : Vec n) (i : Fin n) (a : Fin d) : ℝ := u x (i, a)

lemma ymFlat_contDiffAt {E : YMField n d} {x : Vec n} (hE : ContDiffAt ℝ ∞ E x) :
    ContDiffAt ℝ ∞ (ymFlat E) x :=
  contDiffAt_pi.mpr fun p => contDiffAt_pi.mp (contDiffAt_pi.mp hE p.1) p.2

lemma ymFlat_contDiff {E : YMField n d} (hE : ContDiff ℝ ∞ E) :
    ContDiff ℝ ∞ (ymFlat E) :=
  contDiff_pi.mpr fun p => contDiff_pi.mp (contDiff_pi.mp hE p.1) p.2

def ymExtract (i : Fin n) : DiffOp2 n (Fin n × Fin d) (Fin d) :=
  DiffOp2.ofMat fun _ b p => if p.1 = i ∧ b = p.2 then 1 else 0

lemma ymExtract_apply (i : Fin n) (E : YMField n d) (x : Vec n) :
    (ymExtract i).apply (ymFlat E) x = E x i := by
  have happ : (ymExtract i).apply (ymFlat E) x =
      ((fun b p => if p.1 = i ∧ b = p.2 then (1 : ℝ) else 0) : Matrix (Fin d) (Fin n × Fin d) ℝ) *ᵥ
        ymFlat E x :=
    DiffOp2.apply_ofMat (fun _ => (fun b p => if p.1 = i ∧ b = p.2 then (1 : ℝ) else 0 :
      Matrix (Fin d) (Fin n × Fin d) ℝ)) (ymFlat E) x
  rw [happ]
  funext b
  simp only [Matrix.mulVec, dotProduct, ymFlat, Fintype.sum_prod_type]
  have hinner : ∀ j : Fin n, ∑ a : Fin d, (if j = i ∧ b = a then (1 : ℝ) else 0) * E x j a =
      if j = i then E x i b else 0 := fun j => by
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simp_rw [hinner]
  simp

lemma ymExtract_smoothOn (i : Fin n) (U : Set (Vec n)) :
    (ymExtract (d := d) i).SmoothOn U :=
  DiffOp2.smoothOn_ofMat fun _ _ _ _ => contDiffAt_const

def ymCurvOp (L : MetricLieAlg d) (A : YMField n d) (m k : Fin n) :
    DiffOp2 n (Fin n × Fin d) (Fin d) :=
  ((DiffOp2.pderivLeft m (ymExtract k)).sub (DiffOp2.pderivLeft k (ymExtract m))).add
    ((DiffOp2.leftMul (fun x => L.adMat (A x m)) (ymExtract k)).sub
      (DiffOp2.leftMul (fun x => L.adMat (A x k)) (ymExtract m)))

lemma ymCurvOp_c2_zero (L : MetricLieAlg d) (A : YMField n d) (m k : Fin n) (x : Vec n)
    (i j : Fin n) : (ymCurvOp L A m k).c2 i j x = 0 := by
  ext b p
  simp [ymCurvOp, DiffOp2.add, DiffOp2.sub, DiffOp2.neg, DiffOp2.pderivLeft, DiffOp2.leftMul,
    ymExtract, DiffOp2.ofMat]
  change (0 : ℝ) + -(0 : ℝ) = 0
  ring

lemma ymCurvOp_smoothOn (L : MetricLieAlg d) {A : YMField n d} {U : Set (Vec n)}
    (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x) (m k : Fin n) :
    (ymCurvOp L A m k).SmoothOn U := by
  have had : ∀ j, ∀ x ∈ U, ∀ b a, ContDiffAt ℝ ∞ (fun y => L.adMat (A y j) b a) x :=
    fun j x hx b a =>
      contDiffAt_pi.mp (L.bracket_contDiffAt (contDiffAt_pi.mp (hA x hx) j) contDiffAt_const) b
  exact DiffOp2.smoothOn_add
    (DiffOp2.smoothOn_sub (DiffOp2.smoothOn_pderivLeft m (ymExtract_smoothOn k U))
      (DiffOp2.smoothOn_pderivLeft k (ymExtract_smoothOn m U)))
    (DiffOp2.smoothOn_sub (DiffOp2.smoothOn_leftMul (had m) (ymExtract_smoothOn k U))
      (DiffOp2.smoothOn_leftMul (had k) (ymExtract_smoothOn m U)))

lemma ymCurvOp_apply (L : MetricLieAlg d) {A : YMField n d} {φ : YMGauge n d} {U : Set (Vec n)}
    (hU : IsOpen U) (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x) {x : Vec n} (hx : x ∈ U)
    (hφ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y) (m k : Fin n) :
    (ymCurvOp L A m k).apply (ymFlat (ymCovDeriv L A φ)) x =
      L.adMat (ymCurvature L A x m k) *ᵥ φ x := by
  have hD_cd : ContDiffAt ℝ ∞ (ymFlat (ymCovDeriv L A φ)) x := by
    refine ymFlat_contDiffAt (contDiffAt_pi.mpr fun j => ?_)
    exact (pderiv_contDiffAt j hφ.self_of_nhds).add
      (L.bracket_contDiffAt (contDiffAt_pi.mp (hA x hx) j) hφ.self_of_nhds)
  have hA_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ A y :=
    Filter.eventually_of_mem (hU.mem_nhds hx) hA
  rw [ymCurvOp, DiffOp2.apply_add, DiffOp2.apply_sub, DiffOp2.apply_sub,
    DiffOp2.apply_pderivLeft hx (ymExtract_smoothOn k U) (fun _ _ _ _ => rfl) hU hD_cd m,
    DiffOp2.apply_pderivLeft hx (ymExtract_smoothOn m U) (fun _ _ _ _ => rfl) hU hD_cd k,
    DiffOp2.apply_leftMul, DiffOp2.apply_leftMul,
    ymExtract_apply, ymExtract_apply]
  have heq_k : (ymExtract k).apply (ymFlat (ymCovDeriv L A φ)) = fun y => ymCovDeriv L A φ y k :=
    funext fun y => ymExtract_apply k (ymCovDeriv L A φ) y
  have heq_m : (ymExtract m).apply (ymFlat (ymCovDeriv L A φ)) = fun y => ymCovDeriv L A φ y m :=
    funext fun y => ymExtract_apply m (ymCovDeriv L A φ) y
  rw [heq_k, heq_m, L.adMat_mulVec, L.adMat_mulVec, L.adMat_mulVec,
    ym_curv_bracket_identity L hA_ev hφ m k]
  abel

def ymCurvDerivOp (L : MetricLieAlg d) (A : YMField n d) (r m k : Fin n) :
    DiffOp2 n (Fin n × Fin d) (Fin d) :=
  ((DiffOp2.pderivLeft r (ymCurvOp L A m k)).add
    (DiffOp2.leftMul (fun x => L.adMat (A x r)) (ymCurvOp L A m k))).sub
    (DiffOp2.leftMul (fun x => L.adMat (ymCurvature L A x m k)) (ymExtract r))

lemma ymCurvDerivOp_smoothOn (L : MetricLieAlg d) {A : YMField n d} {U : Set (Vec n)}
    (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x) (r m k : Fin n) :
    (ymCurvDerivOp L A r m k).SmoothOn U := by
  have hadA : ∀ j, ∀ x ∈ U, ∀ b a, ContDiffAt ℝ ∞ (fun y => L.adMat (A y j) b a) x :=
    fun j x hx b a =>
      contDiffAt_pi.mp (L.bracket_contDiffAt (contDiffAt_pi.mp (hA x hx) j) contDiffAt_const) b
  have hF_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (fun y => ymCurvature L A y m k) x := fun x hx => by
    unfold ymCurvature
    exact ((pderiv_contDiffAt m (contDiffAt_pi.mp (hA x hx) k)).sub
      (pderiv_contDiffAt k (contDiffAt_pi.mp (hA x hx) m))).add
      (L.bracket_contDiffAt (contDiffAt_pi.mp (hA x hx) m) (contDiffAt_pi.mp (hA x hx) k))
  have hadF : ∀ x ∈ U, ∀ b a, ContDiffAt ℝ ∞ (fun y => L.adMat (ymCurvature L A y m k) b a) x :=
    fun x hx b a => contDiffAt_pi.mp (L.bracket_contDiffAt (hF_cd x hx) contDiffAt_const) b
  exact DiffOp2.smoothOn_sub
    (DiffOp2.smoothOn_add (DiffOp2.smoothOn_pderivLeft r (ymCurvOp_smoothOn L hA m k))
      (DiffOp2.smoothOn_leftMul (hadA r) (ymCurvOp_smoothOn L hA m k)))
    (DiffOp2.smoothOn_leftMul hadF (ymExtract_smoothOn r U))

lemma ymCurvDerivOp_apply (L : MetricLieAlg d) {A : YMField n d} {φ : YMGauge n d} {U : Set (Vec n)}
    (hU : IsOpen U) (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x) {x : Vec n} (hx : x ∈ U)
    (hφ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y) (r m k : Fin n) :
    (ymCurvDerivOp L A r m k).apply (ymFlat (ymCovDeriv L A φ)) x =
      L.adMat (ymCurvatureDeriv L A x r m k) *ᵥ φ x := by
  have hD_cd : ContDiffAt ℝ ∞ (ymFlat (ymCovDeriv L A φ)) x := by
    refine ymFlat_contDiffAt (contDiffAt_pi.mpr fun j => ?_)
    exact (pderiv_contDiffAt j hφ.self_of_nhds).add
      (L.bracket_contDiffAt (contDiffAt_pi.mp (hA x hx) j) hφ.self_of_nhds)
  have hA_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ A y :=
    Filter.eventually_of_mem (hU.mem_nhds hx) hA
  rw [ymCurvDerivOp, DiffOp2.apply_sub, DiffOp2.apply_add,
    DiffOp2.apply_pderivLeft hx (ymCurvOp_smoothOn L hA m k)
      (fun y _ i j => ymCurvOp_c2_zero L A m k y i j) hU hD_cd r,
    DiffOp2.apply_leftMul, DiffOp2.apply_leftMul,
    ymCurvOp_apply L hU hA hx hφ m k, ymExtract_apply]
  have hnear_curv : (ymCurvOp L A m k).apply (ymFlat (ymCovDeriv L A φ)) =ᶠ[𝓝 x]
      fun y => L.bracket (ymCurvature L A y m k) (φ y) := by
    filter_upwards [hU.mem_nhds hx, eventually_eventually_nhds.mpr hφ] with y hy hφy
    rw [ymCurvOp_apply L hU hA hy hφy m k, L.adMat_mulVec]
  rw [pderiv_congr r hnear_curv, L.adMat_mulVec, L.adMat_mulVec, L.adMat_mulVec, L.adMat_mulVec,
    ym_curvDeriv_bracket_identity L hA_ev hφ r m k]

def ymGramOp (L : MetricLieAlg d) (A : YMField n d) : DiffOp2 n (Fin n × Fin d) (Fin d) :=
  (DiffOp2.sumFinset Finset.univ fun m : Fin n =>
    DiffOp2.sumFinset Finset.univ fun k : Fin n =>
      DiffOp2.leftMul (fun x => (L.adMat (ymCurvature L A x m k))ᵀ) (ymCurvOp L A m k)).add
  (DiffOp2.sumFinset Finset.univ fun r : Fin n =>
    DiffOp2.sumFinset Finset.univ fun m : Fin n =>
      DiffOp2.sumFinset Finset.univ fun k : Fin n =>
        DiffOp2.leftMul (fun x => (L.adMat (ymCurvatureDeriv L A x r m k))ᵀ)
          (ymCurvDerivOp L A r m k))

lemma ymGramOp_smoothOn (L : MetricLieAlg d) {A : YMField n d} {U : Set (Vec n)}
    (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x) :
    (ymGramOp L A).SmoothOn U := by
  have hF_cd : ∀ m k, ∀ x ∈ U, ContDiffAt ℝ ∞ (fun y => ymCurvature L A y m k) x := fun m k x hx => by
    unfold ymCurvature
    exact ((pderiv_contDiffAt m (contDiffAt_pi.mp (hA x hx) k)).sub
      (pderiv_contDiffAt k (contDiffAt_pi.mp (hA x hx) m))).add
      (L.bracket_contDiffAt (contDiffAt_pi.mp (hA x hx) m) (contDiffAt_pi.mp (hA x hx) k))
  have hDF_cd : ∀ r m k, ∀ x ∈ U, ContDiffAt ℝ ∞ (fun y => ymCurvatureDeriv L A y r m k) x :=
    fun r m k x hx => by
      unfold ymCurvatureDeriv
      exact (pderiv_contDiffAt r (hF_cd m k x hx)).add
        (L.bracket_contDiffAt (contDiffAt_pi.mp (hA x hx) r) (hF_cd m k x hx))
  refine DiffOp2.smoothOn_add ?_ ?_
  · refine DiffOp2.smoothOn_sumFinset _ fun m _ => DiffOp2.smoothOn_sumFinset _ fun k _ => ?_
    refine DiffOp2.smoothOn_leftMul ?_ (ymCurvOp_smoothOn L hA m k)
    intro x hx b a
    exact contDiffAt_pi.mp (L.bracket_contDiffAt (hF_cd m k x hx) contDiffAt_const) a
  · refine DiffOp2.smoothOn_sumFinset _ fun r _ =>
      DiffOp2.smoothOn_sumFinset _ fun m _ => DiffOp2.smoothOn_sumFinset _ fun k _ => ?_
    refine DiffOp2.smoothOn_leftMul ?_ (ymCurvDerivOp_smoothOn L hA r m k)
    intro x hx b a
    exact contDiffAt_pi.mp (L.bracket_contDiffAt (hDF_cd r m k x hx) contDiffAt_const) a

lemma ymGramOp_apply (L : MetricLieAlg d) {A : YMField n d} {φ : YMGauge n d} {U : Set (Vec n)}
    (hU : IsOpen U) (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x) {x : Vec n} (hx : x ∈ U)
    (hφ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y) :
    (ymGramOp L A).apply (ymFlat (ymCovDeriv L A φ)) x = ymGram L A x *ᵥ φ x := by
  rw [ymGramOp, DiffOp2.apply_add]
  simp_rw [DiffOp2.apply_sumFinset, DiffOp2.apply_leftMul,
    ymCurvOp_apply L hU hA hx hφ, ymCurvDerivOp_apply L hU hA hx hφ, Matrix.mulVec_mulVec]
  funext a
  unfold ymGram
  simp only [Pi.add_apply, Finset.sum_apply, Matrix.add_mulVec, Matrix.sum_mulVec]

def ymLeftInv (L : MetricLieAlg d) (A : YMField n d) : DiffOp2 n (Fin n × Fin d) (Fin d) :=
  DiffOp2.leftMul (fun x => (ymGram L A x).det⁻¹ • (ymGram L A x).adjugate) (ymGramOp L A)

lemma ymGram_contDiffAt (L : MetricLieAlg d) {A : YMField n d} {U : Set (Vec n)}
    (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x) {x : Vec n} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (fun y (a b : Fin d) => ymGram L A y a b : Vec n → SMat d) x := by
  have hF_cd : ∀ m k, ContDiffAt ℝ ∞ (fun y => ymCurvature L A y m k) x := fun m k => by
    unfold ymCurvature
    exact ((pderiv_contDiffAt m (contDiffAt_pi.mp (hA x hx) k)).sub
      (pderiv_contDiffAt k (contDiffAt_pi.mp (hA x hx) m))).add
      (L.bracket_contDiffAt (contDiffAt_pi.mp (hA x hx) m) (contDiffAt_pi.mp (hA x hx) k))
  have hDF_cd : ∀ r m k, ContDiffAt ℝ ∞ (fun y => ymCurvatureDeriv L A y r m k) x := fun r m k => by
    unfold ymCurvatureDeriv
    exact (pderiv_contDiffAt r (hF_cd m k)).add
      (L.bracket_contDiffAt (contDiffAt_pi.mp (hA x hx) r) (hF_cd m k))
  refine contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => ?_
  unfold ymGram
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine (ContDiffAt.sum fun m _ => ContDiffAt.sum fun k _ => ContDiffAt.sum fun c _ => ?_).add
    (ContDiffAt.sum fun r _ => ContDiffAt.sum fun m _ => ContDiffAt.sum fun k _ =>
      ContDiffAt.sum fun c _ => ?_)
  · exact (contDiffAt_pi.mp (L.bracket_contDiffAt (hF_cd m k) contDiffAt_const) c).mul
      (contDiffAt_pi.mp (L.bracket_contDiffAt (hF_cd m k) contDiffAt_const) c)
  · exact (contDiffAt_pi.mp (L.bracket_contDiffAt (hDF_cd r m k) contDiffAt_const) c).mul
      (contDiffAt_pi.mp (L.bracket_contDiffAt (hDF_cd r m k) contDiffAt_const) c)

lemma ymLeftInv_smoothOn (L : MetricLieAlg d) {A : YMField n d} {U : Set (Vec n)}
    (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    (hirr : ∀ x ∈ U, YMInfinitesimallyIrreducible L A x) :
    (ymLeftInv L A).SmoothOn U := by
  refine DiffOp2.smoothOn_leftMul ?_ (ymGramOp_smoothOn L hA)
  intro x hx b a
  have hG : ContDiffAt ℝ ∞ (fun y (p q : Fin d) => ymGram L A y p q : Vec n → SMat d) x :=
    ymGram_contDiffAt L hA hx
  have hdet : ContDiffAt ℝ ∞ (fun y => (ymGram L A y).det) x :=
    contDiff_matrix_det.contDiffAt.comp x hG
  have hadj : ContDiffAt ℝ ∞ (fun y => (ymGram L A y).adjugate b a) x :=
    contDiffAt_pi.mp (contDiffAt_pi.mp (contDiff_matrix_adjugate.contDiffAt.comp x hG) b) a
  exact (hdet.inv (hirr x hx).ne').mul hadj

theorem ymLeftInv_apply (L : MetricLieAlg d) {A : YMField n d} {φ : YMGauge n d} {U : Set (Vec n)}
    (hU : IsOpen U) (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x) {x : Vec n} (hx : x ∈ U)
    (hirr : YMInfinitesimallyIrreducible L A x) (hφ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y) :
    (ymLeftInv L A).apply (ymFlat (ymCovDeriv L A φ)) x = φ x := by
  rw [ymLeftInv, DiffOp2.apply_leftMul, ymGramOp_apply L hU hA hx hφ,
    Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hirr.ne', one_smul]

theorem ymInfinitesimallyIrreducible_implies_irreducible (L : MetricLieAlg d) {A : YMField n d}
    {U : Set (Vec n)} (hU : IsOpen U) (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    (hirr : ∀ x ∈ U, YMInfinitesimallyIrreducible L A x) :
    YMIrreducibleOn L U A := by
  intro φ hφ hker x hx
  have hzero : ymFlat (ymCovDeriv L A φ) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    funext p
    simp [ymFlat, hker y hy p.1]
  have h1 := ymLeftInv_apply L hU hA hx (hirr x hx) (Eventually.of_forall fun _ => hφ.contDiffAt)
  rw [(ymLeftInv L A).apply_eq_zero_of_eventuallyEq_zero hzero] at h1
  exact h1.symm

def ymRightInv (L : MetricLieAlg d) (A : YMField n d) (ρ : YMGauge n d) : YMField n d :=
  ymUnflat ((ymLeftInv L A).adj.apply ρ)

lemma ymRightInv_contDiffAt (L : MetricLieAlg d) {A : YMField n d} {ρ : YMGauge n d}
    {U : Set (Vec n)} (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    (hirr : ∀ x ∈ U, YMInfinitesimallyIrreducible L A x)
    {x : Vec n} (hx : x ∈ U) (hρ : ContDiffAt ℝ ∞ ρ x) :
    ContDiffAt ℝ ∞ (ymRightInv L A ρ) x := by
  have hcd := DiffOp2.contDiffAt_apply hx (DiffOp2.adj_smoothOn (ymLeftInv_smoothOn L hA hirr)) hρ
  exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun a => contDiffAt_pi.mp hcd (i, a)

theorem ymRightInv_off (L : MetricLieAlg d) (A : YMField n d) {K : Set (Vec n)} (hK : IsClosed K)
    {ρ : YMGauge n d} (hρ : ∀ x ∉ K, ρ x = 0) :
    ∀ x ∉ K, ymRightInv L A ρ x = 0 := by
  intro x hx
  have h0 := (ymLeftInv L A).adj.apply_off_closed hK hρ x hx
  funext i a
  exact congrFun h0 (i, a)

lemma ymRightInv_contDiff_of_off (L : MetricLieAlg d) {A : YMField n d} {ρ : YMGauge n d}
    {U K : Set (Vec n)} (hK : IsClosed K) (hKU : K ⊆ U)
    (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x) (hirr : ∀ x ∈ U, YMInfinitesimallyIrreducible L A x)
    (hρ : ContDiff ℝ ∞ ρ) (hoff : ∀ x ∉ K, ρ x = 0) :
    ContDiff ℝ ∞ (ymRightInv L A ρ) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ K
  · exact ymRightInv_contDiffAt L hA hirr (hKU hx) hρ.contDiffAt
  · refine (contDiffAt_const (c := (0 : Fin n → Vec d))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    exact ymRightInv_off L A hK hoff y hy

theorem ymRightInv_solves (L : MetricLieAlg d) {A : YMField n d} {ρ : YMGauge n d}
    {U : Set (Vec n)} (hU : IsOpen U) (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    (hirr : ∀ x ∈ U, YMInfinitesimallyIrreducible L A x)
    (hρ : ∀ x ∈ U, ContDiffAt ℝ ∞ ρ x) :
    ∀ x ∈ U, ymGauss L A (ymRightInv L A ρ) x = ρ x := by
  have he_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (ymRightInv L A ρ) x := fun x hx =>
    ymRightInv_contDiffAt L hA hirr hx (hρ x hx)
  have hdiff_cont : ContinuousOn (fun x => ymGauss L A (ymRightInv L A ρ) x - ρ x) U := by
    intro x hx
    have hG_cd : ContDiffAt ℝ ∞ (ymGauss L A (ymRightInv L A ρ)) x := by
      unfold ymGauss
      exact (ContDiffAt.sum fun i _ =>
        (pderiv_contDiffAt i (contDiffAt_pi.mp (he_cd x hx) i)).add
          (L.bracket_contDiffAt (contDiffAt_pi.mp (hA x hx) i)
            (contDiffAt_pi.mp (he_cd x hx) i))).neg
    exact (hG_cd.sub (hρ x hx)).continuousAt.continuousWithinAt
  have hzero : ∀ x ∈ U, ymGauss L A (ymRightInv L A ρ) x - ρ x = 0 := by
    refine fundamental_lemma_vec hU hdiff_cont ?_
    intro φ hφ hcs hsupp
    have hD_cd : ContDiff ℝ ∞ (ymFlat (ymCovDeriv L A φ)) := by
      refine contDiff_iff_contDiffAt.mpr fun x => ?_
      by_cases hx : x ∈ U
      · refine ymFlat_contDiffAt (contDiffAt_pi.mpr fun i => ?_)
        exact (pderiv_contDiffAt i hφ.contDiffAt).add
          (L.bracket_contDiffAt (contDiffAt_pi.mp (hA x hx) i) hφ.contDiffAt)
      · have hnear : φ =ᶠ[𝓝 x] fun _ => (0 : Vec d) := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds
            (fun hm => hx (hsupp hm))] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hzero_f : ymFlat (ymCovDeriv L A φ) =ᶠ[𝓝 x] 0 := by
          filter_upwards [eventually_eventually_nhds.mpr hnear] with y hy
          funext p
          simp only [ymFlat, ymCovDeriv, Pi.zero_apply]
          rw [pderiv_congr p.1 hy, pderiv_const, hy.self_of_nhds, L.bracket_zero_right, add_zero]
          rfl
        exact contDiffAt_const.congr_of_eventuallyEq hzero_f
    have hD_cs : HasCompactSupport (ymFlat (ymCovDeriv L A φ)) :=
      HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
        by_contra hnot
        have hnear : φ =ᶠ[𝓝 x] fun _ => (0 : Vec d) := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        apply hx
        funext p
        simp only [ymFlat, ymCovDeriv, Pi.zero_apply]
        rw [pderiv_congr p.1 hnear, pderiv_const, hnear.self_of_nhds, L.bracket_zero_right, add_zero]
        rfl
    have hD_supp : tsupport (ymFlat (ymCovDeriv L A φ)) ⊆ U :=
      (closure_mono (s := Function.support (ymFlat (ymCovDeriv L A φ))) (t := tsupport φ) fun x hx => by
        by_contra hnot
        have hnear : φ =ᶠ[𝓝 x] fun _ => (0 : Vec d) := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        apply hx
        funext p
        simp only [ymFlat, ymCovDeriv, Pi.zero_apply]
        rw [pderiv_congr p.1 hnear, pderiv_const, hnear.self_of_nhds, L.bracket_zero_right, add_zero]
        rfl).trans (by rw [tsupport, closure_closure]; exact hsupp)
    have hpair1 : ∫ x : Vec n, euclInner (ymGauss L A (ymRightInv L A ρ) x) (φ x) =
        ∫ x : Vec n, ∑ p : Fin n × Fin d,
          ymFlat (ymCovDeriv L A φ) x p * (ymLeftInv L A).adj.apply ρ x p := by
      rw [ym_formal_adjoint_on L hU hA he_cd hφ hcs hsupp]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold euclInner ymRightInv ymUnflat ymFlat
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    have hpair2 := transpose_left_inverse_integral hU (ymLeftInv_smoothOn L hA hirr) hρ
      hD_cd hD_cs hD_supp hsupp fun x hx =>
        ymLeftInv_apply L hU hA hx (hirr x hx) (Eventually.of_forall fun _ => hφ.contDiffAt)
    have hInt_eq : ∫ x : Vec n, euclInner (ymGauss L A (ymRightInv L A ρ) x) (φ x) =
        ∫ x : Vec n, euclInner (ρ x) (φ x) := by
      rw [hpair1, hpair2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      unfold euclInner
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    have hsupp_a : ∀ a, tsupport (fun y => φ y a) ⊆ U := fun a =>
      (closure_mono (s := Function.support (fun y => φ y a)) (t := Function.support φ)
        fun y hy h0 => hy (congrFun h0 a)).trans hsupp
    have hint1 : Integrable (fun x => euclInner (ymGauss L A (ymRightInv L A ρ) x) (φ x)) volume := by
      have hG_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (ymGauss L A (ymRightInv L A ρ)) x := fun x hx => by
        unfold ymGauss
        exact (ContDiffAt.sum fun i _ =>
          (pderiv_contDiffAt i (contDiffAt_pi.mp (he_cd x hx) i)).add
            (L.bracket_contDiffAt (contDiffAt_pi.mp (hA x hx) i)
              (contDiffAt_pi.mp (he_cd x hx) i))).neg
      have hcd : ContDiff ℝ ∞ (fun x => euclInner (ymGauss L A (ymRightInv L A ρ) x) (φ x)) :=
        ContDiff.sum fun a _ =>
          contDiff_mul_of_tsupport_subset hU (fun x hx => contDiffAt_pi.mp (hG_cd x hx) a)
            (contDiff_pi.mp hφ a) (hsupp_a a)
      exact hcd.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
          by_contra hnot; exact hx (by simp [euclInner, image_eq_zero_of_notMem_tsupport hnot]))
    have hint2 : Integrable (fun x => euclInner (ρ x) (φ x)) volume := by
      have hcd : ContDiff ℝ ∞ (fun x => euclInner (ρ x) (φ x)) :=
        ContDiff.sum fun a _ =>
          contDiff_mul_of_tsupport_subset hU (fun x hx => contDiffAt_pi.mp (hρ x hx) a)
            (contDiff_pi.mp hφ a) (hsupp_a a)
      exact hcd.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
          by_contra hnot; exact hx (by simp [euclInner, image_eq_zero_of_notMem_tsupport hnot]))
    have hsplit : (fun x => euclInner (ymGauss L A (ymRightInv L A ρ) x - ρ x) (φ x)) =
        fun x => euclInner (ymGauss L A (ymRightInv L A ρ) x) (φ x) - euclInner (ρ x) (φ x) := by
      funext x
      simp only [euclInner, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [hsplit, integral_sub hint1 hint2, hInt_eq, sub_self]
  intro x hx
  exact sub_eq_zero.mp (hzero x hx)

theorem isOpen_ymInfinitesimallyIrreducible (L : MetricLieAlg d) {A : YMField n d}
    {U : Set (Vec n)} (hU : IsOpen U) (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x) :
    IsOpen { x ∈ U | YMInfinitesimallyIrreducible L A x } := by
  rw [isOpen_iff_mem_nhds]
  intro x ⟨hxU, hxIrr⟩
  have hdet_cont : ContinuousAt (fun y => (ymGram L A y).det) x :=
    (contDiff_matrix_det.contDiffAt.comp x (ymGram_contDiffAt L hA hxU)).continuousAt
  have h1 : ∀ᶠ y in 𝓝 x, 0 < (ymGram L A y).det := hdet_cont (isOpen_Ioi.mem_nhds hxIrr)
  filter_upwards [hU.mem_nhds hxU, h1] with y hyU hyIrr
  exact ⟨hyU, hyIrr⟩

lemma ymGram_det_pos_of_su2_ker {A : YMField n 3} {x : Vec n}
    (hker : ∀ w : Vec 3,
      (∀ i j, su2.bracket (ymCurvature su2 A x i j) w = 0) →
      (∀ k i j, su2.bracket (ymCurvatureDeriv su2 A x k i j) w = 0) → w = 0) :
    YMInfinitesimallyIrreducible su2 A x := by
  unfold YMInfinitesimallyIrreducible
  have hsym : IsSymm (ymGram su2 A x) := fun a b => by
    unfold ymGram
    have htr : (ymGram su2 A x)ᵀ = ymGram su2 A x := by
      unfold ymGram
      rw [Matrix.transpose_add, Matrix.transpose_sum, Matrix.transpose_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.transpose_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.transpose_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.transpose_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    exact congrFun (congrFun htr b) a
  have hpos : PosDef (ymGram su2 A x) := by
    intro w hw
    have hquad : ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
        ∑ a : Fin 3, ∑ b : Fin 3, w a * w b * (Mᵀ * M) a b = euclInner (M *ᵥ w) (M *ᵥ w) := fun M => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, euclInner, Matrix.mulVec, dotProduct]
      calc
        ∑ a, ∑ b, w a * w b * ∑ c, M c a * M c b
            = ∑ a, ∑ b, ∑ c, (M c a * w a) * (M c b * w b) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        _ = ∑ a, ∑ c, ∑ b, (M c a * w a) * (M c b * w b) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ c, ∑ a, ∑ b, (M c a * w a) * (M c b * w b) := Finset.sum_comm
        _ = ∑ c, (∑ a, M c a * w a) * (∑ b, M c b * w b) := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
    have hsum : ∑ a : Fin 3, ∑ b : Fin 3, w a * w b * ymGram su2 A x a b =
        (∑ i : Fin n, ∑ j : Fin n, euclInner (su2.bracket (ymCurvature su2 A x i j) w)
          (su2.bracket (ymCurvature su2 A x i j) w)) +
        (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          euclInner (su2.bracket (ymCurvatureDeriv su2 A x k i j) w)
            (su2.bracket (ymCurvatureDeriv su2 A x k i j) w)) := by
      unfold ymGram
      simp_rw [Matrix.add_apply, Matrix.sum_apply, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      congr 1
      · calc
          ∑ a, ∑ b, ∑ i, ∑ j, w a * w b * ((su2.adMat (ymCurvature su2 A x i j))ᵀ *
              su2.adMat (ymCurvature su2 A x i j)) a b
              = ∑ i, ∑ j, ∑ a, ∑ b, w a * w b * ((su2.adMat (ymCurvature su2 A x i j))ᵀ *
                  su2.adMat (ymCurvature su2 A x i j)) a b := by
                have h1 : ∀ a, ∑ b, ∑ i, ∑ j, w a * w b * ((su2.adMat (ymCurvature su2 A x i j))ᵀ *
                    su2.adMat (ymCurvature su2 A x i j)) a b =
                    ∑ i, ∑ j, ∑ b, w a * w b * ((su2.adMat (ymCurvature su2 A x i j))ᵀ *
                    su2.adMat (ymCurvature su2 A x i j)) a b := fun a => by
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
                simp_rw [h1]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                rw [hquad, su2.adMat_mulVec]
      · calc
          ∑ a, ∑ b, ∑ k, ∑ i, ∑ j, w a * w b * ((su2.adMat (ymCurvatureDeriv su2 A x k i j))ᵀ *
              su2.adMat (ymCurvatureDeriv su2 A x k i j)) a b
              = ∑ k, ∑ i, ∑ j, ∑ a, ∑ b, w a * w b * ((su2.adMat (ymCurvatureDeriv su2 A x k i j))ᵀ *
                  su2.adMat (ymCurvatureDeriv su2 A x k i j)) a b := by
                have h1 : ∀ a, ∑ b, ∑ k, ∑ i, ∑ j, w a * w b *
                    ((su2.adMat (ymCurvatureDeriv su2 A x k i j))ᵀ *
                      su2.adMat (ymCurvatureDeriv su2 A x k i j)) a b =
                    ∑ k, ∑ i, ∑ j, ∑ b, w a * w b *
                    ((su2.adMat (ymCurvatureDeriv su2 A x k i j))ᵀ *
                      su2.adMat (ymCurvatureDeriv su2 A x k i j)) a b := fun a => by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
                simp_rw [h1]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun j _ => by rw [hquad, su2.adMat_mulVec]
    rw [hsum]
    have hnn1 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        euclInner (su2.bracket (ymCurvature su2 A x i j) w)
          (su2.bracket (ymCurvature su2 A x i j) w) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => euclInner_self_nonneg _
    have hnn2 : 0 ≤ ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        euclInner (su2.bracket (ymCurvatureDeriv su2 A x k i j) w)
          (su2.bracket (ymCurvatureDeriv su2 A x k i j) w) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => euclInner_self_nonneg _
    by_contra hle
    have h0 : (∑ i : Fin n, ∑ j : Fin n,
          euclInner (su2.bracket (ymCurvature su2 A x i j) w)
            (su2.bracket (ymCurvature su2 A x i j) w)) +
        (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          euclInner (su2.bracket (ymCurvatureDeriv su2 A x k i j) w)
            (su2.bracket (ymCurvatureDeriv su2 A x k i j) w)) = 0 := by linarith
    have h01 : ∑ i : Fin n, ∑ j : Fin n,
        euclInner (su2.bracket (ymCurvature su2 A x i j) w)
          (su2.bracket (ymCurvature su2 A x i j) w) = 0 := by linarith
    have h02 : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        euclInner (su2.bracket (ymCurvatureDeriv su2 A x k i j) w)
          (su2.bracket (ymCurvatureDeriv su2 A x k i j) w) = 0 := by linarith
    have hker1 : ∀ i j, su2.bracket (ymCurvature su2 A x i j) w = 0 := fun i j => by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun _ _ => euclInner_self_nonneg _).mp h01 i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        euclInner_self_nonneg _).mp hi j (Finset.mem_univ j)
      exact euclInner_self_eq_zero.mp hj
    have hker2 : ∀ k i j, su2.bracket (ymCurvatureDeriv su2 A x k i j) w = 0 := fun k i j => by
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          euclInner_self_nonneg _).mp h02 k (Finset.mem_univ k)
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun _ _ => euclInner_self_nonneg _).mp hk i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        euclInner_self_nonneg _).mp hi j (Finset.mem_univ j)
      exact euclInner_self_eq_zero.mp hj
    exact hw (hker w hker1 hker2)
  exact det_pos_of_posDef hsym hpos

def su2Witness (hn : 2 ≤ n) : YMField n 3 := fun x i =>
  if i = ⟨1, by omega⟩ then
    ![x ⟨0, by omega⟩, (1 / 2 : ℝ) * (x ⟨0, by omega⟩) ^ 2, 0]
  else 0

lemma su2Witness_smooth (hn : 2 ≤ n) : ContDiff ℝ ∞ (su2Witness hn) := by
  refine contDiff_pi.mpr fun i => ?_
  unfold su2Witness
  split_ifs
  · refine contDiff_pi.mpr fun a => ?_
    fin_cases a
    · simpa using (contDiff_apply ℝ (fun _ : Fin n => ℝ) ⟨0, by omega⟩)
    · simpa using contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin n => ℝ) ⟨0, by omega⟩).pow 2)
    · simpa using contDiff_const
  · exact contDiff_const

theorem su2Witness_infinitesimallyIrreducible (hn : 2 ≤ n) (x : Vec n) :
    YMInfinitesimallyIrreducible su2 (su2Witness hn) x := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1]
  have hA0 : (fun y : Vec n => su2Witness hn y i0) = fun _ => (0 : Vec 3) := by
    funext y; simp [su2Witness, i0]
  have hF01 : ∀ y : Vec n, ymCurvature su2 (su2Witness hn) y i0 i1 = ![1, y i0, 0] := fun y => by
    unfold ymCurvature
    have h0 : su2Witness hn y i0 = 0 := congrFun hA0 y
    rw [hA0, h0, pderiv_const, su2.bracket_zero_left, sub_zero, add_zero]
    have hd1 : DifferentiableAt ℝ (fun z : Vec n => su2Witness hn z i1) y :=
      (contDiff_pi.mp (su2Witness_smooth hn) i1).contDiffAt.differentiableAt (by simp)
    funext a
    rw [← pderiv_pi_apply i0 a hd1]
    fin_cases a
    · change pderiv i0 (fun y => su2Witness hn y i1 0) y = 1
      have hfn : (fun z : Vec n => su2Witness hn z i1 0) = fun z => z i0 := by
        funext z; simp [su2Witness, i0, i1]
      rw [hfn]
      have hd : HasDerivAt (fun t : ℝ => (y + t • eVec i0) i0) 1 0 := by
        simpa [eVec, Pi.single_apply] using (hasDerivAt_const (0 : ℝ) (y i0)).fun_add (hasDerivAt_id (0 : ℝ))
      have hlin := hasDerivAt_pderiv_line (f := fun z : Vec n => z i0) (x := y) i0
        ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i0).contDiffAt (n := ∞) |>.differentiableAt (by simp))
      exact hlin.unique hd
    · change pderiv i0 (fun y => su2Witness hn y i1 1) y = y i0
      have hfn : (fun z : Vec n => su2Witness hn z i1 1) = fun z => (1 / 2 : ℝ) * (z i0) ^ 2 := by
        funext z; simp [su2Witness, i0, i1]
      rw [hfn]
      have hd_lin : HasDerivAt (fun t : ℝ => (y + t • eVec i0) i0) 1 0 := by
        simpa [eVec, Pi.single_apply] using (hasDerivAt_const (0 : ℝ) (y i0)).fun_add (hasDerivAt_id (0 : ℝ))
      have hd_sq : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * ((y + t • eVec i0) i0) ^ 2) (y i0) 0 := by
        have h := (hd_lin.pow 2).const_mul (1 / 2 : ℝ)
        simpa [eVec, Pi.single_apply] using h
      have hlin := hasDerivAt_pderiv_line (f := fun z : Vec n => (1 / 2 : ℝ) * (z i0) ^ 2) (x := y) i0
        ((contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i0).pow 2)).contDiffAt (n := ∞) |>.differentiableAt
          (by simp))
      exact hlin.unique hd_sq
    · change pderiv i0 (fun y => su2Witness hn y i1 2) y = 0
      have hfn : (fun z : Vec n => su2Witness hn z i1 2) = fun _ => (0 : ℝ) := by
        funext z; simp [su2Witness, i1]
      rw [hfn, pderiv_const]
  have hDF01 : ymCurvatureDeriv su2 (su2Witness hn) x i0 i0 i1 = ![0, 1, 0] := by
    unfold ymCurvatureDeriv
    have h0 : su2Witness hn x i0 = 0 := congrFun hA0 x
    rw [h0, su2.bracket_zero_left, add_zero]
    have hfn : (fun y : Vec n => ymCurvature su2 (su2Witness hn) y i0 i1) = fun y => ![1, y i0, 0] :=
      funext hF01
    rw [hfn]
    have hd : DifferentiableAt ℝ (fun y : Vec n => (![1, y i0, 0] : Vec 3)) x := by
      refine differentiableAt_pi.mpr fun a => ?_
      fin_cases a
      · simp
      · simpa using ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i0).contDiffAt (n := ∞) (x := x)).differentiableAt (by simp)
      · simp
    funext a
    rw [← pderiv_pi_apply i0 a hd]
    fin_cases a
    · dsimp only; simpa using pderiv_const i0 (1 : ℝ) x
    · dsimp only
      have hd1 : HasDerivAt (fun t : ℝ => (x + t • eVec i0) i0) 1 0 := by
        simpa [eVec, Pi.single_apply] using (hasDerivAt_const (0 : ℝ) (x i0)).fun_add (hasDerivAt_id (0 : ℝ))
      have hlin := hasDerivAt_pderiv_line (f := fun z : Vec n => z i0) (x := x) i0
        (((contDiff_apply ℝ (fun _ : Fin n => ℝ) i0).contDiffAt (n := ∞) (x := x)).differentiableAt (by simp))
      simpa using hlin.unique hd1
    · dsimp only; simpa using pderiv_const i0 (0 : ℝ) x
  refine ymGram_det_pos_of_su2_ker fun w hker1 hker2 => ?_
  have h1 := hker1 i0 i1
  have h2 := hker2 i0 i0 i1
  rw [hF01 x] at h1
  rw [hDF01] at h2
  have h10 := congrFun h1 0
  have h11 := congrFun h1 1
  have h12 := congrFun h1 2
  have h20 := congrFun h2 0
  have h22 := congrFun h2 2
  simp [su2, su2Bracket] at h10 h11 h12 h20 h22
  rw [h22, mul_zero, sub_zero] at h12
  funext a
  fin_cases a <;> simp [h22, h12, h20]

theorem su2_infinitesimallyIrreducible_dense (hn : 2 ≤ n) {A : YMField n 3} {x₀ : Vec n}
    (hA : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ ∞ A y) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : YMField n 3) (t : ℝ), ContDiff ℝ ∞ B ∧ 0 < t ∧ t < ε ∧
      YMInfinitesimallyIrreducible su2 (fun y => A y + t • B y) x₀ := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩

  let v_shift : Vec 3 := (2 : ℝ) • su2.bracket (A x₀ i0) ![1, 0, 0]
  let c : ℝ := if v_shift 1 = -1 then 2 else 1
  have hc_ne : c + v_shift 1 ≠ 0 := by
    dsimp only [c]
    split_ifs with h
    · linarith
    · intro h0; apply h; linarith

  let B : YMField n 3 := fun y i =>
    if i = i1 then
      ![y i0 - x₀ i0, (c / 2) * (y i0 - x₀ i0) ^ 2, 0]
    else 0
  have hB_cd : ContDiff ℝ ∞ B := by
    refine contDiff_pi.mpr fun i => ?_
    dsimp only [B]
    split_ifs
    · refine contDiff_pi.mpr fun a => ?_
      fin_cases a
      · simpa using (contDiff_apply ℝ (fun _ : Fin n => ℝ) i0).sub contDiff_const
      · simpa using contDiff_const.mul (((contDiff_apply ℝ (fun _ : Fin n => ℝ) i0).sub contDiff_const).pow 2)
      · simpa using contDiff_const
    · exact contDiff_const

  have hB_x0 : ∀ i, B x₀ i = 0 := fun i => by
    dsimp only [B]
    split_ifs
    · funext a; fin_cases a <;> simp
    · rfl
  have hB0 : ∀ y, B y i0 = 0 := fun y => by simp [B, i0, i1]
  have hB_br : ∀ y i j, su2.bracket (B y i) (B y j) = 0 := fun y i j => by
    by_cases hi : i = i1
    · by_cases hj : j = i1
      · subst hi hj; exact su2.bracket_self _
      · simp [B, hj, su2.bracket_zero_right]
    · simp [B, hi, su2.bracket_zero_left]

  have hF01_At : ∀ (t : ℝ) (y : Vec n), ContDiffAt ℝ ∞ A y →
      ymCurvature su2 (fun z => A z + t • B z) y i0 i1 =
      ymCurvature su2 A y i0 i1 +
      t • (![1, c * (y i0 - x₀ i0), 0] + su2.bracket (A y i0) (B y i1)) := fun t y hAy => by
    unfold ymCurvature
    have hBi0 : (fun z => A z i0 + t • B z i0) = fun z => A z i0 := by
      funext z; simp [hB0 z]
    have hdB1 : pderiv i0 (fun z => B z i1) y = ![1, c * (y i0 - x₀ i0), 0] := by
      have hd1 : DifferentiableAt ℝ (fun z : Vec n => B z i1) y :=
        (contDiff_pi.mp hB_cd i1).contDiffAt.differentiableAt (by simp)
      funext a
      rw [← pderiv_pi_apply i0 a hd1]
      fin_cases a
      · change pderiv i0 (fun z => B z i1 0) y = 1
        have hfn : (fun z : Vec n => B z i1 0) = fun z => z i0 - x₀ i0 := by
          funext z; simp [B]
        rw [hfn]
        have hd : HasDerivAt (fun s : ℝ => (y + s • eVec i0) i0 - x₀ i0) 1 0 := by
          simpa [eVec, Pi.single_apply] using
            ((hasDerivAt_const (0 : ℝ) (y i0)).fun_add (hasDerivAt_id (0 : ℝ))).sub_const (x₀ i0)
        have hlin := hasDerivAt_pderiv_line (f := fun z : Vec n => z i0 - x₀ i0) (x := y) i0
          (((contDiff_apply ℝ (fun _ : Fin n => ℝ) i0).sub contDiff_const).contDiffAt (n := ∞) |>.differentiableAt
            (by simp))
        exact hlin.unique hd
      · change pderiv i0 (fun z => B z i1 1) y = c * (y i0 - x₀ i0)
        have hfn : (fun z : Vec n => B z i1 1) = fun z => (c / 2) * (z i0 - x₀ i0) ^ 2 := by
          funext z; simp [B]
        rw [hfn]
        have hd_lin : HasDerivAt (fun s : ℝ => (y + s • eVec i0) i0 - x₀ i0) 1 0 := by
          simpa [eVec, Pi.single_apply] using
            ((hasDerivAt_const (0 : ℝ) (y i0)).fun_add (hasDerivAt_id (0 : ℝ))).sub_const (x₀ i0)
        have hd_sq : HasDerivAt (fun s : ℝ => (c / 2) * ((y + s • eVec i0) i0 - x₀ i0) ^ 2)
            (c * (y i0 - x₀ i0)) 0 := by
          have h := (hd_lin.pow 2).const_mul (c / 2)
          convert h using 1
          simp [eVec]; ring
        have hlin := hasDerivAt_pderiv_line (f := fun z : Vec n => (c / 2) * (z i0 - x₀ i0) ^ 2)
          (x := y) i0
          ((contDiff_const.mul (((contDiff_apply ℝ (fun _ : Fin n => ℝ) i0).sub contDiff_const).pow 2)).contDiffAt
            (n := ∞) |>.differentiableAt (by simp))
        exact hlin.unique hd_sq
      · change pderiv i0 (fun z => B z i1 2) y = 0
        have hfn : (fun z : Vec n => B z i1 2) = fun _ => (0 : ℝ) := by
          funext z; simp [B]
        rw [hfn, pderiv_const]
    have hBi1_d : pderiv i0 (fun z => A z i1 + t • B z i1) y =
        pderiv i0 (fun z => A z i1) y + t • ![1, c * (y i0 - x₀ i0), 0] := by
      rw [pderiv_add i0 ((contDiffAt_pi.mp hAy i1).differentiableAt (by simp))
            (((contDiff_pi.mp hB_cd i1).contDiffAt.const_smul t).differentiableAt (by simp)),
          pderiv_const_smul i0 t ((contDiff_pi.mp hB_cd i1).contDiffAt.differentiableAt (by simp)),
          hdB1]
    simp only [Pi.add_apply, Pi.smul_apply] at hBi0 hBi1_d ⊢
    rw [hBi0, hBi1_d, hB0 y, smul_zero, add_zero, su2.bracket_add_right, su2.bracket_smul_right,
      smul_add]
    abel

  have hF01_x0 : ∀ t : ℝ, ymCurvature su2 (fun z => A z + t • B z) x₀ i0 i1 =
      ymCurvature su2 A x₀ i0 i1 + t • ![1, 0, 0] := fun t => by
    rw [hF01_At t x₀ hA.self_of_nhds, hB_x0 i1, su2.bracket_zero_right, add_zero, sub_self, mul_zero]
  have hDF01_x0 : ∀ t : ℝ, ymCurvatureDeriv su2 (fun z => A z + t • B z) x₀ i0 i0 i1 =
      ymCurvatureDeriv su2 A x₀ i0 i0 i1 + t • (![0, c, 0] + v_shift) := fun t => by
    unfold ymCurvatureDeriv
    have hnear : (fun y => ymCurvature su2 (fun z => A z + t • B z) y i0 i1) =ᶠ[𝓝 x₀]
        fun y => ymCurvature su2 A y i0 i1 +
          t • (![1, c * (y i0 - x₀ i0), 0] + su2.bracket (A y i0) (B y i1)) :=
      hA.mono fun y hy => hF01_At t y hy
    rw [pderiv_congr i0 hnear]
    have hFA_cd : ContDiffAt ℝ ∞ (fun y => ymCurvature su2 A y i0 i1) x₀ := by
      unfold ymCurvature
      exact ((pderiv_contDiffAt i0 (contDiffAt_pi.mp hA.self_of_nhds i1)).sub
        (pderiv_contDiffAt i1 (contDiffAt_pi.mp hA.self_of_nhds i0))).add
        (su2.bracket_contDiffAt (contDiffAt_pi.mp hA.self_of_nhds i0)
          (contDiffAt_pi.mp hA.self_of_nhds i1))
    have hlin_cd : ContDiffAt ℝ ∞ (fun y : Vec n => (![1, c * (y i0 - x₀ i0), 0] : Vec 3)) x₀ := by
      refine contDiffAt_pi.mpr fun a => ?_
      fin_cases a
      · simpa using contDiffAt_const
      · simpa using contDiffAt_const.mul ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i0).contDiffAt.sub contDiffAt_const)
      · simpa using contDiffAt_const
    have hbr_cd : ContDiffAt ℝ ∞ (fun y => su2.bracket (A y i0) (B y i1)) x₀ :=
      su2.bracket_contDiffAt (contDiffAt_pi.mp hA.self_of_nhds i0) (contDiff_pi.mp hB_cd i1).contDiffAt
    rw [pderiv_add i0 (hFA_cd.differentiableAt (by simp))
          (((hlin_cd.add hbr_cd).const_smul t).differentiableAt (by simp)),
        pderiv_const_smul i0 t ((hlin_cd.add hbr_cd).differentiableAt (by simp)),
        pderiv_add i0 (hlin_cd.differentiableAt (by simp)) (hbr_cd.differentiableAt (by simp)),
        su2.pderiv_bracket i0 ((contDiffAt_pi.mp hA.self_of_nhds i0).differentiableAt (by simp))
          ((contDiff_pi.mp hB_cd i1).contDiffAt.differentiableAt (by simp))]
    have hd_lin : pderiv i0 (fun y : Vec n => (![1, c * (y i0 - x₀ i0), 0] : Vec 3)) x₀ = ![0, c, 0] := by
      funext a
      rw [← pderiv_pi_apply i0 a (hlin_cd.differentiableAt (by simp))]
      fin_cases a
      · dsimp only; simpa using pderiv_const i0 (1 : ℝ) x₀
      · dsimp only
        have hd1 : HasDerivAt (fun s : ℝ => c * ((x₀ + s • eVec i0) i0 - x₀ i0)) c 0 := by
          have h := (((hasDerivAt_const (0 : ℝ) (x₀ i0)).fun_add (hasDerivAt_id (0 : ℝ))).sub_const (x₀ i0)).const_mul c
          simpa [eVec, Pi.single_apply] using h
        have hlin := hasDerivAt_pderiv_line (f := fun z : Vec n => c * (z i0 - x₀ i0)) (x := x₀) i0
          ((contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i0).sub contDiff_const)).contDiffAt
            (n := ∞) |>.differentiableAt (by simp))
        simpa using hlin.unique hd1
      · dsimp only; simpa using pderiv_const i0 (0 : ℝ) x₀
    have hdB1_x0 : pderiv i0 (fun z => B z i1) x₀ = ![1, 0, 0] := by
      have hd1 : DifferentiableAt ℝ (fun z : Vec n => B z i1) x₀ :=
        (contDiff_pi.mp hB_cd i1).contDiffAt.differentiableAt (by simp)
      funext a
      rw [← pderiv_pi_apply i0 a hd1]
      fin_cases a
      · change pderiv i0 (fun z => B z i1 0) x₀ = 1
        have hfn : (fun z : Vec n => B z i1 0) = fun z => z i0 - x₀ i0 := by funext z; simp [B]
        rw [hfn]
        have hd : HasDerivAt (fun s : ℝ => (x₀ + s • eVec i0) i0 - x₀ i0) 1 0 := by
          simpa [eVec, Pi.single_apply] using
            ((hasDerivAt_const (0 : ℝ) (x₀ i0)).fun_add (hasDerivAt_id (0 : ℝ))).sub_const (x₀ i0)
        have hlin := hasDerivAt_pderiv_line (f := fun z : Vec n => z i0 - x₀ i0) (x := x₀) i0
          (((contDiff_apply ℝ (fun _ : Fin n => ℝ) i0).sub contDiff_const).contDiffAt (n := ∞) |>.differentiableAt
            (by simp))
        exact hlin.unique hd
      · change pderiv i0 (fun z => B z i1 1) x₀ = 0
        have hfn : (fun z : Vec n => B z i1 1) = fun z => (c / 2) * (z i0 - x₀ i0) ^ 2 := by funext z; simp [B]
        rw [hfn]
        have hd_lin : HasDerivAt (fun s : ℝ => (x₀ + s • eVec i0) i0 - x₀ i0) 1 0 := by
          simpa [eVec, Pi.single_apply] using
            ((hasDerivAt_const (0 : ℝ) (x₀ i0)).fun_add (hasDerivAt_id (0 : ℝ))).sub_const (x₀ i0)
        have hd_sq : HasDerivAt (fun s : ℝ => (c / 2) * ((x₀ + s • eVec i0) i0 - x₀ i0) ^ 2) 0 0 := by
          have h := (hd_lin.pow 2).const_mul (c / 2)
          convert h using 1
          simp [eVec]
        have hlin := hasDerivAt_pderiv_line (f := fun z : Vec n => (c / 2) * (z i0 - x₀ i0) ^ 2)
          (x := x₀) i0
          ((contDiff_const.mul (((contDiff_apply ℝ (fun _ : Fin n => ℝ) i0).sub contDiff_const).pow 2)).contDiffAt
            (n := ∞) |>.differentiableAt (by simp))
        exact hlin.unique hd_sq
      · change pderiv i0 (fun z => B z i1 2) x₀ = 0
        have hfn : (fun z : Vec n => B z i1 2) = fun _ => (0 : ℝ) := by funext z; simp [B]
        rw [hfn, pderiv_const]
    rw [hd_lin, hB_x0 i1, su2.bracket_zero_right, zero_add, hdB1_x0, hF01_x0 t]
    simp only [Pi.add_apply, Pi.smul_apply, hB0 x₀, smul_zero, add_zero]
    rw [su2.bracket_add_right, su2.bracket_smul_right]
    funext a
    simp only [v_shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

  let u₀ : Vec 3 := ymCurvature su2 A x₀ i0 i1
  let v₀ : Vec 3 := ymCurvatureDeriv su2 A x₀ i0 i0 i1
  let u₁ : Vec 3 := ![1, 0, 0]
  let v₁ : Vec 3 := ![0, c, 0] + v_shift
  let q : ℝ → ℝ := fun t => su2.bracket (u₀ + t • u₁) (v₀ + t • v₁) 2
  have hq_quad : ∀ t : ℝ, q t =
      (u₀ 0 * v₀ 1 - u₀ 1 * v₀ 0) +
      t * (u₀ 0 * v₁ 1 + u₁ 0 * v₀ 1 - u₀ 1 * v₁ 0 - u₁ 1 * v₀ 0) +
      t ^ 2 * (c + v_shift 1) := fun t => by
    simp only [q, su2, su2Bracket, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u₁, v₁, v_shift,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

  have hex : ∃ t : ℝ, 0 < t ∧ t < ε ∧ q t ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 := hall (ε / 4) (by linarith) (by linarith)
    have h2 := hall (ε / 2) (by linarith) (by linarith)
    have h3 := hall (3 * ε / 4) (by linarith) (by linarith)
    rw [hq_quad] at h1 h2 h3
    have hcomb : (ε / 4) ^ 2 * (c + v_shift 1) = 0 := by linarith
    have hε2 : (ε / 4) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    exact hc_ne ((mul_eq_zero.mp hcomb).resolve_left hε2)
  obtain ⟨t, ht0, htε, hqt⟩ := hex
  refine ⟨B, t, hB_cd, ht0, htε, ?_⟩
  refine ymGram_det_pos_of_su2_ker fun w hker1 hker2 => ?_
  have hw1 : su2.bracket (u₀ + t • u₁) w = 0 := by
    simpa only [u₀, u₁, hF01_x0 t] using hker1 i0 i1
  have hw2 : su2.bracket (v₀ + t • v₁) w = 0 := by
    simpa only [v₀, v₁, hDF01_x0 t] using hker2 i0 i0 i1

  have hcr : su2.bracket (su2.bracket (u₀ + t • u₁) (v₀ + t • v₁)) w = 0 := by
    have hj := su2.bracket_jacobi (u₀ + t • u₁) (v₀ + t • v₁) w
    rw [hw2, su2.bracket_zero_right, zero_add,
      su2.bracket_antisymm w (u₀ + t • u₁), su2.bracket_neg_right, hw1,
      su2.bracket_zero_right, neg_zero, zero_add, su2.bracket_antisymm] at hj
    exact neg_eq_zero.mp hj
  have hdot : euclInner (su2.bracket (u₀ + t • u₁) (v₀ + t • v₁)) w = 0 := by
    have had := su2.ad_invariant (u₀ + t • u₁) (v₀ + t • v₁) w
    rw [hw1] at had
    simp only [euclInner, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at had
    exact had

  let p : Vec 3 := su2.bracket (u₀ + t • u₁) (v₀ + t • v₁)
  have hp2 : p 2 ≠ 0 := hqt
  have hp_sq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 > 0 := by
    have : 0 < p 2 ^ 2 := sq_pos_of_ne_zero hp2
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have hcr_p : su2.bracket p w = 0 := hcr
  have hdot_p : euclInner p w = 0 := hdot
  have hc0 : p 1 * w 2 - p 2 * w 1 = 0 := congrFun hcr_p 0
  have hc1 : p 2 * w 0 - p 0 * w 2 = 0 := congrFun hcr_p 1
  have hc2 : p 0 * w 1 - p 1 * w 0 = 0 := congrFun hcr_p 2
  have hd0 : p 0 * w 0 + p 1 * w 1 + p 2 * w 2 = 0 := by
    simpa only [euclInner, Fin.sum_univ_three] using hdot_p

  have hlag : (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) =
      (p 0 * w 0 + p 1 * w 1 + p 2 * w 2) ^ 2 +
      (p 1 * w 2 - p 2 * w 1) ^ 2 +
      (p 2 * w 0 - p 0 * w 2) ^ 2 +
      (p 0 * w 1 - p 1 * w 0) ^ 2 := by ring
  have hzero_lag : (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) = 0 := by
    rw [hlag, hd0, hc0, hc1, hc2]; ring
  have hw_sq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 0 :=
    (mul_eq_zero.mp hzero_lag).resolve_left hp_sq.ne'
  funext a
  fin_cases a <;> simp <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]

end Gromov.Physics.YangMills
end
