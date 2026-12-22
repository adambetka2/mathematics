module

public import Gromov.Physics.YangMills.Prolonged.DiffOp3

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology
open Filter Topology Set MeasureTheory
open Gromov.Targets Gromov.Nash Gromov.Lifting Gromov.Physics Gromov.Physics.YangMills

namespace Gromov.Physics.YangMills.Prolonged

variable {n d : ℕ}

lemma ymCurvature_contDiffAt (L : MetricLieAlg d) {A : YMField n d} {x : Vec n}
    (hA : ContDiffAt ℝ ∞ A x) (m k : Fin n) :
    ContDiffAt ℝ ∞ (fun y => ymCurvature L A y m k) x := by
  unfold ymCurvature
  exact ((pderiv_contDiffAt m (contDiffAt_pi.mp hA k)).sub
    (pderiv_contDiffAt k (contDiffAt_pi.mp hA m))).add
    (L.bracket_contDiffAt (contDiffAt_pi.mp hA m) (contDiffAt_pi.mp hA k))

lemma ymCurvatureDeriv_contDiffAt (L : MetricLieAlg d) {A : YMField n d} {x : Vec n}
    (hA : ContDiffAt ℝ ∞ A x) (r m k : Fin n) :
    ContDiffAt ℝ ∞ (fun y => ymCurvatureDeriv L A y r m k) x := by
  unfold ymCurvatureDeriv
  exact (pderiv_contDiffAt r (ymCurvature_contDiffAt L hA m k)).add
    (L.bracket_contDiffAt (contDiffAt_pi.mp hA r) (ymCurvature_contDiffAt L hA m k))

lemma ymCurvatureDeriv2_contDiffAt (L : MetricLieAlg d) {A : YMField n d} {x : Vec n}
    (hA : ContDiffAt ℝ ∞ A x) (s r m k : Fin n) :
    ContDiffAt ℝ ∞ (fun y => ymCurvatureDeriv2 L A y s r m k) x := by
  unfold ymCurvatureDeriv2
  exact (pderiv_contDiffAt s (ymCurvatureDeriv_contDiffAt L hA r m k)).add
    (L.bracket_contDiffAt (contDiffAt_pi.mp hA s) (ymCurvatureDeriv_contDiffAt L hA r m k))

lemma ymCovDeriv_contDiffAt (L : MetricLieAlg d) {A : YMField n d} {φ : YMGauge n d} {x : Vec n}
    (hA : ContDiffAt ℝ ∞ A x) (hφ : ContDiffAt ℝ ∞ φ x) (i : Fin n) :
    ContDiffAt ℝ ∞ (fun y => ymCovDeriv L A φ y i) x := by
  unfold ymCovDeriv
  exact (pderiv_contDiffAt i hφ).add (L.bracket_contDiffAt (contDiffAt_pi.mp hA i) hφ)

lemma ymCovDeriv_add (L : MetricLieAlg d) {A : YMField n d} {X Y : YMGauge n d} {x : Vec n}
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) (i : Fin n) :
    ymCovDeriv L A (fun y => X y + Y y) x i = ymCovDeriv L A X x i + ymCovDeriv L A Y x i := by
  unfold ymCovDeriv
  rw [pderiv_add i hX hY, L.bracket_add_right]
  abel

lemma ymCovDeriv_sub (L : MetricLieAlg d) {A : YMField n d} {X Y : YMGauge n d} {x : Vec n}
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) (i : Fin n) :
    ymCovDeriv L A (fun y => X y - Y y) x i = ymCovDeriv L A X x i - ymCovDeriv L A Y x i := by
  unfold ymCovDeriv
  rw [pderiv_sub i hX hY, L.bracket_sub_right]
  abel

theorem ymCovDeriv_bracket_leibniz (L : MetricLieAlg d) {A : YMField n d} {X Y : YMGauge n d}
    {x : Vec n} (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) (s : Fin n) :
    ymCovDeriv L A (fun y => L.bracket (X y) (Y y)) x s =
      L.bracket (ymCovDeriv L A X x s) (Y x) + L.bracket (X x) (ymCovDeriv L A Y x s) := by
  unfold ymCovDeriv
  rw [L.pderiv_bracket s hX hY, L.bracket_add_left, L.bracket_add_right,
    L.bracket_leibniz (A x s) (X x) (Y x)]
  funext c
  simp only [Pi.add_apply]
  ring

theorem ymCovDeriv_comm (L : MetricLieAlg d) {A : YMField n d} {φ : YMGauge n d} {x : Vec n}
    (hA : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ A y) (hφ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y)
    (m k : Fin n) :
    ymCovDeriv L A (fun y => ymCovDeriv L A φ y k) x m -
      ymCovDeriv L A (fun y => ymCovDeriv L A φ y m) x k =
      L.bracket (ymCurvature L A x m k) (φ x) := by
  rw [ym_curv_bracket_identity L hA hφ m k]
  unfold ymCovDeriv
  abel

theorem ym_curvDeriv2_bracket_identity (L : MetricLieAlg d) {A : YMField n d} {φ : YMGauge n d}
    {x : Vec n} (hA : ContDiffAt ℝ ∞ A x) (hφ : ContDiffAt ℝ ∞ φ x) (s r m k : Fin n) :
    L.bracket (ymCurvatureDeriv2 L A x s r m k) (φ x) =
      pderiv s (fun y => L.bracket (ymCurvatureDeriv L A y r m k) (φ y)) x +
      L.bracket (A x s) (L.bracket (ymCurvatureDeriv L A x r m k) (φ x)) -
      L.bracket (ymCurvatureDeriv L A x r m k) (ymCovDeriv L A φ x s) := by
  have hDF_d : DifferentiableAt ℝ (fun y => ymCurvatureDeriv L A y r m k) x :=
    (ymCurvatureDeriv_contDiffAt L hA r m k).differentiableAt (by simp)
  have hleib := ymCovDeriv_bracket_leibniz L (A := A) hDF_d (hφ.differentiableAt (by simp)) s
  change ymCovDeriv L A (fun y => L.bracket (ymCurvatureDeriv L A y r m k) (φ y)) x s =
    L.bracket (ymCurvatureDeriv2 L A x s r m k) (φ x) +
      L.bracket (ymCurvatureDeriv L A x r m k) (ymCovDeriv L A φ x s) at hleib
  change pderiv s (fun y => L.bracket (ymCurvatureDeriv L A y r m k) (φ y)) x +
      L.bracket (A x s) (L.bracket (ymCurvatureDeriv L A x r m k) (φ x)) =
    L.bracket (ymCurvatureDeriv2 L A x s r m k) (φ x) +
      L.bracket (ymCurvatureDeriv L A x r m k) (ymCovDeriv L A φ x s) at hleib
  funext c
  have hc := congrFun hleib c
  simp only [Pi.add_apply, Pi.sub_apply] at hc ⊢
  linarith

theorem ym_curvDeriv2_expanded_identity (L : MetricLieAlg d) {A : YMField n d} {φ : YMGauge n d}
    {U : Set (Vec n)} (hU : IsOpen U) (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    {x : Vec n} (hx : x ∈ U) (hφ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y) (s r m k : Fin n) :
    let η : YMField n d := ymCovDeriv L A φ
    let B : Vec n → Vec d := fun y =>
      ymCovDeriv L A (fun z => η z k) y m - ymCovDeriv L A (fun z => η z m) y k
    L.bracket (ymCurvatureDeriv2 L A x s r m k) (φ x) =
      ymCovDeriv L A (fun y => ymCovDeriv L A B y r) x s -
      L.bracket (ymCurvatureDeriv L A x s m k) (η x r) -
      L.bracket (ymCurvature L A x m k) (ymCovDeriv L A (fun y => η y r) x s) -
      L.bracket (ymCurvatureDeriv L A x r m k) (η x s) := by
  intro η B
  have hA_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ A y := Filter.eventually_of_mem (hU.mem_nhds hx) hA
  have hB_near : B =ᶠ[𝓝 x] fun y => L.bracket (ymCurvature L A y m k) (φ y) := by
    filter_upwards [eventually_eventually_nhds.mpr hA_ev, eventually_eventually_nhds.mpr hφ] with y hAy hφy
    exact ymCovDeriv_comm L hAy hφy m k
  have hC_near : (fun y => L.bracket (ymCurvatureDeriv L A y r m k) (φ y)) =ᶠ[𝓝 x]
      fun y => ymCovDeriv L A B y r - L.bracket (ymCurvature L A y m k) (η y r) := by
    filter_upwards [eventually_eventually_nhds.mpr hA_ev, eventually_eventually_nhds.mpr hφ,
      eventually_eventually_nhds.mpr hB_near] with y hAy hφy hBy
    have hBy' : B =ᶠ[𝓝 y] fun z => L.bracket (ymCurvature L A z m k) (φ z) := hBy
    rw [ym_curvDeriv_bracket_identity L hAy hφy r m k]
    change pderiv r (fun z => L.bracket (ymCurvature L A z m k) (φ z)) y +
        L.bracket (A y r) (L.bracket (ymCurvature L A y m k) (φ y)) -
        L.bracket (ymCurvature L A y m k) (η y r) =
      pderiv r B y + L.bracket (A y r) (B y) - L.bracket (ymCurvature L A y m k) (η y r)
    rw [pderiv_congr r hBy'.symm, hBy'.self_of_nhds]
  have hB_cd : ContDiffAt ℝ ∞ B x :=
    (L.bracket_contDiffAt (ymCurvature_contDiffAt L (hA x hx) m k) hφ.self_of_nhds).congr_of_eventuallyEq hB_near
  have hDB_d : DifferentiableAt ℝ (fun y => ymCovDeriv L A B y r) x :=
    (ymCovDeriv_contDiffAt L (hA x hx) hB_cd r).differentiableAt (by simp)
  have hF_d : DifferentiableAt ℝ (fun y => ymCurvature L A y m k) x :=
    (ymCurvature_contDiffAt L (hA x hx) m k).differentiableAt (by simp)
  have hηr_d : DifferentiableAt ℝ (fun y => η y r) x :=
    (ymCovDeriv_contDiffAt L (hA x hx) hφ.self_of_nhds r).differentiableAt (by simp)
  have hFη_d : DifferentiableAt ℝ (fun y => L.bracket (ymCurvature L A y m k) (η y r)) x :=
    (L.bracket_contDiffAt (ymCurvature_contDiffAt L (hA x hx) m k)
      (ymCovDeriv_contDiffAt L (hA x hx) hφ.self_of_nhds r)).differentiableAt (by simp)
  have hrec := ym_curvDeriv2_bracket_identity L (hA x hx) hφ.self_of_nhds s r m k
  have hcovC : pderiv s (fun y => L.bracket (ymCurvatureDeriv L A y r m k) (φ y)) x +
      L.bracket (A x s) (L.bracket (ymCurvatureDeriv L A x r m k) (φ x)) =
      ymCovDeriv L A (fun y => ymCovDeriv L A B y r - L.bracket (ymCurvature L A y m k) (η y r)) x s := by
    have hCx : L.bracket (ymCurvatureDeriv L A x r m k) (φ x) =
        ymCovDeriv L A B x r - L.bracket (ymCurvature L A x m k) (η x r) := hC_near.self_of_nhds
    change _ = pderiv s (fun y => ymCovDeriv L A B y r - L.bracket (ymCurvature L A y m k) (η y r)) x +
      L.bracket (A x s) (ymCovDeriv L A B x r - L.bracket (ymCurvature L A x m k) (η x r))
    rw [pderiv_congr s hC_near, hCx]
  rw [hrec, hcovC, ymCovDeriv_sub L hDB_d hFη_d s, ymCovDeriv_bracket_leibniz L hF_d hηr_d s]
  change (ymCovDeriv L A (fun y => ymCovDeriv L A B y r) x s -
      (L.bracket (ymCurvatureDeriv L A x s m k) (η x r) +
       L.bracket (ymCurvature L A x m k) (ymCovDeriv L A (fun y => η y r) x s))) -
      L.bracket (ymCurvatureDeriv L A x r m k) (η x s) = _
  abel

lemma ymCurvDeriv2Op_smoothOn (L : MetricLieAlg d) {A : YMField n d} {U : Set (Vec n)}
    (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x) (s r m k : Fin n) :
    (ymCurvDeriv2Op L A s r m k).SmoothOn U := by
  have hadA : ∀ x ∈ U, ∀ b a, ContDiffAt ℝ ∞ (fun y => L.adMat (A y s) b a) x := fun x hx b a =>
    contDiffAt_pi.mp (L.bracket_contDiffAt (contDiffAt_pi.mp (hA x hx) s) contDiffAt_const) b
  have hadDF : ∀ x ∈ U, ∀ b a,
      ContDiffAt ℝ ∞ (fun y => L.adMat (ymCurvatureDeriv L A y r m k) b a) x := fun x hx b a =>
    contDiffAt_pi.mp (L.bracket_contDiffAt (ymCurvatureDeriv_contDiffAt L (hA x hx) r m k)
      contDiffAt_const) b
  exact DiffOp3.smoothOn_sub
    (DiffOp3.smoothOn_add
      (DiffOp3.smoothOn_pderivLeftOfDiffOp2 s (ymCurvDerivOp_smoothOn L hA r m k))
      (DiffOp3.smoothOn_leftMul hadA
        (DiffOp3.smoothOn_ofDiffOp2 (ymCurvDerivOp_smoothOn L hA r m k))))
    (DiffOp3.smoothOn_leftMul hadDF (DiffOp3.smoothOn_ofDiffOp2 (ymExtract_smoothOn s U)))

theorem ymCurvDeriv2Op_apply (L : MetricLieAlg d) {A : YMField n d} {φ : YMGauge n d}
    {U : Set (Vec n)} (hU : IsOpen U) (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    {x : Vec n} (hx : x ∈ U) (hφ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y) (s r m k : Fin n) :
    (ymCurvDeriv2Op L A s r m k).apply (ymFlat (ymCovDeriv L A φ)) x =
      L.adMat (ymCurvatureDeriv2 L A x s r m k) *ᵥ φ x := by
  have hD_cd : ContDiffAt ℝ ∞ (ymFlat (ymCovDeriv L A φ)) x :=
    ymFlat_contDiffAt (contDiffAt_pi.mpr fun j => ymCovDeriv_contDiffAt L (hA x hx) hφ.self_of_nhds j)
  rw [ymCurvDeriv2Op, DiffOp3.apply_sub, DiffOp3.apply_add,
    DiffOp3.apply_pderivLeftOfDiffOp2 hx (ymCurvDerivOp_smoothOn L hA r m k) hD_cd s,
    DiffOp3.apply_leftMul, DiffOp3.apply_ofDiffOp2,
    DiffOp3.apply_leftMul, DiffOp3.apply_ofDiffOp2,
    ymCurvDerivOp_apply L hU hA hx hφ r m k, ymExtract_apply]
  have hnear_df : (ymCurvDerivOp L A r m k).apply (ymFlat (ymCovDeriv L A φ)) =ᶠ[𝓝 x]
      fun y => L.bracket (ymCurvatureDeriv L A y r m k) (φ y) := by
    filter_upwards [hU.mem_nhds hx, eventually_eventually_nhds.mpr hφ] with y hy hφy
    rw [ymCurvDerivOp_apply L hU hA hy hφy r m k, L.adMat_mulVec]
  rw [pderiv_congr s hnear_df, L.adMat_mulVec, L.adMat_mulVec, L.adMat_mulVec, L.adMat_mulVec,
    ym_curvDeriv2_bracket_identity L (hA x hx) hφ.self_of_nhds s r m k]

lemma ymGram2Op_smoothOn (L : MetricLieAlg d) {A : YMField n d} {U : Set (Vec n)}
    (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x) :
    (ymGram2Op L A).SmoothOn U := by
  refine DiffOp3.smoothOn_add (DiffOp3.smoothOn_ofDiffOp2 (ymGramOp_smoothOn L hA)) ?_
  refine DiffOp3.smoothOn_sumFinset _ fun s _ =>
    DiffOp3.smoothOn_sumFinset _ fun r _ =>
      DiffOp3.smoothOn_sumFinset _ fun m _ =>
        DiffOp3.smoothOn_sumFinset _ fun k _ => ?_
  refine DiffOp3.smoothOn_leftMul ?_ (ymCurvDeriv2Op_smoothOn L hA s r m k)
  intro x hx b a
  exact contDiffAt_pi.mp
    (L.bracket_contDiffAt (ymCurvatureDeriv2_contDiffAt L (hA x hx) s r m k) contDiffAt_const) a

theorem ymGram2Op_apply (L : MetricLieAlg d) {A : YMField n d} {φ : YMGauge n d}
    {U : Set (Vec n)} (hU : IsOpen U) (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    {x : Vec n} (hx : x ∈ U) (hφ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y) :
    (ymGram2Op L A).apply (ymFlat (ymCovDeriv L A φ)) x = ymGram2 L A x *ᵥ φ x := by
  rw [ymGram2Op, DiffOp3.apply_add, DiffOp3.apply_ofDiffOp2, ymGramOp_apply L hU hA hx hφ]
  simp_rw [DiffOp3.apply_sumFinset, DiffOp3.apply_leftMul,
    ymCurvDeriv2Op_apply L hU hA hx hφ, Matrix.mulVec_mulVec]
  funext a
  unfold ymGram2
  simp only [Pi.add_apply, Finset.sum_apply, Matrix.add_mulVec, Matrix.sum_mulVec]

theorem targetInhomogeneousIdentity_proved : TargetInhomogeneousIdentity := by
  intro n d L U hU A φ hA x hx hφ
  exact ⟨fun s r m k => ym_curvDeriv2_bracket_identity L (hA x hx) hφ.self_of_nhds s r m k,
    fun s r m k => ym_curvDeriv2_expanded_identity L hU hA hx hφ s r m k,
    fun s r m k => ymCurvDeriv2Op_apply L hU hA hx hφ s r m k,
    ymGram2Op_apply L hU hA hx hφ⟩

lemma quad_transpose_mul_self (M : Matrix (Fin d) (Fin d) ℝ) (w : Vec d) :
    ∑ a : Fin d, ∑ b : Fin d, w a * w b * (Mᵀ * M) a b = euclInner (M *ᵥ w) (M *ᵥ w) := by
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

private lemma gram_term_symm (M : Matrix (Fin d) (Fin d) ℝ) : IsSymm (Mᵀ * M) := fun a b => by
  have htr : (Mᵀ * M)ᵀ = Mᵀ * M := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  exact congrFun (congrFun htr b) a

lemma ymGram_symm (L : MetricLieAlg d) (A : YMField n d) (x : Vec n) :
    IsSymm (ymGram L A x) := fun a b => by
  unfold ymGram
  simp only [Matrix.add_apply, Matrix.sum_apply]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => gram_term_symm _ a b
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => gram_term_symm _ a b

lemma ymGram2_symm (L : MetricLieAlg d) (A : YMField n d) (x : Vec n) :
    IsSymm (ymGram2 L A x) := fun a b => by
  unfold ymGram2
  simp only [Matrix.add_apply, Matrix.sum_apply]
  rw [ymGram_symm L A x a b]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => gram_term_symm _ a b

lemma ymGram_quad (L : MetricLieAlg d) (A : YMField n d) (x : Vec n) (w : Vec d) :
    ∑ a : Fin d, ∑ b : Fin d, w a * w b * ymGram L A x a b =
      (∑ i : Fin n, ∑ j : Fin n,
        euclInner (L.bracket (ymCurvature L A x i j) w) (L.bracket (ymCurvature L A x i j) w)) +
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        euclInner (L.bracket (ymCurvatureDeriv L A x k i j) w)
          (L.bracket (ymCurvatureDeriv L A x k i j) w)) := by
  unfold ymGram
  simp only [Matrix.add_apply, Matrix.sum_apply, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  · calc
      ∑ a, ∑ b, ∑ i, ∑ j, w a * w b *
          ((L.adMat (ymCurvature L A x i j))ᵀ * L.adMat (ymCurvature L A x i j)) a b
          = ∑ a, ∑ i, ∑ b, ∑ j, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ b, ∑ j, _ := Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ j, ∑ b, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ a, ∑ b, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [quad_transpose_mul_self, L.adMat_mulVec]
  · calc
      ∑ a, ∑ b, ∑ k, ∑ i, ∑ j, w a * w b *
          ((L.adMat (ymCurvatureDeriv L A x k i j))ᵀ * L.adMat (ymCurvatureDeriv L A x k i j)) a b
          = ∑ a, ∑ k, ∑ b, ∑ i, ∑ j, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k, ∑ a, ∑ b, ∑ i, ∑ j, _ := Finset.sum_comm
      _ = ∑ k, ∑ a, ∑ i, ∑ b, ∑ j, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ a, ∑ b, ∑ j, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ a, ∑ j, ∑ b, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, ∑ a, ∑ b, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by rw [quad_transpose_mul_self, L.adMat_mulVec]

lemma ymGram2_quad (L : MetricLieAlg d) (A : YMField n d) (x : Vec n) (w : Vec d) :
    ∑ a : Fin d, ∑ b : Fin d, w a * w b * ymGram2 L A x a b =
      (∑ a : Fin d, ∑ b : Fin d, w a * w b * ymGram L A x a b) +
      (∑ s : Fin n, ∑ r : Fin n, ∑ m : Fin n, ∑ k : Fin n,
        euclInner (L.bracket (ymCurvatureDeriv2 L A x s r m k) w)
          (L.bracket (ymCurvatureDeriv2 L A x s r m k) w)) := by
  unfold ymGram2
  simp only [Matrix.add_apply, Matrix.sum_apply, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  calc
    ∑ a, ∑ b, ∑ s, ∑ r, ∑ m, ∑ k, w a * w b *
        ((L.adMat (ymCurvatureDeriv2 L A x s r m k))ᵀ *
          L.adMat (ymCurvatureDeriv2 L A x s r m k)) a b
        = ∑ a, ∑ s, ∑ b, ∑ r, ∑ m, ∑ k, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s, ∑ a, ∑ b, ∑ r, ∑ m, ∑ k, _ := Finset.sum_comm
    _ = ∑ s, ∑ a, ∑ r, ∑ b, ∑ m, ∑ k, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s, ∑ r, ∑ a, ∑ b, ∑ m, ∑ k, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s, ∑ r, ∑ a, ∑ m, ∑ b, ∑ k, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s, ∑ r, ∑ m, ∑ a, ∑ b, ∑ k, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s, ∑ r, ∑ m, ∑ a, ∑ k, ∑ b, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s, ∑ r, ∑ m, ∑ k, ∑ a, ∑ b, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by
            rw [quad_transpose_mul_self, L.adMat_mulVec]

lemma ymGram_posSemidef (L : MetricLieAlg d) (A : YMField n d) (x : Vec n) (w : Vec d) :
    0 ≤ ∑ a : Fin d, ∑ b : Fin d, w a * w b * ymGram L A x a b := by
  rw [ymGram_quad]
  exact add_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => euclInner_self_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      euclInner_self_nonneg _)

lemma ymGram2_posSemidef (L : MetricLieAlg d) (A : YMField n d) (x : Vec n) (w : Vec d) :
    0 ≤ ∑ a : Fin d, ∑ b : Fin d, w a * w b * ymGram2 L A x a b := by
  rw [ymGram2_quad]
  exact add_nonneg (ymGram_posSemidef L A x w)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => euclInner_self_nonneg _)

theorem ymGram2_det_pos_of_ker (L : MetricLieAlg d) {A : YMField n d} {x : Vec n}
    (hker : ∀ w : Vec d,
      (∀ m k, L.bracket (ymCurvature L A x m k) w = 0) →
      (∀ r m k, L.bracket (ymCurvatureDeriv L A x r m k) w = 0) →
      (∀ s r m k, L.bracket (ymCurvatureDeriv2 L A x s r m k) w = 0) → w = 0) :
    YMProlongedIrreducible L A x := by
  have hpd : PosDef (ymGram2 L A x) := by
    intro w hw
    rw [ymGram2_quad, ymGram_quad]
    have hnn1 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        euclInner (L.bracket (ymCurvature L A x i j) w) (L.bracket (ymCurvature L A x i j) w) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => euclInner_self_nonneg _
    have hnn2 : 0 ≤ ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        euclInner (L.bracket (ymCurvatureDeriv L A x k i j) w)
          (L.bracket (ymCurvatureDeriv L A x k i j) w) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        euclInner_self_nonneg _
    have hnn3 : 0 ≤ ∑ s : Fin n, ∑ r : Fin n, ∑ m : Fin n, ∑ k : Fin n,
        euclInner (L.bracket (ymCurvatureDeriv2 L A x s r m k) w)
          (L.bracket (ymCurvatureDeriv2 L A x s r m k) w) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => euclInner_self_nonneg _
    by_contra hle
    have h01 : ∑ i : Fin n, ∑ j : Fin n,
        euclInner (L.bracket (ymCurvature L A x i j) w) (L.bracket (ymCurvature L A x i j) w) = 0 := by
      linarith
    have h02 : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        euclInner (L.bracket (ymCurvatureDeriv L A x k i j) w)
          (L.bracket (ymCurvatureDeriv L A x k i j) w) = 0 := by linarith
    have h03 : ∑ s : Fin n, ∑ r : Fin n, ∑ m : Fin n, ∑ k : Fin n,
        euclInner (L.bracket (ymCurvatureDeriv2 L A x s r m k) w)
          (L.bracket (ymCurvatureDeriv2 L A x s r m k) w) = 0 := by linarith
    have hk1 : ∀ m k, L.bracket (ymCurvature L A x m k) w = 0 := fun m k => by
      have hm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => euclInner_self_nonneg _).mp h01 m (Finset.mem_univ m)
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        euclInner_self_nonneg _).mp hm k (Finset.mem_univ k)
      exact euclInner_self_eq_zero.mp hk
    have hk2 : ∀ r m k, L.bracket (ymCurvatureDeriv L A x r m k) w = 0 := fun r m k => by
      have hr := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          euclInner_self_nonneg _).mp h02 r (Finset.mem_univ r)
      have hm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => euclInner_self_nonneg _).mp hr m (Finset.mem_univ m)
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        euclInner_self_nonneg _).mp hm k (Finset.mem_univ k)
      exact euclInner_self_eq_zero.mp hk
    have hk3 : ∀ s r m k, L.bracket (ymCurvatureDeriv2 L A x s r m k) w = 0 := fun s r m k => by
      have hs := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          euclInner_self_nonneg _).mp h03 s (Finset.mem_univ s)
      have hr := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          euclInner_self_nonneg _).mp hs r (Finset.mem_univ r)
      have hm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => euclInner_self_nonneg _).mp hr m (Finset.mem_univ m)
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        euclInner_self_nonneg _).mp hm k (Finset.mem_univ k)
      exact euclInner_self_eq_zero.mp hk
    exact hw (hker w hk1 hk2 hk3)
  exact ⟨det_pos_of_posDef (ymGram2_symm L A x) hpd⟩

theorem ymGram2_det_eq_zero_of_ker (L : MetricLieAlg d) {A : YMField n d} {x : Vec n}
    {w : Vec d} (hw : w ≠ 0)
    (hk1 : ∀ m k, L.bracket (ymCurvature L A x m k) w = 0)
    (hk2 : ∀ r m k, L.bracket (ymCurvatureDeriv L A x r m k) w = 0)
    (hk3 : ∀ s r m k, L.bracket (ymCurvatureDeriv2 L A x s r m k) w = 0) :
    ymGram2 L A x *ᵥ w = 0 ∧ (ymGram2 L A x).det = 0 ∧ ¬ YMProlongedIrreducible L A x := by
  have hmul : ymGram2 L A x *ᵥ w = 0 := by
    unfold ymGram2 ymGram
    simp only [Matrix.add_mulVec, Matrix.sum_mulVec, ← Matrix.mulVec_mulVec, L.adMat_mulVec]
    have h1 : ∑ i : Fin n, ∑ j : Fin n,
        (L.adMat (ymCurvature L A x i j))ᵀ *ᵥ L.bracket (ymCurvature L A x i j) w = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        rw [hk1 i j, Matrix.mulVec_zero]
    have h2 : ∑ r : Fin n, ∑ m : Fin n, ∑ k : Fin n,
        (L.adMat (ymCurvatureDeriv L A x r m k))ᵀ *ᵥ L.bracket (ymCurvatureDeriv L A x r m k) w = 0 :=
      Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun k _ => by
        rw [hk2 r m k, Matrix.mulVec_zero]
    have h3 : ∑ s : Fin n, ∑ r : Fin n, ∑ m : Fin n, ∑ k : Fin n,
        (L.adMat (ymCurvatureDeriv2 L A x s r m k))ᵀ *ᵥ
          L.bracket (ymCurvatureDeriv2 L A x s r m k) w = 0 :=
      Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun r _ =>
        Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun k _ => by
          rw [hk3 s r m k, Matrix.mulVec_zero]
    rw [h1, h2, h3, add_zero, add_zero]
  have hdet : (ymGram2 L A x).det = 0 := by
    by_contra hne
    have hinv : ((ymGram2 L A x).det⁻¹ • (ymGram2 L A x).adjugate) * ymGram2 L A x = 1 := by
      rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hne, one_smul]
    have hw0 : w = 0 := by
      calc w = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ w := (Matrix.one_mulVec w).symm
        _ = (((ymGram2 L A x).det⁻¹ • (ymGram2 L A x).adjugate) * ymGram2 L A x) *ᵥ w := by rw [hinv]
        _ = ((ymGram2 L A x).det⁻¹ • (ymGram2 L A x).adjugate) *ᵥ (ymGram2 L A x *ᵥ w) :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmul, Matrix.mulVec_zero]
    exact hw hw0
  exact ⟨hmul, hdet, fun h => by linarith [h.det_pos]⟩

theorem ymInfinitesimallyIrreducible_implies_prolonged (L : MetricLieAlg d) {A : YMField n d}
    {x : Vec n} (hirr : YMInfinitesimallyIrreducible L A x) :
    YMProlongedIrreducible L A x := by
  refine ymGram2_det_pos_of_ker L fun w hk1 hk2 _ => ?_
  have hmul : ymGram L A x *ᵥ w = 0 := by
    unfold ymGram
    simp only [Matrix.add_mulVec, Matrix.sum_mulVec, ← Matrix.mulVec_mulVec, L.adMat_mulVec]
    have h1 : ∑ i : Fin n, ∑ j : Fin n,
        (L.adMat (ymCurvature L A x i j))ᵀ *ᵥ L.bracket (ymCurvature L A x i j) w = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        rw [hk1 i j, Matrix.mulVec_zero]
    have h2 : ∑ r : Fin n, ∑ m : Fin n, ∑ k : Fin n,
        (L.adMat (ymCurvatureDeriv L A x r m k))ᵀ *ᵥ L.bracket (ymCurvatureDeriv L A x r m k) w = 0 :=
      Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun k _ => by
        rw [hk2 r m k, Matrix.mulVec_zero]
    rw [h1, h2, add_zero]
  have hdet : (ymGram L A x).det ≠ 0 := hirr.ne'
  have hinv : ((ymGram L A x).det⁻¹ • (ymGram L A x).adjugate) * ymGram L A x = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  calc w = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ w := (Matrix.one_mulVec w).symm
    _ = (((ymGram L A x).det⁻¹ • (ymGram L A x).adjugate) * ymGram L A x) *ᵥ w := by rw [hinv]
    _ = ((ymGram L A x).det⁻¹ • (ymGram L A x).adjugate) *ᵥ (ymGram L A x *ᵥ w) :=
          (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hmul, Matrix.mulVec_zero]

lemma ymGram2_contDiffAt (L : MetricLieAlg d) {A : YMField n d} {U : Set (Vec n)}
    (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x) {x : Vec n} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (fun y (a b : Fin d) => ymGram2 L A y a b : Vec n → SMat d) x := by
  have h1 := ymGram_contDiffAt L hA hx
  refine contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => ?_
  unfold ymGram2
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine (contDiffAt_pi.mp (contDiffAt_pi.mp h1 a) b).add ?_
  refine ContDiffAt.sum fun s _ => ContDiffAt.sum fun r _ =>
    ContDiffAt.sum fun m _ => ContDiffAt.sum fun k _ => ContDiffAt.sum fun c _ => ?_
  have hD2 := ymCurvatureDeriv2_contDiffAt L (hA x hx) s r m k
  exact (contDiffAt_pi.mp (L.bracket_contDiffAt hD2 contDiffAt_const) c).mul
    (contDiffAt_pi.mp (L.bracket_contDiffAt hD2 contDiffAt_const) c)

lemma matInv_entry_contDiffAt {M : Vec n → Matrix (Fin d) (Fin d) ℝ} {x : Vec n}
    (hM : ContDiffAt ℝ ∞ (fun y (p q : Fin d) => M y p q : Vec n → SMat d) x)
    (hdet : (M x).det ≠ 0) (b a : Fin d) :
    ContDiffAt ℝ ∞ (fun y => ((M y).det⁻¹ • (M y).adjugate) b a) x := by
  have hdet_cd : ContDiffAt ℝ ∞ (fun y => (M y).det) x :=
    contDiff_matrix_det.contDiffAt.comp x hM
  have hadj_cd : ContDiffAt ℝ ∞ (fun y => (M y).adjugate b a) x :=
    contDiffAt_pi.mp (contDiffAt_pi.mp (contDiff_matrix_adjugate.contDiffAt.comp x hM) b) a
  exact (hdet_cd.inv hdet).mul hadj_cd

theorem isOpen_ymProlongedIrreducible (L : MetricLieAlg d) {A : YMField n d}
    {U : Set (Vec n)} (hU : IsOpen U) (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x) :
    IsOpen { x ∈ U | YMProlongedIrreducible L A x } := by
  rw [isOpen_iff_mem_nhds]
  intro x ⟨hxU, hxIrr⟩
  have hdet_cont : ContinuousAt (fun y => (ymGram2 L A y).det) x :=
    (contDiff_matrix_det.contDiffAt.comp x (ymGram2_contDiffAt L hA hxU)).continuousAt
  have h1 : ∀ᶠ y in 𝓝 x, 0 < (ymGram2 L A y).det := hdet_cont (isOpen_Ioi.mem_nhds hxIrr.det_pos)
  filter_upwards [hU.mem_nhds hxU, h1] with y hyU hyIrr
  exact ⟨hyU, ⟨hyIrr⟩⟩

lemma ymLeftInv2_smoothOn (L : MetricLieAlg d) {A : YMField n d} {U : Set (Vec n)}
    (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    (hirr : ∀ x ∈ U, YMProlongedIrreducible L A x) :
    (ymLeftInv2 L A).SmoothOn U :=
  DiffOp3.smoothOn_leftMul
    (fun x hx b a => matInv_entry_contDiffAt (ymGram2_contDiffAt L hA hx) (hirr x hx).det_pos.ne' b a)
    (ymGram2Op_smoothOn L hA)

theorem ymLeftInv2_apply (L : MetricLieAlg d) {A : YMField n d} {φ : YMGauge n d}
    {U : Set (Vec n)} (hU : IsOpen U) (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    {x : Vec n} (hx : x ∈ U) (hirr : YMProlongedIrreducible L A x)
    (hφ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y) :
    (ymLeftInv2 L A).apply (ymFlat (ymCovDeriv L A φ)) x = φ x := by
  rw [ymLeftInv2, DiffOp3.apply_leftMul, ymGram2Op_apply L hU hA hx hφ,
    Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hirr.det_pos.ne', one_smul]

theorem ymProlongedIrreducible_implies_irreducible (L : MetricLieAlg d) {A : YMField n d}
    {U : Set (Vec n)} (hU : IsOpen U) (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    (hirr : ∀ x ∈ U, YMProlongedIrreducible L A x) :
    YMIrreducibleOn L U A := by
  intro φ hφ hker x hx
  have hzero : ymFlat (ymCovDeriv L A φ) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    funext p
    simp [ymFlat, hker y hy p.1]
  have h1 := ymLeftInv2_apply L hU hA hx (hirr x hx) (Eventually.of_forall fun _ => hφ.contDiffAt)
  rw [(ymLeftInv2 L A).apply_eq_zero_of_eventuallyEq_zero hzero] at h1
  exact h1.symm

lemma ymRightInv2_contDiffAt (L : MetricLieAlg d) {A : YMField n d} {ρ : YMGauge n d}
    {U : Set (Vec n)} (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    (hirr : ∀ x ∈ U, YMProlongedIrreducible L A x)
    {x : Vec n} (hx : x ∈ U) (hρ : ContDiffAt ℝ ∞ ρ x) :
    ContDiffAt ℝ ∞ (ymRightInv2 L A ρ) x := by
  have hcd := DiffOp3.contDiffAt_apply hx (DiffOp3.adj_smoothOn (ymLeftInv2_smoothOn L hA hirr)) hρ
  exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun a => contDiffAt_pi.mp hcd (i, a)

theorem ymRightInv2_off (L : MetricLieAlg d) (A : YMField n d) {K : Set (Vec n)} (hK : IsClosed K)
    {ρ : YMGauge n d} (hρ : Off K ρ) :
    Off K (ymRightInv2 L A ρ) := by
  intro x hx
  have h0 := (ymLeftInv2 L A).adj.apply_off_closed hK hρ x hx
  funext i a
  exact congrFun h0 (i, a)

lemma ymRightInv2_contDiff_of_off (L : MetricLieAlg d) {A : YMField n d} {ρ : YMGauge n d}
    {U K : Set (Vec n)} (hK : IsClosed K) (hKU : K ⊆ U)
    (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x) (hirr : ∀ x ∈ U, YMProlongedIrreducible L A x)
    (hρ : ContDiff ℝ ∞ ρ) (hoff : Off K ρ) :
    ContDiff ℝ ∞ (ymRightInv2 L A ρ) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ K
  · exact ymRightInv2_contDiffAt L hA hirr (hKU hx) hρ.contDiffAt
  · refine (contDiffAt_const (c := (0 : Fin n → Vec d))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    exact ymRightInv2_off L A hK hoff y hy

theorem ymRightInv2_congr_jet3 (L : MetricLieAlg d) (A : YMField n d)
    {ρ ρ' : YMGauge n d} {x : Vec n}
    (hρ : ContDiffAt ℝ ∞ ρ x) (hρ' : ContDiffAt ℝ ∞ ρ' x) (hjet : jet 3 ρ x = jet 3 ρ' x) :
    ymRightInv2 L A ρ x = ymRightInv2 L A ρ' x := by
  have heq := (ymLeftInv2 L A).adj.apply_congr_jet3 hρ hρ' hjet
  funext i a
  exact congrFun heq (i, a)

theorem ymRightInv2_solves (L : MetricLieAlg d) {A : YMField n d} {ρ : YMGauge n d}
    {U : Set (Vec n)} (hU : IsOpen U) (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    (hirr : ∀ x ∈ U, YMProlongedIrreducible L A x)
    (hρ : ∀ x ∈ U, ContDiffAt ℝ ∞ ρ x) :
    ∀ x ∈ U, ymGauss L A (ymRightInv2 L A ρ) x = ρ x := by
  have he_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (ymRightInv2 L A ρ) x := fun x hx =>
    ymRightInv2_contDiffAt L hA hirr hx (hρ x hx)
  have hdiff_cont : ContinuousOn (fun x => ymGauss L A (ymRightInv2 L A ρ) x - ρ x) U := by
    intro x hx
    have hG_cd : ContDiffAt ℝ ∞ (ymGauss L A (ymRightInv2 L A ρ)) x := by
      unfold ymGauss
      exact (ContDiffAt.sum fun i _ =>
        (pderiv_contDiffAt i (contDiffAt_pi.mp (he_cd x hx) i)).add
          (L.bracket_contDiffAt (contDiffAt_pi.mp (hA x hx) i)
            (contDiffAt_pi.mp (he_cd x hx) i))).neg
    exact (hG_cd.sub (hρ x hx)).continuousAt.continuousWithinAt
  have hzero : ∀ x ∈ U, ymGauss L A (ymRightInv2 L A ρ) x - ρ x = 0 := by
    refine fundamental_lemma_vec hU hdiff_cont ?_
    intro φ hφ hcs hsupp
    have hD_cd : ContDiff ℝ ∞ (ymFlat (ymCovDeriv L A φ)) := by
      refine contDiff_iff_contDiffAt.mpr fun x => ?_
      by_cases hx : x ∈ U
      · exact ymFlat_contDiffAt (contDiffAt_pi.mpr fun i =>
          ymCovDeriv_contDiffAt L (hA x hx) hφ.contDiffAt i)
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
    have hpair1 : ∫ x : Vec n, euclInner (ymGauss L A (ymRightInv2 L A ρ) x) (φ x) =
        ∫ x : Vec n, ∑ p : Fin n × Fin d,
          ymFlat (ymCovDeriv L A φ) x p * (ymLeftInv2 L A).adj.apply ρ x p := by
      rw [ym_formal_adjoint_on L hU hA he_cd hφ hcs hsupp]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold euclInner ymRightInv2 ymUnflat ymFlat
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    have hpair2 := DiffOp3.transpose_left_inverse_integral hU (ymLeftInv2_smoothOn L hA hirr) hρ
      hD_cd hD_cs hD_supp hsupp fun x hx =>
        ymLeftInv2_apply L hU hA hx (hirr x hx) (Eventually.of_forall fun _ => hφ.contDiffAt)
    have hInt_eq : ∫ x : Vec n, euclInner (ymGauss L A (ymRightInv2 L A ρ) x) (φ x) =
        ∫ x : Vec n, euclInner (ρ x) (φ x) := by
      rw [hpair1, hpair2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      unfold euclInner
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    have hsupp_a : ∀ a, tsupport (fun y => φ y a) ⊆ U := fun a =>
      (closure_mono (s := Function.support (fun y => φ y a)) (t := Function.support φ)
        fun y hy h0 => hy (congrFun h0 a)).trans hsupp
    have hint1 : Integrable (fun x => euclInner (ymGauss L A (ymRightInv2 L A ρ) x) (φ x)) volume := by
      have hG_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (ymGauss L A (ymRightInv2 L A ρ)) x := fun x hx => by
        unfold ymGauss
        exact (ContDiffAt.sum fun i _ =>
          (pderiv_contDiffAt i (contDiffAt_pi.mp (he_cd x hx) i)).add
            (L.bracket_contDiffAt (contDiffAt_pi.mp (hA x hx) i)
              (contDiffAt_pi.mp (he_cd x hx) i))).neg
      have hcd : ContDiff ℝ ∞ (fun x => euclInner (ymGauss L A (ymRightInv2 L A ρ) x) (φ x)) :=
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
    have hsplit : (fun x => euclInner (ymGauss L A (ymRightInv2 L A ρ) x - ρ x) (φ x)) =
        fun x => euclInner (ymGauss L A (ymRightInv2 L A ρ) x) (φ x) - euclInner (ρ x) (φ x) := by
      funext x
      simp only [euclInner, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [hsplit, integral_sub hint1 hint2, hInt_eq, sub_self]
  intro x hx
  exact sub_eq_zero.mp (hzero x hx)

theorem targetLinearRightInverse_proved : TargetLinearRightInverse := by
  intro n d L U hU A hA hirr
  refine ⟨ymProlongedIrreducible_implies_irreducible L hU hA hirr, fun {ρ} hρ => ?_⟩
  exact ⟨fun x hx => ymRightInv2_contDiffAt L hA hirr hx (hρ x hx),
    fun hK hoff => ymRightInv2_off L A hK hoff,
    fun hρx hρ'x hjet => ymRightInv2_congr_jet3 L A hρx hρ'x hjet,
    ymRightInv2_solves L hU hA hirr hρ⟩

end Gromov.Physics.YangMills.Prolonged
end
