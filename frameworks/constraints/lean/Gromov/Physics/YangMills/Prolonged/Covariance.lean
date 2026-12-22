module

public import Gromov.Physics.YangMills.Prolonged.Recovery

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology
open Filter Topology Set MeasureTheory
open Gromov.Targets Gromov.Nash Gromov.Lifting Gromov.Physics Gromov.Physics.YangMills

namespace Gromov.Physics.YangMills.Prolonged

variable {n d : ℕ}

lemma euclInner_mulVec_left (M : Matrix (Fin d) (Fin d) ℝ) (u v : Vec d) :
    euclInner (M *ᵥ u) v = euclInner u (Mᵀ *ᵥ v) := by
  simp only [euclInner, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

namespace YMGaugeTransform

variable {L : MetricLieAlg d} {U : Set (Vec n)}

lemma g_det_sq (gt : YMGaugeTransform L U) {x : Vec n} (hx : x ∈ U) :
    (gt.g x).det * (gt.g x).det = 1 := by
  have h := congrArg Matrix.det (gt.g_orth x hx)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact h

lemma g_mul_transpose (gt : YMGaugeTransform L U) {x : Vec n} (hx : x ∈ U) :
    gt.g x * (gt.g x)ᵀ = 1 := by
  have hdet : (gt.g x).det ≠ 0 := by
    intro h0
    have hsq := gt.g_det_sq hx
    rw [h0, zero_mul] at hsq
    exact zero_ne_one hsq
  have hR : gt.g x * ((gt.g x).det⁻¹ • (gt.g x).adjugate) = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have htr : (gt.g x)ᵀ = (gt.g x).det⁻¹ • (gt.g x).adjugate := by
    calc (gt.g x)ᵀ = (gt.g x)ᵀ * (gt.g x * ((gt.g x).det⁻¹ • (gt.g x).adjugate)) := by
            rw [hR, Matrix.mul_one]
      _ = ((gt.g x)ᵀ * gt.g x) * ((gt.g x).det⁻¹ • (gt.g x).adjugate) := by
            rw [Matrix.mul_assoc]
      _ = (gt.g x).det⁻¹ • (gt.g x).adjugate := by rw [gt.g_orth x hx, Matrix.one_mul]
  rw [htr, hR]

lemma euclInner_g_mulVec (gt : YMGaugeTransform L U) {x : Vec n} (hx : x ∈ U) (u v : Vec d) :
    euclInner (gt.g x *ᵥ u) (gt.g x *ᵥ v) = euclInner u v := by
  rw [euclInner_mulVec_left, Matrix.mulVec_mulVec, gt.g_orth x hx, Matrix.one_mulVec]

lemma g_mulVec_contDiffAt (gt : YMGaugeTransform L U) {v : Vec n → Vec d} {x : Vec n}
    (hx : x ∈ U) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => gt.g y *ᵥ v y) x :=
  contDiffAt_pi.mpr fun a => by
    change ContDiffAt ℝ ∞ (fun y => ∑ b : Fin d, gt.g y a b * v y b) x
    exact ContDiffAt.sum fun b _ => (gt.g_smooth x hx a b).mul (contDiffAt_pi.mp hv b)

lemma g_transpose_mulVec_contDiffAt (gt : YMGaugeTransform L U) {v : Vec n → Vec d} {x : Vec n}
    (hx : x ∈ U) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => (gt.g y)ᵀ *ᵥ v y) x :=
  contDiffAt_pi.mpr fun a => by
    change ContDiffAt ℝ ∞ (fun y => ∑ b : Fin d, gt.g y b a * v y b) x
    exact ContDiffAt.sum fun b _ => (gt.g_smooth x hx b a).mul (contDiffAt_pi.mp hv b)

lemma actGauge_contDiffAt (gt : YMGaugeTransform L U) {φ : YMGauge n d} {x : Vec n}
    (hx : x ∈ U) (hφ : ContDiffAt ℝ ∞ φ x) :
    ContDiffAt ℝ ∞ (gt.actGauge φ) x :=
  gt.g_mulVec_contDiffAt hx hφ

lemma actField_contDiffAt (gt : YMGaugeTransform L U) {E : YMField n d} {x : Vec n}
    (hx : x ∈ U) (hE : ContDiffAt ℝ ∞ E x) :
    ContDiffAt ℝ ∞ (gt.actField E) x :=
  contDiffAt_pi.mpr fun i => gt.g_mulVec_contDiffAt hx (contDiffAt_pi.mp hE i)

lemma actConn_contDiffAt (gt : YMGaugeTransform L U) {A : YMField n d} {x : Vec n}
    (hx : x ∈ U) (hA : ContDiffAt ℝ ∞ A x) :
    ContDiffAt ℝ ∞ (gt.actConn A) x :=
  contDiffAt_pi.mpr fun i =>
    (gt.g_mulVec_contDiffAt hx (contDiffAt_pi.mp hA i)).add
      (contDiffAt_pi.mp (gt.θ_smooth x hx) i)

lemma pderiv_g_mulVec (gt : YMGaugeTransform L U) {v : Vec n → Vec d} {x : Vec n}
    (hx : x ∈ U) (hv : DifferentiableAt ℝ v x) (i : Fin n) :
    pderiv i (fun y => gt.g y *ᵥ v y) x =
      gt.g x *ᵥ pderiv i v x - L.bracket (gt.θ x i) (gt.g x *ᵥ v x) := by
  have hgd : ∀ a b, DifferentiableAt ℝ (fun y => gt.g y a b) x := fun a b =>
    (gt.g_smooth x hx a b).differentiableAt (by simp)
  have hvd : ∀ b, DifferentiableAt ℝ (fun y => v y b) x := fun b => differentiableAt_pi.mp hv b
  have hgv_d : DifferentiableAt ℝ (fun y => gt.g y *ᵥ v y) x :=
    differentiableAt_pi.mpr fun a => by
      change DifferentiableAt ℝ (fun y => ∑ b : Fin d, gt.g y a b * v y b) x
      exact DifferentiableAt.fun_sum fun b _ => (hgd a b).fun_mul (hvd b)
  have hg_col : ∀ b : Fin d, pderiv i (fun y => gt.g y *ᵥ eVec b) x =
      -L.bracket (gt.θ x i) (gt.g x *ᵥ eVec b) := fun b => gt.g_pderiv x hx i (eVec b)
  have hg_entry : ∀ a b : Fin d, pderiv i (fun y => gt.g y a b) x =
      (-L.bracket (gt.θ x i) (gt.g x *ᵥ eVec b)) a := fun a b => by
    have hge_d : DifferentiableAt ℝ (fun y => gt.g y *ᵥ eVec b) x :=
      differentiableAt_pi.mpr fun c => by
        change DifferentiableAt ℝ (fun y => ∑ e : Fin d, gt.g y c e * eVec b e) x
        exact DifferentiableAt.fun_sum fun e _ => (hgd c e).fun_mul (differentiableAt_const _)
    have hfn : (fun y => gt.g y a b) = fun y => (gt.g y *ᵥ eVec b) a := by
      funext y; simp [Matrix.mulVec, dotProduct, eVec, Pi.single_apply]
    rw [hfn, pderiv_pi_apply i a hge_d, hg_col b]
  have hgv_decomp : gt.g x *ᵥ v x = ∑ b : Fin d, v x b • (gt.g x *ᵥ eVec b) := by
    funext c
    simp [Matrix.mulVec, dotProduct, eVec, Finset.sum_apply, mul_comm]
  have hbr_decomp : L.bracket (gt.θ x i) (gt.g x *ᵥ v x) =
      ∑ b : Fin d, v x b • L.bracket (gt.θ x i) (gt.g x *ᵥ eVec b) := by
    rw [hgv_decomp, L.bracket_sum_right]
    exact Finset.sum_congr rfl fun b _ => L.bracket_smul_right _ _ _
  funext a
  rw [← pderiv_pi_apply i a hgv_d]
  have hsum_fn : (fun y => (gt.g y *ᵥ v y) a) = fun y => ∑ b : Fin d, gt.g y a b * v y b := rfl
  rw [hsum_fn, pderiv_sum Finset.univ i fun b _ => (hgd a b).fun_mul (hvd b)]
  simp_rw [fun b => pderiv_mul i (hgd a b) (hvd b), hg_entry, pderiv_pi_apply i _ hv,
    Finset.sum_add_distrib]
  rw [Pi.sub_apply, hbr_decomp, Finset.sum_apply]
  have hterm1 : ∑ b : Fin d, (-L.bracket (gt.θ x i) (gt.g x *ᵥ eVec b)) a * v x b =
      -(∑ b : Fin d, (v x b • L.bracket (gt.θ x i) (gt.g x *ᵥ eVec b)) a) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hterm2 : ∑ b : Fin d, gt.g x a b * pderiv i v x b = (gt.g x *ᵥ pderiv i v x) a := rfl
  rw [hterm1, hterm2]
  ring

lemma adMat_gauge_cov (gt : YMGaugeTransform L U) {x : Vec n} (hx : x ∈ U) (v : Vec d) :
    L.adMat (gt.g x *ᵥ v) = gt.g x * L.adMat v * (gt.g x)ᵀ := by
  have hmul : ∀ w : Vec d, L.adMat (gt.g x *ᵥ v) *ᵥ w = (gt.g x * L.adMat v * (gt.g x)ᵀ) *ᵥ w := by
    intro w
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, L.adMat_mulVec, L.adMat_mulVec,
      gt.g_bracket x hx v ((gt.g x)ᵀ *ᵥ w), Matrix.mulVec_mulVec, gt.g_mul_transpose hx,
      Matrix.one_mulVec]
  ext a b
  have hb := congrFun (hmul (eVec b)) a
  simpa [Matrix.mulVec, dotProduct, eVec, Pi.single_apply] using hb

end YMGaugeTransform

theorem ymCovDeriv_gauge_cov (L : MetricLieAlg d) {U : Set (Vec n)} (gt : YMGaugeTransform L U)
    {A : YMField n d} {φ : YMGauge n d} {x : Vec n} (hx : x ∈ U)
    (hφ : DifferentiableAt ℝ φ x) (i : Fin n) :
    ymCovDeriv L (gt.actConn A) (gt.actGauge φ) x i = gt.g x *ᵥ ymCovDeriv L A φ x i := by
  unfold ymCovDeriv YMGaugeTransform.actConn YMGaugeTransform.actGauge
  rw [gt.pderiv_g_mulVec hx hφ i, L.bracket_add_left, ← gt.g_bracket x hx (A x i) (φ x),
    Matrix.mulVec_add]
  abel

theorem ymGauss_gauge_cov (L : MetricLieAlg d) {U : Set (Vec n)} (gt : YMGaugeTransform L U)
    {A E : YMField n d} {x : Vec n} (hx : x ∈ U) (hE : DifferentiableAt ℝ E x) :
    ymGauss L (gt.actConn A) (gt.actField E) x = gt.g x *ᵥ ymGauss L A E x := by
  have hEi : ∀ i : Fin n, DifferentiableAt ℝ (fun y => E y i) x := fun i =>
    differentiableAt_pi.mp hE i
  have hcov : ∀ i : Fin n,
      pderiv i (fun y => gt.actField E y i) x + L.bracket (gt.actConn A x i) (gt.actField E x i) =
      gt.g x *ᵥ (pderiv i (fun y => E y i) x + L.bracket (A x i) (E x i)) := fun i =>
    ymCovDeriv_gauge_cov L gt hx (hEi i) i
  unfold ymGauss
  simp_rw [hcov]
  rw [Matrix.mulVec_neg]
  congr 1
  funext a
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_comm

theorem ymCurvature_gauge_cov (L : MetricLieAlg d) {U : Set (Vec n)} (gt : YMGaugeTransform L U)
    {A : YMField n d} {x : Vec n} (hx : x ∈ U) (hA : DifferentiableAt ℝ A x) (m k : Fin n) :
    ymCurvature L (gt.actConn A) x m k = gt.g x *ᵥ ymCurvature L A x m k := by
  have hAm : DifferentiableAt ℝ (fun y => A y m) x := differentiableAt_pi.mp hA m
  have hAk : DifferentiableAt ℝ (fun y => A y k) x := differentiableAt_pi.mp hA k
  have hθm : DifferentiableAt ℝ (fun y => gt.θ y m) x :=
    (contDiffAt_pi.mp (gt.θ_smooth x hx) m).differentiableAt (by simp)
  have hθk : DifferentiableAt ℝ (fun y => gt.θ y k) x :=
    (contDiffAt_pi.mp (gt.θ_smooth x hx) k).differentiableAt (by simp)
  have hgAm : DifferentiableAt ℝ (fun y => gt.g y *ᵥ A y m) x :=
    differentiableAt_pi.mpr fun a => by
      change DifferentiableAt ℝ (fun y => ∑ b : Fin d, gt.g y a b * A y m b) x
      exact DifferentiableAt.fun_sum fun b _ =>
        ((gt.g_smooth x hx a b).differentiableAt (by simp)).fun_mul (differentiableAt_pi.mp hAm b)
  have hgAk : DifferentiableAt ℝ (fun y => gt.g y *ᵥ A y k) x :=
    differentiableAt_pi.mpr fun a => by
      change DifferentiableAt ℝ (fun y => ∑ b : Fin d, gt.g y a b * A y k b) x
      exact DifferentiableAt.fun_sum fun b _ =>
        ((gt.g_smooth x hx a b).differentiableAt (by simp)).fun_mul (differentiableAt_pi.mp hAk b)
  unfold ymCurvature YMGaugeTransform.actConn
  rw [pderiv_add m hgAk hθk, pderiv_add k hgAm hθm,
    gt.pderiv_g_mulVec hx hAk m, gt.pderiv_g_mulVec hx hAm k,
    L.bracket_add_left, L.bracket_add_right, L.bracket_add_right,
    ← gt.g_bracket x hx (A x m) (A x k),
    L.bracket_antisymm (gt.g x *ᵥ A x m) (gt.θ x k),
    Matrix.mulVec_add, Matrix.mulVec_sub]
  have hmc := gt.θ_mc x hx m k
  funext c
  have hmc_c := congrFun hmc c
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hmc_c ⊢
  linarith

theorem ymCurvatureDeriv_gauge_cov (L : MetricLieAlg d) {U : Set (Vec n)} (hU : IsOpen U)
    (gt : YMGaugeTransform L U) {A : YMField n d} (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    {x : Vec n} (hx : x ∈ U) (r m k : Fin n) :
    ymCurvatureDeriv L (gt.actConn A) x r m k = gt.g x *ᵥ ymCurvatureDeriv L A x r m k := by
  have hnear : (fun y => ymCurvature L (gt.actConn A) y m k) =ᶠ[𝓝 x]
      gt.actGauge (fun y => ymCurvature L A y m k) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ymCurvature_gauge_cov L gt hy ((hA y hy).differentiableAt (by simp)) m k
  have hFx : ymCurvature L (gt.actConn A) x m k =
      gt.actGauge (fun y => ymCurvature L A y m k) x := hnear.self_of_nhds
  have hF_d : DifferentiableAt ℝ (fun y => ymCurvature L A y m k) x :=
    (ymCurvature_contDiffAt L (hA x hx) m k).differentiableAt (by simp)
  unfold ymCurvatureDeriv
  rw [pderiv_congr r hnear, hFx]
  exact ymCovDeriv_gauge_cov L gt hx hF_d r

theorem ymCurvatureDeriv2_gauge_cov (L : MetricLieAlg d) {U : Set (Vec n)} (hU : IsOpen U)
    (gt : YMGaugeTransform L U) {A : YMField n d} (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    {x : Vec n} (hx : x ∈ U) (s r m k : Fin n) :
    ymCurvatureDeriv2 L (gt.actConn A) x s r m k = gt.g x *ᵥ ymCurvatureDeriv2 L A x s r m k := by
  have hnear : (fun y => ymCurvatureDeriv L (gt.actConn A) y r m k) =ᶠ[𝓝 x]
      gt.actGauge (fun y => ymCurvatureDeriv L A y r m k) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ymCurvatureDeriv_gauge_cov L hU gt hA hy r m k
  have hDFx : ymCurvatureDeriv L (gt.actConn A) x r m k =
      gt.actGauge (fun y => ymCurvatureDeriv L A y r m k) x := hnear.self_of_nhds
  have hDF_d : DifferentiableAt ℝ (fun y => ymCurvatureDeriv L A y r m k) x :=
    (ymCurvatureDeriv_contDiffAt L (hA x hx) r m k).differentiableAt (by simp)
  unfold ymCurvatureDeriv2
  rw [pderiv_congr s hnear, hDFx]
  exact ymCovDeriv_gauge_cov L gt hx hDF_d s

private lemma gram_term_gauge_cov (L : MetricLieAlg d) {U : Set (Vec n)}
    (gt : YMGaugeTransform L U) {x : Vec n} (hx : x ∈ U) (v : Vec d) :
    (L.adMat (gt.g x *ᵥ v))ᵀ * L.adMat (gt.g x *ᵥ v) =
      gt.g x * ((L.adMat v)ᵀ * L.adMat v) * (gt.g x)ᵀ := by
  rw [gt.adMat_gauge_cov hx v, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    gt.g x * ((L.adMat v)ᵀ * (gt.g x)ᵀ) * (gt.g x * L.adMat v * (gt.g x)ᵀ)
        = gt.g x * (L.adMat v)ᵀ * ((gt.g x)ᵀ * gt.g x) * L.adMat v * (gt.g x)ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = gt.g x * ((L.adMat v)ᵀ * L.adMat v) * (gt.g x)ᵀ := by
          rw [gt.g_orth x hx, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

theorem ymGram_gauge_cov (L : MetricLieAlg d) {U : Set (Vec n)} (hU : IsOpen U)
    (gt : YMGaugeTransform L U) {A : YMField n d} (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    {x : Vec n} (hx : x ∈ U) :
    ymGram L (gt.actConn A) x = gt.g x * ymGram L A x * (gt.g x)ᵀ := by
  unfold ymGram
  simp_rw [ymCurvature_gauge_cov L gt hx ((hA x hx).differentiableAt (by simp)),
    ymCurvatureDeriv_gauge_cov L hU gt hA hx, gram_term_gauge_cov L gt hx]
  rw [Matrix.mul_add, Matrix.add_mul]
  congr 1
  · simp_rw [Matrix.mul_sum, Matrix.sum_mul]
  · simp_rw [Matrix.mul_sum, Matrix.sum_mul]

theorem ymGram_det_gauge_inv (L : MetricLieAlg d) {U : Set (Vec n)} (hU : IsOpen U)
    (gt : YMGaugeTransform L U) {A : YMField n d} (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    {x : Vec n} (hx : x ∈ U) :
    (ymGram L (gt.actConn A) x).det = (ymGram L A x).det := by
  rw [ymGram_gauge_cov L hU gt hA hx, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have h1 := gt.g_det_sq hx
  calc (gt.g x).det * (ymGram L A x).det * (gt.g x).det
      = ((gt.g x).det * (gt.g x).det) * (ymGram L A x).det := by ring
    _ = (ymGram L A x).det := by rw [h1, one_mul]

theorem ymGram2_gauge_cov (L : MetricLieAlg d) {U : Set (Vec n)} (hU : IsOpen U)
    (gt : YMGaugeTransform L U) {A : YMField n d} (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    {x : Vec n} (hx : x ∈ U) :
    ymGram2 L (gt.actConn A) x = gt.g x * ymGram2 L A x * (gt.g x)ᵀ := by
  unfold ymGram2
  rw [ymGram_gauge_cov L hU gt hA hx]
  simp_rw [ymCurvatureDeriv2_gauge_cov L hU gt hA hx, gram_term_gauge_cov L gt hx]
  rw [Matrix.mul_add, Matrix.add_mul]
  congr 1
  simp_rw [Matrix.mul_sum, Matrix.sum_mul]

theorem ymGram2_det_gauge_inv (L : MetricLieAlg d) {U : Set (Vec n)} (hU : IsOpen U)
    (gt : YMGaugeTransform L U) {A : YMField n d} (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    {x : Vec n} (hx : x ∈ U) :
    (ymGram2 L (gt.actConn A) x).det = (ymGram2 L A x).det := by
  rw [ymGram2_gauge_cov L hU gt hA hx, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have h1 := gt.g_det_sq hx
  calc (gt.g x).det * (ymGram2 L A x).det * (gt.g x).det
      = ((gt.g x).det * (gt.g x).det) * (ymGram2 L A x).det := by ring
    _ = (ymGram2 L A x).det := by rw [h1, one_mul]

theorem ymProlongedIrreducible_gauge_iff (L : MetricLieAlg d) {U : Set (Vec n)} (hU : IsOpen U)
    (gt : YMGaugeTransform L U) {A : YMField n d} (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    {x : Vec n} (hx : x ∈ U) :
    YMProlongedIrreducible L (gt.actConn A) x ↔ YMProlongedIrreducible L A x := by
  constructor <;> intro h <;> refine ⟨?_⟩
  · have hpos := h.det_pos
    rwa [ymGram2_det_gauge_inv L hU gt hA hx] at hpos
  · rw [ymGram2_det_gauge_inv L hU gt hA hx]
    exact h.det_pos

private lemma ymCurvOp_apply_any (L : MetricLieAlg d) {A η : YMField n d} {U : Set (Vec n)}
    (hU : IsOpen U) {x : Vec n} (hx : x ∈ U) (hη : ContDiffAt ℝ ∞ η x) (m k : Fin n) :
    (ymCurvOp L A m k).apply (ymFlat η) x =
      ymCovDeriv L A (fun y => η y k) x m - ymCovDeriv L A (fun y => η y m) x k := by
  have hηf : ContDiffAt ℝ ∞ (ymFlat η) x := ymFlat_contDiffAt hη
  rw [ymCurvOp, DiffOp2.apply_add, DiffOp2.apply_sub, DiffOp2.apply_sub,
    DiffOp2.apply_pderivLeft hx (ymExtract_smoothOn k U) (fun _ _ _ _ => rfl) hU hηf m,
    DiffOp2.apply_pderivLeft hx (ymExtract_smoothOn m U) (fun _ _ _ _ => rfl) hU hηf k,
    DiffOp2.apply_leftMul, DiffOp2.apply_leftMul, ymExtract_apply, ymExtract_apply]
  have heq_k : (ymExtract k).apply (ymFlat η) = fun y => η y k :=
    funext fun y => ymExtract_apply k η y
  have heq_m : (ymExtract m).apply (ymFlat η) = fun y => η y m :=
    funext fun y => ymExtract_apply m η y
  rw [heq_k, heq_m, L.adMat_mulVec, L.adMat_mulVec]
  unfold ymCovDeriv
  abel

theorem ymCurvOp_gauge_cov (L : MetricLieAlg d) {U : Set (Vec n)} (hU : IsOpen U)
    (gt : YMGaugeTransform L U) {A η : YMField n d} {x : Vec n} (hx : x ∈ U)
    (hη : ContDiffAt ℝ ∞ η x) (m k : Fin n) :
    (ymCurvOp L (gt.actConn A) m k).apply (ymFlat (gt.actField η)) x =
      gt.g x *ᵥ (ymCurvOp L A m k).apply (ymFlat η) x := by
  rw [ymCurvOp_apply_any L hU hx (gt.actField_contDiffAt hx hη) m k,
    ymCurvOp_apply_any L hU hx hη m k]
  change ymCovDeriv L (gt.actConn A) (gt.actGauge (fun y => η y k)) x m -
      ymCovDeriv L (gt.actConn A) (gt.actGauge (fun y => η y m)) x k = _
  rw [ymCovDeriv_gauge_cov L gt hx ((contDiffAt_pi.mp hη k).differentiableAt (by simp)) m,
    ymCovDeriv_gauge_cov L gt hx ((contDiffAt_pi.mp hη m).differentiableAt (by simp)) k,
    Matrix.mulVec_sub]

theorem ymCurvDerivOp_gauge_cov (L : MetricLieAlg d) {U : Set (Vec n)} (hU : IsOpen U)
    (gt : YMGaugeTransform L U) {A η : YMField n d}
    (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x) (hη : ∀ x ∈ U, ContDiffAt ℝ ∞ η x)
    {x : Vec n} (hx : x ∈ U) (r m k : Fin n) :
    (ymCurvDerivOp L (gt.actConn A) r m k).apply (ymFlat (gt.actField η)) x =
      gt.g x *ᵥ (ymCurvDerivOp L A r m k).apply (ymFlat η) x := by
  have hA' : ∀ y ∈ U, ContDiffAt ℝ ∞ (gt.actConn A) y := fun y hy => gt.actConn_contDiffAt hy (hA y hy)
  have hηf : ContDiffAt ℝ ∞ (ymFlat η) x := ymFlat_contDiffAt (hη x hx)
  have hηf' : ContDiffAt ℝ ∞ (ymFlat (gt.actField η)) x :=
    ymFlat_contDiffAt (gt.actField_contDiffAt hx (hη x hx))
  rw [ymCurvDerivOp, ymCurvDerivOp, DiffOp2.apply_sub, DiffOp2.apply_sub,
    DiffOp2.apply_add, DiffOp2.apply_add,
    DiffOp2.apply_pderivLeft hx (ymCurvOp_smoothOn L hA' m k)
      (fun y _ i j => ymCurvOp_c2_zero L (gt.actConn A) m k y i j) hU hηf' r,
    DiffOp2.apply_pderivLeft hx (ymCurvOp_smoothOn L hA m k)
      (fun y _ i j => ymCurvOp_c2_zero L A m k y i j) hU hηf r,
    DiffOp2.apply_leftMul, DiffOp2.apply_leftMul,
    DiffOp2.apply_leftMul, DiffOp2.apply_leftMul,
    ymExtract_apply, ymExtract_apply]
  have hnear : (ymCurvOp L (gt.actConn A) m k).apply (ymFlat (gt.actField η)) =ᶠ[𝓝 x]
      gt.actGauge ((ymCurvOp L A m k).apply (ymFlat η)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ymCurvOp_gauge_cov L hU gt hy (hη y hy) m k
  have hcurv_d : DifferentiableAt ℝ ((ymCurvOp L A m k).apply (ymFlat η)) x :=
    (DiffOp2.contDiffAt_apply hx (ymCurvOp_smoothOn L hA m k) hηf).differentiableAt (by simp)
  rw [pderiv_congr r hnear, hnear.self_of_nhds,
    L.adMat_mulVec, L.adMat_mulVec, L.adMat_mulVec, L.adMat_mulVec]
  have hcov1 : pderiv r (gt.actGauge ((ymCurvOp L A m k).apply (ymFlat η))) x +
      L.bracket (gt.actConn A x r) (gt.actGauge ((ymCurvOp L A m k).apply (ymFlat η)) x) =
      gt.g x *ᵥ (pderiv r ((ymCurvOp L A m k).apply (ymFlat η)) x +
        L.bracket (A x r) ((ymCurvOp L A m k).apply (ymFlat η) x)) :=
    ymCovDeriv_gauge_cov L gt hx hcurv_d r
  have hcov2 : L.bracket (ymCurvature L (gt.actConn A) x m k) (gt.actField η x r) =
      gt.g x *ᵥ L.bracket (ymCurvature L A x m k) (η x r) := by
    rw [ymCurvature_gauge_cov L gt hx ((hA x hx).differentiableAt (by simp)) m k,
      YMGaugeTransform.actField, ← gt.g_bracket x hx]
  rw [hcov1, hcov2, Matrix.mulVec_sub]

theorem ymCurvDeriv2Op_gauge_cov (L : MetricLieAlg d) {U : Set (Vec n)} (hU : IsOpen U)
    (gt : YMGaugeTransform L U) {A η : YMField n d}
    (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x) (hη : ∀ x ∈ U, ContDiffAt ℝ ∞ η x)
    {x : Vec n} (hx : x ∈ U) (s r m k : Fin n) :
    (ymCurvDeriv2Op L (gt.actConn A) s r m k).apply (ymFlat (gt.actField η)) x =
      gt.g x *ᵥ (ymCurvDeriv2Op L A s r m k).apply (ymFlat η) x := by
  have hA' : ∀ y ∈ U, ContDiffAt ℝ ∞ (gt.actConn A) y := fun y hy => gt.actConn_contDiffAt hy (hA y hy)
  have hηf : ContDiffAt ℝ ∞ (ymFlat η) x := ymFlat_contDiffAt (hη x hx)
  have hηf' : ContDiffAt ℝ ∞ (ymFlat (gt.actField η)) x :=
    ymFlat_contDiffAt (gt.actField_contDiffAt hx (hη x hx))
  rw [ymCurvDeriv2Op, ymCurvDeriv2Op, DiffOp3.apply_sub, DiffOp3.apply_sub,
    DiffOp3.apply_add, DiffOp3.apply_add,
    DiffOp3.apply_pderivLeftOfDiffOp2 hx (ymCurvDerivOp_smoothOn L hA' r m k) hηf' s,
    DiffOp3.apply_pderivLeftOfDiffOp2 hx (ymCurvDerivOp_smoothOn L hA r m k) hηf s,
    DiffOp3.apply_leftMul, DiffOp3.apply_leftMul,
    DiffOp3.apply_leftMul, DiffOp3.apply_leftMul,
    DiffOp3.apply_ofDiffOp2, DiffOp3.apply_ofDiffOp2,
    DiffOp3.apply_ofDiffOp2, DiffOp3.apply_ofDiffOp2,
    ymExtract_apply, ymExtract_apply]
  have hnear : (ymCurvDerivOp L (gt.actConn A) r m k).apply (ymFlat (gt.actField η)) =ᶠ[𝓝 x]
      gt.actGauge ((ymCurvDerivOp L A r m k).apply (ymFlat η)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ymCurvDerivOp_gauge_cov L hU gt hA hη hy r m k
  have hcurv_d : DifferentiableAt ℝ ((ymCurvDerivOp L A r m k).apply (ymFlat η)) x :=
    (DiffOp2.contDiffAt_apply hx (ymCurvDerivOp_smoothOn L hA r m k) hηf).differentiableAt (by simp)
  rw [pderiv_congr s hnear, hnear.self_of_nhds,
    L.adMat_mulVec, L.adMat_mulVec, L.adMat_mulVec, L.adMat_mulVec]
  have hcov1 : pderiv s (gt.actGauge ((ymCurvDerivOp L A r m k).apply (ymFlat η))) x +
      L.bracket (gt.actConn A x s) (gt.actGauge ((ymCurvDerivOp L A r m k).apply (ymFlat η)) x) =
      gt.g x *ᵥ (pderiv s ((ymCurvDerivOp L A r m k).apply (ymFlat η)) x +
        L.bracket (A x s) ((ymCurvDerivOp L A r m k).apply (ymFlat η) x)) :=
    ymCovDeriv_gauge_cov L gt hx hcurv_d s
  have hcov2 : L.bracket (ymCurvatureDeriv L (gt.actConn A) x r m k) (gt.actField η x s) =
      gt.g x *ᵥ L.bracket (ymCurvatureDeriv L A x r m k) (η x s) := by
    rw [ymCurvatureDeriv_gauge_cov L hU gt hA hx r m k,
      YMGaugeTransform.actField, ← gt.g_bracket x hx]
  rw [hcov1, hcov2, Matrix.mulVec_sub]

private lemma adMat_transpose_mulVec_gauge (L : MetricLieAlg d) {U : Set (Vec n)}
    (gt : YMGaugeTransform L U) {x : Vec n} (hx : x ∈ U) (v w : Vec d) :
    (L.adMat (gt.g x *ᵥ v))ᵀ *ᵥ (gt.g x *ᵥ w) = gt.g x *ᵥ ((L.adMat v)ᵀ *ᵥ w) := by
  rw [gt.adMat_gauge_cov hx v, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have h1 : gt.g x * ((L.adMat v)ᵀ * (gt.g x)ᵀ) * gt.g x = gt.g x * (L.adMat v)ᵀ := by
    calc gt.g x * ((L.adMat v)ᵀ * (gt.g x)ᵀ) * gt.g x
        = gt.g x * (L.adMat v)ᵀ * ((gt.g x)ᵀ * gt.g x) := by simp only [Matrix.mul_assoc]
      _ = gt.g x * (L.adMat v)ᵀ := by rw [gt.g_orth x hx, Matrix.mul_one]
  rw [h1]

private lemma mulVec_sum {α : Type*} (s : Finset α) (M : Matrix (Fin d) (Fin d) ℝ) (f : α → Vec d) :
    M *ᵥ (∑ a ∈ s, f a) = ∑ a ∈ s, M *ᵥ f a := by
  funext c
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem ymGramOp_gauge_cov (L : MetricLieAlg d) {U : Set (Vec n)} (hU : IsOpen U)
    (gt : YMGaugeTransform L U) {A η : YMField n d}
    (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x) (hη : ∀ x ∈ U, ContDiffAt ℝ ∞ η x)
    {x : Vec n} (hx : x ∈ U) :
    (ymGramOp L (gt.actConn A)).apply (ymFlat (gt.actField η)) x =
      gt.g x *ᵥ (ymGramOp L A).apply (ymFlat η) x := by
  rw [ymGramOp, ymGramOp, DiffOp2.apply_add, DiffOp2.apply_add, Matrix.mulVec_add]
  simp_rw [DiffOp2.apply_sumFinset, DiffOp2.apply_leftMul,
    ymCurvature_gauge_cov L gt hx ((hA x hx).differentiableAt (by simp)),
    ymCurvatureDeriv_gauge_cov L hU gt hA hx,
    ymCurvOp_gauge_cov L hU gt hx (hη x hx),
    ymCurvDerivOp_gauge_cov L hU gt hA hη hx,
    adMat_transpose_mulVec_gauge L gt hx, mulVec_sum]

theorem ymGram2Op_gauge_cov (L : MetricLieAlg d) {U : Set (Vec n)} (hU : IsOpen U)
    (gt : YMGaugeTransform L U) {A η : YMField n d}
    (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x) (hη : ∀ x ∈ U, ContDiffAt ℝ ∞ η x)
    {x : Vec n} (hx : x ∈ U) :
    (ymGram2Op L (gt.actConn A)).apply (ymFlat (gt.actField η)) x =
      gt.g x *ᵥ (ymGram2Op L A).apply (ymFlat η) x := by
  rw [ymGram2Op, ymGram2Op, DiffOp3.apply_add, DiffOp3.apply_add,
    DiffOp3.apply_ofDiffOp2, DiffOp3.apply_ofDiffOp2,
    ymGramOp_gauge_cov L hU gt hA hη hx, Matrix.mulVec_add]
  simp_rw [DiffOp3.apply_sumFinset, DiffOp3.apply_leftMul,
    ymCurvatureDeriv2_gauge_cov L hU gt hA hx,
    ymCurvDeriv2Op_gauge_cov L hU gt hA hη hx,
    adMat_transpose_mulVec_gauge L gt hx, mulVec_sum]

theorem ymLeftInv2_gauge_cov (L : MetricLieAlg d) {U : Set (Vec n)} (hU : IsOpen U)
    (gt : YMGaugeTransform L U) {A η : YMField n d}
    (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x) (hη : ∀ x ∈ U, ContDiffAt ℝ ∞ η x)
    {x : Vec n} (hx : x ∈ U) (hirr : YMProlongedIrreducible L A x) :
    (ymLeftInv2 L (gt.actConn A)).apply (ymFlat (gt.actField η)) x =
      gt.g x *ᵥ (ymLeftInv2 L A).apply (ymFlat η) x := by
  rw [ymLeftInv2, ymLeftInv2, DiffOp3.apply_leftMul, DiffOp3.apply_leftMul,
    ymGram2Op_gauge_cov L hU gt hA hη hx]
  set G := ymGram2 L A x
  set G' := ymGram2 L (gt.actConn A) x
  have hG' : G' = gt.g x * G * (gt.g x)ᵀ := ymGram2_gauge_cov L hU gt hA hx
  have hdet : G.det ≠ 0 := hirr.det_pos.ne'
  have hdet' : G'.det ≠ 0 := by
    rw [ymGram2_det_gauge_inv L hU gt hA hx]; exact hdet
  have hinv_eq : (G'.det⁻¹ • G'.adjugate) = gt.g x * (G.det⁻¹ • G.adjugate) * (gt.g x)ᵀ := by
    have hL : (G'.det⁻¹ • G'.adjugate) * G' = 1 := by
      rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet', one_smul]
    have hR : G' * (gt.g x * (G.det⁻¹ • G.adjugate) * (gt.g x)ᵀ) = 1 := by
      rw [hG']
      calc
        gt.g x * G * (gt.g x)ᵀ * (gt.g x * (G.det⁻¹ • G.adjugate) * (gt.g x)ᵀ)
            = gt.g x * G * ((gt.g x)ᵀ * gt.g x) * (G.det⁻¹ • G.adjugate) * (gt.g x)ᵀ := by
              simp only [Matrix.mul_assoc]
        _ = gt.g x * (G * (G.det⁻¹ • G.adjugate)) * (gt.g x)ᵀ := by
              rw [gt.g_orth x hx, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = gt.g x * (1 : Matrix (Fin d) (Fin d) ℝ) * (gt.g x)ᵀ := by
              rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]
        _ = 1 := by rw [Matrix.mul_one, gt.g_mul_transpose hx]
    calc (G'.det⁻¹ • G'.adjugate)
        = (G'.det⁻¹ • G'.adjugate) * (G' * (gt.g x * (G.det⁻¹ • G.adjugate) * (gt.g x)ᵀ)) := by
            rw [hR, Matrix.mul_one]
      _ = ((G'.det⁻¹ • G'.adjugate) * G') * (gt.g x * (G.det⁻¹ • G.adjugate) * (gt.g x)ᵀ) := by
            rw [← Matrix.mul_assoc]
      _ = gt.g x * (G.det⁻¹ • G.adjugate) * (gt.g x)ᵀ := by rw [hL, Matrix.one_mul]
  rw [hinv_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hkill : gt.g x * (G.det⁻¹ • G.adjugate) * (gt.g x)ᵀ * gt.g x =
      gt.g x * (G.det⁻¹ • G.adjugate) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, gt.g_orth x hx, Matrix.mul_one]
  rw [hkill]

theorem ymRightInv2_gauge_cov (L : MetricLieAlg d) {U : Set (Vec n)} (hU : IsOpen U)
    (gt : YMGaugeTransform L U) {A : YMField n d} (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    (hirr : ∀ x ∈ U, YMProlongedIrreducible L A x)
    {ρ : YMGauge n d} (hρ : ∀ x ∈ U, ContDiffAt ℝ ∞ ρ x) :
    ∀ x ∈ U, ymRightInv2 L (gt.actConn A) (gt.actGauge ρ) x = gt.actField (ymRightInv2 L A ρ) x := by
  have hA' : ∀ x ∈ U, ContDiffAt ℝ ∞ (gt.actConn A) x := fun x hx => gt.actConn_contDiffAt hx (hA x hx)
  have hirr' : ∀ x ∈ U, YMProlongedIrreducible L (gt.actConn A) x := fun x hx =>
    (ymProlongedIrreducible_gauge_iff L hU gt hA hx).mpr (hirr x hx)
  have hρ' : ∀ x ∈ U, ContDiffAt ℝ ∞ (gt.actGauge ρ) x := fun x hx => gt.actGauge_contDiffAt hx (hρ x hx)
  have he_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (ymRightInv2 L A ρ) x := fun x hx =>
    ymRightInv2_contDiffAt L hA hirr hx (hρ x hx)
  have he'_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (ymRightInv2 L (gt.actConn A) (gt.actGauge ρ)) x := fun x hx =>
    ymRightInv2_contDiffAt L hA' hirr' hx (hρ' x hx)
  have hcomp : ∀ i : Fin n, ∀ x ∈ U,
      ymRightInv2 L (gt.actConn A) (gt.actGauge ρ) x i - gt.g x *ᵥ ymRightInv2 L A ρ x i = 0 := by
    intro i
    have hcont : ContinuousOn
        (fun x => ymRightInv2 L (gt.actConn A) (gt.actGauge ρ) x i - gt.g x *ᵥ ymRightInv2 L A ρ x i) U :=
      fun x hx => ((contDiffAt_pi.mp (he'_cd x hx) i).sub
        (gt.g_mulVec_contDiffAt hx (contDiffAt_pi.mp (he_cd x hx) i))).continuousAt.continuousWithinAt
    refine fundamental_lemma_vec hU hcont ?_
    intro φ hφ hcs hsupp

    let η : YMField n d := fun x j => if j = i then φ x else 0
    let η_pull : YMField n d := fun x j => if j = i then (gt.g x)ᵀ *ᵥ φ x else 0
    have hφ_supp_a : ∀ a : Fin d, tsupport (fun y => φ y a) ⊆ U := fun a =>
      (closure_mono (s := Function.support (fun y => φ y a)) (t := Function.support φ)
        fun y hy h0 => hy (congrFun h0 a)).trans hsupp
    have hη_cd : ContDiff ℝ ∞ η := contDiff_pi.mpr fun j => by
      by_cases hj : j = i
      · subst hj; simpa [η] using hφ
      · simp [η, hj]; exact contDiff_const
    have hη_pull_cd : ContDiff ℝ ∞ η_pull := contDiff_pi.mpr fun j => by
      by_cases hj : j = i
      · subst hj
        refine contDiff_pi.mpr fun a => ?_
        have hfn : (fun y => η_pull y j a) = fun y => ∑ b : Fin d, gt.g y b a * φ y b := by
          funext y; simp [η_pull, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        rw [hfn]
        exact ContDiff.sum fun b _ =>
          contDiff_mul_of_tsupport_subset hU (fun x hx => gt.g_smooth x hx b a)
            (contDiff_pi.mp hφ b) (hφ_supp_a b)
      · simp [η_pull, hj]; exact contDiff_const
    have hη_flat_cd : ContDiff ℝ ∞ (ymFlat η) := ymFlat_contDiff hη_cd
    have hη_pull_flat_cd : ContDiff ℝ ∞ (ymFlat η_pull) := ymFlat_contDiff hη_pull_cd
    have hη_flat_cs : HasCompactSupport (ymFlat η) :=
      HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
        by_contra hnot
        have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
        apply hx; funext p; simp [ymFlat, η, h0]
    have hη_pull_flat_cs : HasCompactSupport (ymFlat η_pull) :=
      HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
        by_contra hnot
        have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
        apply hx; funext p; simp [ymFlat, η_pull, h0]
    have hη_flat_supp : tsupport (ymFlat η) ⊆ U :=
      (closure_mono (s := Function.support (ymFlat η)) (t := Function.support φ) fun x hx h0 =>
        hx (by funext p; simp [ymFlat, η, h0])).trans hsupp
    have hη_pull_flat_supp : tsupport (ymFlat η_pull) ⊆ U :=
      (closure_mono (s := Function.support (ymFlat η_pull)) (t := Function.support φ) fun x hx h0 =>
        hx (by funext p; simp [ymFlat, η_pull, h0])).trans hsupp
    have hact_eq : ∀ x ∈ U, gt.actField η_pull x = η x := fun x hx => by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [YMGaugeTransform.actField, η_pull, η, ↓reduceIte, Matrix.mulVec_mulVec,
          gt.g_mul_transpose hx, Matrix.one_mulVec]
      · simp [YMGaugeTransform.actField, η_pull, η, hj]
    have hint1 : Integrable (fun x => euclInner (ymRightInv2 L (gt.actConn A) (gt.actGauge ρ) x i) (φ x))
        volume := by
      have hcd : ContDiff ℝ ∞ (fun x => euclInner (ymRightInv2 L (gt.actConn A) (gt.actGauge ρ) x i) (φ x)) :=
        ContDiff.sum fun a _ => contDiff_mul_of_tsupport_subset hU
          (fun x hx => contDiffAt_pi.mp (contDiffAt_pi.mp (he'_cd x hx) i) a)
          (contDiff_pi.mp hφ a) (hφ_supp_a a)
      exact hcd.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
          by_contra hnot; exact hx (by simp [euclInner, image_eq_zero_of_notMem_tsupport hnot]))
    have hint2 : Integrable (fun x => euclInner (gt.g x *ᵥ ymRightInv2 L A ρ x i) (φ x)) volume := by
      have hcd : ContDiff ℝ ∞ (fun x => euclInner (gt.g x *ᵥ ymRightInv2 L A ρ x i) (φ x)) :=
        ContDiff.sum fun a _ => contDiff_mul_of_tsupport_subset hU
          (fun x hx => contDiffAt_pi.mp (gt.g_mulVec_contDiffAt hx (contDiffAt_pi.mp (he_cd x hx) i)) a)
          (contDiff_pi.mp hφ a) (hφ_supp_a a)
      exact hcd.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
          by_contra hnot; exact hx (by simp [euclInner, image_eq_zero_of_notMem_tsupport hnot]))
    have hsplit : (fun x => euclInner
          (ymRightInv2 L (gt.actConn A) (gt.actGauge ρ) x i - gt.g x *ᵥ ymRightInv2 L A ρ x i) (φ x)) =
        fun x => euclInner (ymRightInv2 L (gt.actConn A) (gt.actGauge ρ) x i) (φ x) -
          euclInner (gt.g x *ᵥ ymRightInv2 L A ρ x i) (φ x) := by
      funext x; simp only [euclInner, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have hI1 : ∫ x : Vec n, euclInner (ymRightInv2 L (gt.actConn A) (gt.actGauge ρ) x i) (φ x) =
        ∫ x : Vec n, ∑ p : Fin n × Fin d,
          ymFlat η x p * (ymLeftInv2 L (gt.actConn A)).adj.apply (gt.actGauge ρ) x p := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Fintype.sum_prod_type]
      have hsum_j : ∀ j : Fin n, ∑ a : Fin d,
            ymFlat η x (j, a) * (ymLeftInv2 L (gt.actConn A)).adj.apply (gt.actGauge ρ) x (j, a) =
          if j = i then euclInner (ymRightInv2 L (gt.actConn A) (gt.actGauge ρ) x i) (φ x) else 0 := fun j => by
        by_cases hj : j = i
        · subst hj
          simp only [↓reduceIte, ymFlat, η, euclInner, ymRightInv2, ymUnflat]
          exact Finset.sum_congr rfl fun a _ => mul_comm _ _
        · simp [ymFlat, η, hj]
      simp only [hsum_j, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hI2 : ∫ x : Vec n, euclInner (gt.g x *ᵥ ymRightInv2 L A ρ x i) (φ x) =
        ∫ x : Vec n, ∑ p : Fin n × Fin d,
          ymFlat η_pull x p * (ymLeftInv2 L A).adj.apply ρ x p := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [euclInner_mulVec_left, Fintype.sum_prod_type]
      have hsum_j : ∀ j : Fin n, ∑ a : Fin d,
            ymFlat η_pull x (j, a) * (ymLeftInv2 L A).adj.apply ρ x (j, a) =
          if j = i then euclInner (ymRightInv2 L A ρ x i) ((gt.g x)ᵀ *ᵥ φ x) else 0 := fun j => by
        by_cases hj : j = i
        · subst hj
          simp only [↓reduceIte, ymFlat, η_pull, euclInner, ymRightInv2, ymUnflat]
          exact Finset.sum_congr rfl fun a _ => mul_comm _ _
        · simp [ymFlat, η_pull, hj]
      simp only [hsum_j, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hadj1 := (ymLeftInv2 L (gt.actConn A)).adj_integral_on hU
      (ymLeftInv2_smoothOn L hA' hirr') hη_flat_cd hη_flat_cs hη_flat_supp hρ'
    have hadj2 := (ymLeftInv2 L A).adj_integral_on hU
      (ymLeftInv2_smoothOn L hA hirr) hη_pull_flat_cd hη_pull_flat_cs hη_pull_flat_supp hρ
    have hEq_int :
        ∫ x : Vec n, ∑ b : Fin d,
          (ymLeftInv2 L (gt.actConn A)).apply (ymFlat η) x b * gt.actGauge ρ x b =
        ∫ x : Vec n, ∑ b : Fin d,
          (ymLeftInv2 L A).apply (ymFlat η_pull) x b * ρ x b := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ U
      · have hnear_f : ymFlat η =ᶠ[𝓝 x] ymFlat (gt.actField η_pull) := by
          filter_upwards [hU.mem_nhds hx] with y hy
          funext p
          simp only [ymFlat, hact_eq y hy]
        have heq_op : (ymLeftInv2 L (gt.actConn A)).apply (ymFlat η) x =
            (ymLeftInv2 L (gt.actConn A)).apply (ymFlat (gt.actField η_pull)) x := by
          funext b
          unfold DiffOp3.apply
          refine Finset.sum_congr rfl fun a _ => ?_
          have ha : (fun y => ymFlat η y a) =ᶠ[𝓝 x] fun y => ymFlat (gt.actField η_pull) y a :=
            hnear_f.mono fun y hy => congrFun hy a
          have hd1 : ∀ l, pderiv l (fun y => ymFlat η y a) =ᶠ[𝓝 x]
              pderiv l (fun y => ymFlat (gt.actField η_pull) y a) := fun l => by
            filter_upwards [eventually_eventually_nhds.mpr ha] with y hy
            exact pderiv_congr l hy
          have hd2 : ∀ j l,
              (fun y => pderiv j (fun z => pderiv l (fun w => ymFlat η w a) z) y) =ᶠ[𝓝 x]
              fun y => pderiv j (fun z => pderiv l (fun w => ymFlat (gt.actField η_pull) w a) z) y :=
            fun j l => by
              filter_upwards [eventually_eventually_nhds.mpr (hd1 l)] with y hy
              exact pderiv_congr j hy
          have hd3 : ∀ m j l,
              pderiv m (fun y => pderiv j (fun z => pderiv l (fun w => ymFlat η w a) z) y) x =
              pderiv m (fun y => pderiv j (fun z => pderiv l (fun w => ymFlat (gt.actField η_pull) w a) z) y) x :=
            fun m j l => pderiv_congr m (hd2 j l)
          have h0x : ymFlat η x a = ymFlat (gt.actField η_pull) x a := ha.self_of_nhds
          have h1x : ∀ l, pderiv l (fun y => ymFlat η y a) x =
              pderiv l (fun y => ymFlat (gt.actField η_pull) y a) x := fun l => (hd1 l).self_of_nhds
          have h2x : ∀ j l, pderiv j (fun z => pderiv l (fun w => ymFlat η w a) z) x =
              pderiv j (fun z => pderiv l (fun w => ymFlat (gt.actField η_pull) w a) z) x :=
            fun j l => (hd2 j l).self_of_nhds
          simp only [h0x, h1x, h2x, hd3]
        rw [heq_op, ymLeftInv2_gauge_cov L hU gt hA (fun _ _ => hη_pull_cd.contDiffAt) hx (hirr x hx)]
        exact gt.euclInner_g_mulVec hx ((ymLeftInv2 L A).apply (ymFlat η_pull) x) (ρ x)
      · have hη_near : ymFlat η =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds
            (fun hm => hx (hη_flat_supp hm))] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hηp_near : ymFlat η_pull =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds
            (fun hm => hx (hη_pull_flat_supp hm))] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        rw [(ymLeftInv2 L (gt.actConn A)).apply_eq_zero_of_eventuallyEq_zero hη_near,
          (ymLeftInv2 L A).apply_eq_zero_of_eventuallyEq_zero hηp_near]
        simp
    rw [hsplit, integral_sub hint1 hint2, hI1, hI2, ← hadj1, ← hadj2, hEq_int, sub_self]
  intro x hx
  funext i
  exact sub_eq_zero.mp (hcomp i x hx)

theorem targetCovariance_proved : TargetCovariance := by
  intro n d L U hU gt A hA
  exact ⟨fun x hx s r m k => ymCurvatureDeriv2_gauge_cov L hU gt hA hx s r m k,
    fun x hx => ymGram2_gauge_cov L hU gt hA hx,
    fun x hx => ymGram2_det_gauge_inv L hU gt hA hx,
    fun x hx => ymProlongedIrreducible_gauge_iff L hU gt hA hx,
    fun {η} hη x hx s r m k => ymCurvDeriv2Op_gauge_cov L hU gt hA hη hx s r m k,
    fun hirr {ρ} hρ => ymRightInv2_gauge_cov L hU gt hA hirr hρ⟩

def so3ZRotMat (α : Vec 3 → ℝ) (x : Vec 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![ ![Real.cos (α x), -Real.sin (α x), 0],
     ![Real.sin (α x),  Real.cos (α x), 0],
     ![0,               0,              1] ]

def so3ZRotTheta (α : Vec 3 → ℝ) : YMField 3 3 := fun x i =>
  -(pderiv i α x) • eVec (2 : Fin 3)

def so3ZRot (α : Vec 3 → ℝ) (hα : ContDiff ℝ ∞ α) : YMGaugeTransform su2 (Set.univ : Set (Vec 3)) where
  g := so3ZRotMat α
  θ := so3ZRotTheta α
  g_smooth := fun x _ i j => by
    fin_cases i <;> fin_cases j <;> simp [so3ZRotMat]
    · exact Real.contDiff_cos.contDiffAt.comp x hα.contDiffAt
    · exact (Real.contDiff_sin.contDiffAt.comp x hα.contDiffAt).neg
    · exact contDiffAt_const
    · exact Real.contDiff_sin.contDiffAt.comp x hα.contDiffAt
    · exact Real.contDiff_cos.contDiffAt.comp x hα.contDiffAt
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact contDiffAt_const
  θ_smooth := fun x _ =>
    contDiffAt_pi.mpr fun i => ((pderiv_contDiffAt i hα.contDiffAt).neg).smul contDiffAt_const
  g_orth := fun x _ => by
    have hcs : Real.cos (α x) ^ 2 + Real.sin (α x) ^ 2 = 1 := Real.cos_sq_add_sin_sq (α x)
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [so3ZRotMat]
    · linarith
    · ring
    · ring
    · linarith
  g_bracket := fun x _ X Y => by
    have hcs : Real.cos (α x) ^ 2 + Real.sin (α x) ^ 2 = 1 := Real.cos_sq_add_sin_sq (α x)
    funext a
    fin_cases a <;>
      simp [so3ZRotMat, su2, su2Bracket, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · ring
    · ring
    · calc X 0 * Y 1 - X 1 * Y 0
          = (Real.cos (α x) ^ 2 + Real.sin (α x) ^ 2) * (X 0 * Y 1 - X 1 * Y 0) := by rw [hcs, one_mul]
        _ = _ := by ring
  g_pderiv := fun x _ i v => by
    have hcd : ContDiff ℝ ∞ (fun y : Vec 3 => so3ZRotMat α y *ᵥ v) := by
      refine contDiff_pi.mpr fun a => ?_
      fin_cases a <;> simp [so3ZRotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · exact ((Real.contDiff_cos.comp hα).mul contDiff_const).add
          (((Real.contDiff_sin.comp hα).mul contDiff_const).neg)
      · exact ((Real.contDiff_sin.comp hα).mul contDiff_const).add
          ((Real.contDiff_cos.comp hα).mul contDiff_const)
      · exact contDiff_const
    have hα_d : HasDerivAt (fun s : ℝ => α (x + s • eVec i)) (pderiv i α x) 0 :=
      hasDerivAt_pderiv_line i (hα.contDiffAt.differentiableAt (by simp))
    have hcos_d : HasDerivAt (fun s : ℝ => Real.cos (α (x + s • eVec i)))
        (-Real.sin (α x) * pderiv i α x) 0 := by
      simpa [zero_smul, add_zero] using hα_d.cos
    have hsin_d : HasDerivAt (fun s : ℝ => Real.sin (α (x + s • eVec i)))
        (Real.cos (α x) * pderiv i α x) 0 := by
      simpa [zero_smul, add_zero] using hα_d.sin
    have h0 : pderiv i (fun y => (so3ZRotMat α y *ᵥ v) 0) x =
        (-su2.bracket (so3ZRotTheta α x i) (so3ZRotMat α x *ᵥ v)) 0 := by
      have hfn : (fun y : Vec 3 => (so3ZRotMat α y *ᵥ v) 0) =
          fun y => Real.cos (α y) * v 0 + -(Real.sin (α y)) * v 1 := by
        funext y; simp [so3ZRotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hfn]
      have hd_line : HasDerivAt (fun s : ℝ =>
          Real.cos (α (x + s • eVec i)) * v 0 + -(Real.sin (α (x + s • eVec i))) * v 1)
          ((-Real.sin (α x) * pderiv i α x) * v 0 + (-(Real.cos (α x) * pderiv i α x)) * v 1) 0 :=
        (hcos_d.mul_const (v 0)).fun_add (hsin_d.neg.mul_const (v 1))
      have hp := hasDerivAt_pderiv_line (f := fun y => Real.cos (α y) * v 0 + -(Real.sin (α y)) * v 1)
        (x := x) i ((contDiff_pi.mp hcd 0).contDiffAt.differentiableAt (by simp) |>.congr_of_eventuallyEq
          (Eventually.of_forall fun y => by simp [so3ZRotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]))
      rw [hp.unique hd_line]
      simp [so3ZRotTheta, so3ZRotMat, su2, su2Bracket, eVec, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
      ring
    have h1 : pderiv i (fun y => (so3ZRotMat α y *ᵥ v) 1) x =
        (-su2.bracket (so3ZRotTheta α x i) (so3ZRotMat α x *ᵥ v)) 1 := by
      have hfn : (fun y : Vec 3 => (so3ZRotMat α y *ᵥ v) 1) =
          fun y => Real.sin (α y) * v 0 + Real.cos (α y) * v 1 := by
        funext y; simp [so3ZRotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hfn]
      have hd_line : HasDerivAt (fun s : ℝ =>
          Real.sin (α (x + s • eVec i)) * v 0 + Real.cos (α (x + s • eVec i)) * v 1)
          ((Real.cos (α x) * pderiv i α x) * v 0 + (-Real.sin (α x) * pderiv i α x) * v 1) 0 :=
        (hsin_d.mul_const (v 0)).fun_add (hcos_d.mul_const (v 1))
      have hp := hasDerivAt_pderiv_line (f := fun y => Real.sin (α y) * v 0 + Real.cos (α y) * v 1)
        (x := x) i ((contDiff_pi.mp hcd 1).contDiffAt.differentiableAt (by simp) |>.congr_of_eventuallyEq
          (Eventually.of_forall fun y => by simp [so3ZRotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]))
      rw [hp.unique hd_line]
      simp [so3ZRotTheta, so3ZRotMat, su2, su2Bracket, eVec, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
      ring
    have h2 : pderiv i (fun y => (so3ZRotMat α y *ᵥ v) 2) x =
        (-su2.bracket (so3ZRotTheta α x i) (so3ZRotMat α x *ᵥ v)) 2 := by
      have hfn : (fun y : Vec 3 => (so3ZRotMat α y *ᵥ v) 2) = fun _ => v 2 := by
        funext y; simp [so3ZRotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hfn, pderiv_const]
      simp [so3ZRotTheta, so3ZRotMat, su2, su2Bracket, eVec]
    funext a
    rw [← pderiv_pi_apply i a (hcd.contDiffAt.differentiableAt (by simp))]
    match a with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2
  θ_mc := fun x _ i j => by
    unfold so3ZRotTheta
    rw [su2.bracket_smul_left, su2.bracket_smul_right, su2.bracket_self, smul_zero, smul_zero, add_zero]
    have hcomm : pderiv i (pderiv j α) x = pderiv j (pderiv i α) x := pderiv_comm i j hα.contDiffAt
    have hpi : ∀ (m k : Fin 3),
        pderiv m (fun y => -(pderiv k α y) • eVec (2 : Fin 3)) x =
          -(pderiv m (pderiv k α) x) • eVec (2 : Fin 3) := fun m k => by
      have hcd_k : DifferentiableAt ℝ (fun y => -(pderiv k α y) • eVec (2 : Fin 3)) x :=
        ((pderiv_contDiffAt k hα.contDiffAt).neg.smul contDiffAt_const).differentiableAt (by simp)
      funext a
      rw [← pderiv_pi_apply m a hcd_k]
      by_cases ha : a = 2
      · subst ha
        have hfn : (fun y => (-(pderiv k α y) • eVec (2 : Fin 3)) 2) = fun y => -(pderiv k α y) := by
          funext y; simp [eVec]
        rw [hfn, pderiv_neg m]
        simp [eVec]
      · have hfn : (fun y => (-(pderiv k α y) • eVec (2 : Fin 3)) a) = fun _ => (0 : ℝ) := by
          funext y; simp [eVec, ha]
        rw [hfn, pderiv_const]
        simp [eVec, ha]
    rw [hpi i j, hpi j i, hcomm, sub_self]

end Gromov.Physics.YangMills.Prolonged
end
