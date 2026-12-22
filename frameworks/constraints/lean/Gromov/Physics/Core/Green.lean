module

public import Gromov.Physics.Core.Divergence
public import Gromov.Physics.YangMills.Defs
public import Gromov.Physics.ScalarCurvature.Defs
public import Gromov.Physics.Einstein.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology
open Filter Topology Set MeasureTheory
open Gromov.Physics.YangMills Gromov.Physics.ScalarCurvature Gromov.Physics.Einstein

namespace Gromov.Physics

variable {n d : ℕ}

private lemma pderiv_zero_fun {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin n) (x : Vec n) : pderiv i (0 : Vec n → F) x = 0 :=
  pderiv_const i (0 : F) x

theorem ym_green (L : MetricLieAlg d) {A e : YMField n d} {φ : YMGauge n d} {x : Vec n}
    (he : DifferentiableAt ℝ e x) (hφ : DifferentiableAt ℝ φ x) :
    euclInner (ymGauss L A e x) (φ x) - ∑ i : Fin n, euclInner (e x i) (ymCovDeriv L A φ x i) =
      -∑ i : Fin n, pderiv i (fun y => euclInner (e y i) (φ y)) x := by
  have he_i : ∀ i a, DifferentiableAt ℝ (fun y => e y i a) x := fun i a =>
    differentiableAt_pi.mp (differentiableAt_pi.mp he i) a
  have hφ_a : ∀ a, DifferentiableAt ℝ (fun y => φ y a) x := fun a =>
    differentiableAt_pi.mp hφ a
  have hp_inner : ∀ i : Fin n,
      pderiv i (fun y => euclInner (e y i) (φ y)) x =
        euclInner (pderiv i (fun y => e y i) x) (φ x) + euclInner (e x i) (pderiv i φ x) := by
    intro i
    unfold euclInner
    rw [pderiv_sum Finset.univ i fun a _ => (he_i i a).fun_mul (hφ_a a)]
    simp_rw [fun a => pderiv_mul i (he_i i a) (hφ_a a), Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [pderiv_pi_apply i a (differentiableAt_pi.mp he i)]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [pderiv_pi_apply i a hφ]
  simp_rw [hp_inner]
  unfold ymGauss ymCovDeriv
  rw [euclInner_neg_left]
  have hsum_left : euclInner (∑ i : Fin n, (pderiv i (fun y => e y i) x + L.bracket (A x i) (e x i))) (φ x) =
      ∑ i : Fin n, (euclInner (pderiv i (fun y => e y i) x) (φ x) +
                    euclInner (L.bracket (A x i) (e x i)) (φ x)) := by
    unfold euclInner
    simp_rw [Finset.sum_apply, Pi.add_apply, Finset.sum_mul, add_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_add_distrib]
  rw [hsum_left]
  simp_rw [euclInner_add_right, Finset.sum_add_distrib]
  have had : ∑ i : Fin n, (euclInner (L.bracket (A x i) (e x i)) (φ x) +
      euclInner (e x i) (L.bracket (A x i) (φ x))) = 0 :=
    Finset.sum_eq_zero fun i _ => L.ad_invariant (A x i) (e x i) (φ x)
  rw [Finset.sum_add_distrib] at had
  linarith

theorem ym_formal_adjoint (L : MetricLieAlg d) {A e : YMField n d} {φ : YMGauge n d}
    (hA : ContDiff ℝ ∞ A) (he : ContDiff ℝ ∞ e) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport e ∨ HasCompactSupport φ) :
    ∫ x : Vec n, euclInner (ymGauss L A e x) (φ x) =
      ∫ x : Vec n, ∑ i : Fin n, euclInner (e x i) (ymCovDeriv L A φ x i) := by
  have he_i : ∀ i, ContDiff ℝ ∞ (fun y => e y i) := fun i => contDiff_pi.mp he i
  have hA_i : ∀ i, ContDiff ℝ ∞ (fun y => A y i) := fun i => contDiff_pi.mp hA i
  have hG_cd : ContDiff ℝ ∞ (ymGauss L A e) := by
    unfold ymGauss
    exact (ContDiff.sum fun i _ =>
      (pderiv_contDiff i (he_i i)).add (L.bracket_contDiff (hA_i i) (he_i i))).neg
  have hD_cd : ∀ i, ContDiff ℝ ∞ (fun y => ymCovDeriv L A φ y i) := fun i =>
    (pderiv_contDiff i hφ).add (L.bracket_contDiff (hA_i i) hφ)
  have hinner_cd : ∀ {u v : Vec n → Vec d}, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
      ContDiff ℝ ∞ (fun y => euclInner (u y) (v y)) := fun hu hv =>
    ContDiff.sum fun a _ => (contDiff_pi.mp hu a).mul (contDiff_pi.mp hv a)
  have hcs_e_i : ∀ i, HasCompactSupport e → HasCompactSupport (fun y => e y i) := fun i hce =>
    hce.mono fun x hx => by
      simp only [Function.mem_support, ne_eq] at hx ⊢
      intro h0; exact hx (congrFun h0 i)
  have hcs_G : HasCompactSupport e → HasCompactSupport (ymGauss L A e) := fun hce => by
    refine HasCompactSupport.of_support_subset_isCompact hce.isCompact fun x hx => ?_
    by_contra hnot
    have hnear : e =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport e).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have h0 : ymGauss L A e x = 0 := by
      unfold ymGauss
      have hterm : ∀ i, pderiv i (fun y => e y i) x + L.bracket (A x i) (e x i) = 0 := fun i => by
        have hni : (fun y => e y i) =ᶠ[𝓝 x] 0 := hnear.mono fun y hy => by simp [hy]
        rw [pderiv_congr i hni, pderiv_zero_fun, hnear.self_of_nhds]
        simp [L.bracket_zero_right]
      simp [hterm]
    exact hx h0
  have hcs_D : ∀ i, HasCompactSupport φ → HasCompactSupport (fun y => ymCovDeriv L A φ y i) :=
    fun i hcφ => by
      refine HasCompactSupport.of_support_subset_isCompact hcφ.isCompact fun x hx => ?_
      by_contra hnot
      have hnear : φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have h0 : ymCovDeriv L A φ x i = 0 := by
        unfold ymCovDeriv
        rw [pderiv_congr i hnear, pderiv_zero_fun, hnear.self_of_nhds]
        simp [L.bracket_zero_right]
      exact hx h0
  have hcs_eucl : ∀ {u v : Vec n → Vec d}, (HasCompactSupport u ∨ HasCompactSupport v) →
      HasCompactSupport (fun y => euclInner (u y) (v y)) := fun huv => by
    rcases huv with hu | hv
    · exact hu.mono fun x hx => by
        simp only [Function.mem_support, ne_eq] at hx ⊢
        intro h0; exact hx (by simp [euclInner, h0])
    · exact hv.mono fun x hx => by
        simp only [Function.mem_support, ne_eq] at hx ⊢
        intro h0; exact hx (by simp [euclInner, h0])
  have hint1 : Integrable (fun x => euclInner (ymGauss L A e x) (φ x)) volume :=
    (hinner_cd hG_cd hφ).continuous.integrable_of_hasCompactSupport
      (hcs_eucl (hc.imp hcs_G id))
  have hint2 : Integrable (fun x => ∑ i : Fin n, euclInner (e x i) (ymCovDeriv L A φ x i)) volume :=
    integrable_sum_finset Finset.univ fun i _ =>
      (hinner_cd (he_i i) (hD_cd i)).continuous.integrable_of_hasCompactSupport
        (hcs_eucl (hc.imp (hcs_e_i i) (hcs_D i)))
  have hdiff : ∫ x : Vec n, (euclInner (ymGauss L A e x) (φ x) -
      ∑ i : Fin n, euclInner (e x i) (ymCovDeriv L A φ x i)) = 0 := by
    have hpt : (fun x => euclInner (ymGauss L A e x) (φ x) -
        ∑ i : Fin n, euclInner (e x i) (ymCovDeriv L A φ x i)) =
        fun x => -∑ i : Fin n, pderiv i (fun y => euclInner (e y i) (φ y)) x :=
      funext fun x => ym_green L (he.differentiable (by simp) x) (hφ.differentiable (by simp) x)
    rw [hpt, integral_neg]
    have hsum0 : ∫ x : Vec n, ∑ i : Fin n, pderiv i (fun y => euclInner (e y i) (φ y)) x = 0 := by
      rw [integral_sum_finset Finset.univ fun i _ =>
        (pderiv_contDiff i (hinner_cd (he_i i) hφ)).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_pderiv i (hcs_eucl (hc.imp (hcs_e_i i) id)))]
      exact Finset.sum_eq_zero fun i _ =>
        integral_pderiv_eq_zero i (hinner_cd (he_i i) hφ) (hcs_eucl (hc.imp (hcs_e_i i) id))
    rw [hsum0, neg_zero]
  rw [integral_sub hint1 hint2] at hdiff
  linarith

lemma covDerivMat_symm {g T : Vec n → SMat n} {x : Vec n}
    (hs : ∀ᶠ y in 𝓝 x, IsSymm (T y)) (a i j : Fin n) :
    covDerivMat g T x a i j = covDerivMat g T x a j i := by
  unfold covDerivMat
  rw [pderiv_congr a (hs.mono fun y hy => hy i j)]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hs.self_of_nhds m j, hs.self_of_nhds i m]
  ring

lemma divCovec_add {g : Vec n → SMat n} {A B : Vec n → Vec n} {x : Vec n}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    divCovec g (fun y c => A y c + B y c) x = divCovec g A x + divCovec g B x := by
  unfold divCovec covDerivVec
  have hstep : ∀ i j, pderiv i (fun y => A y j + B y j) x -
      ∑ l, christoffel g x l i j * (A x l + B x l) =
      (pderiv i (fun y => A y j) x - ∑ l, christoffel g x l i j * A x l) +
      (pderiv i (fun y => B y j) x - ∑ l, christoffel g x l i j * B x l) := by
    intro i j
    rw [pderiv_add i (differentiableAt_pi.mp hA j) (differentiableAt_pi.mp hB j)]
    simp_rw [mul_add, Finset.sum_add_distrib]; ring
  simp_rw [hstep, mul_add, Finset.sum_add_distrib]

lemma divCovec_sub {g : Vec n → SMat n} {A B : Vec n → Vec n} {x : Vec n}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    divCovec g (fun y c => A y c - B y c) x = divCovec g A x - divCovec g B x := by
  unfold divCovec covDerivVec
  have hstep : ∀ i j, pderiv i (fun y => A y j - B y j) x -
      ∑ l, christoffel g x l i j * (A x l - B x l) =
      (pderiv i (fun y => A y j) x - ∑ l, christoffel g x l i j * A x l) -
      (pderiv i (fun y => B y j) x - ∑ l, christoffel g x l i j * B x l) := by
    intro i j
    rw [pderiv_sub i (differentiableAt_pi.mp hA j) (differentiableAt_pi.mp hB j)]
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  simp_rw [hstep, mul_sub, Finset.sum_sub_distrib]

lemma divCovec_const_mul {g : Vec n → SMat n} {A : Vec n → Vec n} {x : Vec n}
    (c : ℝ) (hA : DifferentiableAt ℝ A x) :
    divCovec g (fun y k => c * A y k) x = c * divCovec g A x := by
  unfold divCovec covDerivVec
  have hstep : ∀ i j, pderiv i (fun y => c * A y j) x -
      ∑ l, christoffel g x l i j * (c * A x l) =
      c * (pderiv i (fun y => A y j) x - ∑ l, christoffel g x l i j * A x l) := by
    intro i j
    rw [pderiv_const_mul i c (differentiableAt_pi.mp hA j)]
    have hsum : ∑ l, christoffel g x l i j * (c * A x l) =
        c * ∑ l, christoffel g x l i j * A x l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [hsum]; ring
  simp_rw [hstep, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma innerMat_metric_right {g : Vec n → SMat n} {h : SMat n} {x : Vec n} (hg : IsMetricAt g x) :
    innerMat g h (g x) x = ∑ i, ∑ j, invMetric g x i j * h i j := by
  have hdet := hg.det_ne_zero
  unfold innerMat
  have hstep : ∀ i j, ∑ a, ∑ b, invMetric g x i a * invMetric g x j b * h i j * g x a b =
      invMetric g x i j * h i j := by
    intro i j
    have ha : ∀ a, ∑ b, invMetric g x i a * invMetric g x j b * h i j * g x a b =
        invMetric g x i a * h i j * (if j = a then 1 else 0) := by
      intro a
      rw [← inv_mul_sum hdet j a, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [invMetric, hg.symm a b]; ring
    simp [ha]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hstep i j

lemma innerMat_comm {g : Vec n → SMat n} {A B : SMat n} {x : Vec n} (hg : IsMetricAt g x) :
    innerMat g A B x = innerMat g B A x := by
  unfold innerMat
  have h1 : ∀ i, ∑ j, ∑ a, ∑ b, invMetric g x i a * invMetric g x j b * A i j * B a b =
      ∑ a, ∑ b, ∑ j, invMetric g x i a * invMetric g x j b * A i j * B a b := by
    intro i
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by
      rw [invMetric, isSymm_inv hg.symm i a, isSymm_inv hg.symm j b]; ring

lemma innerMat_add_right {g : Vec n → SMat n} {A B C : SMat n} {x : Vec n} :
    innerMat g A (fun i j => B i j + C i j) x = innerMat g A B x + innerMat g A C x := by
  unfold innerMat
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma innerMat_sub_right {g : Vec n → SMat n} {A B C : SMat n} {x : Vec n} :
    innerMat g A (fun i j => B i j - C i j) x = innerMat g A B x - innerMat g A C x := by
  unfold innerMat
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma innerMat_smul_right {g : Vec n → SMat n} {A B : SMat n} {x : Vec n} (c : ℝ) :
    innerMat g A (fun i j => c * B i j) x = c * innerMat g A B x := by
  unfold innerMat
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem adjScalar_symm {g : Vec n → SMat n} {f : Vec n → ℝ} {x : Vec n}
    (hg : IsMetricAt g x) (hf : ContDiffAt ℝ ∞ f x) :
    IsSymm (adjScalar g f x) := by
  intro i j
  unfold adjScalar
  rw [hessian_symm hg hf i j, hg.symm i j, ricci_symm hg i j]

def scalarFlux (g h : Vec n → SMat n) (f : Vec n → ℝ) (y : Vec n) (i : Fin n) : ℝ :=
  (∑ b, ∑ j, invMetric g y b j * (covDerivMat g h y b i j * f y - h y i j * pderiv b f y)) -
  (∑ p, ∑ q, invMetric g y p q * (covDerivMat g h y i p q * f y - h y p q * pderiv i f y))

theorem scalar_green {g h : Vec n → SMat n} {f : Vec n → ℝ} {x : Vec n}
    (hg : IsMetricAt g x) (hh : ContDiffAt ℝ ∞ h x) (hf : ContDiffAt ℝ ∞ f x)
    (hsym : ∀ᶠ y in 𝓝 x, IsSymm (h y)) :
    linScalar g h x * f x - innerMat g (h x) (adjScalar g f x) x =
      divCovec g (scalarFlux g h f) x := by
  have hdh : DifferentiableAt ℝ h x := hh.differentiableAt (by simp)
  have hdf : DifferentiableAt ℝ f x := hf.differentiableAt (by simp)
  have hnabh_cd : ContDiffAt ℝ ∞ (covDerivMat g h) x :=
    contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      covDerivMat_contDiffAt hg hh a i j
  have hdf_vec_cd : ContDiffAt ℝ ∞ (fun y k => pderiv k f y) x :=
    contDiffAt_pi.mpr fun k => pderiv_contDiffAt k hf
  let S1 : Vec n → Fin n → SMat n := fun y b i j => covDerivMat g h y b i j * f y
  let S2 : Vec n → Fin n → SMat n := fun y b i j => h y i j * pderiv b f y
  have hS1_diff : DifferentiableAt ℝ S1 x :=
    differentiableAt_pi.mpr fun b => differentiableAt_pi.mpr fun i =>
      differentiableAt_pi.mpr fun j =>
        (differentiableAt_pi.mp (differentiableAt_pi.mp (differentiableAt_pi.mp
          (hnabh_cd.differentiableAt (by simp)) b) i) j).fun_mul hdf
  have hS2_diff : DifferentiableAt ℝ S2 x :=
    differentiableAt_pi.mpr fun b => differentiableAt_pi.mpr fun i =>
      differentiableAt_pi.mpr fun j =>
        (differentiableAt_pi.mp (differentiableAt_pi.mp hdh i) j).fun_mul
          (differentiableAt_pi.mp (hdf_vec_cd.differentiableAt (by simp)) b)
  let U1 : Vec n → Vec n := fun y i => ∑ b, ∑ j, invMetric g y b j * S1 y b i j
  let U2 : Vec n → Vec n := fun y i => ∑ b, ∑ j, invMetric g y b j * S2 y b i j
  let V1 : Vec n → Vec n := fun y i => ∑ p, ∑ q, invMetric g y p q * S1 y i p q
  let V2 : Vec n → Vec n := fun y i => ∑ p, ∑ q, invMetric g y p q * S2 y i p q
  have hinv_d : ∀ a b, DifferentiableAt ℝ (fun y => invMetric g y a b) x := fun a b =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg) a) b).differentiableAt (by simp)
  have hU1_d : DifferentiableAt ℝ U1 x :=
    differentiableAt_pi.mpr fun i => DifferentiableAt.fun_sum fun b _ =>
      DifferentiableAt.fun_sum fun j _ =>
        (hinv_d b j).fun_mul (differentiableAt_pi.mp (differentiableAt_pi.mp (differentiableAt_pi.mp hS1_diff b) i) j)
  have hU2_d : DifferentiableAt ℝ U2 x :=
    differentiableAt_pi.mpr fun i => DifferentiableAt.fun_sum fun b _ =>
      DifferentiableAt.fun_sum fun j _ =>
        (hinv_d b j).fun_mul (differentiableAt_pi.mp (differentiableAt_pi.mp (differentiableAt_pi.mp hS2_diff b) i) j)
  have hV1_d : DifferentiableAt ℝ V1 x :=
    differentiableAt_pi.mpr fun i => DifferentiableAt.fun_sum fun p _ =>
      DifferentiableAt.fun_sum fun q _ =>
        (hinv_d p q).fun_mul (differentiableAt_pi.mp (differentiableAt_pi.mp (differentiableAt_pi.mp hS1_diff i) p) q)
  have hV2_d : DifferentiableAt ℝ V2 x :=
    differentiableAt_pi.mpr fun i => DifferentiableAt.fun_sum fun p _ =>
      DifferentiableAt.fun_sum fun q _ =>
        (hinv_d p q).fun_mul (differentiableAt_pi.mp (differentiableAt_pi.mp (differentiableAt_pi.mp hS2_diff i) p) q)
  have hflux_eq : scalarFlux g h f = fun y i => (U1 y i - U2 y i) - (V1 y i - V2 y i) := by
    funext y i
    simp only [scalarFlux, U1, U2, V1, V2, S1, S2, mul_sub, Finset.sum_sub_distrib]
  rw [hflux_eq,
    divCovec_sub (A := fun y i => U1 y i - U2 y i) (B := fun y i => V1 y i - V2 y i)
      (hU1_d.fun_sub hU2_d) (hV1_d.fun_sub hV2_d),
    divCovec_sub hU1_d hU2_d, divCovec_sub hV1_d hV2_d]
  have hc1 : ∀ a b i j, covDeriv3 g S1 x a b i j =
      covDeriv3 g (covDerivMat g h) x a b i j * f x + covDerivMat g h x b i j * pderiv a f x :=
    fun a b i j => covDeriv3_mul_scalar (hnabh_cd.differentiableAt (by simp)) hdf a b i j
  have hc2 : ∀ a b i j, covDeriv3 g S2 x a b i j =
      hessian g f x a b * h x i j + pderiv b f x * covDerivMat g h x a i j := by
    intro a b i j
    have hcomm : S2 = fun y c p q => pderiv c f y * h y p q := by
      funext y c p q; simp [S2, mul_comm]
    rw [hcomm, covDeriv3_vec_mul_mat (hdf_vec_cd.differentiableAt (by simp)) hdh a b i j]
    rfl

  have hdivU : divCovec g U1 x - divCovec g U2 x =
      (∑ a, ∑ b, ∑ i, ∑ j, invMetric g x a i * invMetric g x b j *
        covDeriv3 g (covDerivMat g h) x a b i j) * f x -
      innerMat g (h x) (hessian g f x) x := by
    unfold divCovec
    dsimp only [U1, U2]
    simp_rw [covDerivVec_contract13 hg hS1_diff, covDerivVec_contract13 hg hS2_diff,
      hc1, hc2, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    have hcross :
        (∑ a, ∑ i, ∑ b, ∑ j, invMetric g x a i * (invMetric g x b j * (covDerivMat g h x b i j * pderiv a f x))) =
        (∑ a, ∑ i, ∑ b, ∑ j, invMetric g x a i * (invMetric g x b j * (pderiv b f x * covDerivMat g h x a i j))) := by
      have h1 : ∀ a, ∑ i, ∑ b, ∑ j, invMetric g x a i * (invMetric g x b j * (covDerivMat g h x b i j * pderiv a f x)) =
          ∑ b, ∑ j, ∑ i, invMetric g x a i * (invMetric g x b j * (covDerivMat g h x b i j * pderiv a f x)) := by
        intro a; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun i _ => ?_
      rw [covDerivMat_symm hsym b i j]; ring
    have hlead :
        (∑ a, ∑ i, ∑ b, ∑ j, invMetric g x a i * (invMetric g x b j * (covDeriv3 g (covDerivMat g h) x a b i j * f x))) =
        (∑ a, ∑ b, ∑ i, ∑ j, invMetric g x a i * invMetric g x b j *
          covDeriv3 g (covDerivMat g h) x a b i j) * f x := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hhess :
        (∑ a, ∑ i, ∑ b, ∑ j, invMetric g x a i * (invMetric g x b j * (hessian g f x a b * h x i j))) =
        innerMat g (h x) (hessian g f x) x := by
      unfold innerMat
      have h1 : ∀ a, ∑ i, ∑ b, ∑ j, invMetric g x a i * (invMetric g x b j * (hessian g f x a b * h x i j)) =
          ∑ i, ∑ j, ∑ b, invMetric g x a i * (invMetric g x b j * (hessian g f x a b * h x i j)) :=
        fun a => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by
          rw [invMetric, isSymm_inv hg.symm a i, isSymm_inv hg.symm b j]; ring
    rw [hlead, hcross, hhess]
    ring

  have hdivV : divCovec g V1 x - divCovec g V2 x =
      (∑ a, ∑ b, ∑ i, ∑ j, invMetric g x a b * invMetric g x i j *
        covDeriv3 g (covDerivMat g h) x a b i j) * f x -
      laplacian g f x * traceMat g h x := by
    unfold divCovec
    dsimp only [V1, V2]
    simp_rw [covDerivVec_contract23 hg hS1_diff, covDerivVec_contract23 hg hS2_diff,
      hc1, hc2, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    have hcross :
        (∑ a, ∑ b, ∑ p, ∑ q, invMetric g x a b * (invMetric g x p q * (covDerivMat g h x b p q * pderiv a f x))) =
        (∑ a, ∑ b, ∑ p, ∑ q, invMetric g x a b * (invMetric g x p q * (pderiv b f x * covDerivMat g h x a p q))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
          rw [invMetric, isSymm_inv hg.symm a b]; ring
    have hlead :
        (∑ a, ∑ b, ∑ p, ∑ q, invMetric g x a b * (invMetric g x p q * (covDeriv3 g (covDerivMat g h) x a b p q * f x))) =
        (∑ a, ∑ b, ∑ i, ∑ j, invMetric g x a b * invMetric g x i j *
          covDeriv3 g (covDerivMat g h) x a b i j) * f x := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hlap :
        (∑ a, ∑ b, ∑ p, ∑ q, invMetric g x a b * (invMetric g x p q * (hessian g f x a b * h x p q))) =
        laplacian g f x * traceMat g h x := by
      unfold laplacian traceMat
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [hlead, hcross, hlap]
    ring
  rw [hdivU, hdivV]
  unfold linScalar adjScalar
  rw [innerMat_sub_right, innerMat_sub_right, innerMat_smul_right, innerMat_smul_right,
    innerMat_metric_right hg, innerMat_comm hg (A := ricci g x) (B := h x)]
  unfold traceMat
  ring

theorem scalar_formal_adjoint {g h : Vec n → SMat n} {f : Vec n → ℝ}
    (hg : IsMetric g) (hh : ContDiff ℝ ∞ h) (hsym : ∀ x, IsSymm (h x)) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport h ∨ HasCompactSupport f) :
    ∫ x : Vec n, linScalar g h x * f x * volDensity g x =
      ∫ x : Vec n, innerMat g (h x) (adjScalar g f x) x * volDensity g x := by
  have hinv_cd : ContDiff ℝ ∞ (invMetric g) :=
    contDiff_iff_contDiffAt.mpr fun x => invMetric_contDiffAt (hg.atPt x)
  have hvol_cd : ContDiff ℝ ∞ (volDensity g) :=
    contDiff_iff_contDiffAt.mpr fun x => volDensity_contDiffAt (hg.atPt x)
  have hric_cd : ContDiff ℝ ∞ (ricci g) :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
      contDiff_iff_contDiffAt.mpr fun x => ricci_contDiffAt (hg.atPt x) i j
  have hnabh_cd : ContDiff ℝ ∞ (covDerivMat g h) :=
    contDiff_pi.mpr fun a => contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
      contDiff_iff_contDiffAt.mpr fun x => covDerivMat_contDiffAt (hg.atPt x) hh.contDiffAt a i j
  have hnab2h_cd : ContDiff ℝ ∞ (covDeriv3 g (covDerivMat g h)) := by
    refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun b =>
      contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    unfold covDeriv3
    refine (pderiv_contDiff a (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hnabh_cd b) i) j)).sub ?_
    refine ContDiff.sum fun m _ => ?_
    have hch : ∀ p q r, ContDiff ℝ ∞ (fun y => christoffel g y p q r) := fun p q r =>
      contDiff_iff_contDiffAt.mpr fun x => christoffel_contDiffAt (hg.atPt x) p q r
    exact (((hch m a b).mul (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hnabh_cd m) i) j)).add
      ((hch m a i).mul (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hnabh_cd b) m) j))).add
      ((hch m a j).mul (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hnabh_cd b) i) m))
  have hlin_cd : ContDiff ℝ ∞ (linScalar g h) := by
    unfold linScalar innerMat
    refine ((ContDiff.sum fun a _ => ContDiff.sum fun b _ => ContDiff.sum fun i _ =>
      ContDiff.sum fun j _ =>
        ((contDiff_pi.mp (contDiff_pi.mp hinv_cd a) b).mul
          (contDiff_pi.mp (contDiff_pi.mp hinv_cd i) j)).mul
          (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hnab2h_cd a) b) i) j)).neg.add
      (ContDiff.sum fun a _ => ContDiff.sum fun b _ => ContDiff.sum fun i _ =>
        ContDiff.sum fun j _ =>
          ((contDiff_pi.mp (contDiff_pi.mp hinv_cd a) i).mul
            (contDiff_pi.mp (contDiff_pi.mp hinv_cd b) j)).mul
            (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hnab2h_cd a) b) i) j))).sub
      (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ContDiff.sum fun a _ =>
        ContDiff.sum fun b _ =>
          (((contDiff_pi.mp (contDiff_pi.mp hinv_cd i) a).mul
            (contDiff_pi.mp (contDiff_pi.mp hinv_cd j) b)).mul
            (contDiff_pi.mp (contDiff_pi.mp hric_cd i) j)).mul
            (contDiff_pi.mp (contDiff_pi.mp hh a) b))
  have hadj_cd : ContDiff ℝ ∞ (adjScalar g f) := by
    have hhess_cd : ContDiff ℝ ∞ (hessian g f) :=
      contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
        contDiff_iff_contDiffAt.mpr fun x =>
          covDerivVec_contDiffAt (hg.atPt x) (contDiffAt_pi.mpr fun k => pderiv_contDiffAt k hf.contDiffAt) i j
    have hlap_cd : ContDiff ℝ ∞ (laplacian g f) :=
      ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
        (contDiff_pi.mp (contDiff_pi.mp hinv_cd i) j).mul (contDiff_pi.mp (contDiff_pi.mp hhess_cd i) j)
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    unfold adjScalar
    exact ((contDiff_pi.mp (contDiff_pi.mp hhess_cd i) j).sub
      (hlap_cd.mul (contDiff_pi.mp (contDiff_pi.mp hg.1 i) j))).sub
      (hf.mul (contDiff_pi.mp (contDiff_pi.mp hric_cd i) j))
  have hflux_cd : ContDiff ℝ ∞ (scalarFlux g h f) := by
    refine contDiff_pi.mpr fun i => ?_
    unfold scalarFlux
    refine (ContDiff.sum fun b _ => ContDiff.sum fun j _ =>
      (contDiff_pi.mp (contDiff_pi.mp hinv_cd b) j).mul
        (((contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hnabh_cd b) i) j).mul hf).sub
          ((contDiff_pi.mp (contDiff_pi.mp hh i) j).mul (pderiv_contDiff b hf)))).sub
      (ContDiff.sum fun p _ => ContDiff.sum fun q _ =>
        (contDiff_pi.mp (contDiff_pi.mp hinv_cd p) q).mul
          (((contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hnabh_cd i) p) q).mul hf).sub
            ((contDiff_pi.mp (contDiff_pi.mp hh p) q).mul (pderiv_contDiff i hf))))
  have hcs_near_h : HasCompactSupport h → ∀ x ∉ tsupport h,
      h x = 0 ∧ covDerivMat g h x = 0 ∧ covDeriv3 g (covDerivMat g h) x = 0 := by
    intro hch x hx
    have hnear : h =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hnab_near : covDerivMat g h =ᶠ[𝓝 x] 0 := by
      filter_upwards [eventually_eventually_nhds.mpr hnear] with y hy
      funext a i j
      unfold covDerivMat
      have hyij : (fun z => h z i j) =ᶠ[𝓝 y] 0 := hy.mono fun z hz => by simp [hz]
      rw [pderiv_congr a hyij, pderiv_zero_fun, hy.self_of_nhds]
      simp
    refine ⟨hnear.self_of_nhds, hnab_near.self_of_nhds, ?_⟩
    funext a b i j
    unfold covDeriv3
    have hyb : (fun z => covDerivMat g h z b i j) =ᶠ[𝓝 x] 0 :=
      hnab_near.mono fun z hz => by simp [hz]
    rw [pderiv_congr a hyb, pderiv_zero_fun, hnab_near.self_of_nhds]
    simp
  have hcs_near_f : HasCompactSupport f → ∀ x ∉ tsupport f,
      f x = 0 ∧ (∀ k, pderiv k f x = 0) ∧ adjScalar g f x = 0 := by
    intro hcf x hx
    have hnear : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hdf_near : ∀ k, pderiv k f =ᶠ[𝓝 x] 0 := fun k => by
      filter_upwards [eventually_eventually_nhds.mpr hnear] with y hy
      rw [pderiv_congr k hy, pderiv_zero_fun]; rfl
    refine ⟨hnear.self_of_nhds, fun k => (hdf_near k).self_of_nhds, ?_⟩
    funext i j
    have hhess0 : ∀ a b, hessian g f x a b = 0 := fun a b => by
      unfold hessian covDerivVec
      rw [pderiv_congr a (hdf_near b), pderiv_zero_fun]
      simp [fun l => (hdf_near l).self_of_nhds]
    unfold adjScalar laplacian
    simp [hhess0, hnear.self_of_nhds]
  have hcs_lin : HasCompactSupport (fun x => linScalar g h x * f x * volDensity g x) := by
    rcases hc with hch | hcf
    · refine HasCompactSupport.of_support_subset_isCompact hch.isCompact fun x hx => ?_
      by_contra hnot
      obtain ⟨h0, _, h2⟩ := hcs_near_h hch x hnot
      have hlin0 : linScalar g h x = 0 := by
        unfold linScalar innerMat
        simp [h0, h2]
      exact hx (by simp [hlin0])
    · refine HasCompactSupport.of_support_subset_isCompact hcf.isCompact fun x hx => ?_
      by_contra hnot
      obtain ⟨hf0, _, _⟩ := hcs_near_f hcf x hnot
      exact hx (by simp [hf0])
  have hcs_adj : HasCompactSupport (fun x => innerMat g (h x) (adjScalar g f x) x * volDensity g x) := by
    rcases hc with hch | hcf
    · refine HasCompactSupport.of_support_subset_isCompact hch.isCompact fun x hx => ?_
      by_contra hnot
      obtain ⟨h0, _, _⟩ := hcs_near_h hch x hnot
      exact hx (by simp [innerMat, h0])
    · refine HasCompactSupport.of_support_subset_isCompact hcf.isCompact fun x hx => ?_
      by_contra hnot
      obtain ⟨_, _, hadj0⟩ := hcs_near_f hcf x hnot
      exact hx (by simp [innerMat, hadj0])
  have hcs_flux : HasCompactSupport (scalarFlux g h f) := by
    rcases hc with hch | hcf
    · refine HasCompactSupport.of_support_subset_isCompact hch.isCompact fun x hx => ?_
      by_contra hnot
      obtain ⟨h0, h1, _⟩ := hcs_near_h hch x hnot
      exact hx (by funext i; unfold scalarFlux; simp [h0, h1])
    · refine HasCompactSupport.of_support_subset_isCompact hcf.isCompact fun x hx => ?_
      by_contra hnot
      obtain ⟨hf0, hdf0, _⟩ := hcs_near_f hcf x hnot
      exact hx (by funext i; unfold scalarFlux; simp [hf0, hdf0])
  have hint1 : Integrable (fun x => linScalar g h x * f x * volDensity g x) volume :=
    ((hlin_cd.mul hf).mul hvol_cd).continuous.integrable_of_hasCompactSupport hcs_lin
  have hint2 : Integrable (fun x => innerMat g (h x) (adjScalar g f x) x * volDensity g x) volume := by
    have hcd : ContDiff ℝ ∞ (fun x => innerMat g (h x) (adjScalar g f x) x * volDensity g x) :=
      (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ContDiff.sum fun a _ =>
        ContDiff.sum fun b _ =>
          (((contDiff_pi.mp (contDiff_pi.mp hinv_cd i) a).mul
            (contDiff_pi.mp (contDiff_pi.mp hinv_cd j) b)).mul
            (contDiff_pi.mp (contDiff_pi.mp hh i) j)).mul
            (contDiff_pi.mp (contDiff_pi.mp hadj_cd a) b)).mul hvol_cd
    exact hcd.continuous.integrable_of_hasCompactSupport hcs_adj
  have hdiff : ∫ x : Vec n, (linScalar g h x * f x * volDensity g x -
      innerMat g (h x) (adjScalar g f x) x * volDensity g x) = 0 := by
    have hpt : (fun x => linScalar g h x * f x * volDensity g x -
        innerMat g (h x) (adjScalar g f x) x * volDensity g x) =
        fun x => divCovec g (scalarFlux g h f) x * volDensity g x := by
      funext x
      rw [← sub_mul, scalar_green (hg.atPt x) hh.contDiffAt hf.contDiffAt (Eventually.of_forall hsym)]
    rw [hpt]
    exact integral_divCovec_vol_eq_zero hg hflux_cd hcs_flux
  rw [integral_sub hint1 hint2] at hdiff
  linarith

lemma matSquare_symm {g K : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hK : IsSymm (K x)) : IsSymm (matSquare g K x) := by
  intro i j
  unfold matSquare
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [hK i a, hK b j, invMetric, isSymm_inv hg.symm a b]; ring

lemma lieDerivMat_symm {g K : Vec n → SMat n} {Y : Vec n → Vec n} {x : Vec n}
    (hKs : ∀ᶠ y in 𝓝 x, IsSymm (K y)) : IsSymm (lieDerivMat g Y K x) := by
  intro i j
  unfold lieDerivMat
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
  rw [covDerivMat_symm hKs l i j]; ring

lemma lieDerivMetric_symm {g : Vec n → SMat n} {Y : Vec n → Vec n} {x : Vec n} :
    IsSymm (lieDerivMetric g Y x) := fun _ _ => add_comm _ _

theorem adjEinsteinH_symm {g K : Vec n → SMat n} {N : Vec n → ℝ} {Y : Vec n → Vec n} {x : Vec n}
    (hg : IsMetricAt g x) (hKs : ∀ᶠ y in 𝓝 x, IsSymm (K y)) (hN : ContDiffAt ℝ ∞ N x) :
    IsSymm (adjEinsteinH g K N Y x) := by
  intro i j
  unfold adjEinsteinH
  rw [adjScalar_symm hg hN i j, matSquare_symm hg hKs.self_of_nhds i j, hKs.self_of_nhds i j,
    lieDerivMat_symm hKs i j, hg.symm i j]

theorem adjEinsteinK_symm {g K : Vec n → SMat n} {N : Vec n → ℝ} {Y : Vec n → Vec n} {x : Vec n}
    (hg : IsMetricAt g x) (hK : IsSymm (K x)) :
    IsSymm (adjEinsteinK g K N Y x) := by
  intro i j
  unfold adjEinsteinK
  rw [hg.symm i j, lieDerivMetric_symm i j, hK i j]

def einsteinFlux (g K h k : Vec n → SMat n) (N : Vec n → ℝ) (Y : Vec n → Vec n)
    (y : Vec n) (i : Fin n) : ℝ :=
  scalarFlux g h N y i +
  (2 * ∑ j, ∑ r, invMetric g y j r * (k y i j * Y y r)) -
  (2 * (traceMat g k y * Y y i)) -
  (2 * ∑ m, ∑ l, invMetric g y m l * (h y i m * ∑ j, ∑ r, invMetric g y j r * (K y l j * Y y r))) +
  (traceMat g h y * ∑ j, ∑ r, invMetric g y j r * (K y i j * Y y r)) +
  (innerMat g (h y) (K y) y * Y y i)

set_option maxHeartbeats 800000 in

theorem einstein_green {g K h k : Vec n → SMat n} {N : Vec n → ℝ} {Y : Vec n → Vec n} {x : Vec n}
    (hg : IsMetricAt g x) (hK : ContDiffAt ℝ ∞ K x) (hKs : ∀ᶠ y in 𝓝 x, IsSymm (K y))
    (hh : ContDiffAt ℝ ∞ h x) (hhs : ∀ᶠ y in 𝓝 x, IsSymm (h y))
    (hk : ContDiffAt ℝ ∞ k x) (hks : ∀ᶠ y in 𝓝 x, IsSymm (k y))
    (hN : ContDiffAt ℝ ∞ N x) (hY : ContDiffAt ℝ ∞ Y x) :
    (linHamiltonian g K h k x * N x + innerVec g (linMomentum g K h k x) (Y x) x) -
    (innerMat g (h x) (adjEinsteinH g K N Y x) x + innerMat g (k x) (adjEinsteinK g K N Y x) x) =
      divCovec g (einsteinFlux g K h k N Y) x := by
  have hinv_d : ∀ a b, DifferentiableAt ℝ (fun y => invMetric g y a b) x := fun a b =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg) a) b).differentiableAt (by simp)
  have hK_d : DifferentiableAt ℝ K x := hK.differentiableAt (by simp)
  have hh_d : DifferentiableAt ℝ h x := hh.differentiableAt (by simp)
  have hk_d : DifferentiableAt ℝ k x := hk.differentiableAt (by simp)
  have hY_d : DifferentiableAt ℝ Y x := hY.differentiableAt (by simp)
  have hinv_sym : ∀ a b, invMetric g x a b = invMetric g x b a :=
    fun a b => isSymm_inv hg.symm a b
  have hKs0 : IsSymm (K x) := hKs.self_of_nhds
  have hhs0 : IsSymm (h x) := hhs.self_of_nhds
  have hks0 : IsSymm (k x) := hks.self_of_nhds

  let VKY : Vec n → Vec n := fun y l => ∑ j, ∑ r, invMetric g y j r * (K y l j * Y y r)
  have hVKY_d : DifferentiableAt ℝ VKY x :=
    differentiableAt_pi.mpr fun l => DifferentiableAt.fun_sum fun j _ =>
      DifferentiableAt.fun_sum fun r _ =>
        (hinv_d j r).fun_mul
          ((differentiableAt_pi.mp (differentiableAt_pi.mp hK_d l) j).fun_mul
            (differentiableAt_pi.mp hY_d r))
  have htr_d : ∀ (T : Vec n → SMat n), DifferentiableAt ℝ T x →
      DifferentiableAt ℝ (traceMat g T) x := fun T hT =>
    DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
      (hinv_d i j).fun_mul (differentiableAt_pi.mp (differentiableAt_pi.mp hT i) j)
  have hinner_d : DifferentiableAt ℝ (fun y => innerMat g (h y) (K y) y) x :=
    DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
      DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
        (((hinv_d i a).fun_mul (hinv_d j b)).fun_mul
          (differentiableAt_pi.mp (differentiableAt_pi.mp hh_d i) j)).fun_mul
          (differentiableAt_pi.mp (differentiableAt_pi.mp hK_d a) b)
  let W0 : Vec n → Vec n := scalarFlux g h N
  let W1 : Vec n → Vec n := fun y i => 2 * ∑ j, ∑ r, invMetric g y j r * (k y i j * Y y r)
  let W2 : Vec n → Vec n := fun y i => 2 * (traceMat g k y * Y y i)
  let W3 : Vec n → Vec n := fun y i => 2 * ∑ m, ∑ l, invMetric g y m l * (h y i m * VKY y l)
  let W4 : Vec n → Vec n := fun y i => traceMat g h y * VKY y i
  let W5 : Vec n → Vec n := fun y i => innerMat g (h y) (K y) y * Y y i
  have hW0_d : DifferentiableAt ℝ W0 x := by
    have hnabh_cd : ContDiffAt ℝ ∞ (covDerivMat g h) x :=
      contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
        covDerivMat_contDiffAt hg hh a i j
    refine differentiableAt_pi.mpr fun i => ?_
    unfold W0 scalarFlux
    refine (DifferentiableAt.fun_sum fun b _ => DifferentiableAt.fun_sum fun j _ =>
      (hinv_d b j).fun_mul
        (((differentiableAt_pi.mp (differentiableAt_pi.mp (differentiableAt_pi.mp
            (hnabh_cd.differentiableAt (by simp)) b) i) j).fun_mul (hN.differentiableAt (by simp))).fun_sub
          ((differentiableAt_pi.mp (differentiableAt_pi.mp hh_d i) j).fun_mul
            ((pderiv_contDiffAt b hN).differentiableAt (by simp))))).fun_sub
      (DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ =>
        (hinv_d p q).fun_mul
          (((differentiableAt_pi.mp (differentiableAt_pi.mp (differentiableAt_pi.mp
              (hnabh_cd.differentiableAt (by simp)) i) p) q).fun_mul (hN.differentiableAt (by simp))).fun_sub
            ((differentiableAt_pi.mp (differentiableAt_pi.mp hh_d p) q).fun_mul
              ((pderiv_contDiffAt i hN).differentiableAt (by simp)))))
  have hW1_d : DifferentiableAt ℝ W1 x :=
    differentiableAt_pi.mpr fun i => (DifferentiableAt.fun_sum fun j _ =>
      DifferentiableAt.fun_sum fun r _ =>
        (hinv_d j r).fun_mul
          ((differentiableAt_pi.mp (differentiableAt_pi.mp hk_d i) j).fun_mul
            (differentiableAt_pi.mp hY_d r))).const_mul 2
  have hW2_d : DifferentiableAt ℝ W2 x :=
    differentiableAt_pi.mpr fun i => ((htr_d k hk_d).fun_mul (differentiableAt_pi.mp hY_d i)).const_mul 2
  have hW3_d : DifferentiableAt ℝ W3 x :=
    differentiableAt_pi.mpr fun i => (DifferentiableAt.fun_sum fun m _ =>
      DifferentiableAt.fun_sum fun l _ =>
        (hinv_d m l).fun_mul
          ((differentiableAt_pi.mp (differentiableAt_pi.mp hh_d i) m).fun_mul
            (differentiableAt_pi.mp hVKY_d l))).const_mul 2
  have hW4_d : DifferentiableAt ℝ W4 x :=
    differentiableAt_pi.mpr fun i => (htr_d h hh_d).fun_mul (differentiableAt_pi.mp hVKY_d i)
  have hW5_d : DifferentiableAt ℝ W5 x :=
    differentiableAt_pi.mpr fun i => hinner_d.fun_mul (differentiableAt_pi.mp hY_d i)
  have hflux_split : einsteinFlux g K h k N Y =
      fun y i => ((((W0 y i + W1 y i) - W2 y i) - W3 y i) + W4 y i) + W5 y i := rfl
  rw [hflux_split,
    divCovec_add (A := fun y i => (((W0 y i + W1 y i) - W2 y i) - W3 y i) + W4 y i) (B := W5)
      ((((hW0_d.fun_add hW1_d).fun_sub hW2_d).fun_sub hW3_d).fun_add hW4_d) hW5_d,
    divCovec_add (A := fun y i => ((W0 y i + W1 y i) - W2 y i) - W3 y i) (B := W4)
      (((hW0_d.fun_add hW1_d).fun_sub hW2_d).fun_sub hW3_d) hW4_d,
    divCovec_sub (A := fun y i => (W0 y i + W1 y i) - W2 y i) (B := W3)
      ((hW0_d.fun_add hW1_d).fun_sub hW2_d) hW3_d,
    divCovec_sub (A := fun y i => W0 y i + W1 y i) (B := W2)
      (hW0_d.fun_add hW1_d) hW2_d,
    divCovec_add hW0_d hW1_d]

  have hdivW0 : divCovec g W0 x = linScalar g h x * N x - innerMat g (h x) (adjScalar g N x) x :=
    (scalar_green hg hh hN hhs).symm
  have hdivW1 : divCovec g W1 x =
      2 * (∑ i, ∑ a, ∑ j, ∑ r, invMetric g x j r * invMetric g x i a *
            covDerivMat g k x a i j * Y x r) +
      innerMat g (k x) (lieDerivMetric g Y x) x := by
    have h1 : divCovec g W1 x = 2 * divCovec g (fun y i => ∑ j, ∑ r, invMetric g y j r * (k y i j * Y y r)) x :=
      divCovec_const_mul 2 (differentiableAt_pi.mpr fun i => DifferentiableAt.fun_sum fun j _ =>
        DifferentiableAt.fun_sum fun r _ => (hinv_d j r).fun_mul
          ((differentiableAt_pi.mp (differentiableAt_pi.mp hk_d i) j).fun_mul
            (differentiableAt_pi.mp hY_d r)))
    rw [h1]
    unfold divCovec
    simp_rw [covDerivVec_mat_mul_vec hg hk_d hY_d, mul_add, Finset.sum_add_distrib,
      mul_add, Finset.sum_add_distrib]
    rw [mul_add]
    congr 1
    · congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by
          rw [hinv_sym a i]; ring
    · unfold innerMat lieDerivMetric
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      have hsym_term :
          ∑ i, ∑ j, ∑ a, ∑ b, invMetric g x i a * invMetric g x j b * k x i j * covDerivVec g Y x b a =
          ∑ i, ∑ j, ∑ a, ∑ b, invMetric g x i a * invMetric g x j b * k x i j * covDerivVec g Y x a b := by
        have hs1 : ∀ i, ∑ j, ∑ a, ∑ b, invMetric g x i a * invMetric g x j b * k x i j * covDerivVec g Y x b a =
            ∑ j, ∑ b, ∑ a, invMetric g x i a * invMetric g x j b * k x i j * covDerivVec g Y x b a :=
          fun i => Finset.sum_congr rfl fun j _ => Finset.sum_comm
        simp_rw [hs1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
            rw [hks0 j i]; ring
      rw [hsym_term, ← two_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun r _ => by rw [hinv_sym a i]; ring
  have hdivW2 : divCovec g W2 x =
      2 * (∑ j, ∑ r, ∑ a, ∑ b, invMetric g x j r * invMetric g x a b *
            covDerivMat g k x j a b * Y x r) +
      2 * divCovec g Y x * traceMat g k x := by
    have h1 : divCovec g W2 x = 2 * divCovec g (fun y i => traceMat g k y * Y y i) x :=
      divCovec_const_mul 2 (differentiableAt_pi.mpr fun i =>
        (htr_d k hk_d).fun_mul (differentiableAt_pi.mp hY_d i))
    rw [h1]
    unfold divCovec
    simp_rw [covDerivVec_scalar_mul (htr_d k hk_d) hY_d,
      show ∀ j, pderiv j (traceMat g k) x = ∑ a, ∑ b, invMetric g x a b * covDerivMat g k x j a b from
        fun j => pderiv_trace_covDeriv hg hk_d j,
      mul_add, Finset.sum_add_distrib]
    rw [mul_add]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    · rw [mul_assoc]; congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by ring
  have hdivW3 : divCovec g W3 x =
      2 * (∑ i, ∑ a, ∑ m, ∑ l, ∑ j, ∑ r,
            invMetric g x j r * invMetric g x i a * invMetric g x m l *
              covDerivMat g h x a i m * K x l j * Y x r) +
      2 * (∑ i, ∑ a, ∑ p, ∑ q, ∑ j, ∑ r,
            invMetric g x j r * invMetric g x i p * invMetric g x a q *
              h x p q * covDerivMat g K x a i j * Y x r) +
      2 * (∑ i, ∑ j, ∑ a, ∑ b, ∑ l, ∑ m,
            invMetric g x i a * invMetric g x j b * invMetric g x l m *
              h x i j * covDerivVec g Y x a m * K x l b) := by
    have h1 : divCovec g W3 x = 2 * divCovec g (fun y i => ∑ m, ∑ l, invMetric g y m l * (h y i m * VKY y l)) x :=
      divCovec_const_mul 2 (differentiableAt_pi.mpr fun i => DifferentiableAt.fun_sum fun m _ =>
        DifferentiableAt.fun_sum fun l _ => (hinv_d m l).fun_mul
          ((differentiableAt_pi.mp (differentiableAt_pi.mp hh_d i) m).fun_mul
            (differentiableAt_pi.mp hVKY_d l)))
    rw [h1]
    unfold divCovec
    simp_rw [covDerivVec_mat_mul_vec hg hh_d hVKY_d,
      show ∀ a l, covDerivVec g VKY x a l =
          ∑ j, ∑ r, invMetric g x j r * (covDerivMat g K x a l j * Y x r + K x l j * covDerivVec g Y x a r) from
        fun a l => covDerivVec_mat_mul_vec hg hK_d hY_d a l]
    dsimp only [VKY]
    simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib,
      mul_add, Finset.sum_add_distrib]
    rw [mul_add, ← add_assoc]
    congr 1
    · congr 1
      · congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by
              rw [hinv_sym a i]; ring
      · congr 1
        simp_rw [Finset.mul_sum]

        have hstep1 :
            ∑ a, ∑ i, ∑ m, ∑ l, ∑ j, ∑ r,
              invMetric g x a i * (invMetric g x m l * (h x i m * (invMetric g x j r * (covDerivMat g K x a l j * Y x r)))) =
            ∑ l, ∑ a, ∑ m, ∑ i, ∑ j, ∑ r,
              invMetric g x j r * invMetric g x l m * invMetric g x a i *
                h x m i * covDerivMat g K x a l j * Y x r := by
          have ha : ∀ a,
              ∑ i, ∑ m, ∑ l, ∑ j, ∑ r,
                invMetric g x a i * (invMetric g x m l * (h x i m * (invMetric g x j r * (covDerivMat g K x a l j * Y x r)))) =
              ∑ l, ∑ m, ∑ i, ∑ j, ∑ r,
                invMetric g x j r * invMetric g x l m * invMetric g x a i *
                  h x m i * covDerivMat g K x a l j * Y x r := by
            intro a
            rw [Finset.sum_comm]
            have hm : ∀ m, ∑ i, ∑ l, ∑ j, ∑ r,
                invMetric g x a i * (invMetric g x m l * (h x i m * (invMetric g x j r * (covDerivMat g K x a l j * Y x r)))) =
                ∑ l, ∑ i, ∑ j, ∑ r,
                invMetric g x a i * (invMetric g x m l * (h x i m * (invMetric g x j r * (covDerivMat g K x a l j * Y x r)))) :=
              fun m => Finset.sum_comm
            simp_rw [hm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ =>
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun r _ => by
                  rw [hinv_sym m l, hhs0 i m]; ring
          simp_rw [ha]
          exact Finset.sum_comm
        exact hstep1
    · congr 1
      simp_rw [Finset.mul_sum]

      have ha : ∀ a,
          ∑ i, ∑ m, ∑ l, ∑ j, ∑ r,
            invMetric g x a i * (invMetric g x m l * (h x i m * (invMetric g x j r * (K x l j * covDerivVec g Y x a r)))) =
          ∑ i, ∑ m, ∑ l, ∑ j, ∑ r,
            invMetric g x i a * invMetric g x m l * invMetric g x j r *
              h x i m * covDerivVec g Y x a r * K x j l := fun a =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
          Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun r _ => by rw [hinv_sym a i, hKs0 l j]; ring
      simp_rw [ha]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
  have hdivW4 : divCovec g W4 x =
      (∑ m, ∑ a, ∑ b, ∑ c, ∑ j, ∑ r,
        invMetric g x j r * invMetric g x m a * invMetric g x b c *
          covDerivMat g h x a b c * K x m j * Y x r) +
      traceMat g h x * divYK g K Y x := by
    unfold divCovec W4
    simp_rw [covDerivVec_scalar_mul (htr_d h hh_d) hVKY_d,
      show ∀ a, pderiv a (traceMat g h) x = ∑ b, ∑ c, invMetric g x b c * covDerivMat g h x a b c from
        fun a => pderiv_trace_covDeriv hg hh_d a,
      show ∀ a m, covDerivVec g VKY x a m =
          ∑ j, ∑ r, invMetric g x j r * (covDerivMat g K x a m j * Y x r + K x m j * covDerivVec g Y x a r) from
        fun a m => covDerivVec_mat_mul_vec hg hK_d hY_d a m,
      VKY, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by
          rw [hinv_sym a m]; ring
    · unfold divYK
      rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => by
        rw [hinv_sym a m]; ring
  have hdivW5 : divCovec g W5 x =
      (∑ j, ∑ r, ∑ i, ∑ a, ∑ l, ∑ b,
        invMetric g x j r * invMetric g x i a * invMetric g x l b *
          K x a b * covDerivMat g h x j i l * Y x r) +
      (∑ j, ∑ r, ∑ i, ∑ a, ∑ l, ∑ b,
        invMetric g x j r * invMetric g x i a * invMetric g x l b *
          covDerivMat g K x j a b * h x i l * Y x r) +
      innerMat g (h x) (K x) x * divCovec g Y x := by
    unfold divCovec W5
    simp_rw [covDerivVec_scalar_mul hinner_d hY_d,
      show ∀ j, pderiv j (fun y => innerMat g (h y) (K y) y) x =
          innerMat g (covDerivMat g h x j) (K x) x + innerMat g (h x) (covDerivMat g K x j) x from
        fun j => pderiv_innerMat_covDeriv hg hh_d hK_d j,
      add_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · unfold innerMat
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun b _ => by ring
      · unfold innerMat
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun b _ => by ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
  rw [hdivW0, hdivW1, hdivW2, hdivW3, hdivW4, hdivW5]

  have hL_ham : linHamiltonian g K h k x * N x =
      linScalar g h x * N x +
      2 * N x * innerMat g (h x) (fun i j => matSquare g K x i j - traceMat g K x * K x i j) x +
      2 * N x * innerMat g (k x) (fun i j => traceMat g K x * g x i j - K x i j) x := by
    unfold linHamiltonian
    rw [innerMat_comm hg (A := fun i j => matSquare g K x i j - traceMat g K x * K x i j) (B := h x),
      innerMat_comm hg (A := fun i j => traceMat g K x * g x i j - K x i j) (B := k x)]
    ring
  have hR_H : innerMat g (h x) (adjEinsteinH g K N Y x) x =
      innerMat g (h x) (adjScalar g N x) x +
      2 * N x * innerMat g (h x) (fun i j => matSquare g K x i j - traceMat g K x * K x i j) x +
      innerMat g (h x) (lieDerivMat g Y K x) x -
      divCovec g Y x * innerMat g (h x) (K x) x -
      divYK g K Y x * traceMat g h x := by
    unfold adjEinsteinH
    rw [innerMat_sub_right, innerMat_sub_right, innerMat_add_right, innerMat_add_right,
      innerMat_smul_right, innerMat_smul_right, innerMat_smul_right, innerMat_metric_right hg]
    rfl
  have hR_K : innerMat g (k x) (adjEinsteinK g K N Y x) x =
      2 * divCovec g Y x * traceMat g k x +
      2 * N x * innerMat g (k x) (fun i j => traceMat g K x * g x i j - K x i j) x -
      innerMat g (k x) (lieDerivMetric g Y x) x := by
    unfold adjEinsteinK
    rw [innerMat_sub_right, innerMat_add_right, innerMat_smul_right, innerMat_smul_right,
      innerMat_metric_right hg, innerMat_sub_right, innerMat_smul_right, innerMat_metric_right hg]
    unfold traceMat
    ring
  have hlie_split : innerMat g (h x) (lieDerivMat g Y K x) x =
      (∑ j, ∑ r, ∑ i, ∑ a, ∑ l, ∑ b,
        invMetric g x j r * invMetric g x i a * invMetric g x l b *
          covDerivMat g K x j a b * h x i l * Y x r) +
      2 * (∑ i, ∑ j, ∑ a, ∑ b, ∑ l, ∑ m,
        invMetric g x i a * invMetric g x j b * invMetric g x l m *
          h x i j * covDerivVec g Y x a m * K x l b) := by
    unfold innerMat lieDerivMat
    simp_rw [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    have h2eq :
        ∑ i, ∑ j, ∑ a, ∑ b, ∑ l, ∑ m,
          invMetric g x i a * invMetric g x j b * h x i j * (invMetric g x l m * (covDerivVec g Y x b m * K x l a)) =
        ∑ i, ∑ j, ∑ a, ∑ b, ∑ l, ∑ m,
          invMetric g x i a * invMetric g x j b * h x i j * (invMetric g x l m * (covDerivVec g Y x a m * K x l b)) := by
      have hs1 : ∀ i, ∑ j, ∑ a, ∑ b, ∑ l, ∑ m,
          invMetric g x i a * invMetric g x j b * h x i j * (invMetric g x l m * (covDerivVec g Y x b m * K x l a)) =
          ∑ j, ∑ b, ∑ a, ∑ l, ∑ m,
          invMetric g x i a * invMetric g x j b * h x i j * (invMetric g x l m * (covDerivVec g Y x b m * K x l a)) :=
        fun i => Finset.sum_congr rfl fun j _ => Finset.sum_comm
      simp_rw [hs1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by
            rw [hhs0 j i]; ring
    rw [h2eq, add_assoc]
    refine congrArg₂ (· + ·) ?_ ?_
    ·
      have h1 :
          ∑ i, ∑ j, ∑ a, ∑ b, ∑ l, ∑ m,
            invMetric g x i a * invMetric g x j b * h x i j * (invMetric g x l m * (Y x m * covDerivMat g K x l a b)) =
          ∑ l, ∑ m, ∑ i, ∑ a, ∑ j, ∑ b,
            invMetric g x l m * invMetric g x i a * invMetric g x j b *
              covDerivMat g K x l a b * h x i j * Y x m := by
        have hstep : ∀ i j,
            ∑ a, ∑ b, ∑ l, ∑ m,
              invMetric g x i a * invMetric g x j b * h x i j * (invMetric g x l m * (Y x m * covDerivMat g K x l a b)) =
            ∑ l, ∑ m, ∑ a, ∑ b,
              invMetric g x l m * invMetric g x i a * invMetric g x j b *
                covDerivMat g K x l a b * h x i j * Y x m := by
          intro i j
          have ha : ∀ a,
              ∑ b, ∑ l, ∑ m,
                invMetric g x i a * invMetric g x j b * h x i j * (invMetric g x l m * (Y x m * covDerivMat g K x l a b)) =
              ∑ l, ∑ m, ∑ b,
                invMetric g x i a * invMetric g x j b * h x i j * (invMetric g x l m * (Y x m * covDerivMat g K x l a b)) := by
            intro a; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
          simp_rw [ha]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun b _ => by ring
        simp_rw [hstep]
        have hi : ∀ i,
            ∑ j, ∑ l, ∑ m, ∑ a, ∑ b,
              invMetric g x l m * invMetric g x i a * invMetric g x j b *
                covDerivMat g K x l a b * h x i j * Y x m =
            ∑ l, ∑ m, ∑ a, ∑ j, ∑ b,
              invMetric g x l m * invMetric g x i a * invMetric g x j b *
                covDerivMat g K x l a b * h x i j * Y x m := by
          intro i
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
        simp_rw [hi]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
      exact h1
    · rw [← two_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  have hL_mom : innerVec g (linMomentum g K h k x) (Y x) x =
      2 * (∑ i, ∑ a, ∑ j, ∑ r, invMetric g x j r * invMetric g x i a * covDerivMat g k x a i j * Y x r) -
      2 * (∑ j, ∑ r, ∑ a, ∑ b, invMetric g x j r * invMetric g x a b * covDerivMat g k x j a b * Y x r) -
      2 * (∑ i, ∑ a, ∑ p, ∑ q, ∑ j, ∑ r, invMetric g x j r * invMetric g x i p * invMetric g x a q *
            h x p q * covDerivMat g K x a i j * Y x r) -
      2 * (∑ i, ∑ a, ∑ m, ∑ l, ∑ j, ∑ r, invMetric g x j r * invMetric g x i a * invMetric g x m l *
            covDerivMat g h x a i m * K x l j * Y x r) +
      (∑ m, ∑ a, ∑ b, ∑ c, ∑ j, ∑ r, invMetric g x j r * invMetric g x m a * invMetric g x b c *
            covDerivMat g h x a b c * K x m j * Y x r) +
      (∑ j, ∑ r, ∑ i, ∑ a, ∑ l, ∑ b, invMetric g x j r * invMetric g x i a * invMetric g x l b *
            K x a b * covDerivMat g h x j i l * Y x r) +
      2 * (∑ j, ∑ r, ∑ i, ∑ a, ∑ l, ∑ b, invMetric g x j r * invMetric g x i a * invMetric g x l b *
            covDerivMat g K x j a b * h x i l * Y x r) := by
    unfold innerVec linMomentum
    have hsplit : ∀ j r,
        invMetric g x j r *
          (2 * ((∑ i, ∑ a, invMetric g x i a * covDerivMat g k x a i j) -
                (∑ a, ∑ b, invMetric g x a b * covDerivMat g k x j a b)) +
           2 * (-(∑ i, ∑ a, ∑ p, ∑ q, invMetric g x i p * invMetric g x a q * h x p q * covDerivMat g K x a i j) -
                (∑ i, ∑ a, ∑ m, ∑ l, invMetric g x i a * invMetric g x m l * covDerivMat g h x a i m * K x l j) +
                (1 / 2 : ℝ) * (∑ m, ∑ a, ∑ b, ∑ c, invMetric g x m a * invMetric g x b c * covDerivMat g h x a b c * K x m j) +
                (1 / 2 : ℝ) * (∑ i, ∑ a, ∑ l, ∑ b, invMetric g x i a * invMetric g x l b * K x a b * covDerivMat g h x j i l) +
                (∑ i, ∑ a, ∑ l, ∑ b, invMetric g x i a * invMetric g x l b * covDerivMat g K x j a b * h x i l))) * Y x r =
        2 * (∑ i, ∑ a, invMetric g x j r * invMetric g x i a * covDerivMat g k x a i j * Y x r) -
        2 * (∑ a, ∑ b, invMetric g x j r * invMetric g x a b * covDerivMat g k x j a b * Y x r) -
        2 * (∑ i, ∑ a, ∑ p, ∑ q, invMetric g x j r * invMetric g x i p * invMetric g x a q * h x p q * covDerivMat g K x a i j * Y x r) -
        2 * (∑ i, ∑ a, ∑ m, ∑ l, invMetric g x j r * invMetric g x i a * invMetric g x m l * covDerivMat g h x a i m * K x l j * Y x r) +
        (∑ m, ∑ a, ∑ b, ∑ c, invMetric g x j r * invMetric g x m a * invMetric g x b c * covDerivMat g h x a b c * K x m j * Y x r) +
        (∑ i, ∑ a, ∑ l, ∑ b, invMetric g x j r * invMetric g x i a * invMetric g x l b * K x a b * covDerivMat g h x j i l * Y x r) +
        2 * (∑ i, ∑ a, ∑ l, ∑ b, invMetric g x j r * invMetric g x i a * invMetric g x l b * covDerivMat g K x j a b * h x i l * Y x r) := by
      intro j r
      have ha1 : ∀ (s1 s2 s3 s4 s5 s6 s7 : ℝ),
          invMetric g x j r * (2 * (s1 - s2) + 2 * (-s3 - s4 + (1 / 2 : ℝ) * s5 + (1 / 2 : ℝ) * s6 + s7)) * Y x r =
          2 * (invMetric g x j r * s1 * Y x r) - 2 * (invMetric g x j r * s2 * Y x r) -
          2 * (invMetric g x j r * s3 * Y x r) - 2 * (invMetric g x j r * s4 * Y x r) +
          (invMetric g x j r * s5 * Y x r) + (invMetric g x j r * s6 * Y x r) +
          2 * (invMetric g x j r * s7 * Y x r) := fun _ _ _ _ _ _ _ => by ring
      have h2a : ∀ (A B : Fin n → Fin n → ℝ),
          invMetric g x j r * (∑ i, ∑ a, A i a * B i a) * Y x r =
          ∑ i, ∑ a, invMetric g x j r * A i a * B i a * Y x r := fun A B => by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      have h4a : ∀ (A B C D : Fin n → Fin n → Fin n → Fin n → ℝ),
          invMetric g x j r * (∑ i, ∑ a, ∑ p, ∑ q, A i a p q * B i a p q * C i a p q * D i a p q) * Y x r =
          ∑ i, ∑ a, ∑ p, ∑ q, invMetric g x j r * A i a p q * B i a p q * C i a p q * D i a p q * Y x r :=
        fun A B C D => by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [ha1, h2a, h2a, h4a, h4a, h4a, h4a, h4a]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsw2 : ∀ (f : Fin n → Fin n → Fin n → Fin n → ℝ),
        ∑ j, ∑ r, ∑ i, ∑ a, f j r i a = ∑ i, ∑ a, ∑ j, ∑ r, f j r i a := by
      intro f
      have h1 : ∀ j, ∑ r, ∑ i, ∑ a, f j r i a = ∑ i, ∑ a, ∑ r, f j r i a := fun j => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    have hsw4 : ∀ (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℝ),
        ∑ j, ∑ r, ∑ i, ∑ a, ∑ p, ∑ q, f j r i a p q =
        ∑ i, ∑ a, ∑ p, ∑ q, ∑ j, ∑ r, f j r i a p q := by
      intro f
      rw [hsw2 (fun j r i a => ∑ p, ∑ q, f j r i a p q)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      exact hsw2 (fun j r p q => f j r i a p q)
    rw [hsw2 (fun j r i a => invMetric g x j r * invMetric g x i a * covDerivMat g k x a i j * Y x r),
      hsw4 (fun j r i a p q => invMetric g x j r * invMetric g x i p * invMetric g x a q * h x p q * covDerivMat g K x a i j * Y x r),
      hsw4 (fun j r i a m l => invMetric g x j r * invMetric g x i a * invMetric g x m l * covDerivMat g h x a i m * K x l j * Y x r),
      hsw4 (fun j r m a b c => invMetric g x j r * invMetric g x m a * invMetric g x b c * covDerivMat g h x a b c * K x m j * Y x r)]
  rw [hL_ham, hL_mom, hR_H, hR_K, hlie_split]
  ring

theorem einstein_formal_adjoint {g K h k : Vec n → SMat n} {N : Vec n → ℝ} {Y : Vec n → Vec n}
    (hg : IsMetric g) (hK : ContDiff ℝ ∞ K) (hKs : ∀ x, IsSymm (K x))
    (hh : ContDiff ℝ ∞ h) (hhs : ∀ x, IsSymm (h x))
    (hk : ContDiff ℝ ∞ k) (hks : ∀ x, IsSymm (k x))
    (hN : ContDiff ℝ ∞ N) (hY : ContDiff ℝ ∞ Y)
    (hc : (HasCompactSupport h ∧ HasCompactSupport k) ∨ (HasCompactSupport N ∧ HasCompactSupport Y)) :
    ∫ x : Vec n, (linHamiltonian g K h k x * N x +
        innerVec g (linMomentum g K h k x) (Y x) x) * volDensity g x =
      ∫ x : Vec n, (innerMat g (h x) (adjEinsteinH g K N Y x) x +
        innerMat g (k x) (adjEinsteinK g K N Y x) x) * volDensity g x := by
  have hinv_cd : ContDiff ℝ ∞ (invMetric g) :=
    contDiff_iff_contDiffAt.mpr fun x => invMetric_contDiffAt (hg.atPt x)
  have hvol_cd : ContDiff ℝ ∞ (volDensity g) :=
    contDiff_iff_contDiffAt.mpr fun x => volDensity_contDiffAt (hg.atPt x)
  have hric_cd : ContDiff ℝ ∞ (ricci g) :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
      contDiff_iff_contDiffAt.mpr fun x => ricci_contDiffAt (hg.atPt x) i j
  have hch_cd : ∀ p q r, ContDiff ℝ ∞ (fun y => christoffel g y p q r) := fun p q r =>
    contDiff_iff_contDiffAt.mpr fun x => christoffel_contDiffAt (hg.atPt x) p q r
  have hnab_cd : ∀ {T : Vec n → SMat n}, ContDiff ℝ ∞ T → ContDiff ℝ ∞ (covDerivMat g T) :=
    fun hT => contDiff_pi.mpr fun a => contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
      contDiff_iff_contDiffAt.mpr fun x => covDerivMat_contDiffAt (hg.atPt x) hT.contDiffAt a i j
  have hnabK_cd := hnab_cd hK
  have hnabh_cd := hnab_cd hh
  have hnabk_cd := hnab_cd hk
  have hnabY_cd : ContDiff ℝ ∞ (covDerivVec g Y) :=
    contDiff_pi.mpr fun a => contDiff_pi.mpr fun b =>
      contDiff_iff_contDiffAt.mpr fun x => covDerivVec_contDiffAt (hg.atPt x) hY.contDiffAt a b
  have hnab2h_cd : ContDiff ℝ ∞ (covDeriv3 g (covDerivMat g h)) := by
    refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun b =>
      contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    unfold covDeriv3
    refine (pderiv_contDiff a (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hnabh_cd b) i) j)).sub ?_
    exact ContDiff.sum fun m _ =>
      (((hch_cd m a b).mul (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hnabh_cd m) i) j)).add
        ((hch_cd m a i).mul (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hnabh_cd b) m) j))).add
        ((hch_cd m a j).mul (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hnabh_cd b) i) m))
  have hinner_cd : ∀ {A B : Vec n → SMat n}, ContDiff ℝ ∞ A → ContDiff ℝ ∞ B →
      ContDiff ℝ ∞ (fun y => innerMat g (A y) (B y) y) := fun hA hB =>
    ContDiff.sum fun i _ => ContDiff.sum fun j _ => ContDiff.sum fun a _ =>
      ContDiff.sum fun b _ =>
        (((contDiff_pi.mp (contDiff_pi.mp hinv_cd i) a).mul
          (contDiff_pi.mp (contDiff_pi.mp hinv_cd j) b)).mul
          (contDiff_pi.mp (contDiff_pi.mp hA i) j)).mul
          (contDiff_pi.mp (contDiff_pi.mp hB a) b)
  have htr_cd : ∀ {A : Vec n → SMat n}, ContDiff ℝ ∞ A → ContDiff ℝ ∞ (traceMat g A) := fun hA =>
    ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (contDiff_pi.mp (contDiff_pi.mp hinv_cd i) j).mul (contDiff_pi.mp (contDiff_pi.mp hA i) j)
  have hlinSc_cd : ContDiff ℝ ∞ (linScalar g h) := by
    unfold linScalar
    refine ((ContDiff.sum fun a _ => ContDiff.sum fun b _ => ContDiff.sum fun i _ =>
      ContDiff.sum fun j _ =>
        ((contDiff_pi.mp (contDiff_pi.mp hinv_cd a) b).mul
          (contDiff_pi.mp (contDiff_pi.mp hinv_cd i) j)).mul
          (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hnab2h_cd a) b) i) j)).neg.add
      (ContDiff.sum fun a _ => ContDiff.sum fun b _ => ContDiff.sum fun i _ =>
        ContDiff.sum fun j _ =>
          ((contDiff_pi.mp (contDiff_pi.mp hinv_cd a) i).mul
            (contDiff_pi.mp (contDiff_pi.mp hinv_cd b) j)).mul
            (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hnab2h_cd a) b) i) j))).sub
      (hinner_cd hric_cd hh)
  have hKsq_cd : ContDiff ℝ ∞ (matSquare g K) :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
      ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
        ((contDiff_pi.mp (contDiff_pi.mp hK i) a).mul
          (contDiff_pi.mp (contDiff_pi.mp hinv_cd a) b)).mul
          (contDiff_pi.mp (contDiff_pi.mp hK b) j)
  have hlinH_cd : ContDiff ℝ ∞ (linHamiltonian g K h k) := by
    unfold linHamiltonian
    refine (hlinSc_cd.add (contDiff_const.mul (hinner_cd
      (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
        (contDiff_pi.mp (contDiff_pi.mp hKsq_cd i) j).sub
          ((htr_cd hK).mul (contDiff_pi.mp (contDiff_pi.mp hK i) j))) hh))).add
      (contDiff_const.mul (hinner_cd
        (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
          ((htr_cd hK).mul (contDiff_pi.mp (contDiff_pi.mp hg.1 i) j)).sub
            (contDiff_pi.mp (contDiff_pi.mp hK i) j)) hk))
  have hlinM_cd : ContDiff ℝ ∞ (linMomentum g K h k) := by
    refine contDiff_pi.mpr fun j => ?_
    unfold linMomentum
    refine (contDiff_const.mul ((ContDiff.sum fun i _ => ContDiff.sum fun a _ =>
      (contDiff_pi.mp (contDiff_pi.mp hinv_cd i) a).mul
        (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hnabk_cd a) i) j)).sub
      (ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
        (contDiff_pi.mp (contDiff_pi.mp hinv_cd a) b).mul
          (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hnabk_cd j) a) b)))).add
      (contDiff_const.mul
        (((((ContDiff.sum fun i _ => ContDiff.sum fun a _ => ContDiff.sum fun p _ => ContDiff.sum fun q _ =>
          (((contDiff_pi.mp (contDiff_pi.mp hinv_cd i) p).mul
            (contDiff_pi.mp (contDiff_pi.mp hinv_cd a) q)).mul
            (contDiff_pi.mp (contDiff_pi.mp hh p) q)).mul
            (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hnabK_cd a) i) j)).neg.sub
          (ContDiff.sum fun i _ => ContDiff.sum fun a _ => ContDiff.sum fun m _ => ContDiff.sum fun l _ =>
            (((contDiff_pi.mp (contDiff_pi.mp hinv_cd i) a).mul
              (contDiff_pi.mp (contDiff_pi.mp hinv_cd m) l)).mul
              (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hnabh_cd a) i) m)).mul
              (contDiff_pi.mp (contDiff_pi.mp hK l) j))).add
          (contDiff_const.mul (ContDiff.sum fun m _ => ContDiff.sum fun a _ => ContDiff.sum fun b _ => ContDiff.sum fun c _ =>
            (((contDiff_pi.mp (contDiff_pi.mp hinv_cd m) a).mul
              (contDiff_pi.mp (contDiff_pi.mp hinv_cd b) c)).mul
              (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hnabh_cd a) b) c)).mul
              (contDiff_pi.mp (contDiff_pi.mp hK m) j)))).add
          (contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun a _ => ContDiff.sum fun l _ => ContDiff.sum fun b _ =>
            (((contDiff_pi.mp (contDiff_pi.mp hinv_cd i) a).mul
              (contDiff_pi.mp (contDiff_pi.mp hinv_cd l) b)).mul
              (contDiff_pi.mp (contDiff_pi.mp hK a) b)).mul
              (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hnabh_cd j) i) l)))).add
          (ContDiff.sum fun i _ => ContDiff.sum fun a _ => ContDiff.sum fun l _ => ContDiff.sum fun b _ =>
            (((contDiff_pi.mp (contDiff_pi.mp hinv_cd i) a).mul
              (contDiff_pi.mp (contDiff_pi.mp hinv_cd l) b)).mul
              (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hnabK_cd j) a) b)).mul
              (contDiff_pi.mp (contDiff_pi.mp hh i) l))))
  have hdivY_cd : ContDiff ℝ ∞ (divCovec g Y) :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (contDiff_pi.mp (contDiff_pi.mp hinv_cd i) j).mul (contDiff_pi.mp (contDiff_pi.mp hnabY_cd i) j)
  have hadjSc_cd : ContDiff ℝ ∞ (adjScalar g N) := by
    have hhess_cd : ContDiff ℝ ∞ (hessian g N) :=
      contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
        contDiff_iff_contDiffAt.mpr fun x =>
          covDerivVec_contDiffAt (hg.atPt x) (contDiffAt_pi.mpr fun a => pderiv_contDiffAt a hN.contDiffAt) i j
    have hlap_cd : ContDiff ℝ ∞ (laplacian g N) :=
      ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
        (contDiff_pi.mp (contDiff_pi.mp hinv_cd i) j).mul (contDiff_pi.mp (contDiff_pi.mp hhess_cd i) j)
    exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
      ((contDiff_pi.mp (contDiff_pi.mp hhess_cd i) j).sub
        (hlap_cd.mul (contDiff_pi.mp (contDiff_pi.mp hg.1 i) j))).sub
        (hN.mul (contDiff_pi.mp (contDiff_pi.mp hric_cd i) j))
  have hadjH_cd : ContDiff ℝ ∞ (adjEinsteinH g K N Y) := by
    have hdivYK_cd : ContDiff ℝ ∞ (divYK g K Y) :=
      ContDiff.sum fun m _ => ContDiff.sum fun a _ => ContDiff.sum fun l _ => ContDiff.sum fun b _ =>
        ((contDiff_pi.mp (contDiff_pi.mp hinv_cd m) a).mul
          (contDiff_pi.mp (contDiff_pi.mp hinv_cd l) b)).mul
          (((contDiff_pi.mp (contDiff_pi.mp hnabY_cd a) b).mul (contDiff_pi.mp (contDiff_pi.mp hK m) l)).add
            ((contDiff_pi.mp hY b).mul (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hnabK_cd a) m) l)))
    have hlieK_cd : ContDiff ℝ ∞ (lieDerivMat g Y K) :=
      contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
        ContDiff.sum fun l _ => ContDiff.sum fun m _ =>
          (contDiff_pi.mp (contDiff_pi.mp hinv_cd l) m).mul
            ((((contDiff_pi.mp hY m).mul (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hnabK_cd l) i) j)).add
              ((contDiff_pi.mp (contDiff_pi.mp hnabY_cd i) m).mul (contDiff_pi.mp (contDiff_pi.mp hK l) j))).add
              ((contDiff_pi.mp (contDiff_pi.mp hnabY_cd j) m).mul (contDiff_pi.mp (contDiff_pi.mp hK l) i)))
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    unfold adjEinsteinH
    exact ((((contDiff_pi.mp (contDiff_pi.mp hadjSc_cd i) j).add
      ((contDiff_const.mul hN).mul ((contDiff_pi.mp (contDiff_pi.mp hKsq_cd i) j).sub
        ((htr_cd hK).mul (contDiff_pi.mp (contDiff_pi.mp hK i) j))))).add
      (contDiff_pi.mp (contDiff_pi.mp hlieK_cd i) j)).sub
      (hdivY_cd.mul (contDiff_pi.mp (contDiff_pi.mp hK i) j))).sub
      (hdivYK_cd.mul (contDiff_pi.mp (contDiff_pi.mp hg.1 i) j))
  have hadjK_cd : ContDiff ℝ ∞ (adjEinsteinK g K N Y) := by
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    unfold adjEinsteinK lieDerivMetric
    exact ((contDiff_const.mul (hdivY_cd.add (hN.mul (htr_cd hK)))).mul
      (contDiff_pi.mp (contDiff_pi.mp hg.1 i) j)).sub
      (((contDiff_pi.mp (contDiff_pi.mp hnabY_cd i) j).add
        (contDiff_pi.mp (contDiff_pi.mp hnabY_cd j) i)).add
        ((contDiff_const.mul hN).mul (contDiff_pi.mp (contDiff_pi.mp hK i) j)))
  have hflux_cd : ContDiff ℝ ∞ (einsteinFlux g K h k N Y) := by
    have hVKY_cd : ContDiff ℝ ∞ (fun y l => ∑ j, ∑ r, invMetric g y j r * (K y l j * Y y r)) :=
      contDiff_pi.mpr fun l => ContDiff.sum fun j _ => ContDiff.sum fun r _ =>
        (contDiff_pi.mp (contDiff_pi.mp hinv_cd j) r).mul
          ((contDiff_pi.mp (contDiff_pi.mp hK l) j).mul (contDiff_pi.mp hY r))
    have hscFlux_cd : ContDiff ℝ ∞ (scalarFlux g h N) :=
      contDiff_pi.mpr fun i =>
        (ContDiff.sum fun b _ => ContDiff.sum fun j _ =>
          (contDiff_pi.mp (contDiff_pi.mp hinv_cd b) j).mul
            (((contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hnabh_cd b) i) j).mul hN).sub
              ((contDiff_pi.mp (contDiff_pi.mp hh i) j).mul (pderiv_contDiff b hN)))).sub
        (ContDiff.sum fun p _ => ContDiff.sum fun q _ =>
          (contDiff_pi.mp (contDiff_pi.mp hinv_cd p) q).mul
            (((contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hnabh_cd i) p) q).mul hN).sub
              ((contDiff_pi.mp (contDiff_pi.mp hh p) q).mul (pderiv_contDiff i hN))))
    refine contDiff_pi.mpr fun i => ?_
    unfold einsteinFlux
    exact (((((contDiff_pi.mp hscFlux_cd i).add
      (contDiff_const.mul (ContDiff.sum fun j _ => ContDiff.sum fun r _ =>
        (contDiff_pi.mp (contDiff_pi.mp hinv_cd j) r).mul
          ((contDiff_pi.mp (contDiff_pi.mp hk i) j).mul (contDiff_pi.mp hY r))))).sub
      (contDiff_const.mul ((htr_cd hk).mul (contDiff_pi.mp hY i)))).sub
      (contDiff_const.mul (ContDiff.sum fun m _ => ContDiff.sum fun l _ =>
        (contDiff_pi.mp (contDiff_pi.mp hinv_cd m) l).mul
          ((contDiff_pi.mp (contDiff_pi.mp hh i) m).mul (contDiff_pi.mp hVKY_cd l))))).add
      ((htr_cd hh).mul (contDiff_pi.mp hVKY_cd i))).add
      ((hinner_cd hh hK).mul (contDiff_pi.mp hY i))

  have hvanish_hk : ∀ x, h =ᶠ[𝓝 x] 0 → k =ᶠ[𝓝 x] 0 →
      h x = 0 ∧ k x = 0 ∧ covDerivMat g h x = 0 ∧ covDerivMat g k x = 0 ∧
      covDeriv3 g (covDerivMat g h) x = 0 := by
    intro x hnh hnk
    have hnab_h : covDerivMat g h =ᶠ[𝓝 x] 0 := by
      filter_upwards [eventually_eventually_nhds.mpr hnh] with y hy
      funext a i j; unfold covDerivMat
      have hy' : (fun z => h z i j) =ᶠ[𝓝 y] 0 := hy.mono fun z hz => by simp [hz]
      rw [pderiv_congr a hy', pderiv_zero_fun, hy.self_of_nhds]; simp
    have hnab_k : covDerivMat g k =ᶠ[𝓝 x] 0 := by
      filter_upwards [eventually_eventually_nhds.mpr hnk] with y hy
      funext a i j; unfold covDerivMat
      have hy' : (fun z => k z i j) =ᶠ[𝓝 y] 0 := hy.mono fun z hz => by simp [hz]
      rw [pderiv_congr a hy', pderiv_zero_fun, hy.self_of_nhds]; simp
    refine ⟨hnh.self_of_nhds, hnk.self_of_nhds, hnab_h.self_of_nhds, hnab_k.self_of_nhds, ?_⟩
    funext a b i j; unfold covDeriv3
    have hy' : (fun z => covDerivMat g h z b i j) =ᶠ[𝓝 x] 0 :=
      hnab_h.mono fun z hz => by simp [hz]
    rw [pderiv_congr a hy', pderiv_zero_fun, hnab_h.self_of_nhds]; simp
  have hvanish_NY : ∀ x, N =ᶠ[𝓝 x] 0 → Y =ᶠ[𝓝 x] 0 →
      N x = 0 ∧ Y x = 0 ∧ (∀ a, pderiv a N x = 0) ∧ adjScalar g N x = 0 ∧ covDerivVec g Y x = 0 := by
    intro x hnN hnY
    have hdN : ∀ a, pderiv a N =ᶠ[𝓝 x] 0 := fun a => by
      filter_upwards [eventually_eventually_nhds.mpr hnN] with y hy
      rw [pderiv_congr a hy, pderiv_zero_fun]; rfl
    refine ⟨hnN.self_of_nhds, hnY.self_of_nhds, fun a => (hdN a).self_of_nhds, ?_, ?_⟩
    · funext i j
      have hhess0 : ∀ a b, hessian g N x a b = 0 := fun a b => by
        unfold hessian covDerivVec
        rw [pderiv_congr a (hdN b), pderiv_zero_fun]; simp [fun l => (hdN l).self_of_nhds]
      unfold adjScalar laplacian; simp [hhess0, hnN.self_of_nhds]
    · funext a b
      unfold covDerivVec
      have hy' : (fun z => Y z b) =ᶠ[𝓝 x] 0 := hnY.mono fun z hz => by simp [hz]
      rw [pderiv_congr a hy', pderiv_zero_fun, hnY.self_of_nhds]; simp
  have hKset : ∃ C : Set (Vec n), IsCompact C ∧
      (∀ x ∉ C, (linHamiltonian g K h k x * N x + innerVec g (linMomentum g K h k x) (Y x) x) *
          volDensity g x = 0) ∧
      (∀ x ∉ C, (innerMat g (h x) (adjEinsteinH g K N Y x) x +
          innerMat g (k x) (adjEinsteinK g K N Y x) x) * volDensity g x = 0) ∧
      (∀ x ∉ C, einsteinFlux g K h k N Y x = 0) := by
    rcases hc with ⟨hch, hck⟩ | ⟨hcN, hcY⟩
    · refine ⟨tsupport h ∪ tsupport k, hch.union hck, ?_, ?_, ?_⟩
      · intro x hx
        have hnh : h =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds (fun hm => hx (Or.inl hm))]
            with y hy; exact image_eq_zero_of_notMem_tsupport hy
        have hnk : k =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport k).isOpen_compl.mem_nhds (fun hm => hx (Or.inr hm))]
            with y hy; exact image_eq_zero_of_notMem_tsupport hy
        obtain ⟨h0, k0, dh0, dk0, d2h0⟩ := hvanish_hk x hnh hnk
        have hH0 : linHamiltonian g K h k x = 0 := by
          unfold linHamiltonian linScalar innerMat; simp [h0, k0, d2h0]
        have hM0 : linMomentum g K h k x = 0 := by
          funext j; unfold linMomentum; simp [h0, dh0, dk0]
        simp [hH0, hM0, innerVec]
      · intro x hx
        have h0 : h x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx (Or.inl hm))
        have k0 : k x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx (Or.inr hm))
        simp [innerMat, h0, k0]
      · intro x hx
        have hnh : h =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds (fun hm => hx (Or.inl hm))]
            with y hy; exact image_eq_zero_of_notMem_tsupport hy
        have hnk : k =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport k).isOpen_compl.mem_nhds (fun hm => hx (Or.inr hm))]
            with y hy; exact image_eq_zero_of_notMem_tsupport hy
        obtain ⟨h0, k0, dh0, _, _⟩ := hvanish_hk x hnh hnk
        funext i; unfold einsteinFlux scalarFlux traceMat innerMat; simp [h0, k0, dh0]
    · refine ⟨tsupport N ∪ tsupport Y, hcN.union hcY, ?_, ?_, ?_⟩
      · intro x hx
        have hN0 : N x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx (Or.inl hm))
        have hY0 : Y x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx (Or.inr hm))
        simp [hN0, hY0, innerVec]
      · intro x hx
        have hnN : N =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport N).isOpen_compl.mem_nhds (fun hm => hx (Or.inl hm))]
            with y hy; exact image_eq_zero_of_notMem_tsupport hy
        have hnY : Y =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport Y).isOpen_compl.mem_nhds (fun hm => hx (Or.inr hm))]
            with y hy; exact image_eq_zero_of_notMem_tsupport hy
        obtain ⟨N0, Y0, _, adjS0, dY0⟩ := hvanish_NY x hnN hnY
        have hAH0 : adjEinsteinH g K N Y x = 0 := by
          funext i j; unfold adjEinsteinH lieDerivMat divCovec divYK; simp [N0, Y0, adjS0, dY0]
        have hAK0 : adjEinsteinK g K N Y x = 0 := by
          funext i j; unfold adjEinsteinK lieDerivMetric divCovec; simp [N0, dY0]
        simp [innerMat, hAH0, hAK0]
      · intro x hx
        have hnN : N =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport N).isOpen_compl.mem_nhds (fun hm => hx (Or.inl hm))]
            with y hy; exact image_eq_zero_of_notMem_tsupport hy
        have hnY : Y =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport Y).isOpen_compl.mem_nhds (fun hm => hx (Or.inr hm))]
            with y hy; exact image_eq_zero_of_notMem_tsupport hy
        obtain ⟨N0, Y0, dN0, _, _⟩ := hvanish_NY x hnN hnY
        funext i; unfold einsteinFlux scalarFlux; simp [N0, Y0, dN0]
  obtain ⟨C, hC_comp, hC_lhs, hC_rhs, hC_flux⟩ := hKset
  have hcs_lhs : HasCompactSupport (fun x => (linHamiltonian g K h k x * N x +
      innerVec g (linMomentum g K h k x) (Y x) x) * volDensity g x) :=
    HasCompactSupport.of_support_subset_isCompact hC_comp fun x hx => by
      by_contra hnot; exact hx (hC_lhs x hnot)
  have hcs_rhs : HasCompactSupport (fun x => (innerMat g (h x) (adjEinsteinH g K N Y x) x +
      innerMat g (k x) (adjEinsteinK g K N Y x) x) * volDensity g x) :=
    HasCompactSupport.of_support_subset_isCompact hC_comp fun x hx => by
      by_contra hnot; exact hx (hC_rhs x hnot)
  have hcs_flux : HasCompactSupport (einsteinFlux g K h k N Y) :=
    HasCompactSupport.of_support_subset_isCompact hC_comp fun x hx => by
      by_contra hnot; exact hx (hC_flux x hnot)
  have hinnerVec_cd : ContDiff ℝ ∞ (fun x => innerVec g (linMomentum g K h k x) (Y x) x) :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      ((contDiff_pi.mp (contDiff_pi.mp hinv_cd i) j).mul
        (contDiff_pi.mp hlinM_cd i)).mul (contDiff_pi.mp hY j)
  have hint1 : Integrable (fun x => (linHamiltonian g K h k x * N x +
      innerVec g (linMomentum g K h k x) (Y x) x) * volDensity g x) volume :=
    (((hlinH_cd.mul hN).add hinnerVec_cd).mul hvol_cd).continuous.integrable_of_hasCompactSupport hcs_lhs
  have hint2 : Integrable (fun x => (innerMat g (h x) (adjEinsteinH g K N Y x) x +
      innerMat g (k x) (adjEinsteinK g K N Y x) x) * volDensity g x) volume :=
    (((hinner_cd hh hadjH_cd).add (hinner_cd hk hadjK_cd)).mul hvol_cd).continuous.integrable_of_hasCompactSupport hcs_rhs
  have hdiff : ∫ x : Vec n, ((linHamiltonian g K h k x * N x +
      innerVec g (linMomentum g K h k x) (Y x) x) * volDensity g x -
      (innerMat g (h x) (adjEinsteinH g K N Y x) x +
        innerMat g (k x) (adjEinsteinK g K N Y x) x) * volDensity g x) = 0 := by
    have hpt : (fun x => (linHamiltonian g K h k x * N x +
        innerVec g (linMomentum g K h k x) (Y x) x) * volDensity g x -
        (innerMat g (h x) (adjEinsteinH g K N Y x) x +
          innerMat g (k x) (adjEinsteinK g K N Y x) x) * volDensity g x) =
        fun x => divCovec g (einsteinFlux g K h k N Y) x * volDensity g x := by
      funext x
      rw [← sub_mul, einstein_green (hg.atPt x) hK.contDiffAt (Eventually.of_forall hKs)
        hh.contDiffAt (Eventually.of_forall hhs) hk.contDiffAt (Eventually.of_forall hks)
        hN.contDiffAt hY.contDiffAt]
    rw [hpt]
    exact integral_divCovec_vol_eq_zero hg hflux_cd hcs_flux
  rw [integral_sub hint1 hint2] at hdiff
  linarith

end Gromov.Physics
end
