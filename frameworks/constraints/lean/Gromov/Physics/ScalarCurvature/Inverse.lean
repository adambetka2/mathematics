module

public import Gromov.Physics.Core.DiffOp
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix
open Filter Topology Set MeasureTheory
open Gromov.Physics

namespace Gromov.Physics.ScalarCurvature

variable {n : ℕ}

theorem gramMatrix_det_pos_of_ker {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    (F : ι → Matrix σ σ ℝ) (hker : ∀ w : σ → ℝ, (∀ i, F i *ᵥ w = 0) → w = 0) :
    0 < (gramMatrix F).det := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let M : SMat (Fintype.card σ) := fun a b => gramMatrix F (e.symm a) (e.symm b)
  have hdet_eq : (gramMatrix F).det = matDet M := by
    have hre : Matrix.reindex e e (gramMatrix F) = toMat M := by
      ext a b; rfl
    rw [← Matrix.det_reindex_self e (gramMatrix F), hre]; rfl
  rw [hdet_eq]
  have hsym : IsSymm M := fun a b => by
    have htr := gramMatrix_symm F
    exact congrFun (congrFun htr (e.symm b)) (e.symm a)
  have hpos : PosDef M := by
    intro v hv
    let w : σ → ℝ := fun r => v (e r)
    have hw : w ≠ 0 := by
      intro hw0
      apply hv
      funext a
      have := congrFun hw0 (e.symm a)
      simpa [w] using this
    have hquad : ∑ a : Fin (Fintype.card σ), ∑ b : Fin (Fintype.card σ), v a * v b * M a b =
        ∑ i : ι, ∑ r : σ, ((F i *ᵥ w) r) ^ 2 := by
      have hre1 : ∑ a : Fin (Fintype.card σ), ∑ b : Fin (Fintype.card σ), v a * v b * M a b =
          ∑ r : σ, ∑ c : σ, w r * w c * gramMatrix F r c := by
        rw [← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp [M, w]
      rw [hre1]
      unfold gramMatrix
      simp_rw [Matrix.sum_apply, Finset.mul_sum, Matrix.mul_apply, Matrix.transpose_apply]
      calc
        ∑ r : σ, ∑ c : σ, ∑ i : ι, w r * w c * ∑ s : σ, F i s r * F i s c
            = ∑ i : ι, ∑ r : σ, ∑ c : σ, ∑ s : σ, (F i s r * w r) * (F i s c * w c) := by
              have h1 : ∀ r : σ, ∑ c : σ, ∑ i : ι, w r * w c * ∑ s : σ, F i s r * F i s c =
                  ∑ i : ι, ∑ c : σ, w r * w c * ∑ s : σ, F i s r * F i s c := fun _ => Finset.sum_comm
              simp_rw [h1]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
                Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ => by ring
        _ = ∑ i : ι, ∑ s : σ, (∑ r : σ, F i s r * w r) * (∑ c : σ, F i s c * w c) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have h1 : ∀ r : σ, ∑ c : σ, ∑ s : σ, (F i s r * w r) * (F i s c * w c) =
                  ∑ s : σ, ∑ c : σ, (F i s r * w r) * (F i s c * w c) := fun _ => Finset.sum_comm
              simp_rw [h1]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ i : ι, ∑ s : σ, ((F i *ᵥ w) s) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
              simp only [Matrix.mulVec, dotProduct, sq]
    rw [hquad]
    have hnn : 0 ≤ ∑ i : ι, ∑ r : σ, ((F i *ᵥ w) r) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_contra hle
    have h0 : ∑ i : ι, ∑ r : σ, ((F i *ᵥ w) r) ^ 2 = 0 := by linarith
    have hall : ∀ i, F i *ᵥ w = 0 := fun i => by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).mp h0 i (Finset.mem_univ i)
      funext r
      have hr := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hi r (Finset.mem_univ r)
      exact sq_eq_zero_iff.mp hr
    exact hw (hker w hall)
  exact det_pos_of_posDef hsym hpos

theorem scalar_compact_right_inverse_implies_nonStatic {U : Set (Vec n)} (hU : IsOpen U)
    {g : Vec n → SMat n} (hg : ∀ x ∈ U, IsMetricAt g x)
    (hsolve : ∀ ψ : Vec n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∃ h : Vec n → SMat n, ContDiff ℝ ∞ h ∧ (∀ x, IsSymm (h x)) ∧
        HasCompactSupport h ∧ tsupport h ⊆ U ∧ ∀ x ∈ U, linScalar g h x = ψ x) :
    NonStaticOn g U := by
  intro f ⟨hf_cd, hf_ker⟩ x₀ hx₀
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let b : ContDiffBump x₀ := ⟨R / 4, R / 2, by positivity, by linarith⟩
  have htsupp_b : tsupport b ⊆ U := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by linarith : R / 2 < R)).trans hball
  let ψ : Vec n → ℝ := fun x => b x * f x
  have hψ_cd : ContDiff ℝ ∞ ψ := b.contDiff.mul hf_cd
  have hψ_cs : HasCompactSupport ψ := b.hasCompactSupport.mul_right
  have hψ_supp : tsupport ψ ⊆ U := Set.Subset.trans (tsupport_mul_subset_left (f := fun x => b x) (g := f)) htsupp_b
  obtain ⟨h, hh_cd, hh_sym, hh_cs, hh_supp, hh_eq⟩ := hsolve ψ hψ_cd hψ_cs hψ_supp

  let W : Vec n → Fin n → ℝ := fun y k =>
    volDensity g y * ∑ j : Fin n, invMetric g y k j * scalarFlux g h f y j
  have hflux_near0 : ∀ x ∉ tsupport h, W =ᶠ[𝓝 x] fun _ _ => (0 : ℝ) := fun x hnot => by
    have hnear : h =ᶠ[𝓝 x] fun _ => (0 : SMat n) := by
      filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    filter_upwards [eventually_eventually_nhds.mpr hnear] with y hy
    funext k
    have hfl0 : ∀ j, scalarFlux g h f y j = 0 := fun j => by
      have hdh0 : ∀ a p q, covDerivMat g h y a p q = 0 := fun a p q => by
        unfold covDerivMat
        have hce : (fun z => h z p q) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
          hy.mono fun z hz => by simp [hz]
        rw [pderiv_congr a hce, pderiv_const]
        simp [hy.self_of_nhds]
      unfold scalarFlux
      simp [hdh0, hy.self_of_nhds]
    simp [W, hfl0]
  have hW_cd : ∀ k : Fin n, ContDiff ℝ ∞ (fun y => W y k) := fun k => by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport h
    · have hg_x := hg x (hh_supp hx)
      have hfl_cd : ∀ j, ContDiffAt ℝ ∞ (fun y => scalarFlux g h f y j) x := fun j => by
        unfold scalarFlux
        refine (ContDiffAt.sum fun b _ => ContDiffAt.sum fun r _ =>
          (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg_x) b) r).mul
            (((covDerivMat_contDiffAt hg_x hh_cd.contDiffAt b j r).mul hf_cd.contDiffAt).sub
              ((contDiffAt_pi.mp (contDiffAt_pi.mp hh_cd.contDiffAt j) r).mul
                (pderiv_contDiffAt b hf_cd.contDiffAt)))).sub
          (ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg_x) p) q).mul
              (((covDerivMat_contDiffAt hg_x hh_cd.contDiffAt j p q).mul hf_cd.contDiffAt).sub
                ((contDiffAt_pi.mp (contDiffAt_pi.mp hh_cd.contDiffAt p) q).mul
                  (pderiv_contDiffAt j hf_cd.contDiffAt))))
      exact (volDensity_contDiffAt hg_x).mul (ContDiffAt.sum fun j _ =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg_x) k) j).mul (hfl_cd j))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      exact (hflux_near0 x hx).mono fun y hy => congrFun hy k
  have hW_cs : ∀ k : Fin n, HasCompactSupport (fun y => W y k) := fun k =>
    HasCompactSupport.of_support_subset_isCompact hh_cs.isCompact fun x hx => by
      by_contra hnot
      exact hx (congrFun (hflux_near0 x hnot).self_of_nhds k)

  have hpt : (fun x : Vec n => ψ x * f x * volDensity g x) =
      fun x => ∑ k : Fin n, pderiv k (fun y => W y k) x := by
    funext x
    by_cases hx : x ∈ U
    · have hg_x := hg x hx
      have hfl_diff : DifferentiableAt ℝ (scalarFlux g h f) x := by
        refine differentiableAt_pi.mpr fun j => ?_
        have hfl_cd : ContDiffAt ℝ ∞ (fun y => scalarFlux g h f y j) x := by
          unfold scalarFlux
          refine (ContDiffAt.sum fun b _ => ContDiffAt.sum fun r _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg_x) b) r).mul
              (((covDerivMat_contDiffAt hg_x hh_cd.contDiffAt b j r).mul hf_cd.contDiffAt).sub
                ((contDiffAt_pi.mp (contDiffAt_pi.mp hh_cd.contDiffAt j) r).mul
                  (pderiv_contDiffAt b hf_cd.contDiffAt)))).sub
            (ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
              (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg_x) p) q).mul
                (((covDerivMat_contDiffAt hg_x hh_cd.contDiffAt j p q).mul hf_cd.contDiffAt).sub
                  ((contDiffAt_pi.mp (contDiffAt_pi.mp hh_cd.contDiffAt p) q).mul
                    (pderiv_contDiffAt j hf_cd.contDiffAt))))
        exact hfl_cd.differentiableAt (by simp)
      have hgr := scalar_green hg_x hh_cd.contDiffAt hf_cd.contDiffAt
        (Eventually.of_forall hh_sym)
      have h0 : innerMat g (h x) (adjScalar g f x) x = 0 := by
        simp [innerMat, hf_ker x hx]
      have hdiv := divCovec_mul_vol hg_x hfl_diff
      rw [← hh_eq x hx]
      have hmul : linScalar g h x * f x * volDensity g x =
          divCovec g (scalarFlux g h f) x * volDensity g x := by
        rw [h0, sub_zero] at hgr; rw [hgr]
      rw [hmul, hdiv]
    · have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (hψ_supp hm)
      have hh_not : x ∉ tsupport h := fun hm => hx (hh_supp hm)
      have hpd0 : ∀ k, pderiv k (fun y => W y k) x = 0 := fun k => by
        rw [pderiv_congr k ((hflux_near0 x hh_not).mono fun y hy => congrFun hy k), pderiv_const]
      simp [hψ0, hpd0]
  have hint_zero : ∫ x : Vec n, ψ x * f x * volDensity g x = 0 := by
    rw [hpt, integral_sum_finset Finset.univ fun k _ =>
      (pderiv_contDiff k (hW_cd k)).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_pderiv k (hW_cs k))]
    simp [fun k => integral_pderiv_eq_zero k (hW_cd k) (hW_cs k)]
  have hnonneg : ∀ x : Vec n, 0 ≤ ψ x * f x * volDensity g x := fun x => by
    by_cases hx : x ∈ U
    · have hsq : 0 ≤ f x * f x := mul_self_nonneg (f x)
      have hvol : 0 ≤ volDensity g x := (volDensity_pos (hg x hx)).le
      have : ψ x * f x * volDensity g x = b x * (f x * f x) * volDensity g x := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg (b.nonneg' x) hsq) hvol
    · have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (hψ_supp hm)
      simp [hψ0]
  have hcont : Continuous (fun x : Vec n => ψ x * f x * volDensity g x) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ U
    · exact ((hψ_cd.continuous.continuousAt.mul hf_cd.continuous.continuousAt).mul
        (volDensity_contDiffAt (hg x hx)).continuousAt)
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds fun hm => hx (hψ_supp hm)] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  have hint : Integrable (fun x : Vec n => ψ x * f x * volDensity g x) volume :=
    hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hψ_cs.isCompact fun x hx => by
        by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot]))
  by_contra hne
  have hpos_x0 : ψ x₀ * f x₀ * volDensity g x₀ ≠ 0 := by
    have hb1 : b x₀ = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    have hvol : volDensity g x₀ ≠ 0 := (volDensity_pos (hg x₀ hx₀)).ne'
    simp only [ψ, hb1, one_mul]
    exact mul_ne_zero (mul_ne_zero hne hne) hvol
  have hpos_int : 0 < ∫ x : Vec n, ψ x * f x * volDensity g x :=
    integral_pos_of_integrable_nonneg_ne_zero hcont hint hnonneg hpos_x0
  linarith

def scalarFlat (α : Vec n → SMat n) (x : Vec n) (p : Fin n × Fin n) : ℝ := α x p.1 p.2

def scalarUnflat (u : Vec n → (Fin n × Fin n → ℝ)) (x : Vec n) (i j : Fin n) : ℝ := u x (i, j)

def scalarSourceOp (g : Vec n → SMat n) (k : Fin n) : DiffOp2 n (Fin n × Fin n) (ScalarIdx n) :=
  DiffOp2.ofMat fun x r p =>
    match r with
    | Sum.inl () => 0
    | Sum.inr j =>
        (if p.1 = k ∧ p.2 = j then (1 : ℝ) else 0) -
          (invMetric g x p.1 p.2 / ((n : ℝ) - 1)) * g x k j

lemma scalarSourceOp_c1_zero (g : Vec n → SMat n) (k i : Fin n) (x : Vec n) :
    (scalarSourceOp g k).c1 i x = 0 := rfl

lemma scalarSourceOp_c2_zero (g : Vec n → SMat n) (k i j : Fin n) (x : Vec n) :
    (scalarSourceOp g k).c2 i j x = 0 := rfl

lemma scalarSourceOp_smoothOn {g : Vec n → SMat n} {U : Set (Vec n)}
    (hg : ∀ x ∈ U, IsMetricAt g x) (k : Fin n) :
    (scalarSourceOp g k).SmoothOn U := by
  refine DiffOp2.smoothOn_ofMat fun x hx r p => ?_
  cases r with
  | inl u => exact contDiffAt_const
  | inr j =>
    exact contDiffAt_const.sub
      (((contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt (hg x hx)) p.1) p.2).div_const _).mul
        (contDiffAt_pi.mp (contDiffAt_pi.mp (hg x hx).contDiffAt k) j))

lemma scalarSourceOp_apply (g α : Vec n → SMat n) (k : Fin n) (x : Vec n) :
    (scalarSourceOp g k).apply (scalarFlat α) x = fun r =>
      match r with
      | Sum.inl () => 0
      | Sum.inr j => α x k j - (traceMat g α x / ((n : ℝ) - 1)) * g x k j := by
  have happ := DiffOp2.apply_ofMat
    (fun y => (fun r p => match r with
      | Sum.inl () => (0 : ℝ)
      | Sum.inr j => (if p.1 = k ∧ p.2 = j then (1 : ℝ) else 0) -
          (invMetric g y p.1 p.2 / ((n : ℝ) - 1)) * g y k j :
      Matrix (ScalarIdx n) (Fin n × Fin n) ℝ)) (scalarFlat α) x
  change (DiffOp2.ofMat _).apply (scalarFlat α) x = _
  rw [happ]
  funext r
  cases r with
  | inl u =>
    cases u
    simp [Matrix.mulVec, dotProduct]
  | inr j =>
    simp only [Matrix.mulVec, dotProduct, scalarFlat, Fintype.sum_prod_type, sub_mul,
      Finset.sum_sub_distrib]
    congr 1
    · have hinner : ∀ a : Fin n, ∑ b : Fin n, (if a = k ∧ b = j then (1 : ℝ) else 0) * α x a b =
          if a = k then α x k j else 0 := fun a => by
        by_cases ha : a = k
        · subst ha; simp
        · simp [ha]
      simp_rw [hinner]; simp
    · unfold traceMat
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring

lemma traceMat_metric {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) :
    traceMat g g x = (n : ℝ) := by
  unfold traceMat
  have hrow : ∀ i : Fin n, ∑ j : Fin n, invMetric g x i j * g x i j = 1 := fun i => by
    have hmul := inv_mul_sum hg.det_ne_zero i i
    simp only [ite_true] at hmul
    rw [← hmul]
    exact Finset.sum_congr rfl fun j _ => by rw [hg.symm i j]; rfl
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

lemma traceMat_adjScalar {g : Vec n → SMat n} {f : Vec n → ℝ} {x : Vec n} (hg : IsMetricAt g x) :
    traceMat g (adjScalar g f) x = -((n : ℝ) - 1) * laplacian g f x - f x * scalarCurvature g x := by
  unfold traceMat adjScalar scalarCurvature
  have hsplit :
      ∑ i : Fin n, ∑ j : Fin n,
        invMetric g x i j * (hessian g f x i j - laplacian g f x * g x i j - f x * ricci g x i j) =
      (∑ i, ∑ j, invMetric g x i j * hessian g f x i j) -
      laplacian g f x * (∑ i, ∑ j, invMetric g x i j * g x i j) -
      f x * (∑ i, ∑ j, invMetric g x i j * ricci g x i j) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  have htr : ∑ i : Fin n, ∑ j : Fin n, invMetric g x i j * g x i j = (n : ℝ) := traceMat_metric hg
  rw [htr]
  unfold laplacian
  ring

theorem scalar_prolongation_identity (hn : 2 ≤ n) {g : Vec n → SMat n} {f : Vec n → ℝ} {x : Vec n}
    (hg : IsMetricAt g x) (k : Fin n) (r : ScalarIdx n) :
    pderiv k (fun y => scalarState f y r) x =
      (scalarConnMat g x k *ᵥ scalarState f x) r +
      (scalarSourceOp g k).apply (scalarFlat (adjScalar g f)) x r := by
  rw [scalarSourceOp_apply]
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  cases r with
  | inl u =>
    cases u
    simp only [scalarState, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, scalarConnMat, zero_mul, zero_add, add_zero]
    simp
  | inr j =>
    simp only [scalarState, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, scalarConnMat]
    have htr := traceMat_adjScalar (f := f) hg
    rw [htr]
    unfold staticTensor adjScalar hessian covDerivVec
    field_simp [hn1]
    ring

def scalarCurvOp (g : Vec n → SMat n) (m k : Fin n) :
    DiffOp2 n (Fin n × Fin n) (ScalarIdx n) :=
  ((DiffOp2.pderivLeft m (scalarSourceOp g k)).sub (DiffOp2.pderivLeft k (scalarSourceOp g m))).add
    ((DiffOp2.leftMul (fun x => scalarConnMat g x k) (scalarSourceOp g m)).sub
      (DiffOp2.leftMul (fun x => scalarConnMat g x m) (scalarSourceOp g k)))

lemma scalarCurvOp_c2_zero (g : Vec n → SMat n) (m k i j : Fin n) (x : Vec n) :
    (scalarCurvOp g m k).c2 i j x = 0 := by
  ext r p
  simp [scalarCurvOp, DiffOp2.add, DiffOp2.sub, DiffOp2.neg, DiffOp2.pderivLeft, DiffOp2.leftMul,
    scalarSourceOp, DiffOp2.ofMat]
  change (0 : ℝ) + -(0 : ℝ) = 0
  ring

lemma scalarConnMat_contDiffAt {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x)
    (k : Fin n) (r c : ScalarIdx n) :
    ContDiffAt ℝ ∞ (fun y => scalarConnMat g y k r c) x := by
  cases r with
  | inl u =>
    cases c with
    | inl v => exact contDiffAt_const
    | inr l => exact contDiffAt_const
  | inr j =>
    cases c with
    | inl v =>
      unfold scalarConnMat staticTensor
      exact (ricci_contDiffAt hg k j).sub
        (((scalarCurvature_contDiffAt hg).div_const _).mul
          (contDiffAt_pi.mp (contDiffAt_pi.mp hg.contDiffAt k) j))
    | inr l =>
      exact christoffel_contDiffAt hg l k j

lemma scalarCurvMat_contDiffAt {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x)
    (m k : Fin n) (r c : ScalarIdx n) :
    ContDiffAt ℝ ∞ (fun y => scalarCurvMat g y m k r c) x := by
  unfold scalarCurvMat
  refine ((pderiv_contDiffAt m (scalarConnMat_contDiffAt hg k r c)).sub
    (pderiv_contDiffAt k (scalarConnMat_contDiffAt hg m r c))).add ?_
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  exact (ContDiffAt.sum fun s _ =>
    (scalarConnMat_contDiffAt hg k r s).mul (scalarConnMat_contDiffAt hg m s c)).sub
    (ContDiffAt.sum fun s _ =>
      (scalarConnMat_contDiffAt hg m r s).mul (scalarConnMat_contDiffAt hg k s c))

lemma scalarGram_contDiffAt {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x)
    (r c : ScalarIdx n) :
    ContDiffAt ℝ ∞ (fun y => scalarGram g y r c) x := by
  unfold scalarGram
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact ContDiffAt.sum fun m _ => ContDiffAt.sum fun k _ => ContDiffAt.sum fun s _ =>
    (scalarCurvMat_contDiffAt hg m k s r).mul (scalarCurvMat_contDiffAt hg m k s c)

lemma scalarCurvOp_smoothOn {g : Vec n → SMat n} {U : Set (Vec n)}
    (hg : ∀ x ∈ U, IsMetricAt g x) (m k : Fin n) :
    (scalarCurvOp g m k).SmoothOn U :=
  DiffOp2.smoothOn_add
    (DiffOp2.smoothOn_sub
      (DiffOp2.smoothOn_pderivLeft m (scalarSourceOp_smoothOn hg k))
      (DiffOp2.smoothOn_pderivLeft k (scalarSourceOp_smoothOn hg m)))
    (DiffOp2.smoothOn_sub
      (DiffOp2.smoothOn_leftMul (fun x hx r c => scalarConnMat_contDiffAt (hg x hx) k r c)
        (scalarSourceOp_smoothOn hg m))
      (DiffOp2.smoothOn_leftMul (fun x hx r c => scalarConnMat_contDiffAt (hg x hx) m r c)
        (scalarSourceOp_smoothOn hg k)))

lemma scalarCurvOp_apply (hn : 2 ≤ n) {g : Vec n → SMat n} {f : Vec n → ℝ} {U : Set (Vec n)}
    (hU : IsOpen U) (hg : ∀ x ∈ U, IsMetricAt g x) {x : Vec n} (hx : x ∈ U)
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (m k : Fin n) :
    (scalarCurvOp g m k).apply (scalarFlat (adjScalar g f)) x =
      -(scalarCurvMat g x m k *ᵥ scalarState f x) := by
  have hg_x := hg x hx
  have hα_cd : ContDiffAt ℝ ∞ (scalarFlat (adjScalar g f)) x := by
    refine contDiffAt_pi.mpr fun p => ?_
    unfold scalarFlat adjScalar laplacian hessian covDerivVec
    have hf_x := hf.self_of_nhds
    exact (((pderiv_contDiffAt p.1 (pderiv_contDiffAt p.2 hf_x)).sub
      (ContDiffAt.sum fun l _ => (christoffel_contDiffAt hg_x l p.1 p.2).mul
        (pderiv_contDiffAt l hf_x))).sub
      ((ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg_x) i) j).mul
          ((pderiv_contDiffAt i (pderiv_contDiffAt j hf_x)).sub
            (ContDiffAt.sum fun l _ => (christoffel_contDiffAt hg_x l i j).mul
              (pderiv_contDiffAt l hf_x)))).mul
        (contDiffAt_pi.mp (contDiffAt_pi.mp hg_x.contDiffAt p.1) p.2))).sub
      (hf_x.mul (ricci_contDiffAt hg_x p.1 p.2))
  have hM : ∀ a r c, ContDiffAt ℝ ∞ (fun y => scalarConnMat g y a r c) x :=
    fun a r c => scalarConnMat_contDiffAt hg_x a r c
  have hW : ∀ c, ContDiffAt ℝ ∞ (fun y => scalarState f y c) x := fun c => by
    cases c with
    | inl u => exact hf.self_of_nhds
    | inr i => exact pderiv_contDiffAt i hf.self_of_nhds
  have hS : ∀ a r, ContDiffAt ℝ ∞ (fun y => (scalarSourceOp g a).apply (scalarFlat (adjScalar g f)) y r) x :=
    fun a r => contDiffAt_pi.mp
      (DiffOp2.contDiffAt_apply hx (scalarSourceOp_smoothOn hg a) hα_cd) r
  have heq : ∀ᶠ y in 𝓝 x, ∀ a r, pderiv a (fun z => scalarState f z r) y =
      (scalarConnMat g y a *ᵥ scalarState f y) r +
      (scalarSourceOp g a).apply (scalarFlat (adjScalar g f)) y r := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact fun a r => scalar_prolongation_identity hn (hg y hy) a r
  have hprol := prolongation_curv_identity hM hW hS heq m k
  have hcurv : scalarCurvMat g x m k = connCurv (scalarConnMat g) x m k := rfl
  rw [hcurv, hprol, neg_neg]
  unfold scalarCurvOp
  rw [DiffOp2.apply_add, DiffOp2.apply_sub, DiffOp2.apply_sub,
    DiffOp2.apply_pderivLeft hx (scalarSourceOp_smoothOn hg k) (fun y _ i j => scalarSourceOp_c2_zero g k i j y) hU hα_cd m,
    DiffOp2.apply_pderivLeft hx (scalarSourceOp_smoothOn hg m) (fun y _ i j => scalarSourceOp_c2_zero g m i j y) hU hα_cd k,
    DiffOp2.apply_leftMul, DiffOp2.apply_leftMul]
  funext r
  simp only [Pi.add_apply, Pi.sub_apply]
  have hpd_k : pderiv m ((scalarSourceOp g k).apply (scalarFlat (adjScalar g f))) x r =
      pderiv m (fun y => (scalarSourceOp g k).apply (scalarFlat (adjScalar g f)) y r) x :=
    (pderiv_pi_apply m r ((DiffOp2.contDiffAt_apply hx (scalarSourceOp_smoothOn hg k) hα_cd).differentiableAt (by simp))).symm
  have hpd_m : pderiv k ((scalarSourceOp g m).apply (scalarFlat (adjScalar g f))) x r =
      pderiv k (fun y => (scalarSourceOp g m).apply (scalarFlat (adjScalar g f)) y r) x :=
    (pderiv_pi_apply k r ((DiffOp2.contDiffAt_apply hx (scalarSourceOp_smoothOn hg m) hα_cd).differentiableAt (by simp))).symm
  rw [hpd_k, hpd_m]
  ring

def scalarGramOp (g : Vec n → SMat n) : DiffOp2 n (Fin n × Fin n) (ScalarIdx n) :=
  DiffOp2.sumFinset Finset.univ fun m : Fin n =>
    DiffOp2.sumFinset Finset.univ fun k : Fin n =>
      DiffOp2.leftMul (fun x => -(scalarCurvMat g x m k)ᵀ) (scalarCurvOp g m k)

lemma scalarGramOp_c2_zero (g : Vec n → SMat n) (i j : Fin n) (x : Vec n) :
    (scalarGramOp g).c2 i j x = 0 := by
  ext r p
  unfold scalarGramOp DiffOp2.sumFinset DiffOp2.leftMul
  simp only [scalarCurvOp_c2_zero, Matrix.mul_zero, Matrix.zero_apply,
    Finset.sum_const_zero]

lemma scalarGramOp_smoothOn {g : Vec n → SMat n} {U : Set (Vec n)}
    (hg : ∀ x ∈ U, IsMetricAt g x) :
    (scalarGramOp g).SmoothOn U :=
  DiffOp2.smoothOn_sumFinset Finset.univ fun m _ =>
    DiffOp2.smoothOn_sumFinset Finset.univ fun k _ =>
      DiffOp2.smoothOn_leftMul
        (fun x hx r c => (scalarCurvMat_contDiffAt (hg x hx) m k c r).neg)
        (scalarCurvOp_smoothOn hg m k)

lemma scalarGramOp_apply (hn : 2 ≤ n) {g : Vec n → SMat n} {f : Vec n → ℝ} {U : Set (Vec n)}
    (hU : IsOpen U) (hg : ∀ x ∈ U, IsMetricAt g x) {x : Vec n} (hx : x ∈ U)
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    (scalarGramOp g).apply (scalarFlat (adjScalar g f)) x =
      scalarGram g x *ᵥ scalarState f x := by
  unfold scalarGramOp
  rw [DiffOp2.apply_sumFinset]
  have hinner : ∀ m : Fin n,
      (DiffOp2.sumFinset Finset.univ fun k : Fin n =>
        DiffOp2.leftMul (fun y => -(scalarCurvMat g y m k)ᵀ) (scalarCurvOp g m k)).apply
        (scalarFlat (adjScalar g f)) x =
      ∑ k : Fin n, ((scalarCurvMat g x m k)ᵀ * scalarCurvMat g x m k) *ᵥ scalarState f x := fun m => by
    rw [DiffOp2.apply_sumFinset]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [DiffOp2.apply_leftMul, scalarCurvOp_apply hn hU hg hx hf m k,
      Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec]
  simp_rw [hinner]
  funext r
  unfold scalarGram
  simp only [Finset.sum_apply, Matrix.sum_mulVec]

def scalarLeftInv (g : Vec n → SMat n) : DiffOp2 n (Fin n × Fin n) Unit :=
  DiffOp2.leftMul
    (fun x _ c => ((scalarGram g x).det⁻¹ • (scalarGram g x).adjugate) (Sum.inl ()) c)
    (scalarGramOp g)

lemma scalarLeftInv_c2_zero (g : Vec n → SMat n) (i j : Fin n) (x : Vec n) :
    (scalarLeftInv g).c2 i j x = 0 := by
  let A : Matrix Unit (ScalarIdx n) ℝ :=
    fun _ c => ((scalarGram g x).det⁻¹ • (scalarGram g x).adjugate) (Sum.inl ()) c
  change A * (scalarGramOp g).c2 i j x = 0
  rw [scalarGramOp_c2_zero, Matrix.mul_zero]

lemma scalarLeftInv_smoothOn {g : Vec n → SMat n} {U : Set (Vec n)}
    (hg : ∀ x ∈ U, IsMetricAt g x) (hns : ∀ x ∈ U, NonStaticJet g x) :
    (scalarLeftInv g).SmoothOn U := by
  refine DiffOp2.smoothOn_leftMul ?_ (scalarGramOp_smoothOn hg)
  intro x hx _ c
  let e : ScalarIdx n ≃ Fin (Fintype.card (ScalarIdx n)) := Fintype.equivFin (ScalarIdx n)
  let G_fin : Vec n → SMat (Fintype.card (ScalarIdx n)) :=
    fun y a b => scalarGram g y (e.symm a) (e.symm b)
  have hG_cd : ContDiffAt ℝ ∞ G_fin x :=
    contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b =>
      scalarGram_contDiffAt (hg x hx) (e.symm a) (e.symm b)
  have hdet_eq : (fun y => (scalarGram g y).det) = fun y => matDet (G_fin y) := by
    funext y
    have hre : Matrix.reindex e e (scalarGram g y) = toMat (G_fin y) := by ext a b; rfl
    rw [← Matrix.det_reindex_self e (scalarGram g y), hre]; rfl
  have hadj_eq : (fun y => (scalarGram g y).adjugate (Sum.inl ()) c) =
      fun y => (toMat (G_fin y)).adjugate (e (Sum.inl ())) (e c) := by
    funext y
    have hre : Matrix.reindex e e (scalarGram g y) = toMat (G_fin y) := by ext a b; rfl
    rw [← hre, Matrix.adjugate_reindex]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  have hdet_cd : ContDiffAt ℝ ∞ (fun y => (scalarGram g y).det) x := by
    rw [hdet_eq]; exact contDiff_matrix_det.contDiffAt.comp x hG_cd
  have hadj_cd : ContDiffAt ℝ ∞ (fun y => (scalarGram g y).adjugate (Sum.inl ()) c) x := by
    rw [hadj_eq]
    exact contDiffAt_pi.mp (contDiffAt_pi.mp (contDiff_matrix_adjugate.contDiffAt.comp x hG_cd) _) _
  exact (hdet_cd.inv (hns x hx).2.2.ne').mul hadj_cd

theorem scalarLeftInv_apply (hn : 2 ≤ n) {g : Vec n → SMat n} {f : Vec n → ℝ} {U : Set (Vec n)}
    (hU : IsOpen U) (hg : ∀ x ∈ U, IsMetricAt g x) {x : Vec n} (hx : x ∈ U)
    (hns : NonStaticJet g x) (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    (scalarLeftInv g).apply (scalarFlat (adjScalar g f)) x () = f x := by
  let A : Vec n → Matrix Unit (ScalarIdx n) ℝ :=
    fun y _ c => ((scalarGram g y).det⁻¹ • (scalarGram g y).adjugate) (Sum.inl ()) c
  have happ : (scalarLeftInv g).apply (scalarFlat (adjScalar g f)) x =
      A x *ᵥ (scalarGramOp g).apply (scalarFlat (adjScalar g f)) x :=
    DiffOp2.apply_leftMul A (scalarGramOp g) (scalarFlat (adjScalar g f)) x
  rw [happ, scalarGramOp_apply hn hU hg hx hf]
  have hrow : (A x *ᵥ (scalarGram g x *ᵥ scalarState f x)) () =
      (((scalarGram g x).det⁻¹ • (scalarGram g x).adjugate) *ᵥ
        (scalarGram g x *ᵥ scalarState f x)) (Sum.inl ()) := rfl
  rw [hrow, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hns.2.2.ne', one_smul]
  rfl

theorem nonStaticJet_implies_nonStaticOn (hn : 2 ≤ n) {g : Vec n → SMat n} {U : Set (Vec n)}
    (hU : IsOpen U) (hg : ∀ x ∈ U, IsMetricAt g x) (hns : ∀ x ∈ U, NonStaticJet g x) :
    NonStaticOn g U := by
  intro f ⟨hf_cd, hf_ker⟩ x hx
  have hzero : scalarFlat (adjScalar g f) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    funext p
    simp [scalarFlat, hf_ker y hy]
  have h1 := scalarLeftInv_apply hn hU hg hx (hns x hx) (Eventually.of_forall fun _ => hf_cd.contDiffAt)
  rw [(scalarLeftInv g).apply_eq_zero_of_eventuallyEq_zero hzero] at h1
  exact h1.symm

def scalarMetricWeight (g : Vec n → SMat n) (w : Vec n → (Fin n × Fin n → ℝ))
    (x : Vec n) (p q : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ((volDensity g x)⁻¹ *
    ((∑ i : Fin n, ∑ j : Fin n, g x p i * g x q j * w x (i, j)) +
     (∑ i : Fin n, ∑ j : Fin n, g x q i * g x p j * w x (i, j))))

def scalarRightInv (g : Vec n → SMat n) (ψ : Vec n → ℝ) : Vec n → SMat n :=
  scalarMetricWeight g ((scalarLeftInv g).adj.apply (fun y _ => volDensity g y * ψ y))

lemma scalarRightInv_symm (g : Vec n → SMat n) (ψ : Vec n → ℝ) (x : Vec n) :
    IsSymm (scalarRightInv g ψ x) := fun p q => by
  unfold scalarRightInv scalarMetricWeight
  ring

lemma innerMat_scalarMetricWeight {g : Vec n → SMat n} {w : Vec n → (Fin n × Fin n → ℝ)}
    {α : SMat n} {x : Vec n} (hg : IsMetricAt g x) (hα : IsSymm α) :
    innerMat g (scalarMetricWeight g w x) α x * volDensity g x =
      ∑ p : Fin n × Fin n, w x p * α p.1 p.2 := by
  have hraw : ∀ (β : SMat n) (u : Fin n × Fin n → ℝ),
      innerMat g (fun p q => ∑ i, ∑ j, g x p i * g x q j * u (i, j)) β x =
      ∑ i, ∑ j, u (i, j) * β i j := fun β u => by
    unfold innerMat
    have hstep1 : ∀ a b : Fin n,
        ∑ p : Fin n, ∑ q : Fin n, invMetric g x p a * invMetric g x q b *
          (∑ i, ∑ j, g x p i * g x q j * u (i, j)) = u (a, b) := fun a b => by
      have h1 : ∀ p q : Fin n,
          invMetric g x p a * invMetric g x q b * (∑ i, ∑ j, g x p i * g x q j * u (i, j)) =
          ∑ i, ∑ j, (invMetric g x a p * g x p i) * (invMetric g x b q * g x q j) * u (i, j) := by
        intro p q
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hs1 : invMetric g x p a = invMetric g x a p := isSymm_inv hg.symm p a
        have hs2 : invMetric g x q b = invMetric g x b q := isSymm_inv hg.symm q b
        rw [hs1, hs2]
        ring
      simp_rw [h1]
      have hswap :
          ∑ p, ∑ q, ∑ i, ∑ j, (invMetric g x a p * g x p i) * (invMetric g x b q * g x q j) * u (i, j) =
          ∑ i, ∑ j, (∑ p, invMetric g x a p * g x p i) * (∑ q, invMetric g x b q * g x q j) * u (i, j) := by
        have hs1 : ∀ p, ∑ q, ∑ i, ∑ j,
            (invMetric g x a p * g x p i) * (invMetric g x b q * g x q j) * u (i, j) =
            ∑ i, ∑ j, ∑ q, (invMetric g x a p * g x p i) * (invMetric g x b q * g x q j) * u (i, j) :=
          fun p => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
        simp_rw [hs1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hswap]
      have hid : ∀ r s : Fin n, ∑ t, invMetric g x r t * g x t s = if r = s then 1 else 0 := fun r s =>
        inv_mul_sum hg.det_ne_zero r s
      simp_rw [hid]
      have hinner : ∀ i : Fin n,
          ∑ j : Fin n, (if a = i then (1 : ℝ) else 0) * (if b = j then (1 : ℝ) else 0) * u (i, j) =
          if a = i then u (a, b) else 0 := fun i => by
        by_cases hai : a = i
        · subst hai; simp
        · simp [hai]
      simp_rw [hinner]; simp
    calc
      ∑ p, ∑ q, ∑ a, ∑ b, invMetric g x p a * invMetric g x q b *
          (∑ i, ∑ j, g x p i * g x q j * u (i, j)) * β a b
          = ∑ a, ∑ b, (∑ p, ∑ q, invMetric g x p a * invMetric g x q b *
              (∑ i, ∑ j, g x p i * g x q j * u (i, j))) * β a b := by
            have hs1 : ∀ p, ∑ q, ∑ a, ∑ b, invMetric g x p a * invMetric g x q b *
                (∑ i, ∑ j, g x p i * g x q j * u (i, j)) * β a b =
                ∑ a, ∑ b, ∑ q, invMetric g x p a * invMetric g x q b *
                (∑ i, ∑ j, g x p i * g x q j * u (i, j)) * β a b := fun p => by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
            simp_rw [hs1]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun p _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ a, ∑ b, u (a, b) * β a b := by
            simp_rw [hstep1]
  have hraw_tr :
      innerMat g (fun p q => ∑ i, ∑ j, g x q i * g x p j * w x (i, j)) α x =
      ∑ i, ∑ j, w x (i, j) * α i j := by
    have hsw : innerMat g (fun p q => ∑ i, ∑ j, g x q i * g x p j * w x (i, j)) α x =
        innerMat g (fun p q => ∑ i, ∑ j, g x p i * g x q j * w x (i, j)) (fun a b => α b a) x := by
      unfold innerMat
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hsw, hraw (fun a b => α b a) (w x)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hα j i]
  have hlin : innerMat g (scalarMetricWeight g w x) α x =
      (1 / 2 : ℝ) * ((volDensity g x)⁻¹ *
        (innerMat g (fun p q => ∑ i, ∑ j, g x p i * g x q j * w x (i, j)) α x +
         innerMat g (fun p q => ∑ i, ∑ j, g x q i * g x p j * w x (i, j)) α x)) := by
    unfold scalarMetricWeight innerMat
    simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_ <;>
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hlin, hraw α (w x), hraw_tr, Fintype.sum_prod_type]
  have hvol : volDensity g x ≠ 0 := (volDensity_pos hg).ne'
  field_simp [hvol]
  ring

lemma scalarRightInv_contDiffAt {g : Vec n → SMat n} {ψ : Vec n → ℝ} {U : Set (Vec n)}
    (hg : ∀ x ∈ U, IsMetricAt g x) (hns : ∀ x ∈ U, NonStaticJet g x)
    {x : Vec n} (hx : x ∈ U) (hψ : ContDiffAt ℝ ∞ ψ x) :
    ContDiffAt ℝ ∞ (scalarRightInv g ψ) x := by
  have hg_x := hg x hx
  have harg : ContDiffAt ℝ ∞ (fun y (_ : Unit) => volDensity g y * ψ y) x :=
    contDiffAt_pi.mpr fun _ => (volDensity_contDiffAt hg_x).mul hψ
  have hw : ContDiffAt ℝ ∞ ((scalarLeftInv g).adj.apply (fun y _ => volDensity g y * ψ y)) x :=
    DiffOp2.contDiffAt_apply hx (DiffOp2.adj_smoothOn (scalarLeftInv_smoothOn hg hns)) harg
  refine contDiffAt_pi.mpr fun p => contDiffAt_pi.mpr fun q => ?_
  unfold scalarRightInv scalarMetricWeight
  refine contDiffAt_const.mul (((volDensity_contDiffAt hg_x).inv (volDensity_pos hg_x).ne').mul ?_)
  exact (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((contDiffAt_pi.mp (contDiffAt_pi.mp hg_x.contDiffAt p) i).mul
      (contDiffAt_pi.mp (contDiffAt_pi.mp hg_x.contDiffAt q) j)).mul (contDiffAt_pi.mp hw (i, j))).add
    (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      ((contDiffAt_pi.mp (contDiffAt_pi.mp hg_x.contDiffAt q) i).mul
        (contDiffAt_pi.mp (contDiffAt_pi.mp hg_x.contDiffAt p) j)).mul (contDiffAt_pi.mp hw (i, j)))

theorem scalarRightInv_off (g : Vec n → SMat n) {K : Set (Vec n)} (hK : IsClosed K)
    {ψ : Vec n → ℝ} (hψ : ∀ x ∉ K, ψ x = 0) :
    ∀ x ∉ K, scalarRightInv g ψ x = 0 := by
  intro x hx
  have harg_off : ∀ y ∉ K, (fun z (_ : Unit) => volDensity g z * ψ z) y = 0 := fun y hy => by
    funext _; simp [hψ y hy]
  have hw0 := (scalarLeftInv g).adj.apply_off_closed hK harg_off x hx
  funext p q
  unfold scalarRightInv scalarMetricWeight
  have hw0_pt : ∀ i j, (scalarLeftInv g).adj.apply (fun y _ => volDensity g y * ψ y) x (i, j) = 0 :=
    fun i j => congrFun hw0 (i, j)
  simp [hw0_pt]

lemma scalarRightInv_contDiff_of_off {g : Vec n → SMat n} {ψ : Vec n → ℝ} {U K : Set (Vec n)}
    (hK : IsClosed K) (hKU : K ⊆ U)
    (hg : ∀ x ∈ U, IsMetricAt g x) (hns : ∀ x ∈ U, NonStaticJet g x)
    (hψ : ContDiff ℝ ∞ ψ) (hoff : ∀ x ∉ K, ψ x = 0) :
    ContDiff ℝ ∞ (scalarRightInv g ψ) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ K
  · exact scalarRightInv_contDiffAt hg hns (hKU hx) hψ.contDiffAt
  · refine (contDiffAt_const (c := (0 : SMat n))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    exact scalarRightInv_off g hK hoff y hy

theorem scalarRightInv_solves (hn : 2 ≤ n) {g : Vec n → SMat n} {ψ : Vec n → ℝ} {U : Set (Vec n)}
    (hU : IsOpen U) (hg : ∀ x ∈ U, IsMetricAt g x) (hns : ∀ x ∈ U, NonStaticJet g x)
    (hψ : ∀ x ∈ U, ContDiffAt ℝ ∞ ψ x) :
    ∀ x ∈ U, linScalar g (scalarRightInv g ψ) x = ψ x := by
  have hh_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (scalarRightInv g ψ) x := fun x hx =>
    scalarRightInv_contDiffAt hg hns hx (hψ x hx)
  have hdiff_cont : ContinuousOn (fun x => (linScalar g (scalarRightInv g ψ) x - ψ x) * volDensity g x) U := by
    intro x hx
    have hg_x := hg x hx
    have hnab_cd : ContDiffAt ℝ ∞ (covDerivMat g (scalarRightInv g ψ)) x :=
      contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
        covDerivMat_contDiffAt hg_x (hh_cd x hx) a i j
    have hL_cd : ContDiffAt ℝ ∞ (linScalar g (scalarRightInv g ψ)) x := by
      unfold linScalar innerMat
      have hcd3 : ∀ a b i j, ContDiffAt ℝ ∞ (fun y => covDeriv3 g (covDerivMat g (scalarRightInv g ψ)) y a b i j) x :=
        fun a b i j => by
          unfold covDeriv3
          refine (pderiv_contDiffAt a (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp hnab_cd b) i) j)).sub
            (ContDiffAt.sum fun m _ => ?_)
          exact (((christoffel_contDiffAt hg_x m a b).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp hnab_cd m) i) j)).add
            ((christoffel_contDiffAt hg_x m a i).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp hnab_cd b) m) j))).add
            ((christoffel_contDiffAt hg_x m a j).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp hnab_cd b) i) m))
      refine ((ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ContDiffAt.sum fun i _ =>
          ContDiffAt.sum fun j _ =>
            ((contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg_x) a) b).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg_x) i) j)).mul (hcd3 a b i j)).neg.add
        (ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ContDiffAt.sum fun i _ =>
          ContDiffAt.sum fun j _ =>
            ((contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg_x) a) i).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg_x) b) j)).mul (hcd3 a b i j))).sub
        (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.sum fun a _ =>
          ContDiffAt.sum fun b _ =>
            (((contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg_x) i) a).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg_x) j) b)).mul
              (ricci_contDiffAt hg_x i j)).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (hh_cd x hx) a) b))
    exact ((hL_cd.sub (hψ x hx)).mul (volDensity_contDiffAt hg_x)).continuousAt.continuousWithinAt
  have hzero : ∀ x ∈ U, (linScalar g (scalarRightInv g ψ) x - ψ x) * volDensity g x = 0 := by
    refine fundamental_lemma_open hU hdiff_cont ?_
    intro f hf hcs hsupp
    have hD_cd : ContDiff ℝ ∞ (scalarFlat (adjScalar g f)) := by
      refine contDiff_iff_contDiffAt.mpr fun x => ?_
      by_cases hx : x ∈ U
      · have hg_x := hg x hx
        refine contDiffAt_pi.mpr fun p => ?_
        unfold scalarFlat adjScalar laplacian hessian covDerivVec
        exact (((pderiv_contDiffAt p.1 (pderiv_contDiffAt p.2 hf.contDiffAt)).sub
          (ContDiffAt.sum fun l _ => (christoffel_contDiffAt hg_x l p.1 p.2).mul
            (pderiv_contDiffAt l hf.contDiffAt))).sub
          ((ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg_x) i) j).mul
              ((pderiv_contDiffAt i (pderiv_contDiffAt j hf.contDiffAt)).sub
                (ContDiffAt.sum fun l _ => (christoffel_contDiffAt hg_x l i j).mul
                  (pderiv_contDiffAt l hf.contDiffAt)))).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp hg_x.contDiffAt p.1) p.2))).sub
          (hf.contDiffAt.mul (ricci_contDiffAt hg_x p.1 p.2))
      · have hnear : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds
            (fun hm => hx (hsupp hm))] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hzero_f : scalarFlat (adjScalar g f) =ᶠ[𝓝 x] 0 := by
          filter_upwards [eventually_eventually_nhds.mpr hnear] with y hy
          have hdf0 : ∀ k, pderiv k f =ᶠ[𝓝 y] fun _ => (0 : ℝ) := fun k =>
            (eventually_eventually_nhds.mpr hy).mono fun z hz => by
              rw [pderiv_congr k hz, pderiv_const]
          funext p
          have hhess0 : ∀ a b, hessian g f y a b = 0 := fun a b => by
            unfold hessian covDerivVec
            rw [pderiv_congr a (hdf0 b), pderiv_const]
            simp [fun l => (hdf0 l).self_of_nhds]
          simp [scalarFlat, adjScalar, laplacian, hhess0, hy.self_of_nhds]
        exact contDiffAt_const.congr_of_eventuallyEq hzero_f
    have hD_cs : HasCompactSupport (scalarFlat (adjScalar g f)) :=
      HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
        by_contra hnot
        have hnear : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hdf0 : ∀ k, pderiv k f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := fun k =>
          (eventually_eventually_nhds.mpr hnear).mono fun z hz => by
            rw [pderiv_congr k hz, pderiv_const]
        apply hx; funext p
        have hhess0 : ∀ a b, hessian g f x a b = 0 := fun a b => by
          unfold hessian covDerivVec
          rw [pderiv_congr a (hdf0 b), pderiv_const]
          simp [fun l => (hdf0 l).self_of_nhds]
        simp [scalarFlat, adjScalar, laplacian, hhess0, hnear.self_of_nhds]
    have hD_supp : tsupport (scalarFlat (adjScalar g f)) ⊆ U :=
      (closure_mono (s := Function.support (scalarFlat (adjScalar g f))) (t := tsupport f) fun x hx => by
        by_contra hnot
        have hnear : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hdf0 : ∀ k, pderiv k f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := fun k =>
          (eventually_eventually_nhds.mpr hnear).mono fun z hz => by
            rw [pderiv_congr k hz, pderiv_const]
        apply hx; funext p
        have hhess0 : ∀ a b, hessian g f x a b = 0 := fun a b => by
          unfold hessian covDerivVec
          rw [pderiv_congr a (hdf0 b), pderiv_const]
          simp [fun l => (hdf0 l).self_of_nhds]
        simp [scalarFlat, adjScalar, laplacian, hhess0, hnear.self_of_nhds]).trans
          (by rw [tsupport, closure_closure]; exact hsupp)
    have hpair1 : ∫ x : Vec n, linScalar g (scalarRightInv g ψ) x * f x * volDensity g x =
        ∫ x : Vec n, ∑ p : Fin n × Fin n,
          scalarFlat (adjScalar g f) x p *
            (scalarLeftInv g).adj.apply (fun y _ => volDensity g y * ψ y) x p := by
      rw [scalar_formal_adjoint_on hU hg hh_cd (fun x _ => scalarRightInv_symm g ψ x) hf hcs hsupp]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ U
      · dsimp only
        rw [scalarRightInv, innerMat_scalarMetricWeight (hg x hx) (adjScalar_symm (hg x hx) hf.contDiffAt)]
        exact Finset.sum_congr rfl fun p _ => mul_comm _ _
      · have h0 : scalarFlat (adjScalar g f) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hx (hD_supp hm)
        have hα0 : adjScalar g f x = 0 := by funext i j; exact congrFun h0 (i, j)
        simp [innerMat, hα0, h0]
    have harg_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (fun y (_ : Unit) => volDensity g y * ψ y) x := fun x hx =>
      contDiffAt_pi.mpr fun _ => (volDensity_contDiffAt (hg x hx)).mul (hψ x hx)
    have hf1_supp : tsupport (fun y (_ : Unit) => f y) ⊆ U :=
      (closure_mono (s := Function.support (fun y (_ : Unit) => f y)) (t := Function.support f)
        fun y hy h0 => hy (funext fun _ => h0)).trans hsupp
    have hpair2 := transpose_left_inverse_integral hU (scalarLeftInv_smoothOn hg hns) harg_cd
      hD_cd hD_cs hD_supp hf1_supp fun x hx => by
        funext u; cases u
        exact scalarLeftInv_apply hn hU hg hx (hns x hx) (Eventually.of_forall fun _ => hf.contDiffAt)
    have hInt_eq : ∫ x : Vec n, linScalar g (scalarRightInv g ψ) x * f x * volDensity g x =
        ∫ x : Vec n, ψ x * volDensity g x * f x := by
      rw [hpair1, hpair2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Finset.univ_unique, Finset.sum_singleton]
      ring
    have hint1 : Integrable (fun x => linScalar g (scalarRightInv g ψ) x * f x * volDensity g x) volume := by
      have hcd : ContDiff ℝ ∞ (fun x => linScalar g (scalarRightInv g ψ) x * f x * volDensity g x) := by
        refine contDiff_iff_contDiffAt.mpr fun x => ?_
        by_cases hx : x ∈ U
        · have hg_x := hg x hx
          have hnab_cd : ContDiffAt ℝ ∞ (covDerivMat g (scalarRightInv g ψ)) x :=
            contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
              covDerivMat_contDiffAt hg_x (hh_cd x hx) a i j
          have hcd3 : ∀ a b i j, ContDiffAt ℝ ∞ (fun y => covDeriv3 g (covDerivMat g (scalarRightInv g ψ)) y a b i j) x :=
            fun a b i j => by
              unfold covDeriv3
              refine (pderiv_contDiffAt a (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp hnab_cd b) i) j)).sub
                (ContDiffAt.sum fun m _ => ?_)
              exact (((christoffel_contDiffAt hg_x m a b).mul
                  (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp hnab_cd m) i) j)).add
                ((christoffel_contDiffAt hg_x m a i).mul
                  (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp hnab_cd b) m) j))).add
                ((christoffel_contDiffAt hg_x m a j).mul
                  (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp hnab_cd b) i) m))
          have hL_cd : ContDiffAt ℝ ∞ (linScalar g (scalarRightInv g ψ)) x := by
            unfold linScalar innerMat
            refine ((ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ContDiffAt.sum fun i _ =>
                ContDiffAt.sum fun j _ =>
                  ((contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg_x) a) b).mul
                    (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg_x) i) j)).mul (hcd3 a b i j)).neg.add
              (ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ContDiffAt.sum fun i _ =>
                ContDiffAt.sum fun j _ =>
                  ((contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg_x) a) i).mul
                    (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg_x) b) j)).mul (hcd3 a b i j))).sub
              (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.sum fun a _ =>
                ContDiffAt.sum fun b _ =>
                  (((contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg_x) i) a).mul
                    (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg_x) j) b)).mul
                    (ricci_contDiffAt hg_x i j)).mul
                    (contDiffAt_pi.mp (contDiffAt_pi.mp (hh_cd x hx) a) b))
          exact (hL_cd.mul hf.contDiffAt).mul (volDensity_contDiffAt hg_x)
        · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
          filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds fun hm => hx (hsupp hm)] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
      exact hcd.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
          by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot]))
    have hint2 : Integrable (fun x => ψ x * volDensity g x * f x) volume := by
      have hcd : ContDiff ℝ ∞ (fun x => ψ x * volDensity g x * f x) :=
        contDiff_mul_of_tsupport_subset hU (fun x hx => (hψ x hx).mul (volDensity_contDiffAt (hg x hx)))
          hf hsupp
      exact hcd.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
          by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot]))
    have hsplit : (fun x => (linScalar g (scalarRightInv g ψ) x - ψ x) * volDensity g x * f x) =
        fun x => linScalar g (scalarRightInv g ψ) x * f x * volDensity g x -
          ψ x * volDensity g x * f x := by
      funext x; ring
    rw [hsplit, integral_sub hint1 hint2, hInt_eq, sub_self]
  intro x hx
  have h0 := hzero x hx
  have hvol : volDensity g x ≠ 0 := (volDensity_pos (hg x hx)).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hvol)

theorem isOpen_nonStaticJet {g : Vec n → SMat n} {U : Set (Vec n)} (hU : IsOpen U)
    (hg : ∀ x ∈ U, IsMetricAt g x) :
    IsOpen { x ∈ U | NonStaticJet g x } := by
  rw [isOpen_iff_mem_nhds]
  intro x ⟨hxU, hxNS⟩
  let e : ScalarIdx n ≃ Fin (Fintype.card (ScalarIdx n)) := Fintype.equivFin (ScalarIdx n)
  let G_fin : Vec n → SMat (Fintype.card (ScalarIdx n)) :=
    fun y a b => scalarGram g y (e.symm a) (e.symm b)
  have hG_cd : ContDiffAt ℝ ∞ G_fin x :=
    contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b =>
      scalarGram_contDiffAt (hg x hxU) (e.symm a) (e.symm b)
  have hdet_eq : (fun y => (scalarGram g y).det) = fun y => matDet (G_fin y) := by
    funext y
    have hre : Matrix.reindex e e (scalarGram g y) = toMat (G_fin y) := by ext a b; rfl
    rw [← Matrix.det_reindex_self e (scalarGram g y), hre]; rfl
  have hdet_cont : ContinuousAt (fun y => (scalarGram g y).det) x := by
    rw [hdet_eq]; exact (contDiff_matrix_det.contDiffAt.comp x hG_cd).continuousAt
  have h1 : ∀ᶠ y in 𝓝 x, 0 < (scalarGram g y).det := hdet_cont (isOpen_Ioi.mem_nhds hxNS.2.2)
  filter_upwards [hU.mem_nhds hxU, h1] with y hyU hyDet
  exact ⟨hyU, (hg y hyU).symm, (hg y hyU).posDef, hyDet⟩

def nonStaticDiag3 (i : Fin 3) (x : Vec 3) : ℝ :=
  match i with
  | 0 => 1 + (x 1) ^ 2 + (x 1) ^ 2 * x 2 + (x 1) ^ 2 * (x 2) ^ 2
  | 1 => 1 + 2 * (x 2) ^ 2
  | 2 => 1 + 3 * (x 0) ^ 2

def nonStaticWitness3 (x : Vec 3) : SMat 3 :=
  fun i j => if i = j then nonStaticDiag3 i x else 0

lemma nonStaticDiag3_pos (i : Fin 3) (x : Vec 3) : 1 ≤ nonStaticDiag3 i x := by
  fin_cases i
  · change 1 ≤ 1 + (x 1) ^ 2 + (x 1) ^ 2 * x 2 + (x 1) ^ 2 * (x 2) ^ 2
    have hq : 0 ≤ (x 2 + 1 / 2) ^ 2 + 3 / 4 := by positivity
    nlinarith [sq_nonneg (x 1)]
  · change 1 ≤ 1 + 2 * (x 2) ^ 2; nlinarith [sq_nonneg (x 2)]
  · change 1 ≤ 1 + 3 * (x 0) ^ 2; nlinarith [sq_nonneg (x 0)]

lemma nonStaticDiag3_smooth (i : Fin 3) : ContDiff ℝ ∞ (nonStaticDiag3 i) := by
  have hx : ∀ k : Fin 3, ContDiff ℝ ∞ (fun x : Vec 3 => x k) := fun k =>
    contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k
  fin_cases i
  · exact ((contDiff_const.add ((hx 1).pow 2)).add (((hx 1).pow 2).mul (hx 2))).add
      (((hx 1).pow 2).mul ((hx 2).pow 2))
  · exact contDiff_const.add (contDiff_const.mul ((hx 2).pow 2))
  · exact contDiff_const.add (contDiff_const.mul ((hx 0).pow 2))

theorem nonStaticWitness3_isMetric : IsMetric nonStaticWitness3 := by
  refine ⟨contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_, fun x => ⟨fun i j => ?_, fun v hv => ?_⟩⟩
  · unfold nonStaticWitness3
    split_ifs
    · exact nonStaticDiag3_smooth i
    · exact contDiff_const
  · unfold nonStaticWitness3
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · have hsum : ∑ i : Fin 3, ∑ j : Fin 3, v i * v j * nonStaticWitness3 x i j =
        ∑ i : Fin 3, nonStaticDiag3 i x * (v i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [nonStaticWitness3]; ring
    rw [hsum]
    have hge : ∑ i : Fin 3, (v i) ^ 2 ≤ ∑ i : Fin 3, nonStaticDiag3 i x * (v i) ^ 2 :=
      Finset.sum_le_sum fun i _ => by nlinarith [nonStaticDiag3_pos i x, sq_nonneg (v i)]
    have hpos : 0 < ∑ i : Fin 3, (v i) ^ 2 := by
      have hne : ∃ i : Fin 3, v i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      obtain ⟨i, hi⟩ := hne
      have hsq : 0 < (v i) ^ 2 := sq_pos_of_ne_zero hi
      have hle : (v i) ^ 2 ≤ ∑ j : Fin 3, (v j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
      linarith
    linarith

private lemma invMetric_diag3 (x : Vec 3) (i j : Fin 3) :
    invMetric nonStaticWitness3 x i j = if i = j then (nonStaticDiag3 i x)⁻¹ else 0 := by
  let D : Matrix (Fin 3) (Fin 3) ℝ := fun a b => if a = b then (nonStaticDiag3 a x)⁻¹ else 0
  have hmul : toMat (nonStaticWitness3 x) * D = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hne : nonStaticDiag3 a x ≠ 0 := by linarith [nonStaticDiag3_pos a x]
    simp only [toMat, Matrix.of_apply, nonStaticWitness3, D]
    by_cases hab : a = b
    · subst hab; simp [mul_inv_cancel₀ hne]
    · simp [hab]
  have hinv := Matrix.inv_eq_right_inv hmul
  exact congrFun (congrFun hinv i) j

private lemma pderiv_mul_unit0 {u v : Vec 3 → ℝ} (hu : ContDiffAt ℝ ∞ u 0) (hv : ContDiffAt ℝ ∞ v 0)
    (hu0 : u 0 = 1) (hv0 : v 0 = 0) (b : Fin 3) :
    pderiv b (fun y => u y * v y) 0 = pderiv b v 0 := by
  rw [pderiv_mul b (hu.differentiableAt (by simp)) (hv.differentiableAt (by simp)), hu0, hv0]
  ring

private lemma pderiv2_mul_unit0 {u v : Vec 3 → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hu0 : u 0 = 1) (hdu0 : ∀ m, pderiv m u 0 = 0) (hv0 : v 0 = 0) (a b : Fin 3) :
    pderiv a (fun y => pderiv b (fun z => u z * v z) y) 0 =
      pderiv a (fun y => pderiv b v y) 0 := by
  have heq : (fun y => pderiv b (fun z => u z * v z) y) =
      fun y => pderiv b u y * v y + u y * pderiv b v y := by
    funext y
    exact pderiv_mul b (hu.contDiffAt.differentiableAt (by simp)) (hv.contDiffAt.differentiableAt (by simp))
  rw [heq, pderiv_add a
    (((pderiv_contDiff b hu).mul hv).contDiffAt.differentiableAt (by simp))
    ((hu.mul (pderiv_contDiff b hv)).contDiffAt.differentiableAt (by simp)),
    pderiv_mul a ((pderiv_contDiff b hu).contDiffAt.differentiableAt (by simp))
      (hv.contDiffAt.differentiableAt (by simp)),
    pderiv_mul a (hu.contDiffAt.differentiableAt (by simp))
      ((pderiv_contDiff b hv).contDiffAt.differentiableAt (by simp)),
    hu0, hv0, hdu0 a, hdu0 b]
  ring

private lemma pderiv_mul_both_zero {f g : Vec 3 → ℝ} (hf : DifferentiableAt ℝ f 0)
    (hg : DifferentiableAt ℝ g 0) (hf0 : f 0 = 0) (hg0 : g 0 = 0) (a : Fin 3) :
    pderiv a (fun y => f y * g y) 0 = 0 := by
  rw [pderiv_mul a hf hg, hf0, hg0]; ring

private lemma pderiv_of_quad {f : Vec 3 → ℝ} {x : Vec 3} {k : Fin 3} (v : ℝ)
    (hf : DifferentiableAt ℝ f x) (a c : ℝ)
    (heq : ∀ t : ℝ, f (x + t • eVec k) = a + v * t + c * t ^ 2) :
    pderiv k f x = v := by
  have hd : HasDerivAt (fun t : ℝ => f (x + t • eVec k)) v 0 := by
    rw [show (fun t : ℝ => f (x + t • eVec k)) = fun t => a + v * t + c * t ^ 2 from funext heq]
    have h1 : HasDerivAt (fun t : ℝ => a + v * t) v 0 := by
      convert (hasDerivAt_const (0 : ℝ) a).fun_add ((hasDerivAt_id' (0 : ℝ)).const_mul v) using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ => c * t ^ 2) 0 0 := by
      convert (hasDerivAt_pow 2 (0 : ℝ)).const_mul c using 1
      norm_num
    convert h1.fun_add h2 using 1
    ring
  exact (hasDerivAt_pderiv_line (f := f) (x := x) k hf).unique hd

private lemma pderiv_nonStaticDiag3 (k i : Fin 3) (x : Vec 3) :
    pderiv k (nonStaticDiag3 i) x =
      match i, k with
      | 0, 1 => 2 * x 1 * (1 + x 2 + (x 2) ^ 2)
      | 0, 2 => (x 1) ^ 2 * (1 + 2 * x 2)
      | 1, 2 => 4 * x 2
      | 2, 0 => 6 * x 0
      | _, _ => 0 := by
  have hd : DifferentiableAt ℝ (nonStaticDiag3 i) x :=
    ((nonStaticDiag3_smooth i).contDiffAt (x := x)).differentiableAt (by simp)
  fin_cases i <;> fin_cases k
  · exact pderiv_of_quad 0 hd (nonStaticDiag3 0 x) 0 fun t => by
      simp [nonStaticDiag3, eVec]
  · exact pderiv_of_quad _ hd (nonStaticDiag3 0 x) (1 + x 2 + (x 2) ^ 2) fun t => by
      simp [nonStaticDiag3, eVec]; ring
  · exact pderiv_of_quad _ hd (nonStaticDiag3 0 x) ((x 1) ^ 2) fun t => by
      simp [nonStaticDiag3, eVec]; ring
  · exact pderiv_of_quad 0 hd (nonStaticDiag3 1 x) 0 fun t => by
      simp [nonStaticDiag3, eVec]
  · exact pderiv_of_quad 0 hd (nonStaticDiag3 1 x) 0 fun t => by
      simp [nonStaticDiag3, eVec]
  · exact pderiv_of_quad _ hd (nonStaticDiag3 1 x) 2 fun t => by
      simp [nonStaticDiag3, eVec]; ring
  · exact pderiv_of_quad _ hd (nonStaticDiag3 2 x) 3 fun t => by
      simp [nonStaticDiag3, eVec]; ring
  · exact pderiv_of_quad 0 hd (nonStaticDiag3 2 x) 0 fun t => by
      simp [nonStaticDiag3, eVec]
  · exact pderiv_of_quad 0 hd (nonStaticDiag3 2 x) 0 fun t => by
      simp [nonStaticDiag3, eVec]

private lemma pderiv2_nonStaticDiag3 (a b i : Fin 3) (x : Vec 3) :
    pderiv a (fun y => pderiv b (nonStaticDiag3 i) y) x =
      match i, a, b with
      | 0, 1, 1 => 2 * (1 + x 2 + (x 2) ^ 2)
      | 0, 2, 1 => 2 * x 1 * (1 + 2 * x 2)
      | 0, 1, 2 => 2 * x 1 * (1 + 2 * x 2)
      | 0, 2, 2 => 2 * (x 1) ^ 2
      | 1, 2, 2 => 4
      | 2, 0, 0 => 6
      | _, _, _ => 0 := by
  have hd : DifferentiableAt ℝ (fun y => pderiv b (nonStaticDiag3 i) y) x :=
    ((pderiv_contDiff b (nonStaticDiag3_smooth i)).contDiffAt (x := x)).differentiableAt (by simp)
  let c_val : ℝ := match i, a, b with
    | 0, 2, 1 => 2 * x 1
    | 0, 1, 2 => 1 + 2 * x 2
    | _, _, _ => 0
  refine pderiv_of_quad _ hd (pderiv b (nonStaticDiag3 i) x) c_val fun t => ?_
  fin_cases i <;> fin_cases b <;> fin_cases a <;>
    simp [c_val, pderiv_nonStaticDiag3, eVec] <;> ring

private lemma pderiv2_nonStaticDiag3_0 (a b i : Fin 3) :
    pderiv a (fun y => pderiv b (nonStaticDiag3 i) y) 0 =
      match i, a, b with
      | 0, 1, 1 => 2
      | 1, 2, 2 => 4
      | 2, 0, 0 => 6
      | _, _, _ => 0 := by
  rw [pderiv2_nonStaticDiag3]
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp

private lemma pderiv3_nonStaticDiag3_0 (a b c i : Fin 3) :
    pderiv a (fun y => pderiv b (fun z => pderiv c (nonStaticDiag3 i) z) y) 0 =
      if i = 0 ∧ ((a = 2 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 2)) then 2
      else 0 := by
  have hd : DifferentiableAt ℝ (fun y => pderiv b (fun z => pderiv c (nonStaticDiag3 i) z) y) 0 :=
    ((pderiv_contDiff b (pderiv_contDiff c (nonStaticDiag3_smooth i))).contDiffAt (x := 0)).differentiableAt (by simp)
  let c_val : ℝ := match i, a, b, c with
    | 0, 2, 1, 1 => 2
    | 0, 1, 2, 2 => 2
    | _, _, _, _ => 0
  refine pderiv_of_quad _ hd (pderiv b (fun z => pderiv c (nonStaticDiag3 i) z) 0) c_val fun t => ?_
  fin_cases i <;> fin_cases b <;> fin_cases c <;> fin_cases a <;>
    simp [c_val, pderiv2_nonStaticDiag3, eVec]
  ring

private lemma christoffel_witness3_eq (l i j : Fin 3) (y : Vec 3) :
    christoffel nonStaticWitness3 y l i j =
      (nonStaticDiag3 l y)⁻¹ *
        ((1 / 2 : ℝ) *
          ((if j = l then pderiv i (nonStaticDiag3 l) y else 0) +
           (if i = l then pderiv j (nonStaticDiag3 l) y else 0) -
           (if i = j then pderiv l (nonStaticDiag3 i) y else 0))) := by
  unfold christoffel
  have hsum : ∑ m : Fin 3, invMetric nonStaticWitness3 y l m *
      (pderiv i (fun z => nonStaticWitness3 z j m) y +
       pderiv j (fun z => nonStaticWitness3 z i m) y -
       pderiv m (fun z => nonStaticWitness3 z i j) y) =
      (nonStaticDiag3 l y)⁻¹ *
      (pderiv i (fun z => nonStaticWitness3 z j l) y +
       pderiv j (fun z => nonStaticWitness3 z i l) y -
       pderiv l (fun z => nonStaticWitness3 z i j) y) := by
    simp_rw [invMetric_diag3]
    simp
  rw [hsum]
  have hpd : ∀ (a b c : Fin 3),
      pderiv a (fun z => nonStaticWitness3 z b c) y =
        if b = c then pderiv a (nonStaticDiag3 b) y else 0 := fun a b c => by
    by_cases hbc : b = c
    · subst hbc; simp [nonStaticWitness3]
    · have h0 : (fun z => nonStaticWitness3 z b c) = fun _ => (0 : ℝ) := by
        funext z; simp [nonStaticWitness3, hbc]
      simp [h0, pderiv_const, hbc]
  rw [hpd i j l, hpd j i l, hpd l i j]
  by_cases hjl : j = l <;> by_cases hil : i = l <;> by_cases hij : i = j <;> simp_all <;> ring

private lemma nonStaticDiag3_inv_smooth (l : Fin 3) :
    ContDiff ℝ ∞ (fun y => (nonStaticDiag3 l y)⁻¹) :=
  (nonStaticDiag3_smooth l).inv fun y => by linarith [nonStaticDiag3_pos l y]

private lemma nonStaticDiag3_at0 (l : Fin 3) : nonStaticDiag3 l 0 = 1 := by
  fin_cases l <;> simp [nonStaticDiag3]

private lemma pderiv_nonStaticDiag3_at0 (m l : Fin 3) : pderiv m (nonStaticDiag3 l) 0 = 0 := by
  rw [pderiv_nonStaticDiag3]; fin_cases l <;> fin_cases m <;> simp

private lemma pderiv_inv_nonStaticDiag3_at0 (m l : Fin 3) :
    pderiv m (fun y => (nonStaticDiag3 l y)⁻¹) 0 = 0 := by
  have h1 := pderiv_mul m (((nonStaticDiag3_smooth l).contDiffAt (x := 0)).differentiableAt (by simp))
    (((nonStaticDiag3_inv_smooth l).contDiffAt (x := 0)).differentiableAt (by simp))
  have hprod : (fun y => nonStaticDiag3 l y * (nonStaticDiag3 l y)⁻¹) = fun _ => (1 : ℝ) := by
    funext y; exact mul_inv_cancel₀ (by linarith [nonStaticDiag3_pos l y])
  rw [hprod, pderiv_const, nonStaticDiag3_at0, pderiv_nonStaticDiag3_at0] at h1
  linarith

private lemma christoffel_witness3_at0 (l i j : Fin 3) :
    christoffel nonStaticWitness3 0 l i j = 0 := by
  rw [christoffel_witness3_eq]
  simp [pderiv_nonStaticDiag3_at0]

private lemma pderiv_christoffel_witness3_at0 (k l i j : Fin 3) :
    pderiv k (fun y => christoffel nonStaticWitness3 y l i j) 0 =
      (1 / 2 : ℝ) *
        ((if j = l then pderiv k (fun y => pderiv i (nonStaticDiag3 l) y) 0 else 0) +
         (if i = l then pderiv k (fun y => pderiv j (nonStaticDiag3 l) y) 0 else 0) -
         (if i = j then pderiv k (fun y => pderiv l (nonStaticDiag3 i) y) 0 else 0)) := by
  let v : Vec 3 → ℝ := fun y => (1 / 2 : ℝ) *
    ((if j = l then pderiv i (nonStaticDiag3 l) y else 0) +
     (if i = l then pderiv j (nonStaticDiag3 l) y else 0) -
     (if i = j then pderiv l (nonStaticDiag3 i) y else 0))
  have hv_cd : ContDiff ℝ ∞ v := by
    refine contDiff_const.mul (ContDiff.sub (ContDiff.add ?_ ?_) ?_)
    · by_cases h : j = l
      · subst h; simp only [↓reduceIte]; exact pderiv_contDiff i (nonStaticDiag3_smooth j)
      · simp [h, contDiff_const]
    · by_cases h : i = l
      · subst h; simp only [↓reduceIte]; exact pderiv_contDiff j (nonStaticDiag3_smooth i)
      · simp [h, contDiff_const]
    · by_cases h : i = j
      · subst h; simp only [↓reduceIte]; exact pderiv_contDiff l (nonStaticDiag3_smooth i)
      · simp [h, contDiff_const]
  have hv0 : v 0 = 0 := by simp [v, pderiv_nonStaticDiag3_at0]
  have heq : (fun y => christoffel nonStaticWitness3 y l i j) =
      fun y => (nonStaticDiag3 l y)⁻¹ * v y := funext fun y => christoffel_witness3_eq l i j y
  rw [heq, pderiv_mul_unit0 (nonStaticDiag3_inv_smooth l).contDiffAt hv_cd.contDiffAt
    (by rw [nonStaticDiag3_at0, inv_one]) hv0 k]
  have hd1 : DifferentiableAt ℝ (fun y => if j = l then pderiv i (nonStaticDiag3 l) y else 0) 0 := by
    by_cases h : j = l
    · subst h; simp only [↓reduceIte]
      exact (pderiv_contDiff i (nonStaticDiag3_smooth j)).contDiffAt.differentiableAt (by simp)
    · simp [h]
  have hd2 : DifferentiableAt ℝ (fun y => if i = l then pderiv j (nonStaticDiag3 l) y else 0) 0 := by
    by_cases h : i = l
    · subst h; simp only [↓reduceIte]
      exact (pderiv_contDiff j (nonStaticDiag3_smooth i)).contDiffAt.differentiableAt (by simp)
    · simp [h]
  have hd3 : DifferentiableAt ℝ (fun y => if i = j then pderiv l (nonStaticDiag3 i) y else 0) 0 := by
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]
      exact (pderiv_contDiff l (nonStaticDiag3_smooth i)).contDiffAt.differentiableAt (by simp)
    · simp [h]
  dsimp only [v]
  rw [pderiv_const_mul k (1 / 2) ((hd1.fun_add hd2).fun_sub hd3),
    pderiv_sub k (hd1.fun_add hd2) hd3, pderiv_add k hd1 hd2]
  have hite : ∀ (P : Prop) [Decidable P] (f : Vec 3 → ℝ),
      pderiv k (fun y => if P then f y else 0) 0 = if P then pderiv k f 0 else 0 := fun P _ f => by
    by_cases hP : P <;> simp [hP, pderiv_const]
  rw [hite, hite, hite]

private lemma pderiv2_christoffel_witness3_at0 (a k l i j : Fin 3) :
    pderiv a (fun y => pderiv k (fun z => christoffel nonStaticWitness3 z l i j) y) 0 =
      (1 / 2 : ℝ) *
        ((if j = l then pderiv a (fun y => pderiv k (fun z => pderiv i (nonStaticDiag3 l) z) y) 0 else 0) +
         (if i = l then pderiv a (fun y => pderiv k (fun z => pderiv j (nonStaticDiag3 l) z) y) 0 else 0) -
         (if i = j then pderiv a (fun y => pderiv k (fun z => pderiv l (nonStaticDiag3 i) z) y) 0 else 0)) := by
  let v : Vec 3 → ℝ := fun y => (1 / 2 : ℝ) *
    ((if j = l then pderiv i (nonStaticDiag3 l) y else 0) +
     (if i = l then pderiv j (nonStaticDiag3 l) y else 0) -
     (if i = j then pderiv l (nonStaticDiag3 i) y else 0))
  have hv_cd : ContDiff ℝ ∞ v := by
    refine contDiff_const.mul (ContDiff.sub (ContDiff.add ?_ ?_) ?_)
    · by_cases h : j = l
      · subst h; simp only [↓reduceIte]; exact pderiv_contDiff i (nonStaticDiag3_smooth j)
      · simp [h, contDiff_const]
    · by_cases h : i = l
      · subst h; simp only [↓reduceIte]; exact pderiv_contDiff j (nonStaticDiag3_smooth i)
      · simp [h, contDiff_const]
    · by_cases h : i = j
      · subst h; simp only [↓reduceIte]; exact pderiv_contDiff l (nonStaticDiag3_smooth i)
      · simp [h, contDiff_const]
  have hv0 : v 0 = 0 := by simp [v, pderiv_nonStaticDiag3_at0]
  have heq : (fun y => christoffel nonStaticWitness3 y l i j) =
      fun y => (nonStaticDiag3 l y)⁻¹ * v y := funext fun y => christoffel_witness3_eq l i j y
  simp_rw [heq]
  rw [pderiv2_mul_unit0 (nonStaticDiag3_inv_smooth l) hv_cd
    (by rw [nonStaticDiag3_at0, inv_one]) (fun m => pderiv_inv_nonStaticDiag3_at0 m l) hv0 a k]
  have h1 : ∀ y : Vec 3, pderiv k v y = (1 / 2 : ℝ) *
      ((if j = l then pderiv k (fun z => pderiv i (nonStaticDiag3 l) z) y else 0) +
       (if i = l then pderiv k (fun z => pderiv j (nonStaticDiag3 l) z) y else 0) -
       (if i = j then pderiv k (fun z => pderiv l (nonStaticDiag3 i) z) y else 0)) := fun y => by
    have hd1 : DifferentiableAt ℝ (fun z => if j = l then pderiv i (nonStaticDiag3 l) z else 0) y := by
      by_cases h : j = l
      · subst h; simp only [↓reduceIte]
        exact (pderiv_contDiff i (nonStaticDiag3_smooth j)).contDiffAt.differentiableAt (by simp)
      · simp [h]
    have hd2 : DifferentiableAt ℝ (fun z => if i = l then pderiv j (nonStaticDiag3 l) z else 0) y := by
      by_cases h : i = l
      · subst h; simp only [↓reduceIte]
        exact (pderiv_contDiff j (nonStaticDiag3_smooth i)).contDiffAt.differentiableAt (by simp)
      · simp [h]
    have hd3 : DifferentiableAt ℝ (fun z => if i = j then pderiv l (nonStaticDiag3 i) z else 0) y := by
      by_cases h : i = j
      · subst h; simp only [↓reduceIte]
        exact (pderiv_contDiff l (nonStaticDiag3_smooth i)).contDiffAt.differentiableAt (by simp)
      · simp [h]
    dsimp only [v]
    rw [pderiv_const_mul k (1 / 2) ((hd1.fun_add hd2).fun_sub hd3),
      pderiv_sub k (hd1.fun_add hd2) hd3, pderiv_add k hd1 hd2]
    have hite : ∀ (P : Prop) [Decidable P] (f : Vec 3 → ℝ),
        pderiv k (fun z => if P then f z else 0) y = if P then pderiv k f y else 0 := fun P _ f => by
      by_cases hP : P <;> simp [hP, pderiv_const]
    rw [hite, hite, hite]
  simp_rw [h1]
  have hd1 : DifferentiableAt ℝ (fun y => if j = l then pderiv k (fun z => pderiv i (nonStaticDiag3 l) z) y else 0) 0 := by
    by_cases h : j = l
    · subst h; simp only [↓reduceIte]
      exact (pderiv_contDiff k (pderiv_contDiff i (nonStaticDiag3_smooth j))).contDiffAt.differentiableAt (by simp)
    · simp [h]
  have hd2 : DifferentiableAt ℝ (fun y => if i = l then pderiv k (fun z => pderiv j (nonStaticDiag3 l) z) y else 0) 0 := by
    by_cases h : i = l
    · subst h; simp only [↓reduceIte]
      exact (pderiv_contDiff k (pderiv_contDiff j (nonStaticDiag3_smooth i))).contDiffAt.differentiableAt (by simp)
    · simp [h]
  have hd3 : DifferentiableAt ℝ (fun y => if i = j then pderiv k (fun z => pderiv l (nonStaticDiag3 i) z) y else 0) 0 := by
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]
      exact (pderiv_contDiff k (pderiv_contDiff l (nonStaticDiag3_smooth i))).contDiffAt.differentiableAt (by simp)
    · simp [h]
  rw [pderiv_const_mul a (1 / 2) ((hd1.fun_add hd2).fun_sub hd3),
    pderiv_sub a (hd1.fun_add hd2) hd3, pderiv_add a hd1 hd2]
  have hite : ∀ (P : Prop) [Decidable P] (f : Vec 3 → ℝ),
      pderiv a (fun y => if P then f y else 0) 0 = if P then pderiv a f 0 else 0 := fun P _ f => by
    by_cases hP : P <;> simp [hP, pderiv_const]
  rw [hite, hite, hite]

private lemma riemann_witness3_at0 (l j k i : Fin 3) :
    riemann nonStaticWitness3 0 l j k i =
      pderiv k (fun y => christoffel nonStaticWitness3 y l i j) 0 -
      pderiv i (fun y => christoffel nonStaticWitness3 y l k j) 0 := by
  unfold riemann
  simp [christoffel_witness3_at0]

private lemma pderiv_riemann_witness3_at0 (a l j k i : Fin 3) :
    pderiv a (fun y => riemann nonStaticWitness3 y l j k i) 0 =
      pderiv a (fun y => pderiv k (fun z => christoffel nonStaticWitness3 z l i j) y) 0 -
      pderiv a (fun y => pderiv i (fun z => christoffel nonStaticWitness3 z l k j) y) 0 := by
  unfold riemann
  have hG : ∀ p q r, ContDiff ℝ ∞ (fun y => christoffel nonStaticWitness3 y p q r) := fun p q r =>
    contDiff_iff_contDiffAt.mpr fun y => christoffel_contDiffAt (nonStaticWitness3_isMetric.atPt y) p q r
  have h1 : DifferentiableAt ℝ (fun y => pderiv k (fun z => christoffel nonStaticWitness3 z l i j) y) 0 :=
    (pderiv_contDiff k (hG l i j)).contDiffAt.differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun y => pderiv i (fun z => christoffel nonStaticWitness3 z l k j) y) 0 :=
    (pderiv_contDiff i (hG l k j)).contDiffAt.differentiableAt (by simp)
  have h3 : DifferentiableAt ℝ (fun y => ∑ m : Fin 3,
      (christoffel nonStaticWitness3 y l k m * christoffel nonStaticWitness3 y m i j -
       christoffel nonStaticWitness3 y l i m * christoffel nonStaticWitness3 y m k j)) 0 :=
    DifferentiableAt.fun_sum fun m _ =>
      (((hG l k m).contDiffAt.differentiableAt (by simp)).fun_mul
        ((hG m i j).contDiffAt.differentiableAt (by simp))).fun_sub
      (((hG l i m).contDiffAt.differentiableAt (by simp)).fun_mul
        ((hG m k j).contDiffAt.differentiableAt (by simp)))
  rw [pderiv_add a (h1.fun_sub h2) h3, pderiv_sub a h1 h2,
    pderiv_sum Finset.univ a fun m _ =>
      (((hG l k m).contDiffAt.differentiableAt (by simp)).fun_mul
        ((hG m i j).contDiffAt.differentiableAt (by simp))).fun_sub
      (((hG l i m).contDiffAt.differentiableAt (by simp)).fun_mul
        ((hG m k j).contDiffAt.differentiableAt (by simp)))]
  have hq0 : ∀ m : Fin 3,
      pderiv a (fun y => christoffel nonStaticWitness3 y l k m * christoffel nonStaticWitness3 y m i j -
        christoffel nonStaticWitness3 y l i m * christoffel nonStaticWitness3 y m k j) 0 = 0 := fun m => by
    rw [pderiv_sub a
      (((hG l k m).contDiffAt.differentiableAt (by simp)).fun_mul
        ((hG m i j).contDiffAt.differentiableAt (by simp)))
      (((hG l i m).contDiffAt.differentiableAt (by simp)).fun_mul
        ((hG m k j).contDiffAt.differentiableAt (by simp))),
      pderiv_mul_both_zero ((hG l k m).contDiffAt.differentiableAt (by simp))
        ((hG m i j).contDiffAt.differentiableAt (by simp))
        (christoffel_witness3_at0 _ _ _) (christoffel_witness3_at0 _ _ _) a,
      pderiv_mul_both_zero ((hG l i m).contDiffAt.differentiableAt (by simp))
        ((hG m k j).contDiffAt.differentiableAt (by simp))
        (christoffel_witness3_at0 _ _ _) (christoffel_witness3_at0 _ _ _) a,
      sub_self]
  simp [hq0]

private lemma pderiv_ricci_witness3_at0 (a j i : Fin 3) :
    pderiv a (fun y => ricci nonStaticWitness3 y j i) 0 =
      ∑ k : Fin 3, pderiv a (fun y => riemann nonStaticWitness3 y k j k i) 0 := by
  unfold ricci
  exact pderiv_sum Finset.univ a fun k _ =>
    (riemann_contDiffAt (nonStaticWitness3_isMetric.atPt 0) k j k i).differentiableAt (by simp)

private lemma pderiv_scalar_witness3_at0 (a : Fin 3) :
    pderiv a (scalarCurvature nonStaticWitness3) 0 =
      ∑ i : Fin 3, pderiv a (fun y => ricci nonStaticWitness3 y i i) 0 := by
  have heq : scalarCurvature nonStaticWitness3 =
      fun y => ∑ i : Fin 3, (nonStaticDiag3 i y)⁻¹ * ricci nonStaticWitness3 y i i := by
    funext y; unfold scalarCurvature
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [invMetric_diag3]
  rw [heq, pderiv_sum Finset.univ a fun i _ =>
    ((nonStaticDiag3_inv_smooth i).contDiffAt.differentiableAt (by simp)).fun_mul
      ((ricci_contDiffAt (nonStaticWitness3_isMetric.atPt 0) i i).differentiableAt (by simp))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_mul a ((nonStaticDiag3_inv_smooth i).contDiffAt.differentiableAt (by simp))
    ((ricci_contDiffAt (nonStaticWitness3_isMetric.atPt 0) i i).differentiableAt (by simp)),
    pderiv_inv_nonStaticDiag3_at0, nonStaticDiag3_at0]
  ring

theorem nonStaticWitness3_nonStaticJet : NonStaticJet nonStaticWitness3 0 := by
  refine ⟨(nonStaticWitness3_isMetric.2 0).1, (nonStaticWitness3_isMetric.2 0).2, ?_⟩

  have hgram : scalarGram nonStaticWitness3 0 =
      gramMatrix (fun p : Fin 3 × Fin 3 => scalarCurvMat nonStaticWitness3 0 p.1 p.2) := by
    unfold scalarGram gramMatrix
    rw [Fintype.sum_prod_type]
  rw [hgram]
  refine gramMatrix_det_pos_of_ker _ fun W hker => ?_

  have hRic0 : ∀ j i : Fin 3, ricci nonStaticWitness3 0 j i =
      match j, i with | 0, 0 => -4 | 1, 1 => -3 | 2, 2 => -5 | _, _ => 0 := fun j i => by
    unfold ricci
    simp_rw [riemann_witness3_at0, pderiv_christoffel_witness3_at0, pderiv2_nonStaticDiag3_0]
    fin_cases j <;> fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num
  have hR0 : scalarCurvature nonStaticWitness3 0 = -12 := by
    unfold scalarCurvature
    simp_rw [invMetric_diag3, nonStaticDiag3_at0, hRic0]
    simp [Fin.sum_univ_three]
    norm_num
  have hT0 : ∀ i j : Fin 3, staticTensor nonStaticWitness3 0 i j =
      match i, j with | 0, 0 => 2 | 1, 1 => 3 | 2, 2 => 1 | _, _ => 0 := fun i j => by
    unfold staticTensor
    rw [hRic0, hR0]
    fin_cases i <;> fin_cases j <;> simp [nonStaticWitness3, nonStaticDiag3_at0] <;> norm_num

  have hF_rr : ∀ m k j l : Fin 3,
      scalarCurvMat nonStaticWitness3 0 m k (Sum.inr j) (Sum.inr l) =
        pderiv m (fun y => christoffel nonStaticWitness3 y l k j) 0 -
        pderiv k (fun y => christoffel nonStaticWitness3 y l m j) 0 +
        (if l = m then staticTensor nonStaticWitness3 0 k j else 0) -
        (if l = k then staticTensor nonStaticWitness3 0 m j else 0) := fun m k j l => by
    unfold scalarCurvMat
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, scalarConnMat, christoffel_witness3_at0, mul_zero,
      Finset.sum_const_zero, add_zero]
    split_ifs <;> ring

  have hF_r0 : ∀ m k j : Fin 3,
      scalarCurvMat nonStaticWitness3 0 m k (Sum.inr j) (Sum.inl ()) =
        pderiv m (fun y => staticTensor nonStaticWitness3 y k j) 0 -
        pderiv k (fun y => staticTensor nonStaticWitness3 y m j) 0 := fun m k j => by
    unfold scalarCurvMat
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
      scalarConnMat, christoffel_witness3_at0, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, sub_self]

  have hdT0 : ∀ a i j : Fin 3,
      pderiv a (fun y => staticTensor nonStaticWitness3 y i j) 0 =
        pderiv a (fun y => ricci nonStaticWitness3 y i j) 0 -
          (pderiv a (scalarCurvature nonStaticWitness3) 0 / 2) * (if i = j then 1 else 0) := fun a i j => by
    unfold staticTensor
    have hg_at0 := nonStaticWitness3_isMetric.atPt 0
    have h1 : DifferentiableAt ℝ (fun y => ricci nonStaticWitness3 y i j) 0 :=
      (ricci_contDiffAt hg_at0 i j).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (fun y => scalarCurvature nonStaticWitness3 y / ((3 : ℕ) - 1 : ℝ)) 0 :=
      ((scalarCurvature_contDiffAt hg_at0).div_const _).differentiableAt (by simp)
    have h3 : DifferentiableAt ℝ (fun y => nonStaticWitness3 y i j) 0 :=
      (contDiffAt_pi.mp (contDiffAt_pi.mp hg_at0.contDiffAt i) j).differentiableAt (by simp)
    rw [pderiv_sub a h1 (h2.fun_mul h3), pderiv_mul a h2 h3]
    have hdg0 : pderiv a (fun y => nonStaticWitness3 y i j) 0 = 0 := by
      by_cases hij : i = j
      · subst hij
        have heq : (fun y => nonStaticWitness3 y i i) = nonStaticDiag3 i := by
          funext y; simp [nonStaticWitness3]
        rw [heq, pderiv_nonStaticDiag3_at0]
      · have heq : (fun y => nonStaticWitness3 y i j) = fun _ => (0 : ℝ) := by
          funext y; simp [nonStaticWitness3, hij]
        rw [heq, pderiv_const]
    have hg0 : nonStaticWitness3 0 i j = if i = j then 1 else 0 := by
      simp [nonStaticWitness3, nonStaticDiag3_at0]
    have hdiv : pderiv a (fun y => scalarCurvature nonStaticWitness3 y / ((3 : ℕ) - 1 : ℝ)) 0 =
        pderiv a (scalarCurvature nonStaticWitness3) 0 / 2 := by
      have heq : (fun y => scalarCurvature nonStaticWitness3 y / ((3 : ℕ) - 1 : ℝ)) =
          fun y => (1 / 2 : ℝ) * scalarCurvature nonStaticWitness3 y := by funext y; norm_num; ring
      rw [heq, pderiv_const_mul a (1 / 2) ((scalarCurvature_contDiffAt hg_at0).differentiableAt (by simp))]
      ring
    rw [hdg0, hg0, hdiv]; ring

  have h01_0 := congrFun (hker (0, 1)) (Sum.inr 0)
  have h01_1 := congrFun (hker (0, 1)) (Sum.inr 1)
  have h02_0 := congrFun (hker (0, 2)) (Sum.inr 0)
  have h12_1 := congrFun (hker (1, 2)) (Sum.inr 1)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton, Pi.zero_apply, Fin.sum_univ_three] at h01_0 h01_1 h02_0 h12_1
  simp only [hF_rr, hF_r0, hdT0, pderiv_scalar_witness3_at0, pderiv_ricci_witness3_at0,
    pderiv_riemann_witness3_at0, pderiv2_christoffel_witness3_at0, pderiv_christoffel_witness3_at0,
    pderiv3_nonStaticDiag3_0, pderiv2_nonStaticDiag3_0, hT0, Fin.sum_univ_three] at h01_0 h01_1 h02_0 h12_1
  norm_num at h01_0 h01_1 h02_0 h12_1
  funext r
  cases r with
  | inl u => cases u; change W (Sum.inl ()) = 0; linarith
  | inr j =>
    fin_cases j
    · change W (Sum.inr 0) = 0; linarith
    · change W (Sum.inr 1) = 0; linarith
    · change W (Sum.inr 2) = 0; linarith

end Gromov.Physics.ScalarCurvature
end
