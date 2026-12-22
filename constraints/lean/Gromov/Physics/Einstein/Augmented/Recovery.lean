module

public import Gromov.Physics.Einstein.Augmented.Statement
public import Gromov.Physics.Einstein.Augmented.DiffOp3

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology
open Filter Topology Set MeasureTheory Gromov.Targets Gromov.Nash Gromov.Lifting
open Gromov.Physics Gromov.Physics.ScalarCurvature Gromov.Physics.Einstein

namespace Gromov.Physics.Einstein.Augmented

lemma kidState_contDiffAt {n : ℕ} {g : Vec n → SMat n} {N : Vec n → ℝ} {Y : Vec n → Vec n}
    {x : Vec n} (hgx : IsMetricAt g x) (hNx : ContDiffAt ℝ ∞ N x) (hYx : ContDiffAt ℝ ∞ Y x)
    (c : KIDIdx n) :
    ContDiffAt ℝ ∞ (fun y => kidState g N Y y c) x := by
  have hnabY := covDerivVec_contDiffAt hgx hYx
  cases c with
  | inl u => exact hNx
  | inr r1 =>
    cases r1 with
    | inl i => exact pderiv_contDiffAt i hNx
    | inr r2 =>
      cases r2 with
      | inl i => exact contDiffAt_pi.mp hYx i
      | inr q =>
        rcases q with ⟨⟨i, j⟩, _⟩
        exact contDiffAt_const.mul ((hnabY i j).sub (hnabY j i))

lemma einsteinFlat_adj_contDiffAt {n : ℕ} {g K : Vec n → SMat n} {N : Vec n → ℝ} {Y : Vec n → Vec n}
    {x : Vec n} (hgx : IsMetricAt g x) (hKx : ContDiffAt ℝ ∞ K x)
    (hNx : ContDiffAt ℝ ∞ N x) (hYx : ContDiffAt ℝ ∞ Y x) :
    ContDiffAt ℝ ∞ (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x := by
  have hinv := invMetric_contDiffAt hgx
  have hnabY := covDerivVec_contDiffAt hgx hYx
  have hdivY : ContDiffAt ℝ ∞ (divCovec g Y) x :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul (hnabY i j)
  have htrK : ContDiffAt ℝ ∞ (traceMat g K) x :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul
        (contDiffAt_pi.mp (contDiffAt_pi.mp hKx i) j)
  refine contDiffAt_pi.mpr fun e => ?_
  cases e with
  | inl p =>
    unfold einsteinFlat adjEinsteinH adjScalar laplacian hessian covDerivVec matSquare lieDerivMat divYK
    have hKsq : ContDiffAt ℝ ∞ (fun y => ∑ a, ∑ b, K y p.1 a * invMetric g y a b * K y b p.2) x :=
      ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
        ((contDiffAt_pi.mp (contDiffAt_pi.mp hKx p.1) a).mul
          (contDiffAt_pi.mp (contDiffAt_pi.mp hinv a) b)).mul
          (contDiffAt_pi.mp (contDiffAt_pi.mp hKx b) p.2)
    have hnabK : ∀ a b c, ContDiffAt ℝ ∞ (fun y => covDerivMat g K y a b c) x :=
      fun a b c => covDerivMat_contDiffAt hgx hKx a b c
    have hhess : ∀ i j, ContDiffAt ℝ ∞ (fun y => pderiv i (fun z => pderiv j N z) y -
        ∑ l, christoffel g y l i j * pderiv l N y) x := fun i j =>
      (pderiv_contDiffAt i (pderiv_contDiffAt j hNx)).sub
        (ContDiffAt.sum fun l _ => (christoffel_contDiffAt hgx l i j).mul (pderiv_contDiffAt l hNx))
    exact (((((hhess p.1 p.2).sub
      ((ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul (hhess i j)).mul
        (contDiffAt_pi.mp (contDiffAt_pi.mp hgx.contDiffAt p.1) p.2))).sub
      (hNx.mul (ricci_contDiffAt hgx p.1 p.2))).add
      ((contDiffAt_const.mul hNx).mul
        (hKsq.sub (htrK.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hKx p.1) p.2))))).add
      (ContDiffAt.sum fun l _ => ContDiffAt.sum fun m _ =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp hinv l) m).mul
          ((((contDiffAt_pi.mp hYx m).mul (hnabK l p.1 p.2)).add
            ((hnabY p.1 m).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hKx l) p.2))).add
            ((hnabY p.2 m).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hKx l) p.1))))).sub
      (hdivY.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hKx p.1) p.2)) |>.sub
      ((ContDiffAt.sum fun m _ => ContDiffAt.sum fun a _ => ContDiffAt.sum fun l _ =>
        ContDiffAt.sum fun b _ =>
          ((contDiffAt_pi.mp (contDiffAt_pi.mp hinv m) a).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv l) b)).mul
            (((hnabY a b).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hKx m) l)).add
              ((contDiffAt_pi.mp hYx b).mul (hnabK a m l)))).mul
        (contDiffAt_pi.mp (contDiffAt_pi.mp hgx.contDiffAt p.1) p.2))
  | inr p =>
    unfold einsteinFlat adjEinsteinK lieDerivMetric
    exact ((contDiffAt_const.mul (hdivY.add (hNx.mul htrK))).mul
      (contDiffAt_pi.mp (contDiffAt_pi.mp hgx.contDiffAt p.1) p.2)).sub
      (((hnabY p.1 p.2).add (hnabY p.2 p.1)).add
        ((contDiffAt_const.mul hNx).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hKx p.1) p.2)))

theorem kidCurvOp_sign_check {U : Set (Vec 3)} (hU : IsOpen U) {g K : Vec 3 → SMat 3}
    {N : Vec 3 → ℝ} {Y : Vec 3 → Vec 3}
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x))
    {x : Vec 3} (hx : x ∈ U)
    (hN : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ N y) (hY : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Y y)
    (m k : Fin 3) :
    (kidCurvOp g K m k).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x =
      -(kidCurvMat g K x m k *ᵥ kidState g N Y x) :=
  kidCurvOp_apply (by omega : 2 ≤ 3) hU hg hK hx hN hY m k

lemma kidCurvOp_c2_inl_zero (g K : Vec 3 → SMat 3) (m k i j : Fin 3) (x : Vec 3)
    (r : KIDIdx 3) (p : Fin 3 × Fin 3) :
    (kidCurvOp g K m k).c2 i j x r (Sum.inl p) = 0 := by
  change (((DiffOp2.pderivLeft m (kidSourceOp g K k)).c2 i j x +
      -(DiffOp2.pderivLeft k (kidSourceOp g K m)).c2 i j x) +
      ((kidConnMat g K x k * (kidSourceOp g K m).c2 i j x) +
       -(kidConnMat g K x m * (kidSourceOp g K k).c2 i j x))) r (Sum.inl p) = 0
  simp only [Matrix.add_apply, Matrix.neg_apply, kidSourceOp_c2_zero, Matrix.mul_zero,
    Matrix.zero_apply, neg_zero, add_zero]
  simp [DiffOp2.pderivLeft, kidSourceOp]

lemma augCurvOp_smoothOn {U : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x) (m k : Fin 3) :
    (augCurvOp g K m k).SmoothOn U :=
  DiffOp2.smoothOn_neg (kidCurvOp_smoothOn hg hK m k)

theorem augCurvOp_apply {U : Set (Vec 3)} (hU : IsOpen U) {g K : Vec 3 → SMat 3}
    {N : Vec 3 → ℝ} {Y : Vec 3 → Vec 3}
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x))
    {x : Vec 3} (hx : x ∈ U)
    (hN : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ N y) (hY : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Y y)
    (m k : Fin 3) :
    (augCurvOp g K m k).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x =
      kidCurvMat g K x m k *ᵥ kidState g N Y x := by
  unfold augCurvOp
  rw [DiffOp2.apply_neg, kidCurvOp_sign_check hU hg hK hx hN hY m k, neg_neg]

lemma augDiffCurvOp_smoothOn {U : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x) (m k : Fin 3) :
    (augDiffCurvOp g K m k).SmoothOn U :=
  DiffOp3.smoothOn_sub
    (DiffOp3.smoothOn_pderivLeftOfDiffOp2 0 (augCurvOp_smoothOn hg hK m k))
    (DiffOp3.smoothOn_ofDiffOp2
      (DiffOp2.smoothOn_leftMul
        (fun x hx r c => kidCurvMat_contDiffAt (hg x hx) (hK x hx) m k r c)
        (kidSourceOp_smoothOn hg hK 0)))

theorem augDiffCurvOp_apply {U : Set (Vec 3)} (hU : IsOpen U) {g K : Vec 3 → SMat 3}
    {N : Vec 3 → ℝ} {Y : Vec 3 → Vec 3}
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x))
    {x : Vec 3} (hx : x ∈ U)
    (hN : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ N y) (hY : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Y y)
    (m k : Fin 3) (r : KIDIdx 3) :
    (augDiffCurvOp g K m k).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x r =
      ∑ c : KIDIdx 3,
        (pderiv 0 (fun y => kidCurvMat g K y m k r c) x +
          (kidCurvMat g K x m k * kidConnMat g K x 0) r c) *
        kidState g N Y x c := by
  have hgx := hg x hx
  have hKx := (hK x hx).1
  have hNx := hN.self_of_nhds
  have hYx := hY.self_of_nhds
  have hK_cd : ∀ y ∈ U, ContDiffAt ℝ ∞ K y := fun y hy => (hK y hy).1
  have hflat_cd := einsteinFlat_adj_contDiffAt hgx hKx hNx hYx
  unfold augDiffCurvOp
  rw [DiffOp3.apply_sub, Pi.sub_apply,
    DiffOp3.apply_pderivLeftOfDiffOp2 hx (augCurvOp_smoothOn hg hK_cd m k) hflat_cd 0,
    DiffOp3.apply_ofDiffOp2, DiffOp2.apply_leftMul]

  have hev : (augCurvOp g K m k).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) =ᶠ[𝓝 x]
      fun y => kidCurvMat g K y m k *ᵥ kidState g N Y y := by
    filter_upwards [hU.mem_nhds hx, eventually_eventually_nhds.mpr hN,
      eventually_eventually_nhds.mpr hY] with y hy hNy hYy
    exact augCurvOp_apply hU hg hK hy hNy hYy m k
  rw [pderiv_congr 0 hev]
  have hFW_d : DifferentiableAt ℝ (fun y => kidCurvMat g K y m k *ᵥ kidState g N Y y) x := by
    refine differentiableAt_pi.mpr fun r' => ?_
    change DifferentiableAt ℝ (fun y => ∑ c : KIDIdx 3, kidCurvMat g K y m k r' c * kidState g N Y y c) x
    exact DifferentiableAt.fun_sum fun c _ =>
      ((kidCurvMat_contDiffAt hgx hKx m k r' c).mul
        (kidState_contDiffAt hgx hNx hYx c)).differentiableAt (by simp)
  rw [← pderiv_pi_apply 0 r hFW_d]
  change pderiv 0 (fun y => ∑ c : KIDIdx 3, kidCurvMat g K y m k r c * kidState g N Y y c) x -
      (kidCurvMat g K x m k *ᵥ
        (kidSourceOp g K 0).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x) r = _
  have hterm_d : ∀ c : KIDIdx 3,
      DifferentiableAt ℝ (fun y => kidCurvMat g K y m k r c * kidState g N Y y c) x := fun c =>
    ((kidCurvMat_contDiffAt hgx hKx m k r c).mul
      (kidState_contDiffAt hgx hNx hYx c)).differentiableAt (by simp)
  rw [pderiv_sum Finset.univ 0 fun c _ => hterm_d c]
  have hterm_pd : ∀ c : KIDIdx 3,
      pderiv 0 (fun y => kidCurvMat g K y m k r c * kidState g N Y y c) x =
      pderiv 0 (fun y => kidCurvMat g K y m k r c) x * kidState g N Y x c +
      kidCurvMat g K x m k r c *
        ((kidConnMat g K x 0 *ᵥ kidState g N Y x) c +
          (kidSourceOp g K 0).apply
            (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x c) := fun c => by
    rw [pderiv_mul 0
      ((kidCurvMat_contDiffAt hgx hKx m k r c).differentiableAt (by simp))
      ((kidState_contDiffAt hgx hNx hYx c).differentiableAt (by simp))]
    have hprol := kid_prolongation_identity (by omega : 2 ≤ 3) hgx hKx
      (Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz => (hK z hz).2) hNx hYx 0 c
    rw [hprol]
  simp_rw [hterm_pd, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
  have hS_eq : (kidCurvMat g K x m k *ᵥ
      (kidSourceOp g K 0).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x) r =
      ∑ c : KIDIdx 3, kidCurvMat g K x m k r c *
        (kidSourceOp g K 0).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x c :=
    rfl
  rw [hS_eq]
  have hFM_eq : ∑ c : KIDIdx 3, kidCurvMat g K x m k r c * (kidConnMat g K x 0 *ᵥ kidState g N Y x) c =
      ∑ c : KIDIdx 3, (kidCurvMat g K x m k * kidConnMat g K x 0) r c * kidState g N Y x c := by
    change (kidCurvMat g K x m k *ᵥ (kidConnMat g K x 0 *ᵥ kidState g N Y x)) r =
      ((kidCurvMat g K x m k * kidConnMat g K x 0) *ᵥ kidState g N Y x) r
    rw [Matrix.mulVec_mulVec]
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hFM_eq]
  ring

lemma origStack3_contDiffAt {g K : Vec 3 → SMat 3} {x : Vec 3}
    (hgx : IsMetricAt g x) (hKx : ContDiffAt ℝ ∞ K x) (r : Fin 30) (c : Fin 10) :
    ContDiffAt ℝ ∞ (fun y => origStack3 g K y r c) x :=
  kidCurvMat_contDiffAt hgx hKx
    (curvPair3 ⟨r.val / 10, by omega⟩).1
    (curvPair3 ⟨r.val / 10, by omega⟩).2
    (kidIdxEquiv3 ⟨r.val % 10, by omega⟩)
    (kidIdxEquiv3 c)

lemma diffStack3_contDiffAt {g K : Vec 3 → SMat 3} {x : Vec 3}
    (hgx : IsMetricAt g x) (hKx : ContDiffAt ℝ ∞ K x) (r : Fin 30) (c : Fin 10) :
    ContDiffAt ℝ ∞ (fun y => diffStack3 g K y r c) x := by
  unfold diffStack3
  refine (pderiv_contDiffAt 0 (origStack3_contDiffAt hgx hKx r c)).add ?_
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun j _ =>
    (origStack3_contDiffAt hgx hKx r j).mul
      (kidConnMat_contDiffAt hgx hKx 0 (kidIdxEquiv3 j) (kidIdxEquiv3 c))

lemma augStack3_contDiffAt {g K : Vec 3 → SMat 3} {x : Vec 3}
    (hgx : IsMetricAt g x) (hKx : ContDiffAt ℝ ∞ K x) (r : Fin 60) (c : Fin 10) :
    ContDiffAt ℝ ∞ (fun y => augStack3 g K y r c) x := by
  unfold augStack3
  by_cases h : r.val < 30
  · simp only [h, ↓reduceDIte]
    exact origStack3_contDiffAt hgx hKx ⟨r.val, h⟩ c
  · simp only [h, ↓reduceDIte]
    exact diffStack3_contDiffAt hgx hKx ⟨r.val - 30, by omega⟩ c

lemma augMinor3_contDiffAt {g K : Vec 3 → SMat 3} (rows : Fin 10 → Fin 60) {x : Vec 3}
    (hgx : IsMetricAt g x) (hKx : ContDiffAt ℝ ∞ K x) (i c : Fin 10) :
    ContDiffAt ℝ ∞ (fun y => augMinor3 g K rows y i c) x :=
  augStack3_contDiffAt hgx hKx (rows i) c

lemma augStackOp_smoothOn {U : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x) :
    (augStackOp g K).SmoothOn U := fun x hx => by
  refine ⟨fun r e => ?_, fun i r e => ?_, fun i j r e => ?_, fun i j l r e => ?_⟩
  · unfold augStackOp; dsimp only
    by_cases h : r.val < 30
    · simp only [h, ↓reduceDIte]
      exact (augCurvOp_smoothOn hg hK _ _ x hx).1 _ e
    · simp only [h, ↓reduceDIte]
      exact (augDiffCurvOp_smoothOn hg hK _ _ x hx).1 _ e
  · unfold augStackOp; dsimp only
    by_cases h : r.val < 30
    · simp only [h, ↓reduceDIte]
      exact (augCurvOp_smoothOn hg hK _ _ x hx).2.1 i _ e
    · simp only [h, ↓reduceDIte]
      exact (augDiffCurvOp_smoothOn hg hK _ _ x hx).2.1 i _ e
  · unfold augStackOp; dsimp only
    by_cases h : r.val < 30
    · simp only [h, ↓reduceDIte]
      exact (augCurvOp_smoothOn hg hK _ _ x hx).2.2 i j _ e
    · simp only [h, ↓reduceDIte]
      exact (augDiffCurvOp_smoothOn hg hK _ _ x hx).2.2.1 i j _ e
  · unfold augStackOp; dsimp only
    by_cases h : r.val < 30
    · simp only [h, ↓reduceDIte]
      exact contDiffAt_const
    · simp only [h, ↓reduceDIte]
      exact (augDiffCurvOp_smoothOn hg hK _ _ x hx).2.2.2 i j l _ e

lemma augStackOp_c3_inl_zero (g K : Vec 3 → SMat 3) (i j l : Fin 3) (x : Vec 3)
    (r : Fin 60) (p : Fin 3 × Fin 3) :
    (augStackOp g K).c3 i j l x r (Sum.inl p) = 0 := by
  unfold augStackOp
  dsimp only
  split_ifs
  · rfl
  · let mk := curvPair3 ⟨(r.val - 30) / 10, by omega⟩
    let idx := kidIdxEquiv3 ⟨(r.val - 30) % 10, by omega⟩
    change ((DiffOp3.pderivLeftOfDiffOp2 0 (augCurvOp g K mk.1 mk.2)).c3 i j l x +
        -(0 : Matrix (KIDIdx 3) (EAdjIdx 3) ℝ)) idx (Sum.inl p) = 0
    simp only [Matrix.add_apply, Matrix.zero_apply, neg_zero, add_zero]
    simp [DiffOp3.pderivLeftOfDiffOp2, augCurvOp, DiffOp2.neg, kidCurvOp_c2_inl_zero]

theorem augStackOp_apply {U : Set (Vec 3)} (hU : IsOpen U) {g K : Vec 3 → SMat 3}
    {N : Vec 3 → ℝ} {Y : Vec 3 → Vec 3}
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x))
    {x : Vec 3} (hx : x ∈ U)
    (hN : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ N y) (hY : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Y y) :
    (augStackOp g K).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x =
      augStack3 g K x *ᵥ kidState3 g N Y x := by
  funext r
  by_cases hr : r.val < 30
  · let mk := curvPair3 ⟨r.val / 10, by omega⟩
    let idx10 : Fin 10 := ⟨r.val % 10, by omega⟩
    let idx := kidIdxEquiv3 idx10
    have hrow_op : (augStackOp g K).apply
        (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x r =
        (augCurvOp g K mk.1 mk.2).apply
          (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x idx := by
      unfold DiffOp3.apply DiffOp2.apply augStackOp
      refine Finset.sum_congr rfl fun e _ => ?_
      simp [hr, mk, idx, idx10]
    rw [hrow_op, augCurvOp_apply hU hg hK hx hN hY mk.1 mk.2]
    change ∑ c : KIDIdx 3, kidCurvMat g K x mk.1 mk.2 idx c * kidState g N Y x c =
      ∑ c : Fin 10, augStack3 g K x r c * kidState3 g N Y x c
    rw [← Equiv.sum_comp kidIdxEquiv3]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [augStack3, hr, ↓reduceDIte, origStack3, kidCurvMat3, kidState3, mk, idx, idx10]
  · let r' : ℕ := r.val - 30
    let mk := curvPair3 ⟨r' / 10, by omega⟩
    let idx10 : Fin 10 := ⟨r' % 10, by omega⟩
    let idx := kidIdxEquiv3 idx10
    have hrow_op : (augStackOp g K).apply
        (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x r =
        (augDiffCurvOp g K mk.1 mk.2).apply
          (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x idx := by
      unfold DiffOp3.apply augStackOp
      refine Finset.sum_congr rfl fun e _ => ?_
      simp [hr, r', mk, idx, idx10]
    rw [hrow_op, augDiffCurvOp_apply hU hg hK hx hN hY mk.1 mk.2 idx]
    change ∑ c : KIDIdx 3,
        (pderiv 0 (fun y => kidCurvMat g K y mk.1 mk.2 idx c) x +
          (kidCurvMat g K x mk.1 mk.2 * kidConnMat g K x 0) idx c) * kidState g N Y x c =
      ∑ c : Fin 10, augStack3 g K x r c * kidState3 g N Y x c
    rw [← Equiv.sum_comp kidIdxEquiv3]
    refine Finset.sum_congr rfl fun c _ => ?_
    refine congrArg₂ (· * ·) ?_ rfl
    simp only [augStack3, hr, ↓reduceDIte, diffStack3, origStack3, kidCurvMat3, kidConnMat3,
      Matrix.mul_apply, r', mk, idx, idx10]
    refine congrArg₂ (· + ·) rfl ?_
    exact (Equiv.sum_comp kidIdxEquiv3 (fun j =>
      kidCurvMat g K x mk.1 mk.2 idx j * kidConnMat g K x 0 j (kidIdxEquiv3 c))).symm

lemma augMinorOp_smoothOn {U : Set (Vec 3)} {g K : Vec 3 → SMat 3} (rows : Fin 10 → Fin 60)
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x) :
    (augMinorOp g K rows).SmoothOn U := fun x hx =>
  ⟨fun i e => (augStackOp_smoothOn hg hK x hx).1 (rows i) e,
   fun a i e => (augStackOp_smoothOn hg hK x hx).2.1 a (rows i) e,
   fun a b i e => (augStackOp_smoothOn hg hK x hx).2.2.1 a b (rows i) e,
   fun a b c i e => (augStackOp_smoothOn hg hK x hx).2.2.2 a b c (rows i) e⟩

lemma augMinorOp_c3_inl_zero (g K : Vec 3 → SMat 3) (rows : Fin 10 → Fin 60)
    (i j l : Fin 3) (x : Vec 3) (a : Fin 10) (p : Fin 3 × Fin 3) :
    (augMinorOp g K rows).c3 i j l x a (Sum.inl p) = 0 :=
  augStackOp_c3_inl_zero g K i j l x (rows a) p

theorem augMinorOp_apply {U : Set (Vec 3)} (hU : IsOpen U) {g K : Vec 3 → SMat 3}
    (rows : Fin 10 → Fin 60) {N : Vec 3 → ℝ} {Y : Vec 3 → Vec 3}
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x))
    {x : Vec 3} (hx : x ∈ U)
    (hN : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ N y) (hY : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Y y) :
    (augMinorOp g K rows).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x =
      augMinor3 g K rows x *ᵥ kidState3 g N Y x := by
  funext i
  have h1 : (augMinorOp g K rows).apply
      (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x i =
      (augStackOp g K).apply
        (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x (rows i) := rfl
  rw [h1, augStackOp_apply hU hg hK hx hN hY]
  rfl

theorem targetSources_proved : TargetSources := by
  refine ⟨?_, augStackOp_c3_inl_zero⟩
  intro U hU g K N Y hg hK x hx hN hY
  exact ⟨fun m k => kidCurvOp_sign_check hU hg hK hx hN hY m k,
    fun m k => augCurvOp_apply hU hg hK hx hN hY m k,
    augStackOp_apply hU hg hK hx hN hY⟩

private lemma inv_entry_contDiffAt {n : ℕ} (M : Vec 3 → Matrix (Fin n) (Fin n) ℝ)
    {x : Vec 3} (hM : ∀ a b, ContDiffAt ℝ ∞ (fun y => M y a b) x)
    (hdet_ne : (M x).det ≠ 0) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun y => ((M y).det⁻¹ • (M y).adjugate) i j) x := by
  let M_fin : Vec 3 → SMat n := fun y a b => M y a b
  have hM_cd : ContDiffAt ℝ ∞ M_fin x :=
    contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b =>
      hM a b
  have hdet_eq : (fun y => (M y).det) = fun y => matDet (M_fin y) := by
    funext y
    have hre : toMat (M_fin y) = M y := by ext a b; rfl
    rw [← hre]; rfl
  have hadj_eq : (fun y => (M y).adjugate i j) =
      fun y => (toMat (M_fin y)).adjugate i j := by
    funext y
    have hre : toMat (M_fin y) = M y := by ext a b; rfl
    rw [← hre]
  have hdet_cd : ContDiffAt ℝ ∞ (fun y => (M y).det) x := by
    rw [hdet_eq]
    exact contDiff_matrix_det.contDiffAt.comp x hM_cd
  have hadj_cd : ContDiffAt ℝ ∞ (fun y => (M y).adjugate i j) x := by
    rw [hadj_eq]
    exact contDiffAt_pi.mp (contDiffAt_pi.mp (contDiff_matrix_adjugate.contDiffAt.comp x hM_cd) i) j
  exact (hdet_cd.inv hdet_ne).mul hadj_cd

lemma augMinor3_inv_contDiffAt {g K : Vec 3 → SMat 3} (rows : Fin 10 → Fin 60) {x : Vec 3}
    (hgx : IsMetricAt g x) (hKx : ContDiffAt ℝ ∞ K x) (haug : AugNoKIDJet g K rows x)
    (i j : Fin 10) :
    ContDiffAt ℝ ∞ (fun y => ((augMinor3 g K rows y).det⁻¹ • (augMinor3 g K rows y).adjugate) i j) x := by
  have hdet_ne : (augMinor3 g K rows x).det ≠ 0 := by
    rcases haug with ⟨_, _, _, hd⟩; exact hd
  exact inv_entry_contDiffAt (augMinor3 g K rows) (augMinor3_contDiffAt rows hgx hKx) hdet_ne i j

lemma augStateRecoverOp_smoothOn {U : Set (Vec 3)} {g K : Vec 3 → SMat 3} (rows : Fin 10 → Fin 60)
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x)
    (haug : ∀ x ∈ U, AugNoKIDJet g K rows x) :
    (augStateRecoverOp g K rows).SmoothOn U :=
  DiffOp3.smoothOn_leftMul
    (fun x hx i j => augMinor3_inv_contDiffAt rows (hg x hx) (hK x hx) (haug x hx) i j)
    (augMinorOp_smoothOn rows hg hK)

theorem augStateRecoverOp_apply {U : Set (Vec 3)} (hU : IsOpen U) {g K : Vec 3 → SMat 3}
    (rows : Fin 10 → Fin 60) {N : Vec 3 → ℝ} {Y : Vec 3 → Vec 3}
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x))
    {x : Vec 3} (hx : x ∈ U) (haug : AugNoKIDJet g K rows x)
    (hN : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ N y) (hY : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Y y) :
    (augStateRecoverOp g K rows).apply
        (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x =
      kidState3 g N Y x := by
  have hdet_ne : (augMinor3 g K rows x).det ≠ 0 := by
    rcases haug with ⟨_, _, _, hd⟩; exact hd
  unfold augStateRecoverOp
  rw [DiffOp3.apply_leftMul, augMinorOp_apply hU rows hg hK hx hN hY, Matrix.mulVec_mulVec]
  have hrec : ((augMinor3 g K rows x).det⁻¹ • (augMinor3 g K rows x).adjugate) *
      augMinor3 g K rows x = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
  rw [hrec, Matrix.one_mulVec]

lemma augLeftInv_smoothOn {U : Set (Vec 3)} {g K : Vec 3 → SMat 3} (rows : Fin 10 → Fin 60)
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x)
    (haug : ∀ x ∈ U, AugNoKIDJet g K rows x) :
    (augLeftInv g K rows).SmoothOn U :=
  DiffOp3.smoothOn_leftMul
    (fun x hx u j =>
      augMinor3_inv_contDiffAt rows (hg x hx) (hK x hx) (haug x hx) (enyIdxFin10 u) j)
    (augMinorOp_smoothOn rows hg hK)

lemma augLeftInv_c3_inl_zero (g K : Vec 3 → SMat 3) (rows : Fin 10 → Fin 60)
    (i j l : Fin 3) (x : Vec 3) (u : ENYIdx 3) (p : Fin 3 × Fin 3) :
    (augLeftInv g K rows).c3 i j l x u (Sum.inl p) = 0 := by
  let A : Matrix (ENYIdx 3) (Fin 10) ℝ := fun u j =>
    ((augMinor3 g K rows x).det⁻¹ • (augMinor3 g K rows x).adjugate) (enyIdxFin10 u) j
  change (A * (augMinorOp g K rows).c3 i j l x) u (Sum.inl p) = 0
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ => by
    change A u k * (augStackOp g K).c3 i j l x (rows k) (Sum.inl p) = 0
    rw [augStackOp_c3_inl_zero, mul_zero]

theorem augLeftInv_apply {U : Set (Vec 3)} (hU : IsOpen U) {g K : Vec 3 → SMat 3}
    (rows : Fin 10 → Fin 60) {N : Vec 3 → ℝ} {Y : Vec 3 → Vec 3}
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x))
    {x : Vec 3} (hx : x ∈ U) (haug : AugNoKIDJet g K rows x)
    (hN : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ N y) (hY : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Y y)
    (u : ENYIdx 3) :
    (augLeftInv g K rows).apply
        (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x u =
      match u with | Sum.inl () => N x | Sum.inr a => Y x a := by
  let A : Vec 3 → Matrix (ENYIdx 3) (Fin 10) ℝ := fun y v j =>
    ((augMinor3 g K rows y).det⁻¹ • (augMinor3 g K rows y).adjugate) (enyIdxFin10 v) j
  let B : Vec 3 → Matrix (Fin 10) (Fin 10) ℝ := fun y =>
    (augMinor3 g K rows y).det⁻¹ • (augMinor3 g K rows y).adjugate
  let f := einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)
  have h1 : (augLeftInv g K rows).apply f x = A x *ᵥ (augMinorOp g K rows).apply f x :=
    DiffOp3.apply_leftMul A (augMinorOp g K rows) f x
  have h2 : (augStateRecoverOp g K rows).apply f x = B x *ᵥ (augMinorOp g K rows).apply f x :=
    DiffOp3.apply_leftMul B (augMinorOp g K rows) f x
  have hrow : (augLeftInv g K rows).apply f x u =
      (augStateRecoverOp g K rows).apply f x (enyIdxFin10 u) := by
    rw [h1, h2]; rfl
  rw [show (augLeftInv g K rows).apply
      (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x u =
      (augStateRecoverOp g K rows).apply
        (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x (enyIdxFin10 u) from hrow,
    augStateRecoverOp_apply hU rows hg hK hx haug hN hY]
  cases u with
  | inl v => cases v; rfl
  | inr a => fin_cases a <;> rfl

theorem augNoKIDJet_implies_noKIDOn {U : Set (Vec 3)} (hU : IsOpen U) {g K : Vec 3 → SMat 3}
    (rows : Fin 10 → Fin 60)
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x))
    (haug : ∀ x ∈ U, AugNoKIDJet g K rows x) :
    NoKIDOn g K U := by
  intro N Y ⟨hN_cd, hY_cd, hker⟩ x hx
  have hzero : einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    funext e
    cases e with
    | inl p =>
      dsimp only [einsteinFlat, Pi.zero_apply]
      exact congrFun (congrFun (congrArg Prod.fst (hker y hy)) p.1) p.2
    | inr p =>
      dsimp only [einsteinFlat, Pi.zero_apply]
      exact congrFun (congrFun (congrArg Prod.snd (hker y hy)) p.1) p.2
  have hN0 := augLeftInv_apply hU rows hg hK hx (haug x hx)
    (Eventually.of_forall fun _ => hN_cd.contDiffAt)
    (Eventually.of_forall fun _ => hY_cd.contDiffAt) (Sum.inl ())
  rw [(augLeftInv g K rows).apply_eq_zero_of_eventuallyEq_zero hzero] at hN0
  refine ⟨hN0.symm, funext fun a => ?_⟩
  have hYa := augLeftInv_apply hU rows hg hK hx (haug x hx)
    (Eventually.of_forall fun _ => hN_cd.contDiffAt)
    (Eventually.of_forall fun _ => hY_cd.contDiffAt) (Sum.inr a)
  rw [(augLeftInv g K rows).apply_eq_zero_of_eventuallyEq_zero hzero] at hYa
  exact hYa.symm

theorem isOpen_augNoKIDJet {U : Set (Vec 3)} (hU : IsOpen U) {g K : Vec 3 → SMat 3}
    (rows : Fin 10 → Fin 60)
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x)) :
    IsOpen { x ∈ U | AugNoKIDJet g K rows x } := by
  rw [isOpen_iff_mem_nhds]
  intro x ⟨hxU, hxAug⟩
  have hdet_ne : (augMinor3 g K rows x).det ≠ 0 := by
    rcases hxAug with ⟨_, _, _, hd⟩; exact hd
  let M_fin : Vec 3 → SMat 10 := fun y a b => augMinor3 g K rows y a b
  have hM_cd : ContDiffAt ℝ ∞ M_fin x :=
    contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b =>
      augMinor3_contDiffAt rows (hg x hxU) (hK x hxU).1 a b
  have hdet_eq : (fun y => (augMinor3 g K rows y).det) = fun y => matDet (M_fin y) := by
    funext y
    have hre : toMat (M_fin y) = augMinor3 g K rows y := by ext a b; rfl
    rw [← hre]; rfl
  have hdet_cont : ContinuousAt (fun y => (augMinor3 g K rows y).det) x := by
    rw [hdet_eq]
    exact (contDiff_matrix_det.contDiffAt.comp x hM_cd).continuousAt
  have hdet_ev : ∀ᶠ y in 𝓝 x, (augMinor3 g K rows y).det ≠ 0 :=
    hdet_cont.eventually_ne hdet_ne
  filter_upwards [hU.mem_nhds hxU, hdet_ev] with y hyU hydet
  exact ⟨hyU, (hg y hyU).symm, (hg y hyU).posDef, (hK y hyU).2, hydet⟩

theorem targetLinearRecovery_proved : TargetLinearRecovery := by
  intro U hU g K rows hg hK haug
  exact ⟨augLeftInv_smoothOn rows hg (fun y hy => (hK y hy).1) haug,
    augLeftInv_c3_inl_zero g K rows,
    fun hx hN hY =>
      ⟨augStateRecoverOp_apply hU rows hg hK hx (haug _ hx) hN hY,
       fun u => augLeftInv_apply hU rows hg hK hx (haug _ hx) hN hY u⟩,
    augNoKIDJet_implies_noKIDOn hU rows hg hK haug⟩

lemma augLeftInv_adj_smoothOn {U : Set (Vec 3)} {g K : Vec 3 → SMat 3} (rows : Fin 10 → Fin 60)
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x)
    (haug : ∀ x ∈ U, AugNoKIDJet g K rows x) :
    (augLeftInv g K rows).adj.SmoothOn U :=
  DiffOp3.adj_smoothOn (augLeftInv_smoothOn rows hg hK haug)

lemma augLeftInv_adj_c3_inl_zero (g K : Vec 3 → SMat 3) (rows : Fin 10 → Fin 60)
    (i j l : Fin 3) (x : Vec 3) (p : Fin 3 × Fin 3) (u : ENYIdx 3) :
    (augLeftInv g K rows).adj.c3 i j l x (Sum.inl p) u = 0 := by
  simp [DiffOp3.adj, augLeftInv_c3_inl_zero]

lemma augRightInv_symm (g K : Vec 3 → SMat 3) (rows : Fin 10 → Fin 60)
    (ρ : Vec 3 → ℝ) (J : Vec 3 → Vec 3) (x : Vec 3) :
    IsSymm (augRightInv g K rows ρ J x).1 ∧ IsSymm (augRightInv g K rows ρ J x).2 := by
  refine ⟨fun p q => ?_, fun p q => ?_⟩ <;> (unfold augRightInv scalarMetricWeight; ring)

lemma augRightInv_off (g K : Vec 3 → SMat 3) (rows : Fin 10 → Fin 60)
    {ρ : Vec 3 → ℝ} {J : Vec 3 → Vec 3} {Kset : Set (Vec 3)} (hK : IsClosed Kset)
    (hρ : Off Kset ρ) (hJ : Off Kset J) :
    Off Kset (fun x => (augRightInv g K rows ρ J x).1) ∧
    Off Kset (fun x => (augRightInv g K rows ρ J x).2) := by
  have hzero : ∀ x ∉ Kset, (augLeftInv g K rows).adj.apply (einsteinInputWeight g ρ J) x = 0 := by
    intro x hx
    have hnear : einsteinInputWeight g ρ J =ᶠ[𝓝 x] 0 := by
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
      funext u
      cases u with
      | inl v => cases v; simp [einsteinInputWeight, hρ y hy]
      | inr b => simp [einsteinInputWeight, hJ y hy]
    exact (augLeftInv g K rows).adj.apply_eq_zero_of_eventuallyEq_zero hnear
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
    (funext p q; unfold augRightInv scalarMetricWeight; simp [hzero x hx])

lemma augRightInv_contDiffAt {U : Set (Vec 3)} {g K : Vec 3 → SMat 3} (rows : Fin 10 → Fin 60)
    {ρ : Vec 3 → ℝ} {J : Vec 3 → Vec 3}
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x)
    (haug : ∀ x ∈ U, AugNoKIDJet g K rows x)
    {x : Vec 3} (hx : x ∈ U) (hρ : ContDiffAt ℝ ∞ ρ x) (hJ : ContDiffAt ℝ ∞ J x) :
    ContDiffAt ℝ ∞ (augRightInv g K rows ρ J) x := by
  have hgx := hg x hx
  have hin_cd : ContDiffAt ℝ ∞ (einsteinInputWeight g ρ J) x := by
    refine contDiffAt_pi.mpr fun u => ?_
    cases u with
    | inl v => cases v; exact (volDensity_contDiffAt hgx).mul hρ
    | inr b =>
      exact (volDensity_contDiffAt hgx).mul
        (ContDiffAt.sum fun a _ =>
          (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hgx) a) b).mul
            (contDiffAt_pi.mp hJ a))
  have hw_cd := DiffOp3.contDiffAt_apply hx
    (augLeftInv_adj_smoothOn rows hg hK haug) hin_cd
  have hwt : ∀ (sel : Fin 3 × Fin 3 → EAdjIdx 3),
      ContDiffAt ℝ ∞ (scalarMetricWeight g (fun y p =>
        (augLeftInv g K rows).adj.apply (einsteinInputWeight g ρ J) y (sel p))) x := fun sel => by
    refine contDiffAt_pi.mpr fun p => contDiffAt_pi.mpr fun q => ?_
    unfold scalarMetricWeight
    exact contDiffAt_const.mul
      (((volDensity_contDiffAt hgx).inv (volDensity_pos hgx).ne').mul
        ((ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
          ((contDiffAt_pi.mp (contDiffAt_pi.mp hgx.contDiffAt p) i).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp hgx.contDiffAt q) j)).mul
            (contDiffAt_pi.mp hw_cd (sel (i, j)))).add
         (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
          ((contDiffAt_pi.mp (contDiffAt_pi.mp hgx.contDiffAt q) i).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp hgx.contDiffAt p) j)).mul
            (contDiffAt_pi.mp hw_cd (sel (i, j))))))
  exact (hwt Sum.inl).prodMk (hwt Sum.inr)

theorem augRightInvH_eq_diffOp2 (g K : Vec 3 → SMat 3) (rows : Fin 10 → Fin 60)
    (ρ : Vec 3 → ℝ) (J : Vec 3 → Vec 3) (x : Vec 3) :
    (augRightInv g K rows ρ J x).1 =
      scalarMetricWeight g ((augLeftInvH g K rows).adj.apply (einsteinInputWeight g ρ J)) x := by
  have hw : ∀ y p,
      (augLeftInv g K rows).adj.apply (einsteinInputWeight g ρ J) y (Sum.inl p) =
        (augLeftInvH g K rows).adj.apply (einsteinInputWeight g ρ J) y p :=
    fun y p => DiffOp3.adj_apply_inl_eq_restrictInl (augLeftInv g K rows)
      (augLeftInv_c3_inl_zero g K rows) (einsteinInputWeight g ρ J) y p
  unfold augRightInv scalarMetricWeight
  funext a b
  simp_rw [hw]

private lemma mul_pderiv2_congr {c u₁ u₂ : Vec 3 → ℝ} {x : Vec 3}
    (hc : Reg c x) (h1 : Reg u₁ x) (h2 : Reg u₂ x)
    (h0 : u₁ x = u₂ x)
    (hd1 : ∀ i, pderiv i u₁ x = pderiv i u₂ x)
    (hd2 : ∀ i j, pderiv i (pderiv j u₁) x = pderiv i (pderiv j u₂) x) :
    (c x * u₁ x = c x * u₂ x) ∧
    (∀ i, pderiv i (fun y => c y * u₁ y) x = pderiv i (fun y => c y * u₂ y) x) ∧
    (∀ i j, pderiv i (fun y => pderiv j (fun z => c z * u₁ z) y) x =
      pderiv i (fun y => pderiv j (fun z => c z * u₂ z) y) x) := by
  refine ⟨by rw [h0], fun i => ?_, fun i j => ?_⟩
  · rw [pderiv_mul i (hc.atPt.differentiableAt (by simp)) (h1.atPt.differentiableAt (by simp)),
      pderiv_mul i (hc.atPt.differentiableAt (by simp)) (h2.atPt.differentiableAt (by simp)),
      h0, hd1 i]
  · have heq1 : (fun y => pderiv j (fun z => c z * u₁ z) y) =ᶠ[𝓝 x]
        fun y => pderiv j c y * u₁ y + c y * pderiv j u₁ y := by
      filter_upwards [hc, h1] with y hcy h1y
      exact pderiv_mul j (hcy.differentiableAt (by simp)) (h1y.differentiableAt (by simp))
    have heq2 : (fun y => pderiv j (fun z => c z * u₂ z) y) =ᶠ[𝓝 x]
        fun y => pderiv j c y * u₂ y + c y * pderiv j u₂ y := by
      filter_upwards [hc, h2] with y hcy h2y
      exact pderiv_mul j (hcy.differentiableAt (by simp)) (h2y.differentiableAt (by simp))
    rw [pderiv_congr i heq1, pderiv_congr i heq2,
      pderiv_add i
        (((pderiv_contDiffAt j hc.atPt).mul h1.atPt).differentiableAt (by simp))
        ((hc.atPt.mul (pderiv_contDiffAt j h1.atPt)).differentiableAt (by simp)),
      pderiv_add i
        (((pderiv_contDiffAt j hc.atPt).mul h2.atPt).differentiableAt (by simp))
        ((hc.atPt.mul (pderiv_contDiffAt j h2.atPt)).differentiableAt (by simp)),
      pderiv_mul i ((pderiv_contDiffAt j hc.atPt).differentiableAt (by simp))
        (h1.atPt.differentiableAt (by simp)),
      pderiv_mul i ((pderiv_contDiffAt j hc.atPt).differentiableAt (by simp))
        (h2.atPt.differentiableAt (by simp)),
      pderiv_mul i (hc.atPt.differentiableAt (by simp))
        ((pderiv_contDiffAt j h1.atPt).differentiableAt (by simp)),
      pderiv_mul i (hc.atPt.differentiableAt (by simp))
        ((pderiv_contDiffAt j h2.atPt).differentiableAt (by simp)),
      h0, hd1 i, hd1 j, hd2 i j]

private lemma mul_pderiv3_congr {c u₁ u₂ : Vec 3 → ℝ} {x : Vec 3}
    (hc : Reg c x) (h1 : Reg u₁ x) (h2 : Reg u₂ x)
    (h0 : u₁ x = u₂ x)
    (hd1 : ∀ i, pderiv i u₁ x = pderiv i u₂ x)
    (hd2 : ∀ i j, pderiv i (pderiv j u₁) x = pderiv i (pderiv j u₂) x)
    (hd3 : ∀ i j l, pderiv i (pderiv j (pderiv l u₁)) x = pderiv i (pderiv j (pderiv l u₂)) x)
    (i j l : Fin 3) :
    pderiv i (fun y => pderiv j (fun z => pderiv l (fun w => c w * u₁ w) z) y) x =
    pderiv i (fun y => pderiv j (fun z => pderiv l (fun w => c w * u₂ w) z) y) x := by
  have hstep : ∀ {u : Vec 3 → ℝ}, Reg u x →
      (fun y => pderiv j (fun z => pderiv l (fun w => c w * u w) z) y) =ᶠ[𝓝 x]
      fun y => (pderiv j (pderiv l c) y * u y + pderiv l c y * pderiv j u y) +
        (pderiv j c y * pderiv l u y + c y * pderiv j (pderiv l u) y) := fun {u} hu => by
    filter_upwards [eventually_eventually_nhds.mpr hc, eventually_eventually_nhds.mpr hu] with y hcy huy
    have h1y : (fun z => pderiv l (fun w => c w * u w) z) =ᶠ[𝓝 y]
        fun z => pderiv l c z * u z + c z * pderiv l u z := by
      filter_upwards [hcy, huy] with z hcz huz
      exact pderiv_mul l (hcz.differentiableAt (by simp)) (huz.differentiableAt (by simp))
    rw [pderiv_congr j h1y,
      pderiv_add j
        (((pderiv_contDiffAt l hcy.self_of_nhds).mul huy.self_of_nhds).differentiableAt (by simp))
        ((hcy.self_of_nhds.mul (pderiv_contDiffAt l huy.self_of_nhds)).differentiableAt (by simp)),
      pderiv_mul j ((pderiv_contDiffAt l hcy.self_of_nhds).differentiableAt (by simp))
        (huy.self_of_nhds.differentiableAt (by simp)),
      pderiv_mul j (hcy.self_of_nhds.differentiableAt (by simp))
        ((pderiv_contDiffAt l huy.self_of_nhds).differentiableAt (by simp))]
  rw [pderiv_congr i (hstep h1), pderiv_congr i (hstep h2)]
  have hterm : ∀ (f v₁ v₂ : Vec 3 → ℝ),
      ContDiffAt ℝ ∞ f x → ContDiffAt ℝ ∞ v₁ x → ContDiffAt ℝ ∞ v₂ x →
      v₁ x = v₂ x → pderiv i v₁ x = pderiv i v₂ x →
      pderiv i (fun y => f y * v₁ y) x = pderiv i (fun y => f y * v₂ y) x :=
    fun f v₁ v₂ hf hv1 hv2 hv0 hvd => by
      rw [pderiv_mul i (hf.differentiableAt (by simp)) (hv1.differentiableAt (by simp)),
        pderiv_mul i (hf.differentiableAt (by simp)) (hv2.differentiableAt (by simp)), hv0, hvd]
  have hd_add : ∀ {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Vec 3 → ℝ},
      ContDiffAt ℝ ∞ a₁ x → ContDiffAt ℝ ∞ b₁ x → ContDiffAt ℝ ∞ c₁ x → ContDiffAt ℝ ∞ d₁ x →
      ContDiffAt ℝ ∞ a₂ x → ContDiffAt ℝ ∞ b₂ x → ContDiffAt ℝ ∞ c₂ x → ContDiffAt ℝ ∞ d₂ x →
      pderiv i a₁ x = pderiv i a₂ x → pderiv i b₁ x = pderiv i b₂ x →
      pderiv i c₁ x = pderiv i c₂ x → pderiv i d₁ x = pderiv i d₂ x →
      pderiv i (fun y => (a₁ y + b₁ y) + (c₁ y + d₁ y)) x =
      pderiv i (fun y => (a₂ y + b₂ y) + (c₂ y + d₂ y)) x :=
    fun ha1 hb1 hc1 hd1' ha2 hb2 hc2 hd2' ea eb ec ed => by
      rw [pderiv_add i ((ha1.add hb1).differentiableAt (by simp)) ((hc1.add hd1').differentiableAt (by simp)),
        pderiv_add i (ha1.differentiableAt (by simp)) (hb1.differentiableAt (by simp)),
        pderiv_add i (hc1.differentiableAt (by simp)) (hd1'.differentiableAt (by simp)),
        pderiv_add i ((ha2.add hb2).differentiableAt (by simp)) ((hc2.add hd2').differentiableAt (by simp)),
        pderiv_add i (ha2.differentiableAt (by simp)) (hb2.differentiableAt (by simp)),
        pderiv_add i (hc2.differentiableAt (by simp)) (hd2'.differentiableAt (by simp)),
        ea, eb, ec, ed]
  exact hd_add
    ((pderiv_contDiffAt j (pderiv_contDiffAt l hc.atPt)).mul h1.atPt)
    ((pderiv_contDiffAt l hc.atPt).mul (pderiv_contDiffAt j h1.atPt))
    ((pderiv_contDiffAt j hc.atPt).mul (pderiv_contDiffAt l h1.atPt))
    (hc.atPt.mul (pderiv_contDiffAt j (pderiv_contDiffAt l h1.atPt)))
    ((pderiv_contDiffAt j (pderiv_contDiffAt l hc.atPt)).mul h2.atPt)
    ((pderiv_contDiffAt l hc.atPt).mul (pderiv_contDiffAt j h2.atPt))
    ((pderiv_contDiffAt j hc.atPt).mul (pderiv_contDiffAt l h2.atPt))
    (hc.atPt.mul (pderiv_contDiffAt j (pderiv_contDiffAt l h2.atPt)))
    (hterm _ _ _ (pderiv_contDiffAt j (pderiv_contDiffAt l hc.atPt)) h1.atPt h2.atPt h0 (hd1 i))
    (hterm _ _ _ (pderiv_contDiffAt l hc.atPt) (pderiv_contDiffAt j h1.atPt)
      (pderiv_contDiffAt j h2.atPt) (hd1 j) (hd2 i j))
    (hterm _ _ _ (pderiv_contDiffAt j hc.atPt) (pderiv_contDiffAt l h1.atPt)
      (pderiv_contDiffAt l h2.atPt) (hd1 l) (hd2 i l))
    (hterm _ _ _ hc.atPt (pderiv_contDiffAt j (pderiv_contDiffAt l h1.atPt))
      (pderiv_contDiffAt j (pderiv_contDiffAt l h2.atPt)) (hd2 j l) (hd3 i j l))

private lemma pderiv_fst_local {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Vec 3 → E × F} {x : Vec 3}
    (i : Fin 3) (hf : DifferentiableAt ℝ f x) :
    pderiv i (fun y => (f y).1) x = (pderiv i f x).1 := by
  have hcomp : HasFDerivAt (fun y => (f y).1)
      ((ContinuousLinearMap.fst ℝ E F).comp (fderiv ℝ f x)) x :=
    (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp x hf.hasFDerivAt
  change fderiv ℝ (fun y => (f y).1) x (eVec i) = (fderiv ℝ f x (eVec i)).1
  rw [hcomp.fderiv]; rfl

private lemma pderiv_snd_local {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Vec 3 → E × F} {x : Vec 3}
    (i : Fin 3) (hf : DifferentiableAt ℝ f x) :
    pderiv i (fun y => (f y).2) x = (pderiv i f x).2 := by
  have hcomp : HasFDerivAt (fun y => (f y).2)
      ((ContinuousLinearMap.snd ℝ E F).comp (fderiv ℝ f x)) x :=
    (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp x hf.hasFDerivAt
  change fderiv ℝ (fun y => (f y).2) x (eVec i) = (fderiv ℝ f x (eVec i)).2
  rw [hcomp.fderiv]; rfl

theorem augRightInvH_congr_jet2 {g K : Vec 3 → SMat 3} (rows : Fin 10 → Fin 60)
    {ρ₁ ρ₂ : Vec 3 → ℝ} {J₁ J₂ : Vec 3 → Vec 3} {x : Vec 3}
    (hgx : IsMetricAt g x)
    (h1 : Reg (fun y => (ρ₁ y, J₁ y)) x) (h2 : Reg (fun y => (ρ₂ y, J₂ y)) x)
    (hjet : jet 2 (fun y => (ρ₁ y, J₁ y)) x = jet 2 (fun y => (ρ₂ y, J₂ y)) x) :
    (augRightInv g K rows ρ₁ J₁ x).1 = (augRightInv g K rows ρ₂ J₂ x).1 := by
  have hρ1 : Reg ρ₁ x := h1.mono fun _ hy => hy.fst
  have hρ2 : Reg ρ₂ x := h2.mono fun _ hy => hy.fst
  have hJ1 : ∀ a, Reg (fun y => J₁ y a) x := fun a => h1.mono fun _ hy => contDiffAt_pi.mp hy.snd a
  have hJ2 : ∀ a, Reg (fun y => J₂ y a) x := fun a => h2.mono fun _ hy => contDiffAt_pi.mp hy.snd a
  have h0 : (ρ₁ x, J₁ x) = (ρ₂ x, J₂ x) := by
    have := congrArg (jetVal0 2) hjet; rwa [jetVal0_jet, jetVal0_jet] at this
  have hρ0 : ρ₁ x = ρ₂ x := congrArg Prod.fst h0
  have hJ0 : ∀ a, J₁ x a = J₂ x a := fun a => congrFun (congrArg Prod.snd h0) a
  have hd1 : ∀ i, pderiv i (fun y => (ρ₁ y, J₁ y)) x = pderiv i (fun y => (ρ₂ y, J₂ y)) x := fun i => by
    have := congrArg (jetVal1 2 (by omega) i) hjet; rwa [jetVal1_jet, jetVal1_jet] at this
  have hρd1 : ∀ i, pderiv i ρ₁ x = pderiv i ρ₂ x := fun i => by
    have h := congrArg Prod.fst (hd1 i)
    rwa [← pderiv_fst_local i (h1.atPt.differentiableAt (by simp)),
      ← pderiv_fst_local i (h2.atPt.differentiableAt (by simp))] at h
  have hJd1 : ∀ i a, pderiv i (fun y => J₁ y a) x = pderiv i (fun y => J₂ y a) x := fun i a => by
    have h := congrFun (congrArg Prod.snd (hd1 i)) a
    rw [← pderiv_snd_local i (h1.atPt.differentiableAt (by simp)),
      ← pderiv_snd_local i (h2.atPt.differentiableAt (by simp)),
      ← pderiv_pi_apply i a (h1.atPt.snd.differentiableAt (by simp)),
      ← pderiv_pi_apply i a (h2.atPt.snd.differentiableAt (by simp))] at h
    exact h
  have hd2 : ∀ i j, pderiv i (pderiv j (fun y => (ρ₁ y, J₁ y))) x =
      pderiv i (pderiv j (fun y => (ρ₂ y, J₂ y))) x := fun i j => by
    have := congrArg (jetVal2 2 le_rfl i j) hjet
    rwa [jetVal2_jet 2 le_rfl i j h1.atPt, jetVal2_jet 2 le_rfl i j h2.atPt] at this
  have hρd2 : ∀ i j, pderiv i (pderiv j ρ₁) x = pderiv i (pderiv j ρ₂) x := fun i j => by
    have h := congrArg Prod.fst (hd2 i j)
    have hlift : ∀ {ρ' : Vec 3 → ℝ} {J' : Vec 3 → Vec 3}, Reg (fun y => (ρ' y, J' y)) x →
        (pderiv i (pderiv j (fun y => (ρ' y, J' y))) x).1 = pderiv i (pderiv j ρ') x := fun hreg => by
      rw [← pderiv_fst_local i ((pderiv_contDiffAt j hreg.atPt).differentiableAt (by simp))]
      refine pderiv_congr i ?_
      filter_upwards [hreg] with y hy
      exact (pderiv_fst_local j (hy.differentiableAt (by simp))).symm
    rwa [hlift h1, hlift h2] at h
  have hJd2 : ∀ i j a, pderiv i (pderiv j (fun y => J₁ y a)) x =
      pderiv i (pderiv j (fun y => J₂ y a)) x := fun i j a => by
    have h := congrFun (congrArg Prod.snd (hd2 i j)) a
    have hlift : ∀ {ρ' : Vec 3 → ℝ} {J' : Vec 3 → Vec 3}, Reg (fun y => (ρ' y, J' y)) x →
        (pderiv i (pderiv j (fun y => (ρ' y, J' y))) x).2 a = pderiv i (pderiv j (fun y => J' y a)) x :=
      fun hreg => by
        rw [← pderiv_snd_local i ((pderiv_contDiffAt j hreg.atPt).differentiableAt (by simp)),
          ← pderiv_pi_apply i a ((pderiv_contDiffAt j hreg.atPt).snd.differentiableAt (by simp))]
        refine pderiv_congr i ?_
        filter_upwards [hreg] with y hy
        rw [← pderiv_snd_local j (hy.differentiableAt (by simp)),
          ← pderiv_pi_apply j a (hy.snd.differentiableAt (by simp))]
    rwa [hlift h1, hlift h2] at h
  have hvol_reg : Reg (volDensity g) x := by
    filter_upwards [hgx.eventually] with y hgy; exact volDensity_contDiffAt hgy
  have hcoeff_reg : ∀ a b, Reg (fun y => volDensity g y * invMetric g y a b) x := fun a b => by
    filter_upwards [hgx.eventually] with y hgy
    exact (volDensity_contDiffAt hgy).mul
      (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hgy) a) b)
  have hwt_eq : ∀ u : ENYIdx 3,
      (einsteinInputWeight g ρ₁ J₁ x u = einsteinInputWeight g ρ₂ J₂ x u) ∧
      (∀ i, pderiv i (fun y => einsteinInputWeight g ρ₁ J₁ y u) x =
        pderiv i (fun y => einsteinInputWeight g ρ₂ J₂ y u) x) ∧
      (∀ i j, pderiv i (fun y => pderiv j (fun z => einsteinInputWeight g ρ₁ J₁ z u) y) x =
        pderiv i (fun y => pderiv j (fun z => einsteinInputWeight g ρ₂ J₂ z u) y) x) := fun u => by
    cases u with
    | inl v =>
      cases v
      exact mul_pderiv2_congr hvol_reg hρ1 hρ2 hρ0 hρd1 hρd2
    | inr b =>
      have hrew : ∀ {ρ' : Vec 3 → ℝ} {J' : Vec 3 → Vec 3},
          (fun y => einsteinInputWeight g ρ' J' y (Sum.inr b)) =
          fun y => ∑ a : Fin 3, (volDensity g y * invMetric g y a b) * J' y a := fun {ρ' J'} => by
        funext y; simp only [einsteinInputWeight, Finset.mul_sum, mul_assoc]
      have hrew_pt : ∀ {ρ' : Vec 3 → ℝ} {J' : Vec 3 → Vec 3},
          einsteinInputWeight g ρ' J' x (Sum.inr b) =
          ∑ a : Fin 3, (volDensity g x * invMetric g x a b) * J' x a := fun {ρ' J'} =>
        congrFun (hrew (ρ' := ρ') (J' := J')) x
      have hterm := fun a => mul_pderiv2_congr (hcoeff_reg a b) (hJ1 a) (hJ2 a)
        (hJ0 a) (fun i => hJd1 i a) (fun i j => hJd2 i j a)
      refine ⟨?_, fun i => ?_, fun i j => ?_⟩
      · rw [hrew_pt, hrew_pt]
        exact Finset.sum_congr rfl fun a _ => (hterm a).1
      · rw [hrew, hrew,
          pderiv_sum Finset.univ i fun a _ =>
            (((hcoeff_reg a b).atPt.mul (hJ1 a).atPt).differentiableAt (by simp)),
          pderiv_sum Finset.univ i fun a _ =>
            (((hcoeff_reg a b).atPt.mul (hJ2 a).atPt).differentiableAt (by simp))]
        exact Finset.sum_congr rfl fun a _ => (hterm a).2.1 i
      · rw [hrew, hrew]
        have hs : ∀ {J' : Vec 3 → Vec 3}, (∀ a, Reg (fun y => J' y a) x) →
            (fun y => pderiv j (fun z => ∑ a : Fin 3, (volDensity g z * invMetric g z a b) * J' z a) y) =ᶠ[𝓝 x]
            fun y => ∑ a : Fin 3, pderiv j (fun z => (volDensity g z * invMetric g z a b) * J' z a) y :=
          fun {J'} hJr => by
            have hall : ∀ᶠ y in 𝓝 x, ∀ a : Fin 3,
                ContDiffAt ℝ ∞ (fun z => (volDensity g z * invMetric g z a b) * J' z a) y := by
              rw [Filter.eventually_all]
              intro a
              filter_upwards [hcoeff_reg a b, hJr a] with y hcy hjy
              exact hcy.mul hjy
            filter_upwards [hall] with y hy
            exact pderiv_sum Finset.univ j fun a _ => (hy a).differentiableAt (by simp)
        rw [pderiv_congr i (hs hJ1), pderiv_congr i (hs hJ2),
          pderiv_sum Finset.univ i fun a _ =>
            (pderiv_contDiffAt j ((hcoeff_reg a b).atPt.mul (hJ1 a).atPt)).differentiableAt (by simp),
          pderiv_sum Finset.univ i fun a _ =>
            (pderiv_contDiffAt j ((hcoeff_reg a b).atPt.mul (hJ2 a).atPt)).differentiableAt (by simp)]
        exact Finset.sum_congr rfl fun a _ => (hterm a).2.2 i j
  rw [augRightInvH_eq_diffOp2, augRightInvH_eq_diffOp2]
  have happ : (augLeftInvH g K rows).adj.apply (einsteinInputWeight g ρ₁ J₁) x =
      (augLeftInvH g K rows).adj.apply (einsteinInputWeight g ρ₂ J₂) x := by
    funext p
    unfold DiffOp2.apply
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [(hwt_eq u).1, (hwt_eq u).2.1, (hwt_eq u).2.2]
  unfold scalarMetricWeight
  funext a b
  simp only [happ]

theorem augRightInvK_congr_jet3 {g K : Vec 3 → SMat 3} (rows : Fin 10 → Fin 60)
    {ρ₁ ρ₂ : Vec 3 → ℝ} {J₁ J₂ : Vec 3 → Vec 3} {x : Vec 3}
    (hgx : IsMetricAt g x)
    (h1 : Reg (fun y => (ρ₁ y, J₁ y)) x) (h2 : Reg (fun y => (ρ₂ y, J₂ y)) x)
    (hjet : jet 3 (fun y => (ρ₁ y, J₁ y)) x = jet 3 (fun y => (ρ₂ y, J₂ y)) x) :
    (augRightInv g K rows ρ₁ J₁ x).2 = (augRightInv g K rows ρ₂ J₂ x).2 := by
  have hjet2 : jet 2 (fun y => (ρ₁ y, J₁ y)) x = jet 2 (fun y => (ρ₂ y, J₂ y)) x := by
    have := congrArg (truncateTower (by omega : 2 ≤ 3)) hjet
    rwa [truncate_jet, truncate_jet] at this
  have hρ1 : Reg ρ₁ x := h1.mono fun _ hy => hy.fst
  have hρ2 : Reg ρ₂ x := h2.mono fun _ hy => hy.fst
  have hJ1 : ∀ a, Reg (fun y => J₁ y a) x := fun a => h1.mono fun _ hy => contDiffAt_pi.mp hy.snd a
  have hJ2 : ∀ a, Reg (fun y => J₂ y a) x := fun a => h2.mono fun _ hy => contDiffAt_pi.mp hy.snd a
  have h0 : (ρ₁ x, J₁ x) = (ρ₂ x, J₂ x) := by
    have := congrArg (jetVal0 2) hjet2; rwa [jetVal0_jet, jetVal0_jet] at this
  have hρ0 : ρ₁ x = ρ₂ x := congrArg Prod.fst h0
  have hJ0 : ∀ a, J₁ x a = J₂ x a := fun a => congrFun (congrArg Prod.snd h0) a
  have hd1 : ∀ i, pderiv i (fun y => (ρ₁ y, J₁ y)) x = pderiv i (fun y => (ρ₂ y, J₂ y)) x := fun i => by
    have := congrArg (jetVal1 2 (by omega) i) hjet2; rwa [jetVal1_jet, jetVal1_jet] at this
  have hρd1 : ∀ i, pderiv i ρ₁ x = pderiv i ρ₂ x := fun i => by
    have h := congrArg Prod.fst (hd1 i)
    rwa [← pderiv_fst_local i (h1.atPt.differentiableAt (by simp)),
      ← pderiv_fst_local i (h2.atPt.differentiableAt (by simp))] at h
  have hJd1 : ∀ i a, pderiv i (fun y => J₁ y a) x = pderiv i (fun y => J₂ y a) x := fun i a => by
    have h := congrFun (congrArg Prod.snd (hd1 i)) a
    rw [← pderiv_snd_local i (h1.atPt.differentiableAt (by simp)),
      ← pderiv_snd_local i (h2.atPt.differentiableAt (by simp)),
      ← pderiv_pi_apply i a (h1.atPt.snd.differentiableAt (by simp)),
      ← pderiv_pi_apply i a (h2.atPt.snd.differentiableAt (by simp))] at h
    exact h
  have hd2 : ∀ i j, pderiv i (pderiv j (fun y => (ρ₁ y, J₁ y))) x =
      pderiv i (pderiv j (fun y => (ρ₂ y, J₂ y))) x := fun i j => by
    have := congrArg (jetVal2 2 le_rfl i j) hjet2
    rwa [jetVal2_jet 2 le_rfl i j h1.atPt, jetVal2_jet 2 le_rfl i j h2.atPt] at this
  have hρd2 : ∀ i j, pderiv i (pderiv j ρ₁) x = pderiv i (pderiv j ρ₂) x := fun i j => by
    have h := congrArg Prod.fst (hd2 i j)
    have hlift : ∀ {ρ' : Vec 3 → ℝ} {J' : Vec 3 → Vec 3}, Reg (fun y => (ρ' y, J' y)) x →
        (pderiv i (pderiv j (fun y => (ρ' y, J' y))) x).1 = pderiv i (pderiv j ρ') x := fun hreg => by
      rw [← pderiv_fst_local i ((pderiv_contDiffAt j hreg.atPt).differentiableAt (by simp))]
      refine pderiv_congr i ?_
      filter_upwards [hreg] with y hy
      exact (pderiv_fst_local j (hy.differentiableAt (by simp))).symm
    rwa [hlift h1, hlift h2] at h
  have hJd2 : ∀ i j a, pderiv i (pderiv j (fun y => J₁ y a)) x =
      pderiv i (pderiv j (fun y => J₂ y a)) x := fun i j a => by
    have h := congrFun (congrArg Prod.snd (hd2 i j)) a
    have hlift : ∀ {ρ' : Vec 3 → ℝ} {J' : Vec 3 → Vec 3}, Reg (fun y => (ρ' y, J' y)) x →
        (pderiv i (pderiv j (fun y => (ρ' y, J' y))) x).2 a = pderiv i (pderiv j (fun y => J' y a)) x :=
      fun hreg => by
        rw [← pderiv_snd_local i ((pderiv_contDiffAt j hreg.atPt).differentiableAt (by simp)),
          ← pderiv_pi_apply i a ((pderiv_contDiffAt j hreg.atPt).snd.differentiableAt (by simp))]
        refine pderiv_congr i ?_
        filter_upwards [hreg] with y hy
        rw [← pderiv_snd_local j (hy.differentiableAt (by simp)),
          ← pderiv_pi_apply j a (hy.snd.differentiableAt (by simp))]
    rwa [hlift h1, hlift h2] at h
  have hd3 : ∀ i j l, pderiv i (pderiv j (pderiv l (fun y => (ρ₁ y, J₁ y)))) x =
      pderiv i (pderiv j (pderiv l (fun y => (ρ₂ y, J₂ y)))) x := fun i j l => by
    have := congrArg (DiffOp3.jetVal3 3 le_rfl i j l) hjet
    rwa [DiffOp3.jetVal3_jet 3 le_rfl i j l h1, DiffOp3.jetVal3_jet 3 le_rfl i j l h2] at this
  have hρd3 : ∀ i j l, pderiv i (pderiv j (pderiv l ρ₁)) x =
      pderiv i (pderiv j (pderiv l ρ₂)) x := fun i j l => by
    have h := congrArg Prod.fst (hd3 i j l)
    have hlift : ∀ {ρ' : Vec 3 → ℝ} {J' : Vec 3 → Vec 3}, Reg (fun y => (ρ' y, J' y)) x →
        (pderiv i (pderiv j (pderiv l (fun y => (ρ' y, J' y)))) x).1 =
          pderiv i (pderiv j (pderiv l ρ')) x := fun hreg => by
      rw [← pderiv_fst_local i ((pderiv_contDiffAt j (pderiv_contDiffAt l hreg.atPt)).differentiableAt (by simp))]
      refine pderiv_congr i ?_
      filter_upwards [eventually_eventually_nhds.mpr hreg] with y hy
      rw [← pderiv_fst_local j ((pderiv_contDiffAt l hy.self_of_nhds).differentiableAt (by simp))]
      refine pderiv_congr j ?_
      filter_upwards [hy] with z hz
      exact (pderiv_fst_local l (hz.differentiableAt (by simp))).symm
    rwa [hlift h1, hlift h2] at h
  have hJd3 : ∀ i j l a, pderiv i (pderiv j (pderiv l (fun y => J₁ y a))) x =
      pderiv i (pderiv j (pderiv l (fun y => J₂ y a))) x := fun i j l a => by
    have h := congrFun (congrArg Prod.snd (hd3 i j l)) a
    have hlift : ∀ {ρ' : Vec 3 → ℝ} {J' : Vec 3 → Vec 3}, Reg (fun y => (ρ' y, J' y)) x →
        (pderiv i (pderiv j (pderiv l (fun y => (ρ' y, J' y)))) x).2 a =
          pderiv i (pderiv j (pderiv l (fun y => J' y a))) x := fun hreg => by
      rw [← pderiv_snd_local i ((pderiv_contDiffAt j (pderiv_contDiffAt l hreg.atPt)).differentiableAt (by simp)),
        ← pderiv_pi_apply i a ((pderiv_contDiffAt j (pderiv_contDiffAt l hreg.atPt)).snd.differentiableAt (by simp))]
      refine pderiv_congr i ?_
      filter_upwards [eventually_eventually_nhds.mpr hreg] with y hy
      rw [← pderiv_snd_local j ((pderiv_contDiffAt l hy.self_of_nhds).differentiableAt (by simp)),
        ← pderiv_pi_apply j a ((pderiv_contDiffAt l hy.self_of_nhds).snd.differentiableAt (by simp))]
      refine pderiv_congr j ?_
      filter_upwards [hy] with z hz
      rw [← pderiv_snd_local l (hz.differentiableAt (by simp)),
        ← pderiv_pi_apply l a (hz.snd.differentiableAt (by simp))]
    rwa [hlift h1, hlift h2] at h
  have hvol_reg : Reg (volDensity g) x := by
    filter_upwards [hgx.eventually] with y hgy; exact volDensity_contDiffAt hgy
  have hcoeff_reg : ∀ a b, Reg (fun y => volDensity g y * invMetric g y a b) x := fun a b => by
    filter_upwards [hgx.eventually] with y hgy
    exact (volDensity_contDiffAt hgy).mul
      (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hgy) a) b)
  have hwt_eq : ∀ u : ENYIdx 3,
      (einsteinInputWeight g ρ₁ J₁ x u = einsteinInputWeight g ρ₂ J₂ x u) ∧
      (∀ i, pderiv i (fun y => einsteinInputWeight g ρ₁ J₁ y u) x =
        pderiv i (fun y => einsteinInputWeight g ρ₂ J₂ y u) x) ∧
      (∀ i j, pderiv i (fun y => pderiv j (fun z => einsteinInputWeight g ρ₁ J₁ z u) y) x =
        pderiv i (fun y => pderiv j (fun z => einsteinInputWeight g ρ₂ J₂ z u) y) x) ∧
      (∀ i j l, pderiv i (fun y => pderiv j (fun z =>
          pderiv l (fun w => einsteinInputWeight g ρ₁ J₁ w u) z) y) x =
        pderiv i (fun y => pderiv j (fun z =>
          pderiv l (fun w => einsteinInputWeight g ρ₂ J₂ w u) z) y) x) := fun u => by
    cases u with
    | inl v =>
      cases v
      have h2' := mul_pderiv2_congr hvol_reg hρ1 hρ2 hρ0 hρd1 hρd2
      exact ⟨h2'.1, h2'.2.1, h2'.2.2,
        fun i j l => mul_pderiv3_congr hvol_reg hρ1 hρ2 hρ0 hρd1 hρd2 hρd3 i j l⟩
    | inr b =>
      have hrew : ∀ {ρ' : Vec 3 → ℝ} {J' : Vec 3 → Vec 3},
          (fun y => einsteinInputWeight g ρ' J' y (Sum.inr b)) =
          fun y => ∑ a : Fin 3, (volDensity g y * invMetric g y a b) * J' y a := fun {ρ' J'} => by
        funext y; simp only [einsteinInputWeight, Finset.mul_sum, mul_assoc]
      have hrew_pt : ∀ {ρ' : Vec 3 → ℝ} {J' : Vec 3 → Vec 3},
          einsteinInputWeight g ρ' J' x (Sum.inr b) =
          ∑ a : Fin 3, (volDensity g x * invMetric g x a b) * J' x a := fun {ρ' J'} =>
        congrFun (hrew (ρ' := ρ') (J' := J')) x
      have hterm := fun a => mul_pderiv2_congr (hcoeff_reg a b) (hJ1 a) (hJ2 a)
        (hJ0 a) (fun i => hJd1 i a) (fun i j => hJd2 i j a)
      refine ⟨?_, fun i => ?_, fun i j => ?_, fun i j l => ?_⟩
      · rw [hrew_pt, hrew_pt]
        exact Finset.sum_congr rfl fun a _ => (hterm a).1
      · rw [hrew, hrew,
          pderiv_sum Finset.univ i fun a _ =>
            (((hcoeff_reg a b).atPt.mul (hJ1 a).atPt).differentiableAt (by simp)),
          pderiv_sum Finset.univ i fun a _ =>
            (((hcoeff_reg a b).atPt.mul (hJ2 a).atPt).differentiableAt (by simp))]
        exact Finset.sum_congr rfl fun a _ => (hterm a).2.1 i
      · rw [hrew, hrew]
        have hs : ∀ {J' : Vec 3 → Vec 3}, (∀ a, Reg (fun y => J' y a) x) →
            (fun y => pderiv j (fun z => ∑ a : Fin 3, (volDensity g z * invMetric g z a b) * J' z a) y) =ᶠ[𝓝 x]
            fun y => ∑ a : Fin 3, pderiv j (fun z => (volDensity g z * invMetric g z a b) * J' z a) y :=
          fun {J'} hJr => by
            have hall : ∀ᶠ y in 𝓝 x, ∀ a : Fin 3,
                ContDiffAt ℝ ∞ (fun z => (volDensity g z * invMetric g z a b) * J' z a) y := by
              rw [Filter.eventually_all]
              intro a
              filter_upwards [hcoeff_reg a b, hJr a] with y hcy hjy
              exact hcy.mul hjy
            filter_upwards [hall] with y hy
            exact pderiv_sum Finset.univ j fun a _ => (hy a).differentiableAt (by simp)
        rw [pderiv_congr i (hs hJ1), pderiv_congr i (hs hJ2),
          pderiv_sum Finset.univ i fun a _ =>
            (pderiv_contDiffAt j ((hcoeff_reg a b).atPt.mul (hJ1 a).atPt)).differentiableAt (by simp),
          pderiv_sum Finset.univ i fun a _ =>
            (pderiv_contDiffAt j ((hcoeff_reg a b).atPt.mul (hJ2 a).atPt)).differentiableAt (by simp)]
        exact Finset.sum_congr rfl fun a _ => (hterm a).2.2 i j
      · rw [hrew, hrew]
        have hs2 : ∀ {J' : Vec 3 → Vec 3}, (∀ a, Reg (fun y => J' y a) x) →
            (fun y => pderiv j (fun z => pderiv l (fun w =>
              ∑ a : Fin 3, (volDensity g w * invMetric g w a b) * J' w a) z) y) =ᶠ[𝓝 x]
            fun y => ∑ a : Fin 3, pderiv j (fun z => pderiv l (fun w =>
              (volDensity g w * invMetric g w a b) * J' w a) z) y := fun {J'} hJr => by
          have hall : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, ∀ a : Fin 3,
              ContDiffAt ℝ ∞ (fun w => (volDensity g w * invMetric g w a b) * J' w a) z := by
            refine eventually_eventually_nhds.mpr ?_
            rw [Filter.eventually_all]
            intro a
            filter_upwards [hcoeff_reg a b, hJr a] with z hcz hjz
            exact hcz.mul hjz
          filter_upwards [hall] with y hy
          have hl : (fun z => pderiv l (fun w =>
              ∑ a : Fin 3, (volDensity g w * invMetric g w a b) * J' w a) z) =ᶠ[𝓝 y]
              fun z => ∑ a : Fin 3, pderiv l (fun w => (volDensity g w * invMetric g w a b) * J' w a) z := by
            filter_upwards [hy] with z hz
            exact pderiv_sum Finset.univ l fun a _ => (hz a).differentiableAt (by simp)
          rw [pderiv_congr j hl,
            pderiv_sum Finset.univ j fun a _ =>
              (pderiv_contDiffAt l (hy.self_of_nhds a)).differentiableAt (by simp)]
        rw [pderiv_congr i (hs2 hJ1), pderiv_congr i (hs2 hJ2),
          pderiv_sum Finset.univ i fun a _ =>
            (pderiv_contDiffAt j (pderiv_contDiffAt l ((hcoeff_reg a b).atPt.mul (hJ1 a).atPt))).differentiableAt (by simp),
          pderiv_sum Finset.univ i fun a _ =>
            (pderiv_contDiffAt j (pderiv_contDiffAt l ((hcoeff_reg a b).atPt.mul (hJ2 a).atPt))).differentiableAt (by simp)]
        exact Finset.sum_congr rfl fun a _ =>
          mul_pderiv3_congr (hcoeff_reg a b) (hJ1 a) (hJ2 a)
            (hJ0 a) (fun m => hJd1 m a) (fun m n => hJd2 m n a) (fun m n r => hJd3 m n r a) i j l
  have happ : (augLeftInv g K rows).adj.apply (einsteinInputWeight g ρ₁ J₁) x =
      (augLeftInv g K rows).adj.apply (einsteinInputWeight g ρ₂ J₂) x := by
    funext e
    unfold DiffOp3.apply
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [(hwt_eq u).1, (hwt_eq u).2.1, (hwt_eq u).2.2.1, (hwt_eq u).2.2.2]
  unfold augRightInv scalarMetricWeight
  funext a b
  simp only [happ]

theorem augRightInv_solves {U : Set (Vec 3)} (hU : IsOpen U) {g K : Vec 3 → SMat 3}
    (rows : Fin 10 → Fin 60) {ρ : Vec 3 → ℝ} {J : Vec 3 → Vec 3}
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x))
    (haug : ∀ x ∈ U, AugNoKIDJet g K rows x)
    (hρ : ∀ x ∈ U, ContDiffAt ℝ ∞ ρ x) (hJ : ∀ x ∈ U, ContDiffAt ℝ ∞ J x) :
    ∀ x ∈ U, linEinstein g K (fun y => (augRightInv g K rows ρ J y).1)
      (fun y => (augRightInv g K rows ρ J y).2) x = (ρ x, J x) := by
  let h : Vec 3 → SMat 3 := fun y => (augRightInv g K rows ρ J y).1
  let k : Vec 3 → SMat 3 := fun y => (augRightInv g K rows ρ J y).2
  have hK_cd_U : ∀ x ∈ U, ContDiffAt ℝ ∞ K x := fun x hx => (hK x hx).1
  have hh_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ h x := fun x hx =>
    (augRightInv_contDiffAt rows hg hK_cd_U haug hx (hρ x hx) (hJ x hx)).fst
  have hk_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ k x := fun x hx =>
    (augRightInv_contDiffAt rows hg hK_cd_U haug hx (hρ x hx) (hJ x hx)).snd
  have hh_sym : ∀ x, IsSymm (h x) := fun x => (augRightInv_symm g K rows ρ J x).1
  have hk_sym : ∀ x, IsSymm (k x) := fun x => (augRightInv_symm g K rows ρ J x).2

  have hweak : ∀ (N : Vec 3 → ℝ) (Y : Vec 3 → Vec 3),
      ContDiff ℝ ∞ N → ContDiff ℝ ∞ Y →
      HasCompactSupport N → HasCompactSupport Y →
      tsupport N ⊆ U → tsupport Y ⊆ U →
      ∫ x : Vec 3, ((linHamiltonian g K h k x - ρ x) * N x +
        innerVec g (linMomentum g K h k x - J x) (Y x) x) * volDensity g x = 0 := by
    intro N Y hN_cd hY_cd hN_cs hY_cs hN_supp hY_supp
    let C : Set (Vec 3) := tsupport N ∪ tsupport Y
    have hC_comp : IsCompact C := hN_cs.union hY_cs
    have hC_sub : C ⊆ U := Set.union_subset hN_supp hY_supp

    let W : Vec 3 → Fin 3 → ℝ := fun y a =>
      volDensity g y * ∑ j : Fin 3, invMetric g y a j * einsteinFlux g K h k N Y y j
    have hW_near0 : ∀ x ∉ C, W =ᶠ[𝓝 x] fun _ _ => (0 : ℝ) := fun x hnot => by
      have hN0 : N =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport N).isOpen_compl.mem_nhds fun hm => hnot (Or.inl hm)] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hY0 : Y =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport Y).isOpen_compl.mem_nhds fun hm => hnot (Or.inr hm)] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      filter_upwards [eventually_eventually_nhds.mpr hN0, eventually_eventually_nhds.mpr hY0] with y hyN hyY
      funext a
      have hdN0 : ∀ c, pderiv c N y = 0 := fun c => by
        rw [pderiv_congr c hyN]; exact pderiv_const c (0 : ℝ) y
      have hfl0 : ∀ j, einsteinFlux g K h k N Y y j = 0 := fun j => by
        unfold einsteinFlux scalarFlux
        simp [hyN.self_of_nhds, hyY.self_of_nhds, hdN0]
      simp [W, hfl0]
    have hW_cd : ∀ a : Fin 3, ContDiff ℝ ∞ (fun y => W y a) := fun a => by
      rw [contDiff_iff_contDiffAt]; intro x
      by_cases hx : x ∈ U
      · have hgx := hg x hx; have hKx := (hK x hx).1; have hinv := invMetric_contDiffAt hgx
        have hdh : ∀ c p q, ContDiffAt ℝ ∞ (fun y => covDerivMat g h y c p q) x :=
          fun c p q => covDerivMat_contDiffAt hgx (hh_cd x hx) c p q
        have htr : ∀ (T : Vec 3 → SMat 3), ContDiffAt ℝ ∞ T x → ContDiffAt ℝ ∞ (traceMat g T) x := fun T hT =>
          ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv p) q).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hT p) q)
        have hVKY : ∀ l, ContDiffAt ℝ ∞ (fun y => ∑ j, ∑ r, invMetric g y j r * (K y l j * Y y r)) x := fun l =>
          ContDiffAt.sum fun j _ => ContDiffAt.sum fun r _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv j) r).mul
              ((contDiffAt_pi.mp (contDiffAt_pi.mp hKx l) j).mul (contDiffAt_pi.mp hY_cd.contDiffAt r))
        have hEF : ∀ j, ContDiffAt ℝ ∞ (fun y => einsteinFlux g K h k N Y y j) x := fun j => by
          unfold einsteinFlux scalarFlux innerMat
          exact ((((((ContDiffAt.sum fun c _ => ContDiffAt.sum fun l _ =>
              (contDiffAt_pi.mp (contDiffAt_pi.mp hinv c) l).mul
                (((hdh c j l).mul hN_cd.contDiffAt).sub
                  ((contDiffAt_pi.mp (contDiffAt_pi.mp (hh_cd x hx) j) l).mul
                    (pderiv_contDiffAt c hN_cd.contDiffAt)))).sub
            (ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
              (contDiffAt_pi.mp (contDiffAt_pi.mp hinv p) q).mul
                (((hdh j p q).mul hN_cd.contDiffAt).sub
                  ((contDiffAt_pi.mp (contDiffAt_pi.mp (hh_cd x hx) p) q).mul
                    (pderiv_contDiffAt j hN_cd.contDiffAt))))).add
            (contDiffAt_const.mul (ContDiffAt.sum fun l _ => ContDiffAt.sum fun r _ =>
              (contDiffAt_pi.mp (contDiffAt_pi.mp hinv l) r).mul
                ((contDiffAt_pi.mp (contDiffAt_pi.mp (hk_cd x hx) j) l).mul
                  (contDiffAt_pi.mp hY_cd.contDiffAt r))))).sub
            (contDiffAt_const.mul ((htr k (hk_cd x hx)).mul (contDiffAt_pi.mp hY_cd.contDiffAt j)))).sub
            (contDiffAt_const.mul (ContDiffAt.sum fun m _ => ContDiffAt.sum fun l _ =>
              (contDiffAt_pi.mp (contDiffAt_pi.mp hinv m) l).mul
                ((contDiffAt_pi.mp (contDiffAt_pi.mp (hh_cd x hx) j) m).mul (hVKY l))))).add
            ((htr h (hh_cd x hx)).mul (hVKY j))).add
            ((ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ => ContDiffAt.sum fun c _ =>
              ContDiffAt.sum fun d _ =>
                (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv p) c).mul
                  (contDiffAt_pi.mp (contDiffAt_pi.mp hinv q) d)).mul
                  (contDiffAt_pi.mp (contDiffAt_pi.mp (hh_cd x hx) p) q)).mul
                  (contDiffAt_pi.mp (contDiffAt_pi.mp hKx c) d)).mul
              (contDiffAt_pi.mp hY_cd.contDiffAt j))
        exact (volDensity_contDiffAt hgx).mul (ContDiffAt.sum fun j _ =>
          (contDiffAt_pi.mp (contDiffAt_pi.mp hinv a) j).mul (hEF j))
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          ((hW_near0 x fun hm => hx (hC_sub hm)).mono fun y hy => congrFun hy a)
    have hW_cs : ∀ a : Fin 3, HasCompactSupport (fun y => W y a) := fun a =>
      HasCompactSupport.of_support_subset_isCompact hC_comp fun y hy => by
        by_contra hnot; exact hy (congrFun (hW_near0 y hnot).self_of_nhds a)

    have hflat_near0 : ∀ x ∉ C, einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y) =ᶠ[𝓝 x] 0 :=
      fun x hnot => by
        have hN0 : N =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport N).isOpen_compl.mem_nhds fun hm => hnot (Or.inl hm)] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hY0 : Y =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport Y).isOpen_compl.mem_nhds fun hm => hnot (Or.inr hm)] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        filter_upwards [eventually_eventually_nhds.mpr hN0, eventually_eventually_nhds.mpr hY0] with y hyN hyY
        have hdN : ∀ a, pderiv a N =ᶠ[𝓝 y] 0 := fun a => by
          filter_upwards [eventually_eventually_nhds.mpr hyN] with z hz
          rw [pderiv_congr a hz]; exact pderiv_const a (0 : ℝ) z
        have hhess0 : ∀ a b, hessian g N y a b = 0 := fun a b => by
          unfold hessian covDerivVec
          have h1 : pderiv a (fun z => pderiv b N z) y = 0 := by
            rw [pderiv_congr a (hdN b)]; exact pderiv_const a (0 : ℝ) y
          rw [h1]; simp [fun l => (hdN l).self_of_nhds]
        have hnabY0 : ∀ a b, covDerivVec g Y y a b = 0 := fun a b => by
          unfold covDerivVec
          have h1 : pderiv a (fun z => Y z b) y = 0 := by
            rw [pderiv_congr a (hyY.mono fun z hz => congrFun hz b)]; exact pderiv_const a (0 : ℝ) y
          rw [h1]; simp [hyY.self_of_nhds]
        funext e
        cases e with
        | inl p =>
          unfold einsteinFlat adjEinsteinH adjScalar laplacian lieDerivMat divCovec divYK
          simp [hhess0, hnabY0, hyN.self_of_nhds, hyY.self_of_nhds]
        | inr p =>
          unfold einsteinFlat adjEinsteinK lieDerivMetric divCovec
          simp [hnabY0, hyN.self_of_nhds]
    have hflat_cd : ContDiff ℝ ∞ (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) := by
      rw [contDiff_iff_contDiffAt]; intro x
      by_cases hx : x ∈ U
      · exact einsteinFlat_adj_contDiffAt (hg x hx) (hK x hx).1 hN_cd.contDiffAt hY_cd.contDiffAt
      · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq (hflat_near0 x fun hm => hx (hC_sub hm))
    have hflat_cs : HasCompactSupport (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) :=
      HasCompactSupport.of_support_subset_isCompact hC_comp fun x hx => by
        by_contra hnot; exact hx (hflat_near0 x hnot).self_of_nhds
    have hflat_supp : tsupport (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) ⊆ U :=
      (closure_minimal (fun x hx => by by_contra hnot; exact hx (hflat_near0 x hnot).self_of_nhds)
        hC_comp.isClosed).trans hC_sub

    have hin_cd_U : ∀ x ∈ U, ContDiffAt ℝ ∞ (einsteinInputWeight g ρ J) x := fun x hx => by
      refine contDiffAt_pi.mpr fun u => ?_
      cases u with
      | inl v => cases v; exact (volDensity_contDiffAt (hg x hx)).mul (hρ x hx)
      | inr b =>
        exact (volDensity_contDiffAt (hg x hx)).mul
          (ContDiffAt.sum fun a _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt (hg x hx)) a) b).mul
              (contDiffAt_pi.mp (hJ x hx) a))
    have hadj_int := DiffOp3.adj_integral_on hU (augLeftInv_smoothOn rows hg hK_cd_U haug)
      hflat_cd hflat_cs hflat_supp hin_cd_U
    have hRHS_pt : (fun x => ∑ u : ENYIdx 3,
        (augLeftInv g K rows).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x u *
          einsteinInputWeight g ρ J x u) =
        fun x => (ρ x * N x + innerVec g (J x) (Y x) x) * volDensity g x := by
      funext x
      by_cases hx : x ∈ U
      · simp_rw [augLeftInv_apply hU rows hg hK hx (haug x hx)
          (Eventually.of_forall fun _ => hN_cd.contDiffAt)
          (Eventually.of_forall fun _ => hY_cd.contDiffAt)]
        simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, einsteinInputWeight]
        unfold innerVec
        have hsum : ∑ b : Fin 3, Y x b * (volDensity g x * ∑ a : Fin 3, invMetric g x a b * J x a) =
            (∑ a : Fin 3, ∑ b : Fin 3, invMetric g x a b * J x a * Y x b) * volDensity g x := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hsum]; ring
      · have hnot : x ∉ C := fun hm => hx (hC_sub hm)
        have hN0 : N x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hnot (Or.inl hm)
        have hY0 : Y x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hnot (Or.inr hm)
        have happ0 := (augLeftInv g K rows).apply_eq_zero_of_eventuallyEq_zero (hflat_near0 x hnot)
        simp [happ0, hN0, hY0, innerVec]
    have hLHS_pt : (fun x => ∑ e : EAdjIdx 3,
        einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y) x e *
          (augLeftInv g K rows).adj.apply (einsteinInputWeight g ρ J) x e) =
        fun x => (innerMat g (h x) (adjEinsteinH g K N Y x) x +
          innerMat g (k x) (adjEinsteinK g K N Y x) x) * volDensity g x := by
      funext x
      by_cases hx : x ∈ U
      · have hgx := hg x hx
        have hKs_ev : ∀ᶠ y in 𝓝 x, IsSymm (K y) :=
          Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => (hK y hy).2
        have hH_sym := adjEinsteinH_symm (Y := Y) hgx hKs_ev hN_cd.contDiffAt
        have hK_sym := adjEinsteinK_symm (N := N) (Y := Y) hgx (hK x hx).2
        rw [add_mul]
        dsimp only [h, k, augRightInv]
        rw [innerMat_scalarMetricWeight hgx hH_sym, innerMat_scalarMetricWeight hgx hK_sym]
        simp only [Fintype.sum_sum_type, einsteinFlat]
        exact congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun p _ => mul_comm _ _)
          (Finset.sum_congr rfl fun p _ => mul_comm _ _)
      · have hnot : x ∉ C := fun hm => hx (hC_sub hm)
        have hf0 := (hflat_near0 x hnot).self_of_nhds
        have hAH0 : adjEinsteinH g K N Y x = 0 := funext fun a => funext fun b => congrFun hf0 (Sum.inl (a, b))
        have hAK0 : adjEinsteinK g K N Y x = 0 := funext fun a => funext fun b => congrFun hf0 (Sum.inr (a, b))
        simp [hf0, hAH0, hAK0, innerMat]

    have hgreen_pt : (fun x =>
        ((linHamiltonian g K h k x * N x + innerVec g (linMomentum g K h k x) (Y x) x) * volDensity g x) -
        ((innerMat g (h x) (adjEinsteinH g K N Y x) x +
          innerMat g (k x) (adjEinsteinK g K N Y x) x) * volDensity g x)) =
        fun x => ∑ a : Fin 3, pderiv a (fun y => W y a) x := by
      funext x
      by_cases hx : x ∈ U
      · have hgx := hg x hx
        have hKs_ev : ∀ᶠ y in 𝓝 x, IsSymm (K y) :=
          Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => (hK y hy).2
        have hgr := einstein_green hgx (hK x hx).1 hKs_ev (hh_cd x hx) (Eventually.of_forall hh_sym)
          (hk_cd x hx) (Eventually.of_forall hk_sym) hN_cd.contDiffAt hY_cd.contDiffAt
        have hinv := invMetric_contDiffAt hgx
        have hKx := (hK x hx).1
        have hdh : ∀ c p q, ContDiffAt ℝ ∞ (fun y => covDerivMat g h y c p q) x :=
          fun c p q => covDerivMat_contDiffAt hgx (hh_cd x hx) c p q
        have htr : ∀ (T : Vec 3 → SMat 3), ContDiffAt ℝ ∞ T x → ContDiffAt ℝ ∞ (traceMat g T) x := fun T hT =>
          ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv p) q).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hT p) q)
        have hVKY : ∀ l, ContDiffAt ℝ ∞ (fun y => ∑ j, ∑ r, invMetric g y j r * (K y l j * Y y r)) x := fun l =>
          ContDiffAt.sum fun j _ => ContDiffAt.sum fun r _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv j) r).mul
              ((contDiffAt_pi.mp (contDiffAt_pi.mp hKx l) j).mul (contDiffAt_pi.mp hY_cd.contDiffAt r))
        have hflux_cd_at : ContDiffAt ℝ ∞ (einsteinFlux g K h k N Y) x := by
          refine contDiffAt_pi.mpr fun j => ?_
          unfold einsteinFlux scalarFlux innerMat
          exact ((((((ContDiffAt.sum fun c _ => ContDiffAt.sum fun l _ =>
              (contDiffAt_pi.mp (contDiffAt_pi.mp hinv c) l).mul
                (((hdh c j l).mul hN_cd.contDiffAt).sub
                  ((contDiffAt_pi.mp (contDiffAt_pi.mp (hh_cd x hx) j) l).mul
                    (pderiv_contDiffAt c hN_cd.contDiffAt)))).sub
            (ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
              (contDiffAt_pi.mp (contDiffAt_pi.mp hinv p) q).mul
                (((hdh j p q).mul hN_cd.contDiffAt).sub
                  ((contDiffAt_pi.mp (contDiffAt_pi.mp (hh_cd x hx) p) q).mul
                    (pderiv_contDiffAt j hN_cd.contDiffAt))))).add
            (contDiffAt_const.mul (ContDiffAt.sum fun l _ => ContDiffAt.sum fun r _ =>
              (contDiffAt_pi.mp (contDiffAt_pi.mp hinv l) r).mul
                ((contDiffAt_pi.mp (contDiffAt_pi.mp (hk_cd x hx) j) l).mul
                  (contDiffAt_pi.mp hY_cd.contDiffAt r))))).sub
            (contDiffAt_const.mul ((htr k (hk_cd x hx)).mul (contDiffAt_pi.mp hY_cd.contDiffAt j)))).sub
            (contDiffAt_const.mul (ContDiffAt.sum fun m _ => ContDiffAt.sum fun l _ =>
              (contDiffAt_pi.mp (contDiffAt_pi.mp hinv m) l).mul
                ((contDiffAt_pi.mp (contDiffAt_pi.mp (hh_cd x hx) j) m).mul (hVKY l))))).add
            ((htr h (hh_cd x hx)).mul (hVKY j))).add
            ((ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ => ContDiffAt.sum fun c _ =>
              ContDiffAt.sum fun d _ =>
                (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv p) c).mul
                  (contDiffAt_pi.mp (contDiffAt_pi.mp hinv q) d)).mul
                  (contDiffAt_pi.mp (contDiffAt_pi.mp (hh_cd x hx) p) q)).mul
                  (contDiffAt_pi.mp (contDiffAt_pi.mp hKx c) d)).mul
              (contDiffAt_pi.mp hY_cd.contDiffAt j))
        rw [← sub_mul, hgr, divCovec_mul_vol hgx (hflux_cd_at.differentiableAt (by simp))]
      · have hnot : x ∉ C := fun hm => hx (hC_sub hm)
        have hN0 : N x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hnot (Or.inl hm)
        have hY0 : Y x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hnot (Or.inr hm)
        have hf0 := (hflat_near0 x hnot).self_of_nhds
        have hAH0 : adjEinsteinH g K N Y x = 0 := funext fun a => funext fun b => congrFun hf0 (Sum.inl (a, b))
        have hAK0 : adjEinsteinK g K N Y x = 0 := funext fun a => funext fun b => congrFun hf0 (Sum.inr (a, b))
        have hW0 : ∀ a, pderiv a (fun y => W y a) x = 0 := fun a => by
          rw [pderiv_congr a ((hW_near0 x hnot).mono fun y hy => congrFun hy a), pderiv_const]
        simp [hN0, hY0, hAH0, hAK0, innerVec, innerMat, hW0]
    have hlin_cd_U : ∀ x ∈ U, ContDiffAt ℝ ∞ (linHamiltonian g K h k) x ∧
        ContDiffAt ℝ ∞ (linMomentum g K h k) x := fun x hx => by
      have hgx := hg x hx; have hKx := (hK x hx).1; have hinv := invMetric_contDiffAt hgx
      have hdh := covDerivMat_contDiffAt hgx (hh_cd x hx)
      have hdk := covDerivMat_contDiffAt hgx (hk_cd x hx)
      have hdK := covDerivMat_contDiffAt hgx hKx
      have hd2h : ∀ a b p q, ContDiffAt ℝ ∞ (fun y => covDeriv3 g (covDerivMat g h) y a b p q) x := fun a b p q => by
        unfold covDeriv3
        exact (pderiv_contDiffAt a (hdh b p q)).sub (ContDiffAt.sum fun m _ =>
          (((christoffel_contDiffAt hgx m a b).mul (hdh m p q)).add
            ((christoffel_contDiffAt hgx m a p).mul (hdh b m q))).add
            ((christoffel_contDiffAt hgx m a q).mul (hdh b p m)))
      constructor
      · unfold linHamiltonian linScalar innerMat matSquare traceMat
        have hK2 : ∀ i j, ContDiffAt ℝ ∞ (fun y => ∑ a, ∑ b, K y i a * invMetric g y a b * K y b j) x := fun i j =>
          ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
            ((contDiffAt_pi.mp (contDiffAt_pi.mp hKx i) a).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp hinv a) b)).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp hKx b) j)
        have htrK : ContDiffAt ℝ ∞ (fun y => ∑ i, ∑ j, invMetric g y i j * K y i j) x :=
          ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hKx i) j)
        exact (((((ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ContDiffAt.sum fun i _ =>
            ContDiffAt.sum fun j _ =>
              ((contDiffAt_pi.mp (contDiffAt_pi.mp hinv a) b).mul
                (contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j)).mul (hd2h a b i j)).neg.add
          (ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ContDiffAt.sum fun i _ =>
            ContDiffAt.sum fun j _ =>
              ((contDiffAt_pi.mp (contDiffAt_pi.mp hinv a) i).mul
                (contDiffAt_pi.mp (contDiffAt_pi.mp hinv b) j)).mul (hd2h a b i j))).sub
          (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.sum fun a _ =>
            ContDiffAt.sum fun b _ =>
              (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) a).mul
                (contDiffAt_pi.mp (contDiffAt_pi.mp hinv j) b)).mul
                (ricci_contDiffAt hgx i j)).mul (contDiffAt_pi.mp (contDiffAt_pi.mp (hh_cd x hx) a) b))).add
          (contDiffAt_const.mul (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
            ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
              (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) a).mul
                (contDiffAt_pi.mp (contDiffAt_pi.mp hinv j) b)).mul
                ((hK2 i j).sub (htrK.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hKx i) j)))).mul
                (contDiffAt_pi.mp (contDiffAt_pi.mp (hh_cd x hx) a) b)))).add
          (contDiffAt_const.mul (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
            ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
              (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) a).mul
                (contDiffAt_pi.mp (contDiffAt_pi.mp hinv j) b)).mul
                ((htrK.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hgx.contDiffAt i) j)).sub
                  (contDiffAt_pi.mp (contDiffAt_pi.mp hKx i) j))).mul
                (contDiffAt_pi.mp (contDiffAt_pi.mp (hk_cd x hx) a) b))))
      · refine contDiffAt_pi.mpr fun j => ?_
        unfold linMomentum
        exact (contDiffAt_const.mul ((ContDiffAt.sum fun i _ => ContDiffAt.sum fun a _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) a).mul (hdk a i j)).sub
          (ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv a) b).mul (hdk j a b)))).add
          (contDiffAt_const.mul (((((ContDiffAt.sum fun i _ => ContDiffAt.sum fun a _ =>
            ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
              (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) p).mul
                (contDiffAt_pi.mp (contDiffAt_pi.mp hinv a) q)).mul
                (contDiffAt_pi.mp (contDiffAt_pi.mp (hh_cd x hx) p) q)).mul (hdK a i j)).neg.sub
            (ContDiffAt.sum fun i _ => ContDiffAt.sum fun a _ => ContDiffAt.sum fun m _ =>
              ContDiffAt.sum fun l _ =>
                (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) a).mul
                  (contDiffAt_pi.mp (contDiffAt_pi.mp hinv m) l)).mul
                  (hdh a i m)).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hKx l) j))).add
            (contDiffAt_const.mul (ContDiffAt.sum fun m _ => ContDiffAt.sum fun a _ =>
              ContDiffAt.sum fun b _ => ContDiffAt.sum fun c _ =>
                (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv m) a).mul
                  (contDiffAt_pi.mp (contDiffAt_pi.mp hinv b) c)).mul
                  (hdh a b c)).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hKx m) j)))).add
            (contDiffAt_const.mul (ContDiffAt.sum fun i _ => ContDiffAt.sum fun a _ =>
              ContDiffAt.sum fun l _ => ContDiffAt.sum fun b _ =>
                (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) a).mul
                  (contDiffAt_pi.mp (contDiffAt_pi.mp hinv l) b)).mul
                  (contDiffAt_pi.mp (contDiffAt_pi.mp hKx a) b)).mul (hdh j i l)))).add
            (ContDiffAt.sum fun i _ => ContDiffAt.sum fun a _ => ContDiffAt.sum fun l _ =>
              ContDiffAt.sum fun b _ =>
                (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) a).mul
                  (contDiffAt_pi.mp (contDiffAt_pi.mp hinv l) b)).mul
                  (hdK j a b)).mul (contDiffAt_pi.mp (contDiffAt_pi.mp (hh_cd x hx) i) l))))
    have hint_lin : Integrable (fun x =>
        (linHamiltonian g K h k x * N x + innerVec g (linMomentum g K h k x) (Y x) x) * volDensity g x) volume := by
      have hcont : Continuous (fun x =>
          (linHamiltonian g K h k x * N x + innerVec g (linMomentum g K h k x) (Y x) x) * volDensity g x) := by
        refine continuous_iff_continuousAt.mpr fun x => ?_
        by_cases hx : x ∈ U
        · have hgx := hg x hx; have hinv := invMetric_contDiffAt hgx
          exact ((((hlin_cd_U x hx).1.mul hN_cd.contDiffAt).add
            (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
              ((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul
                (contDiffAt_pi.mp (hlin_cd_U x hx).2 i)).mul
                (contDiffAt_pi.mp hY_cd.contDiffAt j))).mul (volDensity_contDiffAt hgx)).continuousAt
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [(isClosed_tsupport N).isOpen_compl.mem_nhds fun hm => hx (hN_supp hm),
            (isClosed_tsupport Y).isOpen_compl.mem_nhds fun hm => hx (hY_supp hm)] with y hy1 hy2
          simp [image_eq_zero_of_notMem_tsupport hy1, image_eq_zero_of_notMem_tsupport hy2, innerVec]
      exact hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hC_comp fun x hx => by
          by_contra hnot
          have hN0 : N x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hnot (Or.inl hm)
          have hY0 : Y x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hnot (Or.inr hm)
          exact hx (by simp [hN0, hY0, innerVec]))
    have hint_adj : Integrable (fun x =>
        (innerMat g (h x) (adjEinsteinH g K N Y x) x +
          innerMat g (k x) (adjEinsteinK g K N Y x) x) * volDensity g x) volume := by
      rw [← hLHS_pt]
      have hcd : ContDiff ℝ ∞ (fun x => ∑ e : EAdjIdx 3,
          einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y) x e *
            (augLeftInv g K rows).adj.apply (einsteinInputWeight g ρ J) x e) := by
        refine ContDiff.sum fun e _ => ?_
        have hsupp_e : tsupport (fun y => einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y) y e) ⊆ U :=
          (closure_mono (s := Function.support fun y => einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y) y e)
            (t := Function.support (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)))
            fun y hy h0 => hy (congrFun h0 e)).trans hflat_supp
        have heq_e : (fun x => einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y) x e *
            (augLeftInv g K rows).adj.apply (einsteinInputWeight g ρ J) x e) =
            fun x => (augLeftInv g K rows).adj.apply (einsteinInputWeight g ρ J) x e *
              einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y) x e :=
          funext fun _ => mul_comm _ _
        rw [heq_e]
        exact contDiff_mul_of_tsupport_subset hU
          (fun x hx => contDiffAt_pi.mp (DiffOp3.contDiffAt_apply hx
            (augLeftInv_adj_smoothOn rows hg hK_cd_U haug) (hin_cd_U x hx)) e)
          (contDiff_pi.mp hflat_cd e) hsupp_e
      exact hcd.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hC_comp fun x hx => by
          by_contra hnot; exact hx (by simp [(hflat_near0 x hnot).self_of_nhds]))
    have hint_rhs : Integrable (fun x =>
        (ρ x * N x + innerVec g (J x) (Y x) x) * volDensity g x) volume := by
      have hcont : Continuous (fun x => (ρ x * N x + innerVec g (J x) (Y x) x) * volDensity g x) := by
        refine continuous_iff_continuousAt.mpr fun x => ?_
        by_cases hx : x ∈ U
        · have hgx := hg x hx; have hinv := invMetric_contDiffAt hgx
          exact (((hρ x hx).mul hN_cd.contDiffAt).add
            (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
              ((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul (contDiffAt_pi.mp (hJ x hx) i)).mul
                (contDiffAt_pi.mp hY_cd.contDiffAt j))).mul (volDensity_contDiffAt hgx) |>.continuousAt
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [(isClosed_tsupport N).isOpen_compl.mem_nhds fun hm => hx (hN_supp hm),
            (isClosed_tsupport Y).isOpen_compl.mem_nhds fun hm => hx (hY_supp hm)] with y hy1 hy2
          simp [image_eq_zero_of_notMem_tsupport hy1, image_eq_zero_of_notMem_tsupport hy2, innerVec]
      exact hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hC_comp fun x hx => by
          by_contra hnot
          have hN0 : N x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hnot (Or.inl hm)
          have hY0 : Y x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hnot (Or.inr hm)
          exact hx (by simp [hN0, hY0, innerVec]))
    have hGint : ∫ x : Vec 3, (linHamiltonian g K h k x * N x +
          innerVec g (linMomentum g K h k x) (Y x) x) * volDensity g x =
        ∫ x : Vec 3, (innerMat g (h x) (adjEinsteinH g K N Y x) x +
          innerMat g (k x) (adjEinsteinK g K N Y x) x) * volDensity g x := by
      have h0 : ∫ x : Vec 3,
          ((linHamiltonian g K h k x * N x + innerVec g (linMomentum g K h k x) (Y x) x) * volDensity g x -
           (innerMat g (h x) (adjEinsteinH g K N Y x) x +
            innerMat g (k x) (adjEinsteinK g K N Y x) x) * volDensity g x) = 0 := by
        rw [hgreen_pt, integral_sum_finset Finset.univ fun a _ =>
          (pderiv_contDiff a (hW_cd a)).continuous.integrable_of_hasCompactSupport
            (hasCompactSupport_pderiv a (hW_cs a))]
        exact Finset.sum_eq_zero fun a _ => integral_pderiv_eq_zero a (hW_cd a) (hW_cs a)
      rw [integral_sub hint_lin hint_adj] at h0
      linarith
    have hInt_eq : ∫ x : Vec 3, (linHamiltonian g K h k x * N x +
          innerVec g (linMomentum g K h k x) (Y x) x) * volDensity g x =
        ∫ x : Vec 3, (ρ x * N x + innerVec g (J x) (Y x) x) * volDensity g x := by
      rw [hGint, ← hLHS_pt, ← hadj_int, hRHS_pt]
    have hsplit : (fun x => ((linHamiltonian g K h k x - ρ x) * N x +
          innerVec g (linMomentum g K h k x - J x) (Y x) x) * volDensity g x) =
        fun x =>
          (linHamiltonian g K h k x * N x + innerVec g (linMomentum g K h k x) (Y x) x) * volDensity g x -
          (ρ x * N x + innerVec g (J x) (Y x) x) * volDensity g x := by
      funext x
      have hsub_vec : innerVec g (linMomentum g K h k x - J x) (Y x) x =
          innerVec g (linMomentum g K h k x) (Y x) x - innerVec g (J x) (Y x) x := by
        unfold innerVec
        simp only [Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
      rw [hsub_vec]; ring
    rw [hsplit, integral_sub hint_lin hint_rhs, hInt_eq, sub_self]

  intro x₀ hx₀
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let b : ContDiffBump x₀ := ⟨R / 4, R / 2, by positivity, by linarith⟩
  have htsupp_b : tsupport b ⊆ U := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by linarith : R / 2 < R)).trans hball
  have hb1 : b x₀ = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have hvol0 : 0 < volDensity g x₀ := volDensity_pos (hg x₀ hx₀)
  have hdiff_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (fun y => linHamiltonian g K h k y - ρ y) x ∧
      ContDiffAt ℝ ∞ (fun y => linMomentum g K h k y - J y) x := fun x hx => by
    have hgx := hg x hx; have hKx := (hK x hx).1; have hinv := invMetric_contDiffAt hgx
    have hdh := covDerivMat_contDiffAt hgx (hh_cd x hx)
    have hdk := covDerivMat_contDiffAt hgx (hk_cd x hx)
    have hdK := covDerivMat_contDiffAt hgx hKx
    have hd2h : ∀ a b p q, ContDiffAt ℝ ∞ (fun y => covDeriv3 g (covDerivMat g h) y a b p q) x := fun a b p q => by
      unfold covDeriv3
      exact (pderiv_contDiffAt a (hdh b p q)).sub (ContDiffAt.sum fun m _ =>
        (((christoffel_contDiffAt hgx m a b).mul (hdh m p q)).add
          ((christoffel_contDiffAt hgx m a p).mul (hdh b m q))).add
          ((christoffel_contDiffAt hgx m a q).mul (hdh b p m)))
    constructor
    · refine ContDiffAt.sub ?_ (hρ x hx)
      unfold linHamiltonian linScalar innerMat matSquare traceMat
      have hK2 : ∀ i j, ContDiffAt ℝ ∞ (fun y => ∑ a, ∑ b, K y i a * invMetric g y a b * K y b j) x := fun i j =>
        ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
          ((contDiffAt_pi.mp (contDiffAt_pi.mp hKx i) a).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv a) b)).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp hKx b) j)
      have htrK : ContDiffAt ℝ ∞ (fun y => ∑ i, ∑ j, invMetric g y i j * K y i j) x :=
        ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
          (contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hKx i) j)
      exact (((((ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ContDiffAt.sum fun i _ =>
          ContDiffAt.sum fun j _ =>
            ((contDiffAt_pi.mp (contDiffAt_pi.mp hinv a) b).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j)).mul (hd2h a b i j)).neg.add
        (ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ContDiffAt.sum fun i _ =>
          ContDiffAt.sum fun j _ =>
            ((contDiffAt_pi.mp (contDiffAt_pi.mp hinv a) i).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp hinv b) j)).mul (hd2h a b i j))).sub
        (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.sum fun a _ =>
          ContDiffAt.sum fun b _ =>
            (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) a).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp hinv j) b)).mul
              (ricci_contDiffAt hgx i j)).mul (contDiffAt_pi.mp (contDiffAt_pi.mp (hh_cd x hx) a) b))).add
        (contDiffAt_const.mul (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
          ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
            (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) a).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp hinv j) b)).mul
              ((hK2 i j).sub (htrK.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hKx i) j)))).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (hh_cd x hx) a) b)))).add
        (contDiffAt_const.mul (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
          ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
            (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) a).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp hinv j) b)).mul
              ((htrK.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hgx.contDiffAt i) j)).sub
                (contDiffAt_pi.mp (contDiffAt_pi.mp hKx i) j))).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (hk_cd x hx) a) b))))
    · refine ContDiffAt.sub (contDiffAt_pi.mpr fun j => ?_) (hJ x hx)
      unfold linMomentum
      exact (contDiffAt_const.mul ((ContDiffAt.sum fun i _ => ContDiffAt.sum fun a _ =>
          (contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) a).mul (hdk a i j)).sub
        (ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
          (contDiffAt_pi.mp (contDiffAt_pi.mp hinv a) b).mul (hdk j a b)))).add
        (contDiffAt_const.mul (((((ContDiffAt.sum fun i _ => ContDiffAt.sum fun a _ =>
          ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
            (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) p).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp hinv a) q)).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (hh_cd x hx) p) q)).mul (hdK a i j)).neg.sub
          (ContDiffAt.sum fun i _ => ContDiffAt.sum fun a _ => ContDiffAt.sum fun m _ =>
            ContDiffAt.sum fun l _ =>
              (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) a).mul
                (contDiffAt_pi.mp (contDiffAt_pi.mp hinv m) l)).mul
                (hdh a i m)).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hKx l) j))).add
          (contDiffAt_const.mul (ContDiffAt.sum fun m _ => ContDiffAt.sum fun a _ =>
            ContDiffAt.sum fun b _ => ContDiffAt.sum fun c _ =>
              (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv m) a).mul
                (contDiffAt_pi.mp (contDiffAt_pi.mp hinv b) c)).mul
                (hdh a b c)).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hKx m) j)))).add
          (contDiffAt_const.mul (ContDiffAt.sum fun i _ => ContDiffAt.sum fun a _ =>
            ContDiffAt.sum fun l _ => ContDiffAt.sum fun b _ =>
              (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) a).mul
                (contDiffAt_pi.mp (contDiffAt_pi.mp hinv l) b)).mul
                (contDiffAt_pi.mp (contDiffAt_pi.mp hKx a) b)).mul (hdh j i l)))).add
          (ContDiffAt.sum fun i _ => ContDiffAt.sum fun a _ => ContDiffAt.sum fun l _ =>
            ContDiffAt.sum fun b _ =>
              (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) a).mul
                (contDiffAt_pi.mp (contDiffAt_pi.mp hinv l) b)).mul
                (hdK j a b)).mul (contDiffAt_pi.mp (contDiffAt_pi.mp (hh_cd x hx) i) l))))
  let N_test : Vec 3 → ℝ := fun y => b y * (linHamiltonian g K h k y - ρ y)
  let Y_test : Vec 3 → Vec 3 := fun y => b y • (linMomentum g K h k y - J y)
  have hNt_cd : ContDiff ℝ ∞ N_test := by
    have heq : N_test = fun y => (linHamiltonian g K h k y - ρ y) * b y :=
      funext fun _ => mul_comm _ _
    rw [heq]
    exact contDiff_mul_of_tsupport_subset hU (fun x hx => (hdiff_cd x hx).1) b.contDiff htsupp_b
  have hYt_cd : ContDiff ℝ ∞ Y_test := by
    refine contDiff_pi.mpr fun j => ?_
    have heq : (fun y => Y_test y j) = fun y => (linMomentum g K h k y - J y) j * b y :=
      funext fun _ => mul_comm _ _
    rw [heq]
    exact contDiff_mul_of_tsupport_subset hU (fun x hx => contDiffAt_pi.mp (hdiff_cd x hx).2 j)
      b.contDiff htsupp_b
  have hNt_cs : HasCompactSupport N_test := b.hasCompactSupport.mul_right
  have hYt_cs : HasCompactSupport Y_test := b.hasCompactSupport.smul_right
  have hNt_supp : tsupport N_test ⊆ U :=
    Set.Subset.trans (tsupport_mul_subset_left (f := fun y => b y)
      (g := fun y => linHamiltonian g K h k y - ρ y)) htsupp_b
  have hYt_supp : tsupport Y_test ⊆ U :=
    Set.Subset.trans (tsupport_smul_subset_left (fun y => b y)
      (fun y => linMomentum g K h k y - J y)) htsupp_b
  have hzero_int := hweak N_test Y_test hNt_cd hYt_cd hNt_cs hYt_cs hNt_supp hYt_supp
  let G : Vec 3 → ℝ := fun y => ((linHamiltonian g K h k y - ρ y) * N_test y +
    innerVec g (linMomentum g K h k y - J y) (Y_test y) y) * volDensity g y
  have hG_nn : ∀ y, 0 ≤ G y := fun y => by
    by_cases hy : y ∈ U
    · have hb := b.nonneg' y
      have hvol := (volDensity_pos (hg y hy)).le
      have h1 : 0 ≤ (linHamiltonian g K h k y - ρ y) * N_test y := by
        dsimp only [N_test]; nlinarith [sq_nonneg (linHamiltonian g K h k y - ρ y)]
      have h2 : 0 ≤ innerVec g (linMomentum g K h k y - J y) (Y_test y) y := by
        have hsm : innerVec g (linMomentum g K h k y - J y) (Y_test y) y =
            b y * innerVec g (linMomentum g K h k y - J y) (linMomentum g K h k y - J y) y := by
          unfold innerVec Y_test; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp; ring
        rw [hsm]; exact mul_nonneg hb (innerVec_nonneg (hg y hy) _)
      exact mul_nonneg (add_nonneg h1 h2) hvol
    · have hb0 : b y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy (htsupp_b hm)
      simp [G, N_test, Y_test, hb0, innerVec]
  have hG_cont : Continuous G := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hy : y ∈ U
    · have hinv := invMetric_contDiffAt (hg y hy)
      exact (((hdiff_cd y hy).1.mul hNt_cd.contDiffAt).add
        (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
          ((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul
            (contDiffAt_pi.mp (hdiff_cd y hy).2 i)).mul
            (contDiffAt_pi.mp hYt_cd.contDiffAt j))).mul
        (volDensity_contDiffAt (hg y hy)) |>.continuousAt
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds fun hm => hy (htsupp_b hm)] with z hz
      simp [G, N_test, Y_test, image_eq_zero_of_notMem_tsupport hz, innerVec]
  have hG_int : Integrable G volume :=
    hG_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact b.hasCompactSupport.isCompact fun y hy => by
        by_contra hnot
        exact hy (by simp [G, N_test, Y_test, image_eq_zero_of_notMem_tsupport hnot, innerVec]))
  have hG0 : G x₀ = 0 :=
    congrFun (Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg hG_nn hG_int).mp hzero_int)
      hG_cont continuous_const) x₀
  have hsum0 : (linHamiltonian g K h k x₀ - ρ x₀) ^ 2 +
      innerVec g (linMomentum g K h k x₀ - J x₀) (linMomentum g K h k x₀ - J x₀) x₀ = 0 := by
    have hm0 := (mul_eq_zero.mp hG0).resolve_right hvol0.ne'
    have hN1 : N_test x₀ = linHamiltonian g K h k x₀ - ρ x₀ := by simp [N_test, hb1]
    have hY1 : Y_test x₀ = linMomentum g K h k x₀ - J x₀ := by simp [Y_test, hb1]
    rw [hN1, hY1] at hm0
    linarith [sq (linHamiltonian g K h k x₀ - ρ x₀)]
  have hH_eq : linHamiltonian g K h k x₀ = ρ x₀ := by
    have hnn := innerVec_nonneg (hg x₀ hx₀) (linMomentum g K h k x₀ - J x₀)
    have hsq0 : (linHamiltonian g K h k x₀ - ρ x₀) ^ 2 = 0 := by
      nlinarith [sq_nonneg (linHamiltonian g K h k x₀ - ρ x₀)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hM_eq : linMomentum g K h k x₀ = J x₀ := by
    by_contra hne
    have hsub_ne : linMomentum g K h k x₀ - J x₀ ≠ 0 := sub_ne_zero.mpr hne
    have hpos := innerVec_pos (hg x₀ hx₀) hsub_ne
    linarith [sq_nonneg (linHamiltonian g K h k x₀ - ρ x₀)]
  exact Prod.ext hH_eq hM_eq

theorem targetLinearRightInverse_proved : TargetLinearRightInverse := by
  intro U hU g K rows hg hK haug ρ J hρ hJ
  exact ⟨fun x hx =>
      let hcd := augRightInv_contDiffAt rows hg (fun y hy => (hK y hy).1) haug hx (hρ x hx) (hJ x hx)
      ⟨hcd.fst, hcd.snd⟩,
    augRightInv_symm g K rows ρ J,
    fun hKc hρo hJo => augRightInv_off g K rows hKc hρo hJo,
    augRightInvH_eq_diffOp2 g K rows ρ J,
    augLeftInv_adj_c3_inl_zero g K rows,
    augRightInv_solves hU rows hg hK haug hρ hJ⟩

end Gromov.Physics.Einstein.Augmented
end
