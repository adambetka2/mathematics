module

public import Gromov.Physics.ScalarCurvature.Inverse

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix
open Filter Topology Set MeasureTheory
open Gromov.Physics Gromov.Physics.ScalarCurvature

namespace Gromov.Physics.Einstein

variable {n : ℕ}

lemma innerVec_eq_quad {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) (v : Vec n) :
    innerVec g v v x =
      ∑ i : Fin n, ∑ j : Fin n,
        (∑ a : Fin n, invMetric g x i a * v a) * (∑ b : Fin n, invMetric g x j b * v b) * g x i j := by
  have hinv_sym : ∀ p q, invMetric g x p q = invMetric g x q p := fun p q => isSymm_inv hg.symm p q
  have hstep : ∑ i : Fin n, ∑ j : Fin n,
      (∑ a : Fin n, invMetric g x i a * v a) * (∑ b : Fin n, invMetric g x j b * v b) * g x i j =
      ∑ a : Fin n, ∑ b : Fin n, v a * v b *
        ∑ j : Fin n, invMetric g x j b * (∑ i : Fin n, invMetric g x a i * g x i j) := by
    have hexp : ∀ i j : Fin n,
        (∑ a : Fin n, invMetric g x i a * v a) * (∑ b : Fin n, invMetric g x j b * v b) * g x i j =
        ∑ a : Fin n, ∑ b : Fin n, v a * v b * (invMetric g x j b * (invMetric g x a i * g x i j)) := fun i j => by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by rw [hinv_sym i a]; ring
    simp_rw [hexp]
    have hsw1 : ∀ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        v a * v b * (invMetric g x j b * (invMetric g x a i * g x i j)) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ j : Fin n,
        v a * v b * (invMetric g x j b * (invMetric g x a i * g x i j)) := fun i => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    simp_rw [hsw1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [hstep]
  have hid : ∀ a j : Fin n, ∑ i : Fin n, invMetric g x a i * g x i j = if a = j then 1 else 0 :=
    fun a j => inv_mul_sum hg.det_ne_zero a j
  simp_rw [hid]
  unfold innerVec
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hj : ∑ j : Fin n, invMetric g x j b * (if a = j then (1 : ℝ) else 0) = invMetric g x a b := by
    simp
  rw [hj]; ring

lemma innerVec_nonneg {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) (v : Vec n) :
    0 ≤ innerVec g v v x := by
  rw [innerVec_eq_quad hg v]
  let w : Vec n := fun i => ∑ a : Fin n, invMetric g x i a * v a
  by_cases hw : w = 0
  · have hw0 : ∀ i, ∑ a : Fin n, invMetric g x i a * v a = 0 := fun i => congrFun hw i
    simp [hw0]
  · exact (hg.posDef w hw).le

lemma innerVec_pos {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) {v : Vec n} (hv : v ≠ 0) :
    0 < innerVec g v v x := by
  rw [innerVec_eq_quad hg v]
  let w : Vec n := fun i => ∑ a : Fin n, invMetric g x i a * v a
  have hw : w ≠ 0 := by
    intro hw0
    apply hv
    funext j
    have hrec : ∑ i : Fin n, g x j i * w i = v j := by
      have h1 : ∑ i : Fin n, g x j i * w i =
          ∑ a : Fin n, (∑ i : Fin n, invMetric g x a i * g x i j) * v a := by
        simp only [w, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by
          have hinv : invMetric g x i a = invMetric g x a i := isSymm_inv hg.symm i a
          rw [hg.symm j i, hinv]; ring
      rw [h1]
      have hid : ∀ a : Fin n, ∑ i : Fin n, invMetric g x a i * g x i j = if a = j then 1 else 0 :=
        fun a => inv_mul_sum hg.det_ne_zero a j
      simp_rw [hid]; simp
    rw [← hrec]
    simp [hw0]
  exact hg.posDef w hw

theorem einstein_compact_right_inverse_implies_noKID {U : Set (Vec n)} (hU : IsOpen U)
    {g K : Vec n → SMat n} (hg : ∀ x ∈ U, IsMetricAt g x)
    (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x))
    (hsolve : ∀ (ρ : Vec n → ℝ) (J : Vec n → Vec n),
      ContDiff ℝ ∞ ρ → ContDiff ℝ ∞ J → HasCompactSupport ρ → HasCompactSupport J →
      tsupport ρ ⊆ U → tsupport J ⊆ U →
      ∃ h k : Vec n → SMat n,
        ContDiff ℝ ∞ h ∧ (∀ x, IsSymm (h x)) ∧ HasCompactSupport h ∧ tsupport h ⊆ U ∧
        ContDiff ℝ ∞ k ∧ (∀ x, IsSymm (k x)) ∧ HasCompactSupport k ∧ tsupport k ⊆ U ∧
        ∀ x ∈ U, linEinstein g K h k x = (ρ x, J x)) :
    NoKIDOn g K U := by
  intro N Y ⟨hN_cd, hY_cd, hNY_ker⟩ x₀ hx₀
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let b : ContDiffBump x₀ := ⟨R / 4, R / 2, by positivity, by linarith⟩
  have htsupp_b : tsupport b ⊆ U := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by linarith : R / 2 < R)).trans hball
  let ρ : Vec n → ℝ := fun x => b x * N x
  let J : Vec n → Vec n := fun x => b x • Y x
  have hρ_cd : ContDiff ℝ ∞ ρ := b.contDiff.mul hN_cd
  have hJ_cd : ContDiff ℝ ∞ J := b.contDiff.smul hY_cd
  have hρ_cs : HasCompactSupport ρ := b.hasCompactSupport.mul_right
  have hJ_cs : HasCompactSupport J := b.hasCompactSupport.smul_right
  have hρ_supp : tsupport ρ ⊆ U :=
    Set.Subset.trans (tsupport_mul_subset_left (f := fun x => b x) (g := N)) htsupp_b
  have hJ_supp : tsupport J ⊆ U :=
    Set.Subset.trans (tsupport_smul_subset_left (fun x => b x) Y) htsupp_b
  obtain ⟨h, k, hh_cd, hh_sym, hh_cs, hh_supp, hk_cd, hk_sym, hk_cs, hk_supp, hhk_eq⟩ :=
    hsolve ρ J hρ_cd hJ_cd hρ_cs hJ_cs hρ_supp hJ_supp

  let W : Vec n → Fin n → ℝ := fun y a =>
    volDensity g y * ∑ j : Fin n, invMetric g y a j * einsteinFlux g K h k N Y y j
  have hW_near0 : ∀ x, x ∉ tsupport h ∪ tsupport k → W =ᶠ[𝓝 x] fun _ _ => (0 : ℝ) := fun x hnot => by
    have hnh : h =ᶠ[𝓝 x] fun _ => (0 : SMat n) := by
      filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds (fun hm => hnot (Or.inl hm))] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hnk : k =ᶠ[𝓝 x] fun _ => (0 : SMat n) := by
      filter_upwards [(isClosed_tsupport k).isOpen_compl.mem_nhds (fun hm => hnot (Or.inr hm))] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    filter_upwards [eventually_eventually_nhds.mpr hnh, eventually_eventually_nhds.mpr hnk] with y hyh hyk
    funext a
    have hfl0 : ∀ j, einsteinFlux g K h k N Y y j = 0 := fun j => by
      have hdh0 : ∀ c p q, covDerivMat g h y c p q = 0 := fun c p q => by
        unfold covDerivMat
        have hp0 : pderiv c (fun z => h z p q) y = 0 := by
          rw [pderiv_congr c (hyh.mono fun z hz => congrFun (congrFun hz p) q), pderiv_const]
        simp [hp0, hyh.self_of_nhds]
      unfold einsteinFlux scalarFlux traceMat innerMat
      simp [hyh.self_of_nhds, hyk.self_of_nhds, hdh0]
    simp [W, hfl0]
  have hW_cd : ∀ a : Fin n, ContDiff ℝ ∞ (fun y => W y a) := fun a => by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · have hgx := hg x hx
      have hKx := (hK x hx).1
      have hinv := invMetric_contDiffAt hgx
      have hdh : ∀ c p q, ContDiffAt ℝ ∞ (fun y => covDerivMat g h y c p q) x :=
        fun c p q => covDerivMat_contDiffAt hgx hh_cd.contDiffAt c p q
      have htr : ∀ (T : Vec n → SMat n), ContDiffAt ℝ ∞ T x → ContDiffAt ℝ ∞ (traceMat g T) x := fun T hT =>
        ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
          (contDiffAt_pi.mp (contDiffAt_pi.mp hinv p) q).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp hT p) q)
      have hVKY : ∀ l, ContDiffAt ℝ ∞ (fun y => ∑ j, ∑ r, invMetric g y j r * (K y l j * Y y r)) x := fun l =>
        ContDiffAt.sum fun j _ => ContDiffAt.sum fun r _ =>
          (contDiffAt_pi.mp (contDiffAt_pi.mp hinv j) r).mul
            ((contDiffAt_pi.mp (contDiffAt_pi.mp hKx l) j).mul (contDiffAt_pi.mp hY_cd.contDiffAt r))
      have hscF : ∀ j, ContDiffAt ℝ ∞ (fun y => scalarFlux g h N y j) x := fun j =>
        (ContDiffAt.sum fun c _ => ContDiffAt.sum fun l _ =>
          (contDiffAt_pi.mp (contDiffAt_pi.mp hinv c) l).mul
            (((hdh c j l).mul hN_cd.contDiffAt).sub
              ((contDiffAt_pi.mp (contDiffAt_pi.mp hh_cd.contDiffAt j) l).mul
                (pderiv_contDiffAt c hN_cd.contDiffAt)))).sub
        (ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
          (contDiffAt_pi.mp (contDiffAt_pi.mp hinv p) q).mul
            (((hdh j p q).mul hN_cd.contDiffAt).sub
              ((contDiffAt_pi.mp (contDiffAt_pi.mp hh_cd.contDiffAt p) q).mul
                (pderiv_contDiffAt j hN_cd.contDiffAt))))
      have hEF : ∀ j, ContDiffAt ℝ ∞ (fun y => einsteinFlux g K h k N Y y j) x := fun j => by
        unfold einsteinFlux innerMat
        exact (((((hscF j).add
          (contDiffAt_const.mul (ContDiffAt.sum fun l _ => ContDiffAt.sum fun r _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv l) r).mul
              ((contDiffAt_pi.mp (contDiffAt_pi.mp hk_cd.contDiffAt j) l).mul
                (contDiffAt_pi.mp hY_cd.contDiffAt r))))).sub
          (contDiffAt_const.mul ((htr k hk_cd.contDiffAt).mul (contDiffAt_pi.mp hY_cd.contDiffAt j)))).sub
          (contDiffAt_const.mul (ContDiffAt.sum fun m _ => ContDiffAt.sum fun l _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv m) l).mul
              ((contDiffAt_pi.mp (contDiffAt_pi.mp hh_cd.contDiffAt j) m).mul (hVKY l))))).add
          ((htr h hh_cd.contDiffAt).mul (hVKY j))).add
          ((ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ => ContDiffAt.sum fun c _ =>
            ContDiffAt.sum fun d _ =>
              (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv p) c).mul
                (contDiffAt_pi.mp (contDiffAt_pi.mp hinv q) d)).mul
                (contDiffAt_pi.mp (contDiffAt_pi.mp hh_cd.contDiffAt p) q)).mul
                (contDiffAt_pi.mp (contDiffAt_pi.mp hKx c) d)).mul
            (contDiffAt_pi.mp hY_cd.contDiffAt j))
      exact (volDensity_contDiffAt hgx).mul (ContDiffAt.sum fun j _ =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp hinv a) j).mul (hEF j))
    · have hnot : x ∉ tsupport h ∪ tsupport k := fun hm =>
        hx (hm.elim (fun h1 => hh_supp h1) (fun h2 => hk_supp h2))
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((hW_near0 x hnot).mono fun y hy => congrFun hy a)
  have hW_cs : ∀ a : Fin n, HasCompactSupport (fun y => W y a) := fun a =>
    HasCompactSupport.of_support_subset_isCompact (hh_cs.union hk_cs) fun y hy => by
      by_contra hnot
      exact hy (congrFun (hW_near0 y hnot).self_of_nhds a)
  let F : Vec n → ℝ := fun x => (ρ x * N x + innerVec g (J x) (Y x) x) * volDensity g x
  have hpt : F = fun x => ∑ a : Fin n, pderiv a (fun y => W y a) x := by
    funext x
    by_cases hx : x ∈ U
    · have hgx := hg x hx
      have hKs_ev : ∀ᶠ y in 𝓝 x, IsSymm (K y) :=
        Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => (hK y hy).2
      have heq_lin := hhk_eq x hx
      have hH_eq : linHamiltonian g K h k x = ρ x := congrArg Prod.fst heq_lin
      have hM_eq : linMomentum g K h k x = J x := congrArg Prod.snd heq_lin
      have hker_x := hNY_ker x hx
      have hadjH0 : adjEinsteinH g K N Y x = 0 := congrArg Prod.fst hker_x
      have hadjK0 : adjEinsteinK g K N Y x = 0 := congrArg Prod.snd hker_x
      have hgr := einstein_green hgx (hK x hx).1 hKs_ev hh_cd.contDiffAt (Eventually.of_forall hh_sym)
        hk_cd.contDiffAt (Eventually.of_forall hk_sym) hN_cd.contDiffAt hY_cd.contDiffAt
      rw [hH_eq, hM_eq, hadjH0, hadjK0] at hgr
      have hzero_rhs : innerMat g (h x) 0 x + innerMat g (k x) 0 x = 0 := by simp [innerMat]
      rw [hzero_rhs, sub_zero] at hgr
      have hflux_cd_at : ContDiffAt ℝ ∞ (einsteinFlux g K h k N Y) x := by
        have hinv := invMetric_contDiffAt hgx
        have hKx := (hK x hx).1
        have hdh : ∀ c p q, ContDiffAt ℝ ∞ (fun y => covDerivMat g h y c p q) x :=
          fun c p q => covDerivMat_contDiffAt hgx hh_cd.contDiffAt c p q
        have htr : ∀ (T : Vec n → SMat n), ContDiffAt ℝ ∞ T x → ContDiffAt ℝ ∞ (traceMat g T) x := fun T hT =>
          ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv p) q).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp hT p) q)
        have hVKY : ∀ l, ContDiffAt ℝ ∞ (fun y => ∑ j, ∑ r, invMetric g y j r * (K y l j * Y y r)) x := fun l =>
          ContDiffAt.sum fun j _ => ContDiffAt.sum fun r _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv j) r).mul
              ((contDiffAt_pi.mp (contDiffAt_pi.mp hKx l) j).mul (contDiffAt_pi.mp hY_cd.contDiffAt r))
        refine contDiffAt_pi.mpr fun j => ?_
        unfold einsteinFlux scalarFlux innerMat
        exact ((((((ContDiffAt.sum fun c _ => ContDiffAt.sum fun l _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv c) l).mul
              (((hdh c j l).mul hN_cd.contDiffAt).sub
                ((contDiffAt_pi.mp (contDiffAt_pi.mp hh_cd.contDiffAt j) l).mul
                  (pderiv_contDiffAt c hN_cd.contDiffAt)))).sub
          (ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv p) q).mul
              (((hdh j p q).mul hN_cd.contDiffAt).sub
                ((contDiffAt_pi.mp (contDiffAt_pi.mp hh_cd.contDiffAt p) q).mul
                  (pderiv_contDiffAt j hN_cd.contDiffAt))))).add
          (contDiffAt_const.mul (ContDiffAt.sum fun l _ => ContDiffAt.sum fun r _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv l) r).mul
              ((contDiffAt_pi.mp (contDiffAt_pi.mp hk_cd.contDiffAt j) l).mul
                (contDiffAt_pi.mp hY_cd.contDiffAt r))))).sub
          (contDiffAt_const.mul ((htr k hk_cd.contDiffAt).mul (contDiffAt_pi.mp hY_cd.contDiffAt j)))).sub
          (contDiffAt_const.mul (ContDiffAt.sum fun m _ => ContDiffAt.sum fun l _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv m) l).mul
              ((contDiffAt_pi.mp (contDiffAt_pi.mp hh_cd.contDiffAt j) m).mul (hVKY l))))).add
          ((htr h hh_cd.contDiffAt).mul (hVKY j))).add
          ((ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ => ContDiffAt.sum fun c _ =>
            ContDiffAt.sum fun d _ =>
              (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv p) c).mul
                (contDiffAt_pi.mp (contDiffAt_pi.mp hinv q) d)).mul
                (contDiffAt_pi.mp (contDiffAt_pi.mp hh_cd.contDiffAt p) q)).mul
                (contDiffAt_pi.mp (contDiffAt_pi.mp hKx c) d)).mul
            (contDiffAt_pi.mp hY_cd.contDiffAt j))
      change (ρ x * N x + innerVec g (J x) (Y x) x) * volDensity g x = _
      rw [hgr, divCovec_mul_vol hgx (hflux_cd_at.differentiableAt (by simp))]
    · have hnot : x ∉ tsupport h ∪ tsupport k := fun hm =>
        hx (hm.elim (fun h1 => hh_supp h1) (fun h2 => hk_supp h2))
      have hρ0 : ρ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (hρ_supp hm)
      have hJ0 : J x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (hJ_supp hm)
      have hW0 : ∀ a, pderiv a (fun y => W y a) x = 0 := fun a => by
        rw [pderiv_congr a ((hW_near0 x hnot).mono fun y hy => congrFun hy a), pderiv_const]
      simp [F, hρ0, hJ0, innerVec, hW0]
  have hint_zero : ∫ x : Vec n, F x = 0 := by
    rw [hpt, integral_sum_finset Finset.univ fun a _ =>
      (pderiv_contDiff a (hW_cd a)).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_pderiv a (hW_cs a))]
    exact Finset.sum_eq_zero fun a _ => integral_pderiv_eq_zero a (hW_cd a) (hW_cs a)
  have hnonneg : ∀ x : Vec n, 0 ≤ F x := fun x => by
    by_cases hx : x ∈ U
    · have hb : 0 ≤ b x := b.nonneg' x
      have hvol : 0 ≤ volDensity g x := (volDensity_pos (hg x hx)).le
      have h1 : 0 ≤ ρ x * N x := by
        change 0 ≤ (b x * N x) * N x; nlinarith [sq_nonneg (N x)]
      have h2 : 0 ≤ innerVec g (J x) (Y x) x := by
        have hsm : innerVec g (J x) (Y x) x = b x * innerVec g (Y x) (Y x) x := by
          unfold innerVec J; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by simp; ring
        rw [hsm]
        exact mul_nonneg hb (innerVec_nonneg (hg x hx) (Y x))
      exact mul_nonneg (add_nonneg h1 h2) hvol
    · have hρ0 : ρ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (hρ_supp hm)
      have hJ0 : J x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (hJ_supp hm)
      simp [F, hρ0, hJ0, innerVec]
  have hcont : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ U
    · have hgx := hg x hx
      have hinv := invMetric_contDiffAt hgx
      have h1 : ContinuousAt (fun y => ρ y * N y) x :=
        hρ_cd.continuous.continuousAt.mul hN_cd.continuous.continuousAt
      have h2 : ContinuousAt (fun y => innerVec g (J y) (Y y) y) x :=
        (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
          ((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul
            (contDiffAt_pi.mp hJ_cd.contDiffAt i)).mul
            (contDiffAt_pi.mp hY_cd.contDiffAt j)).continuousAt
      exact (h1.add h2).mul (volDensity_contDiffAt hgx).continuousAt
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds fun hm => hx (hρ_supp hm),
        (isClosed_tsupport J).isOpen_compl.mem_nhds fun hm => hx (hJ_supp hm)] with y hy1 hy2
      simp [F, image_eq_zero_of_notMem_tsupport hy1, image_eq_zero_of_notMem_tsupport hy2, innerVec]
  have hint : Integrable F volume :=
    hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hρ_cs.union hJ_cs) fun x hx => by
        by_contra hnot
        have h1 : ρ x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hnot (Or.inl hm))
        have h2 : J x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hnot (Or.inr hm))
        exact hx (by simp [F, h1, h2, innerVec]))
  have hF0 : F x₀ = 0 := by
    have hae := (integral_eq_zero_iff_of_nonneg hnonneg hint).mp hint_zero
    have hvan : ∀ x, F x = 0 := fun x =>
      congrFun (Measure.eq_of_ae_eq hae hcont continuous_const) x
    exact hvan x₀
  have hb1 : b x₀ = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have hvol : 0 < volDensity g x₀ := volDensity_pos (hg x₀ hx₀)
  have hsum0 : (N x₀) ^ 2 + innerVec g (Y x₀) (Y x₀) x₀ = 0 := by
    have hmul0 : ρ x₀ * N x₀ + innerVec g (J x₀) (Y x₀) x₀ = 0 :=
      (mul_eq_zero.mp hF0).resolve_right hvol.ne'
    have hJ1 : J x₀ = Y x₀ := by simp [J, hb1]
    have hρ1 : ρ x₀ = N x₀ := by simp [ρ, hb1]
    rw [hρ1, hJ1] at hmul0
    linarith [sq (N x₀)]
  have hN0 : N x₀ = 0 := by
    have hnn := innerVec_nonneg (hg x₀ hx₀) (Y x₀)
    have hsq0 : (N x₀) ^ 2 = 0 := by nlinarith [sq_nonneg (N x₀)]
    exact sq_eq_zero_iff.mp hsq0
  have hY0 : Y x₀ = 0 := by
    by_contra hYne
    have hpos := innerVec_pos (hg x₀ hx₀) hYne
    linarith [sq_nonneg (N x₀)]
  exact ⟨hN0, hY0⟩

abbrev EAdjIdx (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n)

abbrev ENYIdx (n : ℕ) := Unit ⊕ Fin n

def einsteinFlat (α β : Vec n → SMat n) (x : Vec n) : EAdjIdx n → ℝ
  | Sum.inl p => α x p.1 p.2
  | Sum.inr p => β x p.1 p.2

def kidStateIdx : ENYIdx n → KIDIdx n
  | Sum.inl () => Sum.inl ()
  | Sum.inr a => Sum.inr (Sum.inr (Sum.inl a))

lemma omegaEntry_add (W₁ W₂ : KIDIdx n → ℝ) (i j : Fin n) :
    omegaEntry (W₁ + W₂) i j = omegaEntry W₁ i j + omegaEntry W₂ i j := by
  unfold omegaEntry
  split_ifs
  · simp
  · simp; ring
  · simp

lemma omegaEntry_smul (c : ℝ) (W : KIDIdx n → ℝ) (i j : Fin n) :
    omegaEntry (c • W) i j = c * omegaEntry W i j := by
  unfold omegaEntry
  split_ifs <;> simp

lemma omegaEntry_zero (i j : Fin n) :
    omegaEntry (0 : KIDIdx n → ℝ) i j = 0 := by
  unfold omegaEntry
  split_ifs <;> simp

lemma omegaEntry_antisymm (W : KIDIdx n → ℝ) (i j : Fin n) :
    omegaEntry W i j = -omegaEntry W j i := by
  unfold omegaEntry
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt.mpr h.le]
  · simp
  · simp [h, not_lt.mpr h.le]

lemma omegaEntry_kidState (g : Vec n → SMat n) (N : Vec n → ℝ) (Y : Vec n → Vec n)
    (x : Vec n) (i j : Fin n) :
    omegaEntry (kidState g N Y x) i j =
      (1 / 2 : ℝ) * (covDerivVec g Y x i j - covDerivVec g Y x j i) := by
  unfold omegaEntry
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, kidState]
  · simp
  · simp [h, not_lt.mpr h.le, kidState]; ring

lemma kidConnApply_add (g K : Vec n → SMat n) (x : Vec n) (k : Fin n) (W₁ W₂ : KIDIdx n → ℝ) :
    kidConnApply g K x k (W₁ + W₂) = kidConnApply g K x k W₁ + kidConnApply g K x k W₂ := by
  funext r
  unfold kidConnApply
  dsimp only
  simp only [Pi.add_apply, omegaEntry_add]
  cases r with
  | inl u => cases u; rfl
  | inr r1 =>
    cases r1 with
    | inl j =>
      simp only [neg_add, add_mul, mul_add, Finset.sum_add_distrib]
      ring
    | inr r2 =>
      cases r2 with
      | inl j =>
        simp only [add_mul, mul_add, Finset.sum_add_distrib]
        ring
      | inr p =>
        rcases p with ⟨⟨i, j⟩, hlt⟩
        simp only [add_mul, mul_add, Finset.sum_add_distrib]
        ring

lemma kidConnApply_smul (g K : Vec n → SMat n) (x : Vec n) (k : Fin n) (c : ℝ) (W : KIDIdx n → ℝ) :
    kidConnApply g K x k (c • W) = c • kidConnApply g K x k W := by
  funext r
  unfold kidConnApply
  dsimp only
  simp only [Pi.smul_apply, smul_eq_mul, omegaEntry_smul]
  cases r with
  | inl u => cases u; rfl
  | inr r1 =>
    cases r1 with
    | inl j =>
      dsimp only
      have hX : ∀ a b : Fin n,
          (-(c * W (Sum.inl ())) * (ricci g x a b + traceMat g K x * K x a b) +
            ∑ l, ∑ m, invMetric g x l m *
              (c * W (Sum.inr (Sum.inr (Sum.inl m))) * covDerivMat g K x l a b +
               c * omegaEntry W a m * K x l b + c * omegaEntry W b m * K x l a)) =
          c * (-W (Sum.inl ()) * (ricci g x a b + traceMat g K x * K x a b) +
            ∑ l, ∑ m, invMetric g x l m *
              (W (Sum.inr (Sum.inr (Sum.inl m))) * covDerivMat g K x l a b +
               omegaEntry W a m * K x l b + omegaEntry W b m * K x l a)) := fun a b => by
        conv_rhs => rw [mul_add, Finset.mul_sum]
        congr 1; · ring
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      simp_rw [hX]
      have htr : ∑ i, ∑ a, invMetric g x i a * (c * (-W (Sum.inl ()) * (ricci g x i a + traceMat g K x * K x i a) +
          ∑ l, ∑ m, invMetric g x l m * (W (Sum.inr (Sum.inr (Sum.inl m))) * covDerivMat g K x l i a +
            omegaEntry W i m * K x l a + omegaEntry W a m * K x l i))) =
          c * ∑ i, ∑ a, invMetric g x i a * (-W (Sum.inl ()) * (ricci g x i a + traceMat g K x * K x i a) +
          ∑ l, ∑ m, invMetric g x l m * (W (Sum.inr (Sum.inr (Sum.inl m))) * covDerivMat g K x l i a +
            omegaEntry W i m * K x l a + omegaEntry W a m * K x l i)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      have hY : ∑ l, ∑ b, invMetric g x l b * (c * W (Sum.inr (Sum.inr (Sum.inl b)))) *
          (∑ a, ∑ d, invMetric g x a d * covDerivMat g K x a d l) =
          c * ∑ l, ∑ b, invMetric g x l b * W (Sum.inr (Sum.inr (Sum.inl b))) *
          (∑ a, ∑ d, invMetric g x a d * covDerivMat g K x a d l) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      have hch : ∑ l, christoffel g x l k j * (c * W (Sum.inr (Sum.inl l))) =
          c * ∑ l, christoffel g x l k j * W (Sum.inr (Sum.inl l)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      rw [htr, hY, hch]; ring
    | inr r2 =>
      cases r2 with
      | inl j =>
        dsimp only
        have hch : ∑ l, christoffel g x l k j * (c * W (Sum.inr (Sum.inr (Sum.inl l)))) =
            c * ∑ l, christoffel g x l k j * W (Sum.inr (Sum.inr (Sum.inl l))) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
        rw [hch]; ring
      | inr p =>
        rcases p with ⟨⟨i, j⟩, hlt⟩
        dsimp only
        have h1 : ∑ l, riemann g x l k i j * (c * W (Sum.inr (Sum.inr (Sum.inl l)))) =
            c * ∑ l, riemann g x l k i j * W (Sum.inr (Sum.inr (Sum.inl l))) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
        have h2 : ∑ l, (christoffel g x l k i * (c * omegaEntry W l j) +
            christoffel g x l k j * (c * omegaEntry W i l)) =
            c * ∑ l, (christoffel g x l k i * omegaEntry W l j +
            christoffel g x l k j * omegaEntry W i l) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
        rw [h1, h2]; ring

lemma kidConnApply_zero (g K : Vec n → SMat n) (x : Vec n) (k : Fin n) :
    kidConnApply g K x k 0 = 0 := by
  have h := kidConnApply_smul g K x k 0 0
  simpa using h

lemma kidConnMat_mulVec (g K : Vec n → SMat n) (x : Vec n) (k : Fin n) (W : KIDIdx n → ℝ) :
    kidConnMat g K x k *ᵥ W = kidConnApply g K x k W := by
  have hdecomp : W = ∑ c : KIDIdx n, W c • Pi.single c (1 : ℝ) := by
    funext r; simp [Finset.sum_apply, Pi.single_apply]
  have hlin : ∀ (s : Finset (KIDIdx n)) (f : KIDIdx n → KIDIdx n → ℝ),
      kidConnApply g K x k (∑ c ∈ s, f c) = ∑ c ∈ s, kidConnApply g K x k (f c) := fun s f => by
    classical
    induction s using Finset.induction_on with
    | empty => simp [kidConnApply_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, kidConnApply_add, ih, Finset.sum_insert ha]
  conv_rhs => rw [hdecomp, hlin]
  funext r
  simp only [Matrix.mulVec, dotProduct, kidConnMat, Finset.sum_apply, kidConnApply_smul,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

def kidS (g β : Vec n → SMat n) (x : Vec n) (i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ((traceMat g β x / ((n : ℝ) - 1)) * g x i j - β x i j)

def kidSMat (g : Vec n → SMat n) (x : Vec n) (i j : Fin n) (p : Fin n × Fin n) : ℝ :=
  (1 / 2 : ℝ) * ((invMetric g x p.1 p.2 / ((n : ℝ) - 1)) * g x i j -
    if p.1 = i ∧ p.2 = j then 1 else 0)

lemma kidS_eq_sum (g β : Vec n → SMat n) (x : Vec n) (i j : Fin n) :
    kidS g β x i j = ∑ p : Fin n × Fin n, kidSMat g x i j p * β x p.1 p.2 := by
  unfold kidS kidSMat traceMat
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a : Fin n, ∑ b : Fin n,
      ((1 / 2 : ℝ) * ((invMetric g x a b / ((n : ℝ) - 1)) * g x i j -
        if a = i ∧ b = j then 1 else 0)) * β x a b =
      (1 / 2 : ℝ) * ((∑ b : Fin n, invMetric g x a b * β x a b) / ((n : ℝ) - 1) * g x i j -
        if a = i then β x i j else 0) := fun a => by
    have hsplit : ∀ b : Fin n,
        ((1 / 2 : ℝ) * ((invMetric g x a b / ((n : ℝ) - 1)) * g x i j -
          if a = i ∧ b = j then 1 else 0)) * β x a b =
        (1 / 2 : ℝ) * (invMetric g x a b * β x a b / ((n : ℝ) - 1) * g x i j) -
        (1 / 2 : ℝ) * ((if a = i ∧ b = j then (1 : ℝ) else 0) * β x a b) := fun b => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    have hdelta : ∑ b : Fin n, (if a = i ∧ b = j then (1 : ℝ) else 0) * β x a b =
        if a = i then β x i j else 0 := by
      by_cases ha : a = i
      · subst ha; simp
      · simp [ha]
    rw [hdelta]; ring
  simp_rw [h1, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
  simp

def kidZ (g K β : Vec n → SMat n) (x : Vec n) (i j : Fin n) : ℝ :=
  (∑ l : Fin n, ∑ m : Fin n, invMetric g x l m *
    (kidS g β x i m * K x l j + kidS g β x j m * K x i l)) -
  (traceMat g β x / (2 * ((n : ℝ) - 1))) * K x i j

def kidZMat (g K : Vec n → SMat n) (x : Vec n) (i j : Fin n) (p : Fin n × Fin n) : ℝ :=
  (∑ l : Fin n, ∑ m : Fin n, invMetric g x l m *
    (kidSMat g x i m p * K x l j + kidSMat g x j m p * K x i l)) -
  (invMetric g x p.1 p.2 / (2 * ((n : ℝ) - 1))) * K x i j

lemma kidZ_eq_sum (g K β : Vec n → SMat n) (x : Vec n) (i j : Fin n) :
    kidZ g K β x i j = ∑ p : Fin n × Fin n, kidZMat g K x i j p * β x p.1 p.2 := by
  unfold kidZ kidZMat
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · simp_rw [kidS_eq_sum]
    have h1 : ∀ l : Fin n, ∑ m : Fin n, ∑ p : Fin n × Fin n,
        invMetric g x l m * (kidSMat g x i m p * β x p.1 p.2 * K x l j) +
        ∑ m : Fin n, ∑ p : Fin n × Fin n,
        invMetric g x l m * (kidSMat g x j m p * β x p.1 p.2 * K x i l) =
        ∑ p : Fin n × Fin n, ∑ m : Fin n,
        invMetric g x l m * (kidSMat g x i m p * K x l j + kidSMat g x j m p * K x i l) * β x p.1 p.2 := fun l => by
      conv_lhs => arg 1; rw [Finset.sum_comm]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    have hL : ∑ l : Fin n, ∑ m : Fin n,
        (∑ p : Fin n × Fin n, invMetric g x l m * (kidSMat g x i m p * β x p.1 p.2 * K x l j) +
         ∑ p : Fin n × Fin n, invMetric g x l m * (kidSMat g x j m p * β x p.1 p.2 * K x i l)) =
        ∑ l : Fin n, ∑ p : Fin n × Fin n, ∑ m : Fin n,
          invMetric g x l m * (kidSMat g x i m p * K x l j + kidSMat g x j m p * K x i l) * β x p.1 p.2 :=
      Finset.sum_congr rfl fun l _ => by rw [Finset.sum_add_distrib, h1 l]
    have hL0 : ∑ l : Fin n, ∑ m : Fin n, invMetric g x l m *
        ((∑ p : Fin n × Fin n, kidSMat g x i m p * β x p.1 p.2) * K x l j +
         (∑ p : Fin n × Fin n, kidSMat g x j m p * β x p.1 p.2) * K x i l) =
        ∑ l : Fin n, ∑ m : Fin n,
          (∑ p : Fin n × Fin n, invMetric g x l m * (kidSMat g x i m p * β x p.1 p.2 * K x l j) +
           ∑ p : Fin n × Fin n, invMetric g x l m * (kidSMat g x j m p * β x p.1 p.2 * K x i l)) :=
      Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by
        rw [mul_add, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    rw [hL0, hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
  · unfold traceMat
    rw [Fintype.sum_prod_type, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring

def kidQ (g K α β : Vec n → SMat n) (x : Vec n) (i j : Fin n) : ℝ :=
  α x i j - kidZ g K β x i j

def kidSourceOp (g K : Vec n → SMat n) (k : Fin n) : DiffOp2 n (EAdjIdx n) (KIDIdx n) where
  c0 x r e :=
    match r, e with
    | Sum.inl (), _ => 0
    | Sum.inr (Sum.inl j), Sum.inl p =>
        (if p.1 = k ∧ p.2 = j then (1 : ℝ) else 0) -
          (invMetric g x p.1 p.2 / ((n : ℝ) - 1)) * g x k j
    | Sum.inr (Sum.inl j), Sum.inr p =>
        -kidZMat g K x k j p +
          (((∑ u : Fin n, ∑ v : Fin n, invMetric g x u v * kidZMat g K x u v p) -
            (∑ u : Fin n, ∑ v : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              invMetric g x u a * invMetric g x v b * kidSMat g x u v p * K x a b)) /
            ((n : ℝ) - 1)) * g x k j
    | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl _ => 0
    | Sum.inr (Sum.inr (Sum.inl j)), Sum.inr p => kidSMat g x k j p
    | Sum.inr (Sum.inr (Sum.inr _)), Sum.inl _ => 0
    | Sum.inr (Sum.inr (Sum.inr ⟨(i, j), _⟩)), Sum.inr p =>
        (pderiv i (fun y => kidSMat g y j k p) x -
          ∑ m : Fin n, (christoffel g x m i j * kidSMat g x m k p +
                        christoffel g x m i k * kidSMat g x j m p)) -
        (pderiv j (fun y => kidSMat g y i k p) x -
          ∑ m : Fin n, (christoffel g x m j i * kidSMat g x m k p +
                        christoffel g x m j k * kidSMat g x i m p))
  c1 l x r e :=
    match r, e with
    | Sum.inr (Sum.inr (Sum.inr ⟨(i, j), _⟩)), Sum.inr p =>
        (if l = i then kidSMat g x j k p else 0) - (if l = j then kidSMat g x i k p else 0)
    | _, _ => 0
  c2 _ _ _ _ _ := 0

lemma kidSourceOp_c2_zero (g K : Vec n → SMat n) (k i j : Fin n) (x : Vec n) :
    (kidSourceOp g K k).c2 i j x = 0 := rfl

lemma kidSMat_contDiffAt {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x)
    (i j : Fin n) (p : Fin n × Fin n) :
    ContDiffAt ℝ ∞ (fun y => kidSMat g y i j p) x := by
  unfold kidSMat
  exact contDiffAt_const.mul
    ((((contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg) p.1) p.2).div_const _).mul
      (contDiffAt_pi.mp (contDiffAt_pi.mp hg.contDiffAt i) j)).sub contDiffAt_const)

lemma kidZMat_contDiffAt {g K : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x)
    (hK : ContDiffAt ℝ ∞ K x) (i j : Fin n) (p : Fin n × Fin n) :
    ContDiffAt ℝ ∞ (fun y => kidZMat g K y i j p) x := by
  unfold kidZMat
  refine (ContDiffAt.sum fun l _ => ContDiffAt.sum fun m _ =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg) l) m).mul
      (((kidSMat_contDiffAt hg i m p).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK l) j)).add
       ((kidSMat_contDiffAt hg j m p).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK i) l)))).sub ?_
  exact ((contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg) p.1) p.2).div_const _).mul
    (contDiffAt_pi.mp (contDiffAt_pi.mp hK i) j)

lemma kidSourceOp_smoothOn {g K : Vec n → SMat n} {U : Set (Vec n)}
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x) (k : Fin n) :
    (kidSourceOp g K k).SmoothOn U := by
  intro x hx
  have hgx := hg x hx
  have hKx := hK x hx
  refine ⟨fun r e => ?_, fun i r e => ?_, fun _ _ _ _ => contDiffAt_const⟩
  · cases r with
    | inl u => exact contDiffAt_const
    | inr r1 =>
      cases r1 with
      | inl j =>
        cases e with
        | inl p =>
          exact contDiffAt_const.sub
            (((contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hgx) p.1) p.2).div_const _).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp hgx.contDiffAt k) j))
        | inr p =>
          refine (kidZMat_contDiffAt hgx hKx k j p).neg.add ?_
          refine (((ContDiffAt.sum fun u _ => ContDiffAt.sum fun v _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hgx) u) v).mul
              (kidZMat_contDiffAt hgx hKx u v p)).sub
            (ContDiffAt.sum fun u _ => ContDiffAt.sum fun v _ => ContDiffAt.sum fun a _ =>
              ContDiffAt.sum fun b _ =>
                (((contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hgx) u) a).mul
                  (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hgx) v) b)).mul
                  (kidSMat_contDiffAt hgx u v p)).mul
                  (contDiffAt_pi.mp (contDiffAt_pi.mp hKx a) b))).div_const _).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp hgx.contDiffAt k) j)
      | inr r2 =>
        cases r2 with
        | inl j =>
          cases e with
          | inl _ => exact contDiffAt_const
          | inr p => exact kidSMat_contDiffAt hgx k j p
        | inr q =>
          rcases q with ⟨⟨a, b⟩, hlt⟩
          cases e with
          | inl _ => exact contDiffAt_const
          | inr p =>
            refine ((pderiv_contDiffAt a (kidSMat_contDiffAt hgx b k p)).sub
              (ContDiffAt.sum fun m _ =>
                ((christoffel_contDiffAt hgx m a b).mul (kidSMat_contDiffAt hgx m k p)).add
                ((christoffel_contDiffAt hgx m a k).mul (kidSMat_contDiffAt hgx b m p)))).sub
              ((pderiv_contDiffAt b (kidSMat_contDiffAt hgx a k p)).sub
              (ContDiffAt.sum fun m _ =>
                ((christoffel_contDiffAt hgx m b a).mul (kidSMat_contDiffAt hgx m k p)).add
                ((christoffel_contDiffAt hgx m b k).mul (kidSMat_contDiffAt hgx a m p))))
  · cases r with
    | inl _ => exact contDiffAt_const
    | inr r1 =>
      cases r1 with
      | inl _ => exact contDiffAt_const
      | inr r2 =>
        cases r2 with
        | inl _ => exact contDiffAt_const
        | inr q =>
          rcases q with ⟨⟨a, b⟩, hlt⟩
          cases e with
          | inl _ => exact contDiffAt_const
          | inr p =>
            refine ContDiffAt.sub ?_ ?_
            · by_cases hia : i = a <;> simp [hia, kidSMat_contDiffAt hgx, contDiffAt_const]
            · by_cases hib : i = b <;> simp [hib, kidSMat_contDiffAt hgx, contDiffAt_const]

lemma kidSourceOp_apply {g K α β : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hβ : ContDiffAt ℝ ∞ β x) (k : Fin n) (r : KIDIdx n) :
    (kidSourceOp g K k).apply (einsteinFlat α β) x r =
      match r with
      | Sum.inl () => 0
      | Sum.inr (Sum.inl j) =>
          kidQ g K α β x k j -
            ((traceMat g (kidQ g K α β) x + innerMat g (kidS g β x) (K x) x) / ((n : ℝ) - 1)) * g x k j
      | Sum.inr (Sum.inr (Sum.inl j)) => kidS g β x k j
      | Sum.inr (Sum.inr (Sum.inr ⟨(i, j), _⟩)) =>
          covDerivMat g (kidS g β) x i j k - covDerivMat g (kidS g β) x j i k := by
  unfold DiffOp2.apply
  simp only [kidSourceOp_c2_zero, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    Fintype.sum_sum_type]
  cases r with
  | inl u =>
    cases u
    simp [kidSourceOp]
  | inr r1 =>
    cases r1 with
    | inl j =>
      simp only [kidSourceOp, zero_mul, Finset.sum_const_zero, add_zero, einsteinFlat]

      have hα_part : ∑ p : Fin n × Fin n,
          ((if p.1 = k ∧ p.2 = j then (1 : ℝ) else 0) -
            (invMetric g x p.1 p.2 / ((n : ℝ) - 1)) * g x k j) * α x p.1 p.2 =
          α x k j - (traceMat g α x / ((n : ℝ) - 1)) * g x k j := by
        rw [Fintype.sum_prod_type]
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        congr 1
        · have h1 : ∀ a : Fin n, ∑ b : Fin n, (if a = k ∧ b = j then (1 : ℝ) else 0) * α x a b =
              if a = k then α x k j else 0 := fun a => by
            by_cases ha : a = k
            · subst ha; simp
            · simp [ha]
          simp_rw [h1]; simp
        · unfold traceMat
          rw [Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_div, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by ring
      have hβ_part : ∑ p : Fin n × Fin n,
          (-kidZMat g K x k j p +
            (((∑ u : Fin n, ∑ v : Fin n, invMetric g x u v * kidZMat g K x u v p) -
              (∑ u : Fin n, ∑ v : Fin n, ∑ a : Fin n, ∑ b : Fin n,
                invMetric g x u a * invMetric g x v b * kidSMat g x u v p * K x a b)) /
              ((n : ℝ) - 1)) * g x k j) * β x p.1 p.2 =
          -kidZ g K β x k j +
            ((traceMat g (kidZ g K β) x - innerMat g (kidS g β x) (K x) x) / ((n : ℝ) - 1)) * g x k j := by
        simp_rw [add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        rw [← kidZ_eq_sum]
        congr 1
        have htrZ : ∑ p : Fin n × Fin n,
            (∑ u : Fin n, ∑ v : Fin n, invMetric g x u v * kidZMat g K x u v p) * β x p.1 p.2 =
            traceMat g (kidZ g K β) x := by
          unfold traceMat
          simp_rw [kidZ_eq_sum, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p _ => by ring
        have hSK : ∑ p : Fin n × Fin n,
            (∑ u : Fin n, ∑ v : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              invMetric g x u a * invMetric g x v b * kidSMat g x u v p * K x a b) * β x p.1 p.2 =
            innerMat g (kidS g β x) (K x) x := by
          unfold innerMat
          simp_rw [kidS_eq_sum]
          have hR : ∑ u : Fin n, ∑ v : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              invMetric g x u a * invMetric g x v b * (∑ p : Fin n × Fin n, kidSMat g x u v p * β x p.1 p.2) * K x a b =
              ∑ p : Fin n × Fin n, ∑ u : Fin n, ∑ v : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              invMetric g x u a * invMetric g x v b * kidSMat g x u v p * K x a b * β x p.1 p.2 := by
            have h1 : ∀ u v a b, invMetric g x u a * invMetric g x v b *
                (∑ p : Fin n × Fin n, kidSMat g x u v p * β x p.1 p.2) * K x a b =
                ∑ p : Fin n × Fin n, invMetric g x u a * invMetric g x v b * kidSMat g x u v p * K x a b * β x p.1 p.2 :=
              fun u v a b => by
                rw [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun p _ => by ring
            simp_rw [h1]
            have hs1 : ∀ u v a, ∑ b : Fin n, ∑ p : Fin n × Fin n,
                invMetric g x u a * invMetric g x v b * kidSMat g x u v p * K x a b * β x p.1 p.2 =
                ∑ p : Fin n × Fin n, ∑ b : Fin n,
                invMetric g x u a * invMetric g x v b * kidSMat g x u v p * K x a b * β x p.1 p.2 :=
              fun _ _ _ => Finset.sum_comm
            simp_rw [hs1]
            have hs2 : ∀ u v, ∑ a : Fin n, ∑ p : Fin n × Fin n, ∑ b : Fin n,
                invMetric g x u a * invMetric g x v b * kidSMat g x u v p * K x a b * β x p.1 p.2 =
                ∑ p : Fin n × Fin n, ∑ a : Fin n, ∑ b : Fin n,
                invMetric g x u a * invMetric g x v b * kidSMat g x u v p * K x a b * β x p.1 p.2 :=
              fun _ _ => Finset.sum_comm
            simp_rw [hs2]
            have hs3 : ∀ u, ∑ v : Fin n, ∑ p : Fin n × Fin n, ∑ a : Fin n, ∑ b : Fin n,
                invMetric g x u a * invMetric g x v b * kidSMat g x u v p * K x a b * β x p.1 p.2 =
                ∑ p : Fin n × Fin n, ∑ v : Fin n, ∑ a : Fin n, ∑ b : Fin n,
                invMetric g x u a * invMetric g x v b * kidSMat g x u v p * K x a b * β x p.1 p.2 :=
              fun _ => Finset.sum_comm
            simp_rw [hs3]
            exact Finset.sum_comm
          rw [hR]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp_rw [Finset.sum_mul]
        have hcomb : ∑ p : Fin n × Fin n,
            (((∑ u, ∑ v, invMetric g x u v * kidZMat g K x u v p) -
              (∑ u, ∑ v, ∑ a, ∑ b, invMetric g x u a * invMetric g x v b * kidSMat g x u v p * K x a b)) /
              ((n : ℝ) - 1)) * g x k j * β x p.1 p.2 =
            ((∑ p : Fin n × Fin n, (∑ u, ∑ v, invMetric g x u v * kidZMat g K x u v p) * β x p.1 p.2 -
              ∑ p : Fin n × Fin n, (∑ u, ∑ v, ∑ a, ∑ b,
                invMetric g x u a * invMetric g x v b * kidSMat g x u v p * K x a b) * β x p.1 p.2) /
              ((n : ℝ) - 1)) * g x k j := by
          rw [sub_div, sub_mul, Finset.sum_div, Finset.sum_div, Finset.sum_mul, Finset.sum_mul,
            ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun p _ => by ring
        rw [hcomb, htrZ, hSK]
      rw [hα_part, hβ_part]
      have htrQ : traceMat g (kidQ g K α β) x = traceMat g α x - traceMat g (kidZ g K β) x := by
        unfold traceMat kidQ
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [htrQ]
      unfold kidQ
      ring
    | inr r2 =>
      cases r2 with
      | inl j =>
        simp only [kidSourceOp, zero_mul, Finset.sum_const_zero, zero_add, add_zero, einsteinFlat]
        exact (kidS_eq_sum g β x k j).symm
      | inr q =>
        rcases q with ⟨⟨i, j⟩, hlt⟩
        simp only [kidSourceOp, zero_mul, Finset.sum_const_zero, zero_add, einsteinFlat]

        have hcovS : ∀ a b : Fin n,
            covDerivMat g (kidS g β) x a b k =
            ∑ p : Fin n × Fin n,
              ((pderiv a (fun y => kidSMat g y b k p) x -
                ∑ m : Fin n, (christoffel g x m a b * kidSMat g x m k p +
                              christoffel g x m a k * kidSMat g x b m p)) * β x p.1 p.2 +
               kidSMat g x b k p * pderiv a (fun y => β y p.1 p.2) x) := fun a b => by
          unfold covDerivMat
          have heqS : (fun y => kidS g β y b k) = fun y => ∑ p : Fin n × Fin n, kidSMat g y b k p * β y p.1 p.2 :=
            funext fun y => kidS_eq_sum g β y b k
          rw [heqS, pderiv_sum Finset.univ a fun p _ =>
            ((kidSMat_contDiffAt hg b k p).differentiableAt (by simp)).fun_mul
              ((contDiffAt_pi.mp (contDiffAt_pi.mp hβ p.1) p.2).differentiableAt (by simp))]
          simp_rw [fun p => pderiv_mul a ((kidSMat_contDiffAt hg b k p).differentiableAt (by simp))
            ((contDiffAt_pi.mp (contDiffAt_pi.mp hβ p.1) p.2).differentiableAt (by simp)),
            kidS_eq_sum]
          have hch : ∑ m : Fin n,
              (christoffel g x m a b * ∑ p : Fin n × Fin n, kidSMat g x m k p * β x p.1 p.2 +
               christoffel g x m a k * ∑ p : Fin n × Fin n, kidSMat g x b m p * β x p.1 p.2) =
              ∑ p : Fin n × Fin n, (∑ m : Fin n, (christoffel g x m a b * kidSMat g x m k p +
                christoffel g x m a k * kidSMat g x b m p)) * β x p.1 p.2 := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun m _ => by ring
          rw [hch, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun p _ => by ring
        rw [hcovS i j, hcovS j i]
        have hderiv_sum : ∀ p : Fin n × Fin n,
            ∑ l : Fin n, ((if l = i then kidSMat g x j k p else 0) -
              (if l = j then kidSMat g x i k p else 0)) * pderiv l (fun y => β y p.1 p.2) x =
            kidSMat g x j k p * pderiv i (fun y => β y p.1 p.2) x -
            kidSMat g x i k p * pderiv j (fun y => β y p.1 p.2) x := fun p => by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          simp
        simp_rw [hderiv_sum]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring

lemma adjEinsteinK_trace_and_S (hn : 2 ≤ n) {g K : Vec n → SMat n} {N : Vec n → ℝ}
    {Y : Vec n → Vec n} {x : Vec n} (hg : IsMetricAt g x) :
    traceMat g (adjEinsteinK g K N Y) x =
      2 * ((n : ℝ) - 1) * (divCovec g Y x + N x * traceMat g K x) ∧
    (∀ i j : Fin n,
      2 * kidS g (adjEinsteinK g K N Y) x i j = lieDerivMetric g Y x i j + 2 * N x * K x i j) := by
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have htr_lie : traceMat g (lieDerivMetric g Y) x = 2 * divCovec g Y x := by
    unfold traceMat lieDerivMetric divCovec
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hsw : ∑ i : Fin n, ∑ j : Fin n, invMetric g x i j * covDerivVec g Y x j i =
        ∑ i : Fin n, ∑ j : Fin n, invMetric g x i j * covDerivVec g Y x i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
        have hinv : invMetric g x i j = invMetric g x j i := isSymm_inv hg.symm i j
        rw [hinv]
    rw [hsw]; ring
  have htr_β : traceMat g (adjEinsteinK g K N Y) x =
      2 * ((n : ℝ) - 1) * (divCovec g Y x + N x * traceMat g K x) := by
    conv_lhs => unfold traceMat adjEinsteinK
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin n, ∑ j : Fin n,
        invMetric g x i j * (2 * (divCovec g Y x + N x * traceMat g K x) * g x i j) =
        2 * (divCovec g Y x + N x * traceMat g K x) * traceMat g g x := by
      conv_rhs => rhs; unfold traceMat
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ i : Fin n, ∑ j : Fin n,
        invMetric g x i j * (lieDerivMetric g Y x i j + 2 * N x * K x i j) =
        traceMat g (lieDerivMetric g Y) x + 2 * N x * traceMat g K x := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      conv_rhs => unfold traceMat
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, traceMat_metric hg, h2, htr_lie]
    ring
  refine ⟨htr_β, fun i j => ?_⟩
  unfold kidS
  rw [htr_β]
  have hdiv : 2 * ((n : ℝ) - 1) * (divCovec g Y x + N x * traceMat g K x) / ((n : ℝ) - 1) =
      2 * (divCovec g Y x + N x * traceMat g K x) := by field_simp [hn1]
  rw [hdiv]
  unfold adjEinsteinK
  ring

set_option maxHeartbeats 800000 in

theorem kid_prolongation_identity (hn : 2 ≤ n) {g K : Vec n → SMat n} {N : Vec n → ℝ}
    {Y : Vec n → Vec n} {x : Vec n}
    (hg : IsMetricAt g x) (hK : ContDiffAt ℝ ∞ K x) (hKs : ∀ᶠ y in 𝓝 x, IsSymm (K y))
    (hN : ContDiffAt ℝ ∞ N x) (hY : ContDiffAt ℝ ∞ Y x) (k : Fin n) (r : KIDIdx n) :
    pderiv k (fun y => kidState g N Y y r) x =
      (kidConnMat g K x k *ᵥ kidState g N Y x) r +
      (kidSourceOp g K k).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x r := by
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hinv_sym : ∀ a b, invMetric g x a b = invMetric g x b a := fun a b => isSymm_inv hg.symm a b
  have hKs0 : IsSymm (K x) := hKs.self_of_nhds

  have hβ_cd : ContDiffAt ℝ ∞ (adjEinsteinK g K N Y) x := by
    have hinv := invMetric_contDiffAt hg
    have hnabY := covDerivVec_contDiffAt hg hY
    have hdivY : ContDiffAt ℝ ∞ (divCovec g Y) x :=
      ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul (hnabY i j)
    have htrK : ContDiffAt ℝ ∞ (traceMat g K) x :=
      ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK i) j)
    refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    unfold adjEinsteinK lieDerivMetric
    exact ((contDiffAt_const.mul (hdivY.add (hN.mul htrK))).mul
      (contDiffAt_pi.mp (contDiffAt_pi.mp hg.contDiffAt i) j)).sub
      (((hnabY i j).add (hnabY j i)).add
        ((contDiffAt_const.mul hN).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK i) j)))
  rw [kidConnMat_mulVec, kidSourceOp_apply hg hβ_cd k r]
  obtain ⟨htr_β, hS_id⟩ := adjEinsteinK_trace_and_S hn (K := K) (N := N) (Y := Y) hg
  have hnabY_decomp : ∀ a b : Fin n,
      covDerivVec g Y x a b =
        omegaEntry (kidState g N Y x) a b - N x * K x a b + kidS g (adjEinsteinK g K N Y) x a b := fun a b => by
    rw [omegaEntry_kidState]
    have h2S := hS_id a b
    unfold lieDerivMetric at h2S
    linarith
  cases r with
  | inl u =>
    cases u
    simp [kidState, kidConnApply]
  | inr r1 =>
    cases r1 with
    | inl j =>

      let α := adjEinsteinH g K N Y
      let β := adjEinsteinK g K N Y
      let S := kidS g β x
      let Om : SMat n := fun a b => omegaEntry (kidState g N Y x) a b
      let tau := traceMat g K x
      let Ksq := innerMat g (K x) (K x) x
      let divK : Vec n := fun l => ∑ a, ∑ b, invMetric g x a b * covDerivMat g K x a b l
      let Xmat : SMat n := fun a b =>
        -N x * (ricci g x a b + tau * K x a b) +
        ∑ l, ∑ m, invMetric g x l m *
          (Y x m * covDerivMat g K x l a b + Om a m * K x l b + Om b m * K x l a)
      let trX := ∑ a, ∑ b, invMetric g x a b * Xmat a b
      let YdivK := ∑ l, ∑ b, invMetric g x l b * Y x b * divK l

      have hdivY_eq : divCovec g Y x = -N x * tau + traceMat g β x / (2 * ((n : ℝ) - 1)) := by
        have h : traceMat g β x / (2 * ((n : ℝ) - 1)) = divCovec g Y x + N x * tau := by
          dsimp only [β, tau]; rw [htr_β]; field_simp [hn1]
        linarith

      have hdivYK_eq : divYK g K Y x = -N x * Ksq + YdivK + innerMat g S (K x) x := by
        unfold divYK
        simp_rw [hnabY_decomp]
        have hOm_zero : ∑ m, ∑ a, ∑ l, ∑ b, invMetric g x m a * invMetric g x l b * (Om a b * K x m l) = 0 := by
          have hneg : ∑ m, ∑ a, ∑ l, ∑ b, invMetric g x m a * invMetric g x l b * (Om a b * K x m l) =
              -(∑ m, ∑ a, ∑ l, ∑ b, invMetric g x m a * invMetric g x l b * (Om a b * K x m l)) := by
            have hsw : ∀ (f : Fin n → Fin n → Fin n → Fin n → ℝ),
                ∑ m, ∑ a, ∑ l, ∑ b, f m a l b = ∑ l, ∑ b, ∑ m, ∑ a, f m a l b := fun f => by
              have h1 : ∀ m, ∑ a, ∑ l, ∑ b, f m a l b = ∑ l, ∑ b, ∑ a, f m a l b := fun m => by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
              simp_rw [h1]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
            conv_lhs => rw [hsw]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun l _ => ?_; rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun b _ => ?_; rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun m _ => ?_; rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hanti : Om a b = -Om b a := omegaEntry_antisymm _ a b
            rw [hanti, hKs0 m l]; ring
          linarith
        have hKsq_eq' : ∑ m, ∑ a, ∑ l, ∑ b, invMetric g x m a * invMetric g x l b * (N x * K x a b * K x m l) =
            N x * Ksq := by
          unfold Ksq innerMat
          simp_rw [Finset.mul_sum]
          have hsw : ∀ m, ∑ a, ∑ l, ∑ b, invMetric g x m a * invMetric g x l b * (N x * K x a b * K x m l) =
              ∑ l, ∑ a, ∑ b, N x * (invMetric g x m a * invMetric g x l b * K x m l * K x a b) := fun m => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun b _ => by ring
          exact Finset.sum_congr rfl fun m _ => hsw m
        have hSK_eq : ∑ m, ∑ a, ∑ l, ∑ b, invMetric g x m a * invMetric g x l b * (S a b * K x m l) =
            innerMat g S (K x) x := by
          unfold innerMat
          have hsw : ∀ m, ∑ a, ∑ l, ∑ b, invMetric g x m a * invMetric g x l b * (S a b * K x m l) =
              ∑ l, ∑ a, ∑ b, invMetric g x m a * invMetric g x l b * K x m l * S a b := fun m => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun b _ => by ring
          simp_rw [hsw]
          exact innerMat_comm hg
        have hYd_eq : ∑ m, ∑ a, ∑ l, ∑ b, invMetric g x m a * invMetric g x l b * (Y x b * covDerivMat g K x a m l) =
            YdivK := by
          unfold YdivK divK
          have hsw : ∀ (f : Fin n → Fin n → Fin n → Fin n → ℝ),
              ∑ m, ∑ a, ∑ l, ∑ b, f m a l b = ∑ l, ∑ b, ∑ a, ∑ m, f m a l b := fun f => by
            have h1 : ∀ m, ∑ a, ∑ l, ∑ b, f m a l b = ∑ l, ∑ b, ∑ a, f m a l b := fun m => by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
            simp_rw [h1]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
          rw [hsw]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
          rw [hinv_sym m a]; ring
        have hexp : ∑ m, ∑ a, ∑ l, ∑ b, invMetric g x m a * invMetric g x l b *
            ((Om a b - N x * K x a b + S a b) * K x m l + Y x b * covDerivMat g K x a m l) =
            (∑ m, ∑ a, ∑ l, ∑ b, invMetric g x m a * invMetric g x l b * (Om a b * K x m l)) -
            (∑ m, ∑ a, ∑ l, ∑ b, invMetric g x m a * invMetric g x l b * (N x * K x a b * K x m l)) +
            (∑ m, ∑ a, ∑ l, ∑ b, invMetric g x m a * invMetric g x l b * (S a b * K x m l)) +
            (∑ m, ∑ a, ∑ l, ∑ b, invMetric g x m a * invMetric g x l b * (Y x b * covDerivMat g K x a m l)) := by
          have hpt : ∀ m a l b, invMetric g x m a * invMetric g x l b *
              ((Om a b - N x * K x a b + S a b) * K x m l + Y x b * covDerivMat g K x a m l) =
              invMetric g x m a * invMetric g x l b * (Om a b * K x m l) -
              invMetric g x m a * invMetric g x l b * (N x * K x a b * K x m l) +
              invMetric g x m a * invMetric g x l b * (S a b * K x m l) +
              invMetric g x m a * invMetric g x l b * (Y x b * covDerivMat g K x a m l) :=
            fun _ _ _ _ => by ring
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [hexp, hOm_zero, hKsq_eq', hSK_eq, hYd_eq]; ring

      have hQ_eq : ∀ a b : Fin n,
          kidQ g K α β x a b =
            hessian g N x a b -
              (laplacian g N x - N x * Ksq + YdivK + innerMat g S (K x) x) * g x a b + Xmat a b := fun a b => by
        have hlieK : lieDerivMat g Y K x a b =
            (∑ l, ∑ m, invMetric g x l m *
              (Y x m * covDerivMat g K x l a b + Om a m * K x l b + Om b m * K x l a)) -
            2 * N x * matSquare g K x a b +
            (∑ l, ∑ m, invMetric g x l m * (S a m * K x l b + S b m * K x a l)) := by
          unfold lieDerivMat
          simp_rw [hnabY_decomp]
          have hK2 : ∑ l, ∑ m, invMetric g x l m * (N x * K x a m * K x l b + N x * K x b m * K x l a) =
              2 * N x * matSquare g K x a b := by
            unfold matSquare
            simp_rw [mul_add, Finset.sum_add_distrib]
            have h1 : ∑ l, ∑ m, invMetric g x l m * (N x * K x a m * K x l b) =
                N x * ∑ m, ∑ l, K x a m * invMetric g x m l * K x l b := by
              rw [Finset.mul_sum, Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ => by rw [hinv_sym l m]; ring
            have h2 : ∑ l, ∑ m, invMetric g x l m * (N x * K x b m * K x l a) =
                N x * ∑ m, ∑ l, K x a m * invMetric g x m l * K x l b := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun m _ => by rw [hKs0 l a, hKs0 b m]; ring
            rw [h1, h2]; ring
          have hexp : ∑ l, ∑ m, invMetric g x l m *
              (Y x m * covDerivMat g K x l a b + (Om a m - N x * K x a m + S a m) * K x l b +
               (Om b m - N x * K x b m + S b m) * K x l a) =
              (∑ l, ∑ m, invMetric g x l m *
                (Y x m * covDerivMat g K x l a b + Om a m * K x l b + Om b m * K x l a)) -
              (∑ l, ∑ m, invMetric g x l m * (N x * K x a m * K x l b + N x * K x b m * K x l a)) +
              (∑ l, ∑ m, invMetric g x l m * (S a m * K x l b + S b m * K x a l)) := by
            have hpt : ∀ l m, invMetric g x l m *
                (Y x m * covDerivMat g K x l a b + (Om a m - N x * K x a m + S a m) * K x l b +
                 (Om b m - N x * K x b m + S b m) * K x l a) =
                invMetric g x l m * (Y x m * covDerivMat g K x l a b + Om a m * K x l b + Om b m * K x l a) -
                invMetric g x l m * (N x * K x a m * K x l b + N x * K x b m * K x l a) +
                invMetric g x l m * (S a m * K x l b + S b m * K x a l) := fun l m => by
              rw [hKs0 l a]; ring
            simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [hexp, hK2]
        unfold kidQ kidZ α adjEinsteinH adjScalar
        rw [hlieK, hdivY_eq, hdivYK_eq]
        dsimp only [Xmat, tau, S]
        ring

      have hPhi_eq :
          laplacian g N x - N x * Ksq + YdivK + innerMat g S (K x) x =
            (trX + N x * Ksq - YdivK) / ((n : ℝ) - 1) -
            (traceMat g (kidQ g K α β) x + innerMat g S (K x) x) / ((n : ℝ) - 1) := by
        have htrQ : traceMat g (kidQ g K α β) x =
            laplacian g N x - (n : ℝ) * (laplacian g N x - N x * Ksq + YdivK + innerMat g S (K x) x) + trX := by
          unfold traceMat
          simp_rw [hQ_eq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have hg_tr : ∑ a : Fin n, ∑ b : Fin n, invMetric g x a b *
              ((laplacian g N x - N x * Ksq + YdivK + innerMat g S (K x) x) * g x a b) =
              (n : ℝ) * (laplacian g N x - N x * Ksq + YdivK + innerMat g S (K x) x) := by
            have h1 : ∑ a : Fin n, ∑ b : Fin n, invMetric g x a b *
                ((laplacian g N x - N x * Ksq + YdivK + innerMat g S (K x) x) * g x a b) =
                (laplacian g N x - N x * Ksq + YdivK + innerMat g S (K x) x) * traceMat g g x := by
              unfold traceMat
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
            rw [h1, traceMat_metric hg]; ring
          rw [hg_tr]
          change laplacian g N x - (n : ℝ) * (laplacian g N x - N x * Ksq + YdivK + innerMat g S (K x) x) + trX = _
          ring
        have hlin : ((n : ℝ) - 1) * (laplacian g N x - N x * Ksq + YdivK + innerMat g S (K x) x) =
            (trX + N x * Ksq - YdivK) - (traceMat g (kidQ g K α β) x + innerMat g S (K x) x) := by
          linarith
        field_simp [hn1]
        linarith

      have hhess_kj : pderiv k (fun y => pderiv j N y) x =
          hessian g N x k j + ∑ l : Fin n, christoffel g x l k j * pderiv l N x := by
        unfold hessian covDerivVec; ring
      change pderiv k (fun y => pderiv j N y) x = _
      rw [hhess_kj]
      have hQkj := hQ_eq k j
      have hhess_sol : hessian g N x k j =
          -Xmat k j + (laplacian g N x - N x * Ksq + YdivK + innerMat g S (K x) x) * g x k j +
            kidQ g K α β x k j := by linarith
      rw [hhess_sol, hPhi_eq]
      dsimp only [kidConnApply, kidState, Xmat, trX, YdivK, divK, tau, Ksq, Om, S, α, β]
      ring
    | inr r2 =>
      cases r2 with
      | inl j =>

        change pderiv k (fun y => Y y j) x = _
        have h1 : pderiv k (fun y => Y y j) x =
            covDerivVec g Y x k j + ∑ l : Fin n, christoffel g x l k j * Y x l := by
          unfold covDerivVec; ring
        rw [h1, hnabY_decomp k j]
        dsimp only [kidConnApply, kidState]
        ring
      | inr q =>

        rcases q with ⟨⟨i, j⟩, hlt⟩
        have hkp := killing_prolongation hg hY k i j

        have hlie_ev : ∀ᶠ y in 𝓝 x, ∀ a b : Fin n,
            lieDerivMetric g Y y a b =
              2 * kidS g (adjEinsteinK g K N Y) y a b - 2 * N y * K y a b := by
          filter_upwards [hg.eventually] with y hy
          intro a b
          have h2S := (adjEinsteinK_trace_and_S hn (K := K) (N := N) (Y := Y) hy).2 a b
          linarith
        have hS_cd : ∀ a b, ContDiffAt ℝ ∞ (fun y => kidS g (adjEinsteinK g K N Y) y a b) x := fun a b => by
          have heq : (fun y => kidS g (adjEinsteinK g K N Y) y a b) =
              fun y => ∑ p : Fin n × Fin n, kidSMat g y a b p * adjEinsteinK g K N Y y p.1 p.2 :=
            funext fun y => kidS_eq_sum g (adjEinsteinK g K N Y) y a b
          rw [heq]
          exact ContDiffAt.sum fun p _ =>
            (kidSMat_contDiffAt hg a b p).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hβ_cd p.1) p.2)
        have hcov_lie : ∀ a b c : Fin n,
            covDerivMat g (lieDerivMetric g Y) x a b c =
              2 * covDerivMat g (kidS g (adjEinsteinK g K N Y)) x a b c -
              2 * (pderiv a N x * K x b c + N x * covDerivMat g K x a b c) := fun a b c => by
          unfold covDerivMat
          have hev_bc : (fun y => lieDerivMetric g Y y b c) =ᶠ[𝓝 x]
              fun y => 2 * kidS g (adjEinsteinK g K N Y) y b c - 2 * (N y * K y b c) :=
            hlie_ev.mono fun y hy => by linarith [hy b c]
          rw [pderiv_congr a hev_bc,
            pderiv_sub a ((contDiffAt_const.mul (hS_cd b c)).differentiableAt (by simp))
              ((contDiffAt_const.mul (hN.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK b) c))).differentiableAt (by simp)),
            pderiv_const_mul a 2 ((hS_cd b c).differentiableAt (by simp)),
            pderiv_const_mul a 2 ((hN.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK b) c)).differentiableAt (by simp)),
            pderiv_mul a (hN.differentiableAt (by simp))
              ((contDiffAt_pi.mp (contDiffAt_pi.mp hK b) c).differentiableAt (by simp))]
          have h0 := hlie_ev.self_of_nhds
          simp_rw [h0]
          have hsum : ∑ m : Fin n,
              (christoffel g x m a b * (2 * kidS g (adjEinsteinK g K N Y) x m c - 2 * N x * K x m c) +
               christoffel g x m a c * (2 * kidS g (adjEinsteinK g K N Y) x b m - 2 * N x * K x b m)) =
              2 * (∑ m : Fin n, (christoffel g x m a b * kidS g (adjEinsteinK g K N Y) x m c +
                                 christoffel g x m a c * kidS g (adjEinsteinK g K N Y) x b m)) -
              2 * N x * (∑ m : Fin n, (christoffel g x m a b * K x m c +
                                       christoffel g x m a c * K x b m)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun m _ => by ring
          rw [hsum]; ring
        have hOm_cov : pderiv k (fun y => kidState g N Y y (Sum.inr (Sum.inr (Sum.inr ⟨(i, j), hlt⟩)))) x =
            covDerivMat g (fun y a b => (1 / 2 : ℝ) * (covDerivVec g Y y a b - covDerivVec g Y y b a)) x k i j +
            ∑ l : Fin n, (christoffel g x l k i * omegaEntry (kidState g N Y x) l j +
                          christoffel g x l k j * omegaEntry (kidState g N Y x) i l) := by
          simp_rw [omegaEntry_kidState]
          unfold covDerivMat kidState
          ring
        rw [hOm_cov, hkp, hcov_lie i j k, hcov_lie j i k]
        dsimp only [kidConnApply, kidState]
        ring

def kidCurvOp (g K : Vec n → SMat n) (m k : Fin n) : DiffOp2 n (EAdjIdx n) (KIDIdx n) :=
  DiffOp2.add
    (DiffOp2.sub (DiffOp2.pderivLeft m (kidSourceOp g K k)) (DiffOp2.pderivLeft k (kidSourceOp g K m)))
    (DiffOp2.sub
      (DiffOp2.leftMul (fun x => kidConnMat g K x k) (kidSourceOp g K m))
      (DiffOp2.leftMul (fun x => kidConnMat g K x m) (kidSourceOp g K k)))

lemma kidConnMat_contDiffAt {g K : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hK : ContDiffAt ℝ ∞ K x) (k : Fin n) (r c : KIDIdx n) :
    ContDiffAt ℝ ∞ (fun y => kidConnMat g K y k r c) x := by
  unfold kidConnMat kidConnApply
  dsimp only
  have hinv := invMetric_contDiffAt hg
  have htrK : ContDiffAt ℝ ∞ (traceMat g K) x :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK i) j)
  have hKsq : ContDiffAt ℝ ∞ (fun y => innerMat g (K y) (K y) y) x :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.sum fun a _ =>
      ContDiffAt.sum fun b _ =>
        (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) a).mul
          (contDiffAt_pi.mp (contDiffAt_pi.mp hinv j) b)).mul
          (contDiffAt_pi.mp (contDiffAt_pi.mp hK i) j)).mul
          (contDiffAt_pi.mp (contDiffAt_pi.mp hK a) b)
  have hnabK : ∀ a b d, ContDiffAt ℝ ∞ (fun y => covDerivMat g K y a b d) x :=
    fun a b d => covDerivMat_contDiffAt hg hK a b d
  have hdivK : ∀ l, ContDiffAt ℝ ∞ (fun y => ∑ a, ∑ b, invMetric g y a b * covDerivMat g K y a b l) x := fun l =>
    ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
      (contDiffAt_pi.mp (contDiffAt_pi.mp hinv a) b).mul (hnabK a b l)
  have hXmat : ∀ a b, ContDiffAt ℝ ∞ (fun y =>
      -(Pi.single (M := fun _ : KIDIdx n => ℝ) c (1 : ℝ) (Sum.inl ())) *
        (ricci g y a b + traceMat g K y * K y a b) +
      ∑ l, ∑ m, invMetric g y l m *
        (Pi.single (M := fun _ : KIDIdx n => ℝ) c (1 : ℝ) (Sum.inr (Sum.inr (Sum.inl m))) *
          covDerivMat g K y l a b +
         omegaEntry (Pi.single (M := fun _ : KIDIdx n => ℝ) c (1 : ℝ)) a m * K y l b +
         omegaEntry (Pi.single (M := fun _ : KIDIdx n => ℝ) c (1 : ℝ)) b m * K y l a)) x := fun a b => by
    refine ((contDiffAt_const (c := -(Pi.single (M := fun _ : KIDIdx n => ℝ) c (1 : ℝ) (Sum.inl ())))).mul ?_).add ?_
    · exact (ricci_contDiffAt hg a b).add (htrK.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK a) b))
    · exact ContDiffAt.sum fun l _ => ContDiffAt.sum fun m _ =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp hinv l) m).mul
          (((contDiffAt_const.mul (hnabK l a b)).add
            (contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK l) b))).add
            (contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK l) a)))
  cases r with
  | inl u => exact contDiffAt_const
  | inr r1 =>
    cases r1 with
    | inl j =>
      refine (((hXmat k j).neg.add ((((ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp hinv a) b).mul (hXmat a b)).add
        (contDiffAt_const.mul hKsq)).sub
        (ContDiffAt.sum fun l _ => ContDiffAt.sum fun b _ =>
          ((contDiffAt_pi.mp (contDiffAt_pi.mp hinv l) b).mul contDiffAt_const).mul (hdivK l))).div_const _ |>.mul
        (contDiffAt_pi.mp (contDiffAt_pi.mp hg.contDiffAt k) j))).add
        (ContDiffAt.sum fun l _ => (christoffel_contDiffAt hg l k j).mul contDiffAt_const))
    | inr r2 =>
      cases r2 with
      | inl j =>
        exact (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK k) j))).add
          (ContDiffAt.sum fun l _ => (christoffel_contDiffAt hg l k j).mul contDiffAt_const)
      | inr q =>
        rcases q with ⟨⟨i, j⟩, hlt⟩
        exact ((ContDiffAt.sum fun l _ => (riemann_contDiffAt hg l k i j).mul contDiffAt_const).add
          (((contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK j) k)).add
            (contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK i) k))).sub
            (contDiffAt_const.mul ((hnabK i j k).sub (hnabK j i k))))).add
          (ContDiffAt.sum fun l _ =>
            ((christoffel_contDiffAt hg l k i).mul contDiffAt_const).add
            ((christoffel_contDiffAt hg l k j).mul contDiffAt_const))

lemma kidCurvMat_contDiffAt {g K : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hK : ContDiffAt ℝ ∞ K x) (m k : Fin n) (r c : KIDIdx n) :
    ContDiffAt ℝ ∞ (fun y => kidCurvMat g K y m k r c) x := by
  unfold kidCurvMat
  refine ((pderiv_contDiffAt m (kidConnMat_contDiffAt hg hK k r c)).sub
    (pderiv_contDiffAt k (kidConnMat_contDiffAt hg hK m r c))).add ?_
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  exact (ContDiffAt.sum fun s _ => (kidConnMat_contDiffAt hg hK k r s).mul (kidConnMat_contDiffAt hg hK m s c)).sub
    (ContDiffAt.sum fun s _ => (kidConnMat_contDiffAt hg hK m r s).mul (kidConnMat_contDiffAt hg hK k s c))

lemma kidGram_contDiffAt {g K : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hK : ContDiffAt ℝ ∞ K x) (r c : KIDIdx n) :
    ContDiffAt ℝ ∞ (fun y => kidGram g K y r c) x := by
  unfold kidGram
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact ContDiffAt.sum fun m _ => ContDiffAt.sum fun k _ => ContDiffAt.sum fun s _ =>
    (kidCurvMat_contDiffAt hg hK m k s r).mul (kidCurvMat_contDiffAt hg hK m k s c)

lemma kidCurvOp_smoothOn {g K : Vec n → SMat n} {U : Set (Vec n)}
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x) (m k : Fin n) :
    (kidCurvOp g K m k).SmoothOn U :=
  DiffOp2.smoothOn_add
    (DiffOp2.smoothOn_sub
      (DiffOp2.smoothOn_pderivLeft m (kidSourceOp_smoothOn hg hK k))
      (DiffOp2.smoothOn_pderivLeft k (kidSourceOp_smoothOn hg hK m)))
    (DiffOp2.smoothOn_sub
      (DiffOp2.smoothOn_leftMul (fun x hx r c => kidConnMat_contDiffAt (hg x hx) (hK x hx) k r c)
        (kidSourceOp_smoothOn hg hK m))
      (DiffOp2.smoothOn_leftMul (fun x hx r c => kidConnMat_contDiffAt (hg x hx) (hK x hx) m r c)
        (kidSourceOp_smoothOn hg hK k)))

lemma kidCurvOp_apply (hn : 2 ≤ n) {g K : Vec n → SMat n} {N : Vec n → ℝ} {Y : Vec n → Vec n}
    {U : Set (Vec n)} (hU : IsOpen U) (hg : ∀ x ∈ U, IsMetricAt g x)
    (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x)) {x : Vec n} (hx : x ∈ U)
    (hN : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ N y) (hY : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Y y) (m k : Fin n) :
    (kidCurvOp g K m k).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x =
      -(kidCurvMat g K x m k *ᵥ kidState g N Y x) := by
  have hgx := hg x hx
  have hKx := (hK x hx).1
  have hNx := hN.self_of_nhds
  have hYx := hY.self_of_nhds
  have hinv := invMetric_contDiffAt hgx
  have hnabY := covDerivVec_contDiffAt hgx hYx
  have hdivY : ContDiffAt ℝ ∞ (divCovec g Y) x :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul (hnabY i j)
  have htrK : ContDiffAt ℝ ∞ (traceMat g K) x :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hKx i) j)
  have hflat_cd : ContDiffAt ℝ ∞ (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x := by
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
        ((contDiffAt_const.mul hNx).mul (hKsq.sub (htrK.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hKx p.1) p.2))))).add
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
  have hM : ∀ a r c, ContDiffAt ℝ ∞ (fun y => kidConnMat g K y a r c) x :=
    fun a r c => kidConnMat_contDiffAt hgx hKx a r c
  have hW : ∀ c, ContDiffAt ℝ ∞ (fun y => kidState g N Y y c) x := fun c => by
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
  have hS : ∀ a r, ContDiffAt ℝ ∞ (fun y =>
      (kidSourceOp g K a).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) y r) x :=
    fun a r => contDiffAt_pi.mp
      (DiffOp2.contDiffAt_apply hx (kidSourceOp_smoothOn hg (fun y hy => (hK y hy).1) a) hflat_cd) r
  have heq : ∀ᶠ y in 𝓝 x, ∀ a r, pderiv a (fun z => kidState g N Y z r) y =
      (kidConnMat g K y a *ᵥ kidState g N Y y) r +
      (kidSourceOp g K a).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) y r := by
    filter_upwards [hU.mem_nhds hx, eventually_eventually_nhds.mpr (hU.mem_nhds hx), hN, hY] with y hy hUy hNy hYy
    exact fun a r => kid_prolongation_identity hn (hg y hy) (hK y hy).1 (hUy.mono fun z hz => (hK z hz).2) hNy hYy a r
  have hprol := prolongation_curv_identity hM hW hS heq m k
  have hcurv : kidCurvMat g K x m k = connCurv (kidConnMat g K) x m k := rfl
  rw [hcurv, hprol, neg_neg]
  unfold kidCurvOp
  rw [DiffOp2.apply_add, DiffOp2.apply_sub, DiffOp2.apply_sub,
    DiffOp2.apply_pderivLeft hx (kidSourceOp_smoothOn hg (fun y hy => (hK y hy).1) k)
      (fun y _ i j => kidSourceOp_c2_zero g K k i j y) hU hflat_cd m,
    DiffOp2.apply_pderivLeft hx (kidSourceOp_smoothOn hg (fun y hy => (hK y hy).1) m)
      (fun y _ i j => kidSourceOp_c2_zero g K m i j y) hU hflat_cd k,
    DiffOp2.apply_leftMul, DiffOp2.apply_leftMul]
  funext r
  simp only [Pi.add_apply, Pi.sub_apply]
  have hpd_k : pderiv m ((kidSourceOp g K k).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y))) x r =
      pderiv m (fun y => (kidSourceOp g K k).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) y r) x :=
    (pderiv_pi_apply m r ((DiffOp2.contDiffAt_apply hx (kidSourceOp_smoothOn hg (fun y hy => (hK y hy).1) k) hflat_cd).differentiableAt (by simp))).symm
  have hpd_m : pderiv k ((kidSourceOp g K m).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y))) x r =
      pderiv k (fun y => (kidSourceOp g K m).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) y r) x :=
    (pderiv_pi_apply k r ((DiffOp2.contDiffAt_apply hx (kidSourceOp_smoothOn hg (fun y hy => (hK y hy).1) m) hflat_cd).differentiableAt (by simp))).symm
  rw [hpd_k, hpd_m]
  ring

def kidGramOp (g K : Vec n → SMat n) : DiffOp2 n (EAdjIdx n) (KIDIdx n) :=
  DiffOp2.sumFinset Finset.univ fun m : Fin n =>
    DiffOp2.sumFinset Finset.univ fun k : Fin n =>
      DiffOp2.leftMul (fun x => -(kidCurvMat g K x m k)ᵀ) (kidCurvOp g K m k)

lemma kidGramOp_smoothOn {g K : Vec n → SMat n} {U : Set (Vec n)}
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x) :
    (kidGramOp g K).SmoothOn U :=
  DiffOp2.smoothOn_sumFinset Finset.univ fun m _ =>
    DiffOp2.smoothOn_sumFinset Finset.univ fun k _ =>
      DiffOp2.smoothOn_leftMul
        (fun x hx r c => (kidCurvMat_contDiffAt (hg x hx) (hK x hx) m k c r).neg)
        (kidCurvOp_smoothOn hg hK m k)

lemma kidGramOp_apply (hn : 2 ≤ n) {g K : Vec n → SMat n} {N : Vec n → ℝ} {Y : Vec n → Vec n}
    {U : Set (Vec n)} (hU : IsOpen U) (hg : ∀ x ∈ U, IsMetricAt g x)
    (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x)) {x : Vec n} (hx : x ∈ U)
    (hN : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ N y) (hY : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Y y) :
    (kidGramOp g K).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x =
      kidGram g K x *ᵥ kidState g N Y x := by
  unfold kidGramOp
  rw [DiffOp2.apply_sumFinset]
  have hinner : ∀ m : Fin n,
      (DiffOp2.sumFinset Finset.univ fun k : Fin n =>
        DiffOp2.leftMul (fun y => -(kidCurvMat g K y m k)ᵀ) (kidCurvOp g K m k)).apply
        (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x =
      ∑ k : Fin n, ((kidCurvMat g K x m k)ᵀ * kidCurvMat g K x m k) *ᵥ kidState g N Y x := fun m => by
    rw [DiffOp2.apply_sumFinset]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [DiffOp2.apply_leftMul, kidCurvOp_apply hn hU hg hK hx hN hY m k,
      Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec]
  simp_rw [hinner]
  funext r
  unfold kidGram
  simp only [Finset.sum_apply, Matrix.sum_mulVec]

def einsteinLeftInv (g K : Vec n → SMat n) : DiffOp2 n (EAdjIdx n) (ENYIdx n) :=
  DiffOp2.leftMul
    (fun x u c => ((kidGram g K x).det⁻¹ • (kidGram g K x).adjugate) (kidStateIdx u) c)
    (kidGramOp g K)

lemma einsteinLeftInv_smoothOn {g K : Vec n → SMat n} {U : Set (Vec n)}
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x)
    (hnk : ∀ x ∈ U, NoKIDJet g K x) :
    (einsteinLeftInv g K).SmoothOn U := by
  refine DiffOp2.smoothOn_leftMul ?_ (kidGramOp_smoothOn hg hK)
  intro x hx u c
  let e : KIDIdx n ≃ Fin (Fintype.card (KIDIdx n)) := Fintype.equivFin (KIDIdx n)
  let G_fin : Vec n → SMat (Fintype.card (KIDIdx n)) :=
    fun y a b => kidGram g K y (e.symm a) (e.symm b)
  have hG_cd : ContDiffAt ℝ ∞ G_fin x :=
    contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b =>
      kidGram_contDiffAt (hg x hx) (hK x hx) (e.symm a) (e.symm b)
  have hdet_eq : (fun y => (kidGram g K y).det) = fun y => matDet (G_fin y) := by
    funext y
    have hre : Matrix.reindex e e (kidGram g K y) = toMat (G_fin y) := by ext a b; rfl
    rw [← Matrix.det_reindex_self e (kidGram g K y), hre]; rfl
  have hadj_eq : (fun y => (kidGram g K y).adjugate (kidStateIdx u) c) =
      fun y => (toMat (G_fin y)).adjugate (e (kidStateIdx u)) (e c) := by
    funext y
    have hre : Matrix.reindex e e (kidGram g K y) = toMat (G_fin y) := by ext a b; rfl
    rw [← hre, Matrix.adjugate_reindex]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  have hdet_cd : ContDiffAt ℝ ∞ (fun y => (kidGram g K y).det) x := by
    rw [hdet_eq]; exact contDiff_matrix_det.contDiffAt.comp x hG_cd
  have hadj_cd : ContDiffAt ℝ ∞ (fun y => (kidGram g K y).adjugate (kidStateIdx u) c) x := by
    rw [hadj_eq]
    exact contDiffAt_pi.mp (contDiffAt_pi.mp (contDiff_matrix_adjugate.contDiffAt.comp x hG_cd) _) _
  exact (hdet_cd.inv (hnk x hx).2.2.2.ne').mul hadj_cd

theorem einsteinLeftInv_apply (hn : 2 ≤ n) {g K : Vec n → SMat n} {N : Vec n → ℝ} {Y : Vec n → Vec n}
    {U : Set (Vec n)} (hU : IsOpen U) (hg : ∀ x ∈ U, IsMetricAt g x)
    (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x)) {x : Vec n} (hx : x ∈ U)
    (hnk : NoKIDJet g K x) (hN : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ N y)
    (hY : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Y y) (u : ENYIdx n) :
    (einsteinLeftInv g K).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x u =
      match u with | Sum.inl () => N x | Sum.inr a => Y x a := by
  let A : Vec n → Matrix (ENYIdx n) (KIDIdx n) ℝ :=
    fun y v c => ((kidGram g K y).det⁻¹ • (kidGram g K y).adjugate) (kidStateIdx v) c
  have happ : (einsteinLeftInv g K).apply
      (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x =
      A x *ᵥ (kidGramOp g K).apply
        (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x :=
    DiffOp2.apply_leftMul A (kidGramOp g K) _ x
  rw [happ, kidGramOp_apply hn hU hg hK hx hN hY]
  have hrec : ((kidGram g K x).det⁻¹ • (kidGram g K x).adjugate) * kidGram g K x = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hnk.2.2.2.ne', one_smul]
  change (A x *ᵥ (kidGram g K x *ᵥ kidState g N Y x)) u = _
  have hrow : (A x *ᵥ (kidGram g K x *ᵥ kidState g N Y x)) u =
      (((kidGram g K x).det⁻¹ • (kidGram g K x).adjugate) *ᵥ (kidGram g K x *ᵥ kidState g N Y x)) (kidStateIdx u) := rfl
  rw [hrow, Matrix.mulVec_mulVec, hrec, Matrix.one_mulVec]
  cases u with
  | inl w => cases w; rfl
  | inr a => rfl

theorem noKIDJet_implies_noKIDOn (hn : 2 ≤ n) {g K : Vec n → SMat n} {U : Set (Vec n)}
    (hU : IsOpen U) (hg : ∀ x ∈ U, IsMetricAt g x)
    (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x))
    (hnk : ∀ x ∈ U, NoKIDJet g K x) :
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
  have hN0 := einsteinLeftInv_apply hn hU hg hK hx (hnk x hx)
    (Eventually.of_forall fun _ => hN_cd.contDiffAt)
    (Eventually.of_forall fun _ => hY_cd.contDiffAt) (Sum.inl ())
  rw [(einsteinLeftInv g K).apply_eq_zero_of_eventuallyEq_zero hzero] at hN0
  refine ⟨hN0.symm, funext fun a => ?_⟩
  have hYa := einsteinLeftInv_apply hn hU hg hK hx (hnk x hx)
    (Eventually.of_forall fun _ => hN_cd.contDiffAt)
    (Eventually.of_forall fun _ => hY_cd.contDiffAt) (Sum.inr a)
  rw [(einsteinLeftInv g K).apply_eq_zero_of_eventuallyEq_zero hzero] at hYa
  exact hYa.symm

def einsteinInputWeight (g : Vec n → SMat n) (ρ : Vec n → ℝ) (J : Vec n → Vec n)
    (x : Vec n) : ENYIdx n → ℝ
  | Sum.inl () => volDensity g x * ρ x
  | Sum.inr b => volDensity g x * ∑ a : Fin n, invMetric g x a b * J x a

def einsteinRightInv (g K : Vec n → SMat n) (ρ : Vec n → ℝ) (J : Vec n → Vec n) :
    Vec n → SMat n × SMat n :=
  let w := (einsteinLeftInv g K).adj.apply (einsteinInputWeight g ρ J)
  fun x => (scalarMetricWeight g (fun y p => w y (Sum.inl p)) x,
            scalarMetricWeight g (fun y p => w y (Sum.inr p)) x)

lemma einsteinRightInv_symm (g K : Vec n → SMat n) (ρ : Vec n → ℝ) (J : Vec n → Vec n) (x : Vec n) :
    IsSymm (einsteinRightInv g K ρ J x).1 ∧ IsSymm (einsteinRightInv g K ρ J x).2 := by
  refine ⟨fun p q => ?_, fun p q => ?_⟩ <;> (unfold einsteinRightInv scalarMetricWeight; ring)

lemma einsteinRightInv_off (g K : Vec n → SMat n) {ρ : Vec n → ℝ} {J : Vec n → Vec n}
    {Kset : Set (Vec n)} (hK : IsClosed Kset)
    (hρ : ∀ x ∉ Kset, ρ x = 0) (hJ : ∀ x ∉ Kset, J x = 0) :
    ∀ x ∉ Kset, einsteinRightInv g K ρ J x = (0, 0) := by
  intro x hx
  have hnear : einsteinInputWeight g ρ J =ᶠ[𝓝 x] 0 := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    funext u
    cases u with
    | inl v => cases v; simp [einsteinInputWeight, hρ y hy]
    | inr b => simp [einsteinInputWeight, hJ y hy]
  have hw0 := (einsteinLeftInv g K).adj.apply_eq_zero_of_eventuallyEq_zero hnear
  apply Prod.ext <;>
    (funext p q; unfold einsteinRightInv scalarMetricWeight; simp [hw0])

lemma einsteinRightInv_contDiffAt {g K : Vec n → SMat n} {ρ : Vec n → ℝ} {J : Vec n → Vec n}
    {U : Set (Vec n)} (hU : IsOpen U) (hg : ∀ x ∈ U, IsMetricAt g x)
    (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x) (hnk : ∀ x ∈ U, NoKIDJet g K x)
    {x : Vec n} (hx : x ∈ U) (hρ : ContDiffAt ℝ ∞ ρ x) (hJ : ContDiffAt ℝ ∞ J x) :
    ContDiffAt ℝ ∞ (einsteinRightInv g K ρ J) x := by
  have _ := hU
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
  have hw_cd := DiffOp2.contDiffAt_apply hx
    (DiffOp2.adj_smoothOn (einsteinLeftInv_smoothOn hg hK hnk)) hin_cd
  have hwt : ∀ (sel : Fin n × Fin n → EAdjIdx n),
      ContDiffAt ℝ ∞ (scalarMetricWeight g (fun y p =>
        (einsteinLeftInv g K).adj.apply (einsteinInputWeight g ρ J) y (sel p))) x := fun sel => by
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

theorem einsteinRightInv_solves (hn : 2 ≤ n) {U : Set (Vec n)} (hU : IsOpen U)
    {g K : Vec n → SMat n} {ρ : Vec n → ℝ} {J : Vec n → Vec n}
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x))
    (hnk : ∀ x ∈ U, NoKIDJet g K x)
    (hρ : ∀ x ∈ U, ContDiffAt ℝ ∞ ρ x) (hJ : ∀ x ∈ U, ContDiffAt ℝ ∞ J x) :
    ∀ x ∈ U, linEinstein g K (fun y => (einsteinRightInv g K ρ J y).1)
      (fun y => (einsteinRightInv g K ρ J y).2) x = (ρ x, J x) := by
  let h : Vec n → SMat n := fun y => (einsteinRightInv g K ρ J y).1
  let k : Vec n → SMat n := fun y => (einsteinRightInv g K ρ J y).2
  have hh_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ h x := fun x hx =>
    (einsteinRightInv_contDiffAt hU hg (fun y hy => (hK y hy).1) hnk hx (hρ x hx) (hJ x hx)).fst
  have hk_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ k x := fun x hx =>
    (einsteinRightInv_contDiffAt hU hg (fun y hy => (hK y hy).1) hnk hx (hρ x hx) (hJ x hx)).snd
  have hh_sym : ∀ x, IsSymm (h x) := fun x => (einsteinRightInv_symm g K ρ J x).1
  have hk_sym : ∀ x, IsSymm (k x) := fun x => (einsteinRightInv_symm g K ρ J x).2

  have hweak : ∀ (N : Vec n → ℝ) (Y : Vec n → Vec n),
      ContDiff ℝ ∞ N → ContDiff ℝ ∞ Y →
      HasCompactSupport N → HasCompactSupport Y →
      tsupport N ⊆ U → tsupport Y ⊆ U →
      ∫ x : Vec n, ((linHamiltonian g K h k x - ρ x) * N x +
        innerVec g (linMomentum g K h k x - J x) (Y x) x) * volDensity g x = 0 := by
    intro N Y hN_cd hY_cd hN_cs hY_cs hN_supp hY_supp
    have hK_cd_U : ∀ x ∈ U, ContDiffAt ℝ ∞ K x := fun x hx => (hK x hx).1
    let C : Set (Vec n) := tsupport N ∪ tsupport Y
    have hC_comp : IsCompact C := hN_cs.union hY_cs
    have hC_sub : C ⊆ U := Set.union_subset hN_supp hY_supp

    let W : Vec n → Fin n → ℝ := fun y a =>
      volDensity g y * ∑ j : Fin n, invMetric g y a j * einsteinFlux g K h k N Y y j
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
    have hW_cd : ∀ a : Fin n, ContDiff ℝ ∞ (fun y => W y a) := fun a => by
      rw [contDiff_iff_contDiffAt]; intro x
      by_cases hx : x ∈ U
      · have hgx := hg x hx; have hKx := (hK x hx).1; have hinv := invMetric_contDiffAt hgx
        have hdh : ∀ c p q, ContDiffAt ℝ ∞ (fun y => covDerivMat g h y c p q) x :=
          fun c p q => covDerivMat_contDiffAt hgx (hh_cd x hx) c p q
        have htr : ∀ (T : Vec n → SMat n), ContDiffAt ℝ ∞ T x → ContDiffAt ℝ ∞ (traceMat g T) x := fun T hT =>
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
    have hW_cs : ∀ a : Fin n, HasCompactSupport (fun y => W y a) := fun a =>
      HasCompactSupport.of_support_subset_isCompact hC_comp fun y hy => by
        by_contra hnot; exact hy (congrFun (hW_near0 y hnot).self_of_nhds a)

    have hflat_cd_U : ∀ x ∈ U, ContDiffAt ℝ ∞
        (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x := fun x hx => by
      have hgx := hg x hx; have hKx := (hK x hx).1; have hinv := invMetric_contDiffAt hgx
      have hnabY := covDerivVec_contDiffAt hgx hY_cd.contDiffAt
      have hdivY : ContDiffAt ℝ ∞ (divCovec g Y) x :=
        ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
          (contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul (hnabY i j)
      have htrK : ContDiffAt ℝ ∞ (traceMat g K) x :=
        ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
          (contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hKx i) j)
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
          (pderiv_contDiffAt i (pderiv_contDiffAt j hN_cd.contDiffAt)).sub
            (ContDiffAt.sum fun l _ => (christoffel_contDiffAt hgx l i j).mul (pderiv_contDiffAt l hN_cd.contDiffAt))
        exact (((((hhess p.1 p.2).sub
          ((ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul (hhess i j)).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp hgx.contDiffAt p.1) p.2))).sub
          (hN_cd.contDiffAt.mul (ricci_contDiffAt hgx p.1 p.2))).add
          ((contDiffAt_const.mul hN_cd.contDiffAt).mul
            (hKsq.sub (htrK.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hKx p.1) p.2))))).add
          (ContDiffAt.sum fun l _ => ContDiffAt.sum fun m _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv l) m).mul
              ((((contDiffAt_pi.mp hY_cd.contDiffAt m).mul (hnabK l p.1 p.2)).add
                ((hnabY p.1 m).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hKx l) p.2))).add
                ((hnabY p.2 m).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hKx l) p.1))))).sub
          (hdivY.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hKx p.1) p.2)) |>.sub
          ((ContDiffAt.sum fun m _ => ContDiffAt.sum fun a _ => ContDiffAt.sum fun l _ =>
            ContDiffAt.sum fun b _ =>
              ((contDiffAt_pi.mp (contDiffAt_pi.mp hinv m) a).mul
                (contDiffAt_pi.mp (contDiffAt_pi.mp hinv l) b)).mul
                (((hnabY a b).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hKx m) l)).add
                  ((contDiffAt_pi.mp hY_cd.contDiffAt b).mul (hnabK a m l)))).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp hgx.contDiffAt p.1) p.2))
      | inr p =>
        unfold einsteinFlat adjEinsteinK lieDerivMetric
        exact ((contDiffAt_const.mul (hdivY.add (hN_cd.contDiffAt.mul htrK))).mul
          (contDiffAt_pi.mp (contDiffAt_pi.mp hgx.contDiffAt p.1) p.2)).sub
          (((hnabY p.1 p.2).add (hnabY p.2 p.1)).add
            ((contDiffAt_const.mul hN_cd.contDiffAt).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hKx p.1) p.2)))
    have hflat_near0 : ∀ x ∉ C, einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y) =ᶠ[𝓝 x] 0 := fun x hnot => by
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
      · exact hflat_cd_U x hx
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
    have hadj_int := DiffOp2.adj_integral_on hU (einsteinLeftInv_smoothOn hg hK_cd_U hnk)
      hflat_cd hflat_cs hflat_supp hin_cd_U

    have hRHS_pt : (fun x => ∑ u : ENYIdx n,
        (einsteinLeftInv g K).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x u *
          einsteinInputWeight g ρ J x u) =
        fun x => (ρ x * N x + innerVec g (J x) (Y x) x) * volDensity g x := by
      funext x
      by_cases hx : x ∈ U
      · simp_rw [einsteinLeftInv_apply hn hU hg hK hx (hnk x hx)
          (Eventually.of_forall fun _ => hN_cd.contDiffAt)
          (Eventually.of_forall fun _ => hY_cd.contDiffAt)]
        simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, einsteinInputWeight]
        unfold innerVec
        have hsum : ∑ b : Fin n, Y x b * (volDensity g x * ∑ a : Fin n, invMetric g x a b * J x a) =
            (∑ a : Fin n, ∑ b : Fin n, invMetric g x a b * J x a * Y x b) * volDensity g x := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hsum]; ring
      · have hnot : x ∉ C := fun hm => hx (hC_sub hm)
        have hN0 : N x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hnot (Or.inl hm)
        have hY0 : Y x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hnot (Or.inr hm)
        have happ0 := (einsteinLeftInv g K).apply_eq_zero_of_eventuallyEq_zero (hflat_near0 x hnot)
        simp [happ0, hN0, hY0, innerVec]
    have hLHS_pt : (fun x => ∑ e : EAdjIdx n,
        einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y) x e *
          (einsteinLeftInv g K).adj.apply (einsteinInputWeight g ρ J) x e) =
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
        dsimp only [h, k, einsteinRightInv]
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
        fun x => ∑ a : Fin n, pderiv a (fun y => W y a) x := by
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
        have htr : ∀ (T : Vec n → SMat n), ContDiffAt ℝ ∞ T x → ContDiffAt ℝ ∞ (traceMat g T) x := fun T hT =>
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

    have hint_lin : Integrable (fun x =>
        (linHamiltonian g K h k x * N x + innerVec g (linMomentum g K h k x) (Y x) x) * volDensity g x) volume := by
      have hcont : Continuous (fun x =>
          (linHamiltonian g K h k x * N x + innerVec g (linMomentum g K h k x) (Y x) x) * volDensity g x) := by
        refine continuous_iff_continuousAt.mpr fun x => ?_
        by_cases hx : x ∈ U
        · have hgx := hg x hx; have hKx := (hK x hx).1; have hinv := invMetric_contDiffAt hgx
          have hdh := covDerivMat_contDiffAt hgx (hh_cd x hx)
          have hdk := covDerivMat_contDiffAt hgx (hk_cd x hx)
          have hdK := covDerivMat_contDiffAt hgx hKx
          have hd2h : ∀ a b p q, ContDiffAt ℝ ∞ (fun y => covDeriv3 g (covDerivMat g h) y a b p q) x := fun a b p q => by
            unfold covDeriv3
            exact (pderiv_contDiffAt a (hdh b p q)).sub (ContDiffAt.sum fun m _ =>
              (((christoffel_contDiffAt hgx m a b).mul (hdh m p q)).add
                ((christoffel_contDiffAt hgx m a p).mul (hdh b m q))).add
                ((christoffel_contDiffAt hgx m a q).mul (hdh b p m)))
          have hlinH_cd : ContDiffAt ℝ ∞ (linHamiltonian g K h k) x := by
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
          have hlinM_cd : ∀ j, ContDiffAt ℝ ∞ (fun y => linMomentum g K h k y j) x := fun j => by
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
          have hinner_cd : ContDiffAt ℝ ∞ (fun y => innerVec g (linMomentum g K h k y) (Y y) y) x :=
            ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
              ((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul (hlinM_cd i)).mul
                (contDiffAt_pi.mp hY_cd.contDiffAt j)
          exact (((hlinH_cd.mul hN_cd.contDiffAt).add hinner_cd).mul (volDensity_contDiffAt hgx)).continuousAt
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
      have hcd : ContDiff ℝ ∞ (fun x => ∑ e : EAdjIdx n,
          einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y) x e *
            (einsteinLeftInv g K).adj.apply (einsteinInputWeight g ρ J) x e) := by
        refine ContDiff.sum fun e _ => ?_
        have hsupp_e : tsupport (fun y => einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y) y e) ⊆ U :=
          (closure_mono (s := Function.support fun y => einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y) y e)
            (t := Function.support (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)))
            fun y hy h0 => hy (congrFun h0 e)).trans hflat_supp
        have heq_e : (fun x => einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y) x e *
            (einsteinLeftInv g K).adj.apply (einsteinInputWeight g ρ J) x e) =
            fun x => (einsteinLeftInv g K).adj.apply (einsteinInputWeight g ρ J) x e *
              einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y) x e :=
          funext fun _ => mul_comm _ _
        rw [heq_e]
        exact contDiff_mul_of_tsupport_subset hU
          (fun x hx => contDiffAt_pi.mp (DiffOp2.contDiffAt_apply hx
            (DiffOp2.adj_smoothOn (einsteinLeftInv_smoothOn hg hK_cd_U hnk)) (hin_cd_U x hx)) e)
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
    have hGint : ∫ x : Vec n, (linHamiltonian g K h k x * N x +
          innerVec g (linMomentum g K h k x) (Y x) x) * volDensity g x =
        ∫ x : Vec n, (innerMat g (h x) (adjEinsteinH g K N Y x) x +
          innerMat g (k x) (adjEinsteinK g K N Y x) x) * volDensity g x := by
      have h0 : ∫ x : Vec n,
          ((linHamiltonian g K h k x * N x + innerVec g (linMomentum g K h k x) (Y x) x) * volDensity g x -
           (innerMat g (h x) (adjEinsteinH g K N Y x) x +
            innerMat g (k x) (adjEinsteinK g K N Y x) x) * volDensity g x) = 0 := by
        rw [hgreen_pt, integral_sum_finset Finset.univ fun a _ =>
          (pderiv_contDiff a (hW_cd a)).continuous.integrable_of_hasCompactSupport
            (hasCompactSupport_pderiv a (hW_cs a))]
        exact Finset.sum_eq_zero fun a _ => integral_pderiv_eq_zero a (hW_cd a) (hW_cs a)
      rw [integral_sub hint_lin hint_adj] at h0
      linarith
    have hInt_eq : ∫ x : Vec n, (linHamiltonian g K h k x * N x +
          innerVec g (linMomentum g K h k x) (Y x) x) * volDensity g x =
        ∫ x : Vec n, (ρ x * N x + innerVec g (J x) (Y x) x) * volDensity g x := by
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

  let N_test : Vec n → ℝ := fun y => b y * (linHamiltonian g K h k y - ρ y)
  let Y_test : Vec n → Vec n := fun y => b y • (linMomentum g K h k y - J y)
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
    Set.Subset.trans (tsupport_mul_subset_left (f := fun y => b y) (g := fun y => linHamiltonian g K h k y - ρ y)) htsupp_b
  have hYt_supp : tsupport Y_test ⊆ U :=
    Set.Subset.trans (tsupport_smul_subset_left (fun y => b y) (fun y => linMomentum g K h k y - J y)) htsupp_b
  have hzero_int := hweak N_test Y_test hNt_cd hYt_cd hNt_cs hYt_cs hNt_supp hYt_supp
  let G : Vec n → ℝ := fun y => ((linHamiltonian g K h k y - ρ y) * N_test y +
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

theorem isOpen_noKIDJet {g K : Vec n → SMat n} {U : Set (Vec n)} (hU : IsOpen U)
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x)) :
    IsOpen { x ∈ U | NoKIDJet g K x } := by
  rw [isOpen_iff_mem_nhds]
  intro x ⟨hxU, hxNK⟩
  let e : KIDIdx n ≃ Fin (Fintype.card (KIDIdx n)) := Fintype.equivFin (KIDIdx n)
  let G_fin : Vec n → SMat (Fintype.card (KIDIdx n)) :=
    fun y a b => kidGram g K y (e.symm a) (e.symm b)
  have hG_cd : ContDiffAt ℝ ∞ G_fin x :=
    contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b =>
      kidGram_contDiffAt (hg x hxU) (hK x hxU).1 (e.symm a) (e.symm b)
  have hdet_eq : (fun y => (kidGram g K y).det) = fun y => matDet (G_fin y) := by
    funext y
    have hre : Matrix.reindex e e (kidGram g K y) = toMat (G_fin y) := by ext a b; rfl
    rw [← Matrix.det_reindex_self e (kidGram g K y), hre]; rfl
  have hdet_cont : ContinuousAt (fun y => (kidGram g K y).det) x := by
    rw [hdet_eq]; exact (contDiff_matrix_det.contDiffAt.comp x hG_cd).continuousAt
  have h1 : ∀ᶠ y in 𝓝 x, 0 < (kidGram g K y).det := hdet_cont (isOpen_Ioi.mem_nhds hxNK.2.2.2)
  filter_upwards [hU.mem_nhds hxU, h1] with y hyU hyDet
  exact ⟨hyU, (hg y hyU).symm, (hg y hyU).posDef, (hK y hyU).2, hyDet⟩

def kidWitnessDiag3 (i : Fin 3) (x : Vec 3) : ℝ :=
  match i with
  | 0 => 1 + x 1
  | 1 => 2 + x 2
  | 2 => 4 + x 0

def kidWitnessK3 (x : Vec 3) : SMat 3 :=
  fun i j => if i = j then kidWitnessDiag3 i x else 0

lemma kidWitnessK3_smooth : ContDiff ℝ ∞ kidWitnessK3 := by
  have hx : ∀ k : Fin 3, ContDiff ℝ ∞ (fun x : Vec 3 => x k) := fun k =>
    contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  unfold kidWitnessK3
  split_ifs
  · fin_cases i
    · exact contDiff_const.add (hx 1)
    · exact contDiff_const.add (hx 2)
    · exact contDiff_const.add (hx 0)
  · exact contDiff_const

lemma kidWitnessK3_symm (x : Vec 3) : IsSymm (kidWitnessK3 x) := fun i j => by
  unfold kidWitnessK3
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

private lemma pderiv_of_quad_einstein {f : Vec 3 → ℝ} {x : Vec 3} {k : Fin 3} (v : ℝ)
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

private lemma flat3_isMetric : IsMetric (fun _ : Vec 3 => matOne 3) :=
  ⟨contDiff_const, fun _ => ⟨isSymm_one, posDef_one⟩⟩

private lemma flat3_invMetric (y : Vec 3) (i j : Fin 3) :
    invMetric (fun _ : Vec 3 => matOne 3) y i j = if i = j then 1 else 0 := by
  have h : toMat (matOne 3) * (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    rw [mul_one]; ext a b; rfl
  have hinv := Matrix.inv_eq_right_inv h
  exact congrFun (congrFun hinv i) j

private lemma flat3_christoffel (y : Vec 3) (l i j : Fin 3) :
    christoffel (fun _ : Vec 3 => matOne 3) y l i j = 0 := by
  unfold christoffel; simp [pderiv_const]

private lemma flat3_riemann (y : Vec 3) (l j k i : Fin 3) :
    riemann (fun _ : Vec 3 => matOne 3) y l j k i = 0 := by
  unfold riemann; simp [flat3_christoffel, pderiv_const]

private lemma flat3_ricci (y : Vec 3) (j i : Fin 3) :
    ricci (fun _ : Vec 3 => matOne 3) y j i = 0 := by
  unfold ricci; simp [flat3_riemann]

private lemma pderiv_kidWitnessK3 (l i j : Fin 3) (y : Vec 3) :
    pderiv l (fun z => kidWitnessK3 z i j) y =
      if i = j ∧ ((i = 0 ∧ l = 1) ∨ (i = 1 ∧ l = 2) ∨ (i = 2 ∧ l = 0)) then 1 else 0 := by
  have hd : DifferentiableAt ℝ (fun z => kidWitnessK3 z i j) y :=
    ((contDiff_pi.mp (contDiff_pi.mp kidWitnessK3_smooth i) j).contDiffAt (x := y)).differentiableAt (by simp)
  refine pderiv_of_quad_einstein _ hd (kidWitnessK3 y i j) 0 fun t => ?_
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [kidWitnessK3, kidWitnessDiag3, eVec] <;> ring

private lemma covDerivMat_kidWitnessK3 (l i j : Fin 3) (y : Vec 3) :
    covDerivMat (fun _ : Vec 3 => matOne 3) kidWitnessK3 y l i j =
      if i = j ∧ ((i = 0 ∧ l = 1) ∨ (i = 1 ∧ l = 2) ∨ (i = 2 ∧ l = 0)) then 1 else 0 := by
  unfold covDerivMat
  simp [flat3_christoffel, pderiv_kidWitnessK3]

private lemma flat3_traceK (y : Vec 3) :
    traceMat (fun _ : Vec 3 => matOne 3) kidWitnessK3 y = 7 + y 0 + y 1 + y 2 := by
  unfold traceMat
  simp [flat3_invMetric, kidWitnessK3, kidWitnessDiag3, Fin.sum_univ_three]
  ring

private lemma flat3_innerK (y : Vec 3) :
    innerMat (fun _ : Vec 3 => matOne 3) (kidWitnessK3 y) (kidWitnessK3 y) y =
      (1 + y 1) ^ 2 + (2 + y 2) ^ 2 + (4 + y 0) ^ 2 := by
  unfold innerMat
  simp [flat3_invMetric, kidWitnessK3, kidWitnessDiag3, Fin.sum_univ_three]
  ring

private lemma flat3_divK (y : Vec 3) (l : Fin 3) :
    (∑ a : Fin 3, ∑ b : Fin 3,
      invMetric (fun _ : Vec 3 => matOne 3) y a b *
        covDerivMat (fun _ : Vec 3 => matOne 3) kidWitnessK3 y a b l) = 0 := by
  fin_cases l <;> simp [flat3_invMetric, covDerivMat_kidWitnessK3, Fin.sum_univ_three]

private lemma flat3_kidConnApply_p (y : Vec 3) (k j : Fin 3) (W : KIDIdx 3 → ℝ) :
    kidConnApply (fun _ : Vec 3 => matOne 3) kidWitnessK3 y k W (Sum.inr (Sum.inl j)) =
      W (Sum.inl ()) * ((7 + y 0 + y 1 + y 2) * kidWitnessK3 y k j) -
      (∑ l : Fin 3, (W (Sum.inr (Sum.inr (Sum.inl l))) *
          covDerivMat (fun _ : Vec 3 => matOne 3) kidWitnessK3 y l k j +
        omegaEntry W k l * kidWitnessK3 y l j + omegaEntry W j l * kidWitnessK3 y l k)) +
      (if k = j then
        (-W (Sum.inl ()) * (7 + y 0 + y 1 + y 2) ^ 2 +
          (W (Sum.inr (Sum.inr (Sum.inl 0))) + W (Sum.inr (Sum.inr (Sum.inl 1))) +
           W (Sum.inr (Sum.inr (Sum.inl 2)))) +
          W (Sum.inl ()) * ((1 + y 1) ^ 2 + (2 + y 2) ^ 2 + (4 + y 0) ^ 2)) / 2
      else 0) := by
  unfold kidConnApply
  dsimp only
  simp only [flat3_ricci, flat3_traceK, flat3_innerK, flat3_christoffel,
    flat3_invMetric, zero_add, zero_mul, Finset.sum_const_zero, add_zero,
    ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hdiv0 : ∀ l : Fin 3,
      (∑ a : Fin 3, covDerivMat (fun _ : Vec 3 => matOne 3) kidWitnessK3 y a a l) = 0 := fun l => by
    fin_cases l <;> simp [covDerivMat_kidWitnessK3]
  have htrX : (∑ a : Fin 3, (-W (Sum.inl ()) * ((7 + y 0 + y 1 + y 2) * kidWitnessK3 y a a) +
      ∑ l : Fin 3, (W (Sum.inr (Sum.inr (Sum.inl l))) *
          covDerivMat (fun _ : Vec 3 => matOne 3) kidWitnessK3 y l a a +
        omegaEntry W a l * kidWitnessK3 y l a + omegaEntry W a l * kidWitnessK3 y l a))) =
      -W (Sum.inl ()) * (7 + y 0 + y 1 + y 2) ^ 2 +
      (W (Sum.inr (Sum.inr (Sum.inl 0))) + W (Sum.inr (Sum.inr (Sum.inl 1))) +
       W (Sum.inr (Sum.inr (Sum.inl 2)))) := by
    have hdiag0 : ∀ a : Fin 3, omegaEntry W a a = 0 := fun a => by simp [omegaEntry]
    simp only [Fin.sum_univ_three, kidWitnessK3, kidWitnessDiag3, covDerivMat_kidWitnessK3,
      hdiag0, ↓reduceIte]
    norm_num
    ring
  simp_rw [hdiv0, mul_zero, Finset.sum_const_zero, sub_zero]
  rw [htrX]
  have hn2 : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  have hmat1 : matOne 3 k j = if k = j then 1 else 0 := by simp [matOne, Matrix.one_apply]
  rw [hn2, hmat1]
  by_cases hkj : k = j <;> simp [hkj] <;> ring

private lemma flat3_kidConnApply_Y (y : Vec 3) (k j : Fin 3) (W : KIDIdx 3 → ℝ) :
    kidConnApply (fun _ : Vec 3 => matOne 3) kidWitnessK3 y k W (Sum.inr (Sum.inr (Sum.inl j))) =
      omegaEntry W k j - W (Sum.inl ()) * kidWitnessK3 y k j := by
  unfold kidConnApply
  simp [flat3_christoffel]

private lemma flat3_kidConnApply_N (y : Vec 3) (k : Fin 3) (W : KIDIdx 3 → ℝ) :
    kidConnApply (fun _ : Vec 3 => matOne 3) kidWitnessK3 y k W (Sum.inl ()) =
      W (Sum.inr (Sum.inl k)) := rfl

private lemma flat3_kidConnApply_Om (y : Vec 3) (k : Fin 3) (W : KIDIdx 3 → ℝ) (q : StrictPair 3) :
    kidConnApply (fun _ : Vec 3 => matOne 3) kidWitnessK3 y k W (Sum.inr (Sum.inr (Sum.inr q))) =
      -W (Sum.inr (Sum.inl q.1.1)) * kidWitnessK3 y q.1.2 k +
      W (Sum.inr (Sum.inl q.1.2)) * kidWitnessK3 y q.1.1 k -
      W (Sum.inl ()) *
        (covDerivMat (fun _ : Vec 3 => matOne 3) kidWitnessK3 y q.1.1 q.1.2 k -
         covDerivMat (fun _ : Vec 3 => matOne 3) kidWitnessK3 y q.1.2 q.1.1 k) := by
  rcases q with ⟨⟨i, j⟩, hlt⟩
  unfold kidConnApply
  simp [flat3_riemann, flat3_christoffel]

set_option maxHeartbeats 800000 in

theorem kidWitnessK3_noKIDJet : NoKIDJet (fun _ : Vec 3 => matOne 3) kidWitnessK3 0 := by
  refine ⟨isSymm_one, posDef_one, kidWitnessK3_symm 0, ?_⟩
  have hgram : kidGram (fun _ : Vec 3 => matOne 3) kidWitnessK3 0 =
      gramMatrix (fun p : Fin 3 × Fin 3 => kidCurvMat (fun _ : Vec 3 => matOne 3) kidWitnessK3 0 p.1 p.2) := by
    unfold kidGram gramMatrix
    rw [Fintype.sum_prod_type]
  rw [hgram]
  refine gramMatrix_det_pos_of_ker _ fun W hker => ?_
  have hF_apply : ∀ (m k : Fin 3) (r : KIDIdx 3),
      (kidCurvMat (fun _ : Vec 3 => matOne 3) kidWitnessK3 0 m k *ᵥ W) r =
        pderiv m (fun y => kidConnApply (fun _ : Vec 3 => matOne 3) kidWitnessK3 y k W r) 0 -
        pderiv k (fun y => kidConnApply (fun _ : Vec 3 => matOne 3) kidWitnessK3 y m W r) 0 +
        kidConnApply (fun _ : Vec 3 => matOne 3) kidWitnessK3 0 k
          (kidConnApply (fun _ : Vec 3 => matOne 3) kidWitnessK3 0 m W) r -
        kidConnApply (fun _ : Vec 3 => matOne 3) kidWitnessK3 0 m
          (kidConnApply (fun _ : Vec 3 => matOne 3) kidWitnessK3 0 k W) r := fun m k r => by
    have hpd : ∀ (a b : Fin 3),
        pderiv a (fun y => kidConnApply (fun _ : Vec 3 => matOne 3) kidWitnessK3 y b W r) 0 =
        ∑ c : KIDIdx 3, pderiv a (fun y => kidConnMat (fun _ : Vec 3 => matOne 3) kidWitnessK3 y b r c) 0 * W c := fun a b => by
      have heq : (fun y => kidConnApply (fun _ : Vec 3 => matOne 3) kidWitnessK3 y b W r) =
          fun y => ∑ c : KIDIdx 3, W c * kidConnMat (fun _ : Vec 3 => matOne 3) kidWitnessK3 y b r c :=
        funext fun y => by
          rw [← kidConnMat_mulVec]
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_congr rfl fun c _ => mul_comm _ _
      rw [heq, pderiv_sum Finset.univ a fun c _ =>
        ((kidConnMat_contDiffAt (flat3_isMetric.atPt 0) kidWitnessK3_smooth.contDiffAt b r c).differentiableAt (by simp)).const_mul _]
      exact Finset.sum_congr rfl fun c _ => by
        rw [pderiv_const_mul a (W c)
          ((kidConnMat_contDiffAt (flat3_isMetric.atPt 0) kidWitnessK3_smooth.contDiffAt b r c).differentiableAt (by simp)),
          mul_comm]
    rw [hpd m k, hpd k m, ← kidConnMat_mulVec, ← kidConnMat_mulVec, ← kidConnMat_mulVec, ← kidConnMat_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    unfold kidCurvMat
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, add_mul, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have happly_cd : ∀ (k : Fin 3) (r : KIDIdx 3),
      DifferentiableAt ℝ (fun y => kidConnApply (fun _ : Vec 3 => matOne 3) kidWitnessK3 y k W r) 0 := fun k r => by
    have heq : (fun y => kidConnApply (fun _ : Vec 3 => matOne 3) kidWitnessK3 y k W r) =
        fun y => ∑ c : KIDIdx 3, kidConnMat (fun _ : Vec 3 => matOne 3) kidWitnessK3 y k r c * W c :=
      funext fun y => by rw [← kidConnMat_mulVec]; rfl
    rw [heq]
    exact DifferentiableAt.fun_sum fun c _ =>
      ((kidConnMat_contDiffAt (flat3_isMetric.atPt 0) kidWitnessK3_smooth.contDiffAt k r c).differentiableAt (by simp)).mul_const _

  have hpd_p : ∀ (m k j : Fin 3),
      pderiv m (fun y => kidConnApply (fun _ : Vec 3 => matOne 3) kidWitnessK3 y k W (Sum.inr (Sum.inl j))) 0 =
        (kidConnApply (fun _ : Vec 3 => matOne 3) kidWitnessK3 (eVec m) k W (Sum.inr (Sum.inl j)) -
         kidConnApply (fun _ : Vec 3 => matOne 3) kidWitnessK3 (-eVec m) k W (Sum.inr (Sum.inl j))) / 2 := fun m k j => by
    let f : Vec 3 → ℝ := fun y =>
      kidConnApply (fun _ : Vec 3 => matOne 3) kidWitnessK3 y k W (Sum.inr (Sum.inl j))
    refine pderiv_of_quad_einstein ((f (eVec m) - f (-eVec m)) / 2) (happly_cd k _)
      (f 0) ((f (eVec m) + f (-eVec m)) / 2 - f 0) fun t => ?_
    dsimp only [f]
    simp only [flat3_kidConnApply_p, Fin.sum_univ_three, zero_add]
    fin_cases m <;> fin_cases k <;> fin_cases j <;>
      simp [kidWitnessK3, kidWitnessDiag3, covDerivMat_kidWitnessK3, eVec] <;> ring
  have hpd_Om : ∀ (m k : Fin 3) (q : StrictPair 3),
      pderiv m (fun y => kidConnApply (fun _ : Vec 3 => matOne 3) kidWitnessK3 y k W (Sum.inr (Sum.inr (Sum.inr q)))) 0 =
        -W (Sum.inr (Sum.inl q.1.1)) * pderiv m (fun y => kidWitnessK3 y q.1.2 k) 0 +
         W (Sum.inr (Sum.inl q.1.2)) * pderiv m (fun y => kidWitnessK3 y q.1.1 k) 0 := fun m k q => by
    have heq : (fun y => kidConnApply (fun _ : Vec 3 => matOne 3) kidWitnessK3 y k W
        (Sum.inr (Sum.inr (Sum.inr q)))) = fun y =>
        (-W (Sum.inr (Sum.inl q.1.1)) * kidWitnessK3 y q.1.2 k +
         W (Sum.inr (Sum.inl q.1.2)) * kidWitnessK3 y q.1.1 k) -
        W (Sum.inl ()) *
          (covDerivMat (fun _ : Vec 3 => matOne 3) kidWitnessK3 0 q.1.1 q.1.2 k -
           covDerivMat (fun _ : Vec 3 => matOne 3) kidWitnessK3 0 q.1.2 q.1.1 k) :=
      funext fun y => by
        rw [flat3_kidConnApply_Om]
        simp only [covDerivMat_kidWitnessK3]
    have hdK : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y => kidWitnessK3 y a b) 0 := fun a b =>
      ((contDiff_pi.mp (contDiff_pi.mp kidWitnessK3_smooth a) b).contDiffAt (x := 0)).differentiableAt (by simp)
    rw [heq, pderiv_sub m
      (((hdK q.1.2 k).const_mul _).fun_add ((hdK q.1.1 k).const_mul _)) (differentiableAt_const _),
      pderiv_add m ((hdK q.1.2 k).const_mul _) ((hdK q.1.1 k).const_mul _),
      pderiv_const_mul m _ (hdK q.1.2 k), pderiv_const_mul m _ (hdK q.1.1 k), pderiv_const]
    ring

  let i01 : StrictPair 3 := ⟨(0, 1), by decide⟩
  let i02 : StrictPair 3 := ⟨(0, 2), by decide⟩
  let i12 : StrictPair 3 := ⟨(1, 2), by decide⟩
  have h1 := congrFun (hker (0, 1)) (Sum.inr (Sum.inl 2))
  have h2 := congrFun (hker (0, 1)) (Sum.inr (Sum.inr (Sum.inr i02)))
  have h3 := congrFun (hker (0, 1)) (Sum.inr (Sum.inr (Sum.inr i12)))
  have h4 := congrFun (hker (0, 2)) (Sum.inr (Sum.inl 1))
  have h5 := congrFun (hker (0, 2)) (Sum.inr (Sum.inr (Sum.inr i12)))
  have h6 := congrFun (hker (0, 1)) (Sum.inr (Sum.inl 0))
  have h7 := congrFun (hker (0, 1)) (Sum.inr (Sum.inl 1))
  have h8 := congrFun (hker (0, 1)) (Sum.inr (Sum.inr (Sum.inr i01)))
  have h9 := congrFun (hker (0, 2)) (Sum.inr (Sum.inr (Sum.inr i02)))
  have h10 := congrFun (hker (1, 2)) (Sum.inr (Sum.inr (Sum.inr i12)))
  simp only [Pi.zero_apply, hF_apply, hpd_p, hpd_Om, pderiv_kidWitnessK3] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp only [flat3_kidConnApply_N, flat3_kidConnApply_p, flat3_kidConnApply_Y, flat3_kidConnApply_Om,
    omegaEntry, covDerivMat_kidWitnessK3, kidWitnessK3, kidWitnessDiag3,
    eVec, Fin.sum_univ_three, i01, i02, i12] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  funext r
  cases r with
  | inl u => cases u; change W (Sum.inl ()) = 0; linarith
  | inr r1 =>
    cases r1 with
    | inl j =>
      fin_cases j
      · change W (Sum.inr (Sum.inl 0)) = 0; linarith
      · change W (Sum.inr (Sum.inl 1)) = 0; linarith
      · change W (Sum.inr (Sum.inl 2)) = 0; linarith
    | inr r2 =>
      cases r2 with
      | inl j =>
        fin_cases j
        · change W (Sum.inr (Sum.inr (Sum.inl 0))) = 0; linarith
        · change W (Sum.inr (Sum.inr (Sum.inl 1))) = 0; linarith
        · change W (Sum.inr (Sum.inr (Sum.inl 2))) = 0; linarith
      | inr q =>
        rcases q with ⟨⟨i, j⟩, hlt⟩
        fin_cases i <;> fin_cases j
        · exact absurd hlt (by decide)
        · change W (Sum.inr (Sum.inr (Sum.inr ⟨(0, 1), by decide⟩))) = 0; linarith
        · change W (Sum.inr (Sum.inr (Sum.inr ⟨(0, 2), by decide⟩))) = 0; linarith
        · exact absurd hlt (by decide)
        · exact absurd hlt (by decide)
        · change W (Sum.inr (Sum.inr (Sum.inr ⟨(1, 2), by decide⟩))) = 0; linarith
        · exact absurd hlt (by decide)
        · exact absurd hlt (by decide)
        · exact absurd hlt (by decide)

end Gromov.Physics.Einstein
end
