module

public import Gromov.Physics.Einstein.Nonlinear

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix
open Filter Topology Metric Set MeasureTheory
open Gromov.Targets Gromov.Nash Gromov.Physics Gromov.Physics.ScalarCurvature

namespace Gromov.Physics.Einstein

variable {n : ℕ}

private lemma contDiffOn_norm_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U Q : Set E} (hQ : IsCompact Q) (hQU : Q ⊆ U)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Q, ‖f z‖ ≤ C := by
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn (hf.continuousOn.mono hQU)
  exact ⟨max 0 B, le_max_left _ _, fun z hz => (hB z hz).trans (le_max_right _ _)⟩

private lemma contDiffOn_lipschitz_on_segment {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U Q : Set E} (hU : IsOpen U) (hQ : IsCompact Q)
    (hQU : Q ⊆ U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {a b : E},
      (∀ s ∈ Icc (0 : ℝ) 1, a + s • (b - a) ∈ Q) → ‖f b - f a‖ ≤ B * ‖b - a‖ := by
  have hfD_cont : ContinuousOn (fderiv ℝ f) Q := by
    refine ContinuousOn.mono ?_ hQU
    intro z hz
    exact ((hf.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn hfD_cont
  refine ⟨max 0 C, le_max_left _ _, fun {a b} hseg => ?_⟩
  let γ : ℝ → F := fun s => f (a + s • (b - a))
  have hγ_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt γ (fderiv ℝ f (a + s • (b - a)) (b - a)) s :=
    fun s hs => by
      have hDd : DifferentiableAt ℝ f (a + s • (b - a)) :=
        (hf.contDiffAt (hU.mem_nhds (hQU (hseg s hs)))).differentiableAt (by simp)
      have hline : HasDerivAt (fun t : ℝ => a + t • (b - a)) (b - a) s := by
        simpa using (hasDerivAt_const s a).fun_add ((hasDerivAt_id s).smul_const (b - a))
      exact hDd.hasFDerivAt.comp_hasDerivAt s hline
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (f := γ) (C := max 0 C * ‖b - a‖)
    (fun s hs => (hγ_deriv s hs).differentiableAt)
    (fun s hs => by
      rw [(hγ_deriv s hs).deriv]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((hC _ (hseg s hs)).trans (le_max_right _ _)) (norm_nonneg _)))
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
  have h1 : γ 1 = f b := by simp [γ]
  have h0 : γ 0 = f a := by simp [γ]
  rw [h1, h0, Real.norm_eq_abs] at hmv
  norm_num at hmv
  exact hmv

private lemma contDiffOn_fderiv_lipschitz_and_d2_bound {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U Q : Set E}
    (hU : IsOpen U) (hQ : IsCompact Q) (hQU : Q ⊆ U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U) :
    (∃ B₂ : ℝ, 0 ≤ B₂ ∧ ∀ {a b : E},
      (∀ s ∈ Icc (0 : ℝ) 1, a + s • (b - a) ∈ Q) →
      ‖fderiv ℝ f b - fderiv ℝ f a‖ ≤ B₂ * ‖b - a‖) ∧
    (∃ Bq : ℝ, 0 ≤ Bq ∧ ∀ z ∈ Q, ∀ u v : E, ‖fderiv ℝ (fderiv ℝ f) z u v‖ ≤ Bq * ‖u‖ * ‖v‖) := by
  have hf1 : ContDiffOn ℝ ∞ (fderiv ℝ f) U := fun z hz =>
    ((hf.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
  have hf2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) U := fun z hz =>
    ((hf1.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
  refine ⟨contDiffOn_lipschitz_on_segment hU hQ hQU hf1, ?_⟩
  obtain ⟨Bq, hBq_nn, hBq⟩ := contDiffOn_norm_bound hQ hQU hf2
  refine ⟨Bq, hBq_nn, fun z hz u v => ?_⟩
  calc ‖fderiv ℝ (fderiv ℝ f) z u v‖
      ≤ ‖fderiv ℝ (fderiv ℝ f) z u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖fderiv ℝ (fderiv ℝ f) z‖ * ‖u‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ (Bq * ‖u‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hBq z hz) (norm_nonneg _)) (norm_nonneg _)
    _ = Bq * ‖u‖ * ‖v‖ := rfl

theorem kidGram_det_eq_zero_of_isKID (hn : 2 ≤ n) {U : Set (Vec n)} (hU : IsOpen U)
    {g₀ K₀ : Vec n → SMat n} (hg₀ : ∀ x ∈ U, IsMetricAt g₀ x)
    (hK₀ : ∀ x ∈ U, ContDiffAt ℝ ∞ K₀ x ∧ IsSymm (K₀ x))
    {N₀ : Vec n → ℝ} {Y₀ : Vec n → Vec n} (hKID : IsKID g₀ K₀ U N₀ Y₀)
    {x : Vec n} (hx : x ∈ U) (hne : N₀ x ≠ 0 ∨ Y₀ x ≠ 0) :
    (kidGram g₀ K₀ x).det = 0 := by
  have hW_ne : kidState g₀ N₀ Y₀ x ≠ 0 := by
    intro h0
    rcases hne with hN | hY
    · exact hN (congrFun h0 (Sum.inl ()))
    · apply hY
      funext a
      exact congrFun h0 (Sum.inr (Sum.inr (Sum.inl a)))
  have hzero : einsteinFlat (adjEinsteinH g₀ K₀ N₀ Y₀) (adjEinsteinK g₀ K₀ N₀ Y₀) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    funext e
    cases e with
    | inl p =>
      dsimp only [einsteinFlat, Pi.zero_apply]
      exact congrFun (congrFun (congrArg Prod.fst (hKID.2.2 y hy)) p.1) p.2
    | inr p =>
      dsimp only [einsteinFlat, Pi.zero_apply]
      exact congrFun (congrFun (congrArg Prod.snd (hKID.2.2 y hy)) p.1) p.2
  have hGW : kidGram g₀ K₀ x *ᵥ kidState g₀ N₀ Y₀ x = 0 := by
    rw [← kidGramOp_apply hn hU hg₀ hK₀ hx
      (Eventually.of_forall fun _ => hKID.1.contDiffAt)
      (Eventually.of_forall fun _ => hKID.2.1.contDiffAt)]
    exact (kidGramOp g₀ K₀).apply_eq_zero_of_eventuallyEq_zero hzero
  by_contra hdet
  have hinv : ((kidGram g₀ K₀ x).det⁻¹ • (kidGram g₀ K₀ x).adjugate) * kidGram g₀ K₀ x = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have hW0 : kidState g₀ N₀ Y₀ x = 0 := by
    calc kidState g₀ N₀ Y₀ x
        = (1 : Matrix (KIDIdx n) (KIDIdx n) ℝ) *ᵥ kidState g₀ N₀ Y₀ x := (Matrix.one_mulVec _).symm
      _ = (((kidGram g₀ K₀ x).det⁻¹ • (kidGram g₀ K₀ x).adjugate) * kidGram g₀ K₀ x) *ᵥ
            kidState g₀ N₀ Y₀ x := by rw [hinv]
      _ = ((kidGram g₀ K₀ x).det⁻¹ • (kidGram g₀ K₀ x).adjugate) *ᵥ
            (kidGram g₀ K₀ x *ᵥ kidState g₀ N₀ Y₀ x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hGW, Matrix.mulVec_zero]
  exact hW_ne hW0

theorem kidGram_det_lipschitz_at_symmetry (hn : 2 ≤ n) {U : Set (Vec n)} (hU : IsOpen U)
    {g₀ K₀ : Vec n → SMat n} (hg₀ : ∀ x ∈ U, IsMetricAt g₀ x)
    (hK₀ : ∀ x ∈ U, ContDiffAt ℝ ∞ K₀ x ∧ IsSymm (K₀ x))
    {N₀ : Vec n → ℝ} {Y₀ : Vec n → Vec n} (hKID : IsKID g₀ K₀ U N₀ Y₀)
    {Q : Set (Tower n 3 (SMat n × SMat n))} (hQ : IsCompact Q)
    (hQ_sub : Q ⊆ einsteinMetricJetDomain n 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g K : Vec n → SMat n} {x : Vec n},
      x ∈ U → (N₀ x ≠ 0 ∨ Y₀ x ≠ 0) →
      IsMetricAt g x → Reg K x →
      (∀ s ∈ Icc (0 : ℝ) 1,
        jet 3 (fun y => (g₀ y, K₀ y)) x +
          s • (jet 3 (fun y => (g y, K y)) x - jet 3 (fun y => (g₀ y, K₀ y)) x) ∈ Q) →
      |(kidGram g K x).det| ≤ C * ‖jet 3 (fun y => (g y - g₀ y, K y - K₀ y)) x‖ := by
  let D : Tower n 3 (SMat n × SMat n) → ℝ := fun z => (kidGramJet3 z).det
  obtain ⟨C, hC_nn, hLip⟩ := contDiffOn_lipschitz_on_segment
    (isOpen_einsteinMetricJetDomain n 3) hQ hQ_sub (kidGramJet3_det_contDiffOn (n := n))
  refine ⟨C, hC_nn, ?_⟩
  intro g K x hx hne hg hK hseg
  let a := jet 3 (fun y => (g₀ y, K₀ y)) x
  let b := jet 3 (fun y => (g y, K y)) x
  have hK₀_reg : Reg K₀ x := Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => (hK₀ y hy).1
  have hDa : D a = 0 := by
    change (kidGramJet3 (jet 3 (fun y => (g₀ y, K₀ y)) x)).det = 0
    rw [kidGramJet3_jet (hg₀ x hx) hK₀_reg]
    exact kidGram_det_eq_zero_of_isKID hn hU hg₀ hK₀ hKID hx hne
  have hDb : D b = (kidGram g K x).det := by
    change (kidGramJet3 (jet 3 (fun y => (g y, K y)) x)).det = _
    rw [kidGramJet3_jet hg hK]
  have hmv := hLip hseg
  change ‖D b - D a‖ ≤ C * ‖b - a‖ at hmv
  rw [hDb, hDa, sub_zero, Real.norm_eq_abs] at hmv
  have hsub_eq : b - a = jet 3 (fun y => (g y - g₀ y, K y - K₀ y)) x := by
    have hfun : (fun y => (g y - g₀ y, K y - K₀ y)) =
        (fun y => (g y, K y)) - (fun y => (g₀ y, K₀ y)) := rfl
    rw [hfun, jet_sub (hg.contDiffAt.prodMk hK.atPt) ((hg₀ x hx).contDiffAt.prodMk (hK₀ x hx).1) 3]
  rwa [hsub_eq] at hmv

def kidPairing (g₀ : Vec n → SMat n) (ρ : Vec n → ℝ) (J : Vec n → Vec n)
    (N₀ : Vec n → ℝ) (Y₀ : Vec n → Vec n) : ℝ :=
  ∫ x : Vec n, (ρ x * N₀ x + innerVec g₀ (J x) (Y₀ x) x) * volDensity g₀ x

theorem kidPairing_linEinstein_eq_zero {U L : Set (Vec n)} (hU : IsOpen U) (hL : IsCompact L)
    (hLU : L ⊆ U) {g₀ K₀ : Vec n → SMat n}
    (hg₀ : ∀ x ∈ U, IsMetricAt g₀ x) (hK₀ : ∀ x ∈ U, ContDiffAt ℝ ∞ K₀ x ∧ IsSymm (K₀ x))
    {N₀ : Vec n → ℝ} {Y₀ : Vec n → Vec n} (hKID : IsKID g₀ K₀ U N₀ Y₀)
    {h k : Vec n → SMat n} (hh : ContDiff ℝ ∞ h) (hhs : ∀ x, IsSymm (h x)) (hh_off : Off L h)
    (hk : ContDiff ℝ ∞ k) (hks : ∀ x, IsSymm (k x)) (hk_off : Off L k) :
    kidPairing g₀ (linHamiltonian g₀ K₀ h k) (linMomentum g₀ K₀ h k) N₀ Y₀ = 0 := by
  let v : Vec n → Vec n := einsteinFlux g₀ K₀ h k N₀ Y₀
  have hnear0 : ∀ x ∉ L, h =ᶠ[𝓝 x] 0 ∧ k =ᶠ[𝓝 x] 0 := fun x hx =>
    ⟨Filter.eventually_of_mem (hL.isClosed.isOpen_compl.mem_nhds hx) hh_off,
     Filter.eventually_of_mem (hL.isClosed.isOpen_compl.mem_nhds hx) hk_off⟩
  have hv_near0 : ∀ x ∉ L, v =ᶠ[𝓝 x] 0 := fun x hx => by
    obtain ⟨hh0, hk0⟩ := hnear0 x hx
    filter_upwards [eventually_eventually_nhds.mpr hh0, hk0] with y hyh hyk
    funext j
    have hdh0 : ∀ c p q, covDerivMat g₀ h y c p q = 0 := fun c p q => by
      unfold covDerivMat
      have hp0 : pderiv c (fun z => h z p q) y = 0 := by
        rw [pderiv_congr c (hyh.mono fun z hz => congrFun (congrFun hz p) q)]
        exact pderiv_const c (0 : ℝ) y
      simp [hp0, hyh.self_of_nhds]
    unfold v einsteinFlux scalarFlux traceMat innerMat
    simp [hyh.self_of_nhds, hyk, hdh0]
  have hv_cd : ContDiff ℝ ∞ v := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · have hgx := hg₀ x hx; have hKx := (hK₀ x hx).1; have hinv := invMetric_contDiffAt hgx
      have hdh : ∀ c p q, ContDiffAt ℝ ∞ (fun y => covDerivMat g₀ h y c p q) x :=
        fun c p q => covDerivMat_contDiffAt hgx hh.contDiffAt c p q
      have htr : ∀ (T : Vec n → SMat n), ContDiffAt ℝ ∞ T x → ContDiffAt ℝ ∞ (traceMat g₀ T) x := fun T hT =>
        ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
          (contDiffAt_pi.mp (contDiffAt_pi.mp hinv p) q).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hT p) q)
      have hVKY : ∀ l, ContDiffAt ℝ ∞ (fun y => ∑ j, ∑ r, invMetric g₀ y j r * (K₀ y l j * Y₀ y r)) x := fun l =>
        ContDiffAt.sum fun j _ => ContDiffAt.sum fun r _ =>
          (contDiffAt_pi.mp (contDiffAt_pi.mp hinv j) r).mul
            ((contDiffAt_pi.mp (contDiffAt_pi.mp hKx l) j).mul (contDiffAt_pi.mp hKID.2.1.contDiffAt r))
      refine contDiffAt_pi.mpr fun j => ?_
      unfold v einsteinFlux scalarFlux innerMat
      exact ((((((ContDiffAt.sum fun c _ => ContDiffAt.sum fun l _ =>
          (contDiffAt_pi.mp (contDiffAt_pi.mp hinv c) l).mul
            (((hdh c j l).mul hKID.1.contDiffAt).sub
              ((contDiffAt_pi.mp (contDiffAt_pi.mp hh.contDiffAt j) l).mul
                (pderiv_contDiffAt c hKID.1.contDiffAt)))).sub
        (ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
          (contDiffAt_pi.mp (contDiffAt_pi.mp hinv p) q).mul
            (((hdh j p q).mul hKID.1.contDiffAt).sub
              ((contDiffAt_pi.mp (contDiffAt_pi.mp hh.contDiffAt p) q).mul
                (pderiv_contDiffAt j hKID.1.contDiffAt))))).add
        (contDiffAt_const.mul (ContDiffAt.sum fun l _ => ContDiffAt.sum fun r _ =>
          (contDiffAt_pi.mp (contDiffAt_pi.mp hinv l) r).mul
            ((contDiffAt_pi.mp (contDiffAt_pi.mp hk.contDiffAt j) l).mul
              (contDiffAt_pi.mp hKID.2.1.contDiffAt r))))).sub
        (contDiffAt_const.mul ((htr k hk.contDiffAt).mul (contDiffAt_pi.mp hKID.2.1.contDiffAt j)))).sub
        (contDiffAt_const.mul (ContDiffAt.sum fun m _ => ContDiffAt.sum fun l _ =>
          (contDiffAt_pi.mp (contDiffAt_pi.mp hinv m) l).mul
            ((contDiffAt_pi.mp (contDiffAt_pi.mp hh.contDiffAt j) m).mul (hVKY l))))).add
        ((htr h hh.contDiffAt).mul (hVKY j))).add
        ((ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ => ContDiffAt.sum fun c _ =>
          ContDiffAt.sum fun d _ =>
            (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv p) c).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp hinv q) d)).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp hh.contDiffAt p) q)).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp hKx c) d)).mul
          (contDiffAt_pi.mp hKID.2.1.contDiffAt j))
    · exact (contDiffAt_const (c := (0 : Vec n))).congr_of_eventuallyEq
        (hv_near0 x fun hm => hx (hLU hm))
  have hv_cs : HasCompactSupport v :=
    HasCompactSupport.of_support_subset_isCompact hL fun x hx => by
      by_contra hnot; exact hx (hv_near0 x hnot).self_of_nhds
  have hv_supp : tsupport v ⊆ U :=
    (closure_minimal (fun x hx => by by_contra hnot; exact hx (hv_near0 x hnot).self_of_nhds)
      hL.isClosed).trans hLU
  have hpt : (fun x => (linHamiltonian g₀ K₀ h k x * N₀ x +
      innerVec g₀ (linMomentum g₀ K₀ h k x) (Y₀ x) x) * volDensity g₀ x) =
      fun x => divCovec g₀ v x * volDensity g₀ x := by
    funext x
    by_cases hx : x ∈ U
    · have hKs_ev : ∀ᶠ y in 𝓝 x, IsSymm (K₀ y) :=
        Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => (hK₀ y hy).2
      have hgr := einstein_green (hg₀ x hx) (hK₀ x hx).1 hKs_ev
        hh.contDiffAt (Eventually.of_forall hhs) hk.contDiffAt (Eventually.of_forall hks)
        hKID.1.contDiffAt hKID.2.1.contDiffAt
      have hadjH0 : adjEinsteinH g₀ K₀ N₀ Y₀ x = 0 := congrArg Prod.fst (hKID.2.2 x hx)
      have hadjK0 : adjEinsteinK g₀ K₀ N₀ Y₀ x = 0 := congrArg Prod.snd (hKID.2.2 x hx)
      rw [hadjH0, hadjK0] at hgr
      have h0 : innerMat g₀ (h x) 0 x + innerMat g₀ (k x) 0 x = 0 := by simp [innerMat]
      rw [h0, sub_zero] at hgr
      rw [hgr]
    · have hnot : x ∉ L := fun hm => hx (hLU hm)
      obtain ⟨hh0, hk0⟩ := hnear0 x hnot
      have hdh_ev : ∀ c p q, (fun y => covDerivMat g₀ h y c p q) =ᶠ[𝓝 x] 0 := fun c p q => by
        filter_upwards [eventually_eventually_nhds.mpr hh0] with y hy
        unfold covDerivMat
        have hp : pderiv c (fun z => h z p q) y = 0 := by
          rw [pderiv_congr c (hy.mono fun z hz => congrFun (congrFun hz p) q)]
          exact pderiv_const c (0 : ℝ) y
        simp [hp, hy.self_of_nhds]
      have hd2h0 : ∀ a b p q, covDeriv3 g₀ (covDerivMat g₀ h) x a b p q = 0 := fun a b p q => by
        unfold covDeriv3
        have hp : pderiv a (fun y => covDerivMat g₀ h y b p q) x = 0 := by
          rw [pderiv_congr a (hdh_ev b p q)]; exact pderiv_const a (0 : ℝ) x
        simp [hp, fun m => (hdh_ev m p q).self_of_nhds,
          fun m => (hdh_ev b m q).self_of_nhds, fun m => (hdh_ev b p m).self_of_nhds]
      have hdk0 : ∀ c p q, covDerivMat g₀ k x c p q = 0 := fun c p q => by
        unfold covDerivMat
        have hp : pderiv c (fun z => k z p q) x = 0 := by
          rw [pderiv_congr c (hk0.mono fun z hz => congrFun (congrFun hz p) q)]
          exact pderiv_const c (0 : ℝ) x
        simp [hp, hk0.self_of_nhds]
      have hlinH0 : linHamiltonian g₀ K₀ h k x = 0 := by
        unfold linHamiltonian linScalar innerMat
        simp [hd2h0, hh0.self_of_nhds, hk0.self_of_nhds]
      have hlinM0 : linMomentum g₀ K₀ h k x = 0 := by
        funext j; unfold linMomentum
        simp [hdk0, fun a p q => (hdh_ev a p q).self_of_nhds, hh0.self_of_nhds]
      have hdiv0 : divCovec g₀ v x = 0 := by
        unfold divCovec covDerivVec
        have hv0 := hv_near0 x hnot
        have hp : ∀ i j, pderiv i (fun y => v y j) x = 0 := fun i j => by
          rw [pderiv_congr i (hv0.mono fun y hy => congrFun hy j)]
          exact pderiv_const i (0 : ℝ) x
        simp [hp, hv0.self_of_nhds]
      simp [hlinH0, hlinM0, innerVec, hdiv0]
  unfold kidPairing
  rw [hpt]
  exact integral_divCovec_vol_eq_zero_on hU hg₀ hv_cd hv_cs hv_supp

private lemma kidPairing_bound_on_compact {U L : Set (Vec n)} (hL : IsCompact L) (hLU : L ⊆ U)
    {g₀ : Vec n → SMat n} (hg₀ : ∀ x ∈ U, IsMetricAt g₀ x)
    {N₀ : Vec n → ℝ} {Y₀ : Vec n → Vec n} (hN₀ : ContDiff ℝ ∞ N₀) (hY₀ : ContDiff ℝ ∞ Y₀) :
    ∃ W_L : ℝ, 0 ≤ W_L ∧ ∀ {f : Vec n → ℝ × Vec n},
      ContinuousOn f L → (∀ x ∉ L, f x = 0) →
      ∀ {B : ℝ}, 0 ≤ B → (∀ x ∈ L, ‖f x‖ ≤ B) →
      |kidPairing g₀ (fun x => (f x).1) (fun x => (f x).2) N₀ Y₀| ≤ W_L * B := by
  let w : Vec n → ℝ := fun x =>
    (|N₀ x| + ∑ i : Fin n, ∑ j : Fin n, |invMetric g₀ x i j| * |Y₀ x j|) * volDensity g₀ x
  have hw_cont : ContinuousOn w L := by
    have h1 : ContinuousOn (fun y => |N₀ y|) L := hN₀.continuous.abs.continuousOn
    have h2 : ContinuousOn (fun y => ∑ i : Fin n, ∑ j : Fin n, |invMetric g₀ y i j| * |Y₀ y j|) L :=
      continuousOn_sum fun i _ => continuousOn_sum fun j _ => fun x hx =>
        (((contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt (hg₀ x (hLU hx))) i) j).continuousAt.abs).mul
          ((contDiffAt_pi.mp hY₀.contDiffAt j).continuousAt.abs)).continuousWithinAt
    have hvol : ContinuousOn (volDensity g₀) L := fun x hx =>
      (volDensity_contDiffAt (hg₀ x (hLU hx))).continuousAt.continuousWithinAt
    exact (h1.add h2).mul hvol
  obtain ⟨M_w, hMw_bound⟩ := hL.exists_bound_of_continuousOn hw_cont
  let Mw : ℝ := max 0 M_w
  have hMw_nn : 0 ≤ Mw := le_max_left _ _
  refine ⟨volume.real L * Mw, mul_nonneg ENNReal.toReal_nonneg hMw_nn, ?_⟩
  intro f hf_cont hf_off B hB hf_bound
  let Φ : Vec n → ℝ := fun x =>
    ((f x).1 * N₀ x + innerVec g₀ (f x).2 (Y₀ x) x) * volDensity g₀ x
  have hΦ_off : ∀ x ∉ L, Φ x = 0 := fun x hx => by
    have h0 : f x = 0 := hf_off x hx
    have h1 : (f x).1 = 0 := congrArg Prod.fst h0
    have h2 : (f x).2 = 0 := congrArg Prod.snd h0
    simp [Φ, h1, h2, innerVec]
  have hΦ_cont : ContinuousOn Φ L := by
    have hf1 : ContinuousOn (fun y => (f y).1) L := continuous_fst.comp_continuousOn hf_cont
    have hf2 : ContinuousOn (fun y => (f y).2) L := continuous_snd.comp_continuousOn hf_cont
    have h1 : ContinuousOn (fun y => (f y).1 * N₀ y) L := hf1.mul hN₀.continuous.continuousOn
    have h2 : ContinuousOn (fun y => innerVec g₀ (f y).2 (Y₀ y) y) L :=
      continuousOn_sum fun i _ => continuousOn_sum fun j _ => fun x hx =>
        (((contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt (hg₀ x (hLU hx))) i) j).continuousAt.continuousWithinAt).mul
          ((continuous_apply i).continuousAt.comp_continuousWithinAt (hf2 x hx))).mul
          ((contDiffAt_pi.mp hY₀.contDiffAt j).continuousAt.continuousWithinAt)
    have hvol : ContinuousOn (volDensity g₀) L := fun x hx =>
      (volDensity_contDiffAt (hg₀ x (hLU hx))).continuousAt.continuousWithinAt
    exact (h1.add h2).mul hvol
  have hΦ_le : ∀ x ∈ L, ‖Φ x‖ ≤ Mw * B := fun x hx => by
    have hvol : 0 ≤ volDensity g₀ x := (volDensity_pos (hg₀ x (hLU hx))).le
    have hfx : ‖f x‖ ≤ B := hf_bound x hx
    have hf1_le : |(f x).1| ≤ B := by
      rw [← Real.norm_eq_abs]; exact (norm_fst_le (f x)).trans hfx
    have hf2_le : ∀ i : Fin n, |(f x).2 i| ≤ B := fun i => by
      rw [← Real.norm_eq_abs]; exact ((norm_le_pi_norm (f x).2 i).trans (norm_snd_le (f x))).trans hfx
    have hinner_le : |innerVec g₀ (f x).2 (Y₀ x) x| ≤
        (∑ i : Fin n, ∑ j : Fin n, |invMetric g₀ x i j| * |Y₀ x j|) * B := by
      unfold innerVec
      calc |∑ i : Fin n, ∑ j : Fin n, invMetric g₀ x i j * (f x).2 i * Y₀ x j|
          ≤ ∑ i : Fin n, |∑ j : Fin n, invMetric g₀ x i j * (f x).2 i * Y₀ x j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |invMetric g₀ x i j * (f x).2 i * Y₀ x j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |invMetric g₀ x i j| * |Y₀ x j| * B := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul]
            have h1 := mul_le_mul_of_nonneg_left (hf2_le i) (abs_nonneg (invMetric g₀ x i j))
            have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (Y₀ x j))
            linarith
        _ = (∑ i : Fin n, ∑ j : Fin n, |invMetric g₀ x i j| * |Y₀ x j|) * B := by
            simp_rw [← Finset.sum_mul]
    have hwx_nn : 0 ≤ w x := mul_nonneg (add_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))) hvol
    have hwx_le : w x ≤ Mw := by
      have hb := hMw_bound x hx
      rw [Real.norm_eq_abs, abs_of_nonneg hwx_nn] at hb
      exact hb.trans (le_max_right _ _)
    rw [Real.norm_eq_abs]
    calc |Φ x|
        = |(f x).1 * N₀ x + innerVec g₀ (f x).2 (Y₀ x) x| * volDensity g₀ x := by
            simp only [Φ, abs_mul, abs_of_nonneg hvol]
      _ ≤ (|(f x).1| * |N₀ x| + |innerVec g₀ (f x).2 (Y₀ x) x|) * volDensity g₀ x := by
            refine mul_le_mul_of_nonneg_right ?_ hvol
            exact (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ (B * |N₀ x| + (∑ i, ∑ j, |invMetric g₀ x i j| * |Y₀ x j|) * B) * volDensity g₀ x := by
            refine mul_le_mul_of_nonneg_right (add_le_add ?_ hinner_le) hvol
            exact mul_le_mul_of_nonneg_right hf1_le (abs_nonneg _)
      _ = w x * B := by dsimp only [w]; ring
      _ ≤ Mw * B := mul_le_mul_of_nonneg_right hwx_le hB
  unfold kidPairing
  change |∫ x : Vec n, Φ x| ≤ volume.real L * Mw * B
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hΦ_off, ← Real.norm_eq_abs]
  have hint_const : IntegrableOn (fun _ : Vec n => Mw * B) L volume :=
    integrableOn_const (hs := hL.measure_lt_top.ne)
  calc ‖∫ x in L, Φ x‖
      ≤ ∫ x in L, ‖Φ x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in L, Mw * B :=
        setIntegral_mono_on (hΦ_cont.integrableOn_compact hL).norm hint_const hL.measurableSet hΦ_le
    _ = volume.real L * (Mw * B) := by rw [setIntegral_const, smul_eq_mul]
    _ = volume.real L * Mw * B := by ring

private lemma einsteinOp_fderiv_lipschitz {Q : Set (Tower n 2 (SMat n × SMat n))} (hQ : IsCompact Q)
    (hQ_sub : Q ⊆ einsteinMetricJetDomain n 2) :
    ∃ B₂ : ℝ, 0 ≤ B₂ ∧ ∀ {a b : Tower n 2 (SMat n × SMat n)},
      (∀ s ∈ Icc (0 : ℝ) 1, a + s • (b - a) ∈ Q) →
      ‖fderiv ℝ (einsteinOp n).F b - fderiv ℝ (einsteinOp n).F a‖ ≤ B₂ * ‖b - a‖ :=
  (contDiffOn_fderiv_lipschitz_and_d2_bound (isOpen_einsteinMetricJetDomain n 2) hQ hQ_sub
    (einsteinOp n).smooth).1

theorem einstein_linear_blowup_lower_bound {U L : Set (Vec n)} (hU : IsOpen U) (hL : IsCompact L)
    (hLU : L ⊆ U) {g₀ K₀ : Vec n → SMat n}
    (hg₀ : ∀ x ∈ U, IsMetricAt g₀ x) (hK₀ : ∀ x ∈ U, ContDiffAt ℝ ∞ K₀ x ∧ IsSymm (K₀ x))
    {N₀ : Vec n → ℝ} {Y₀ : Vec n → Vec n} (hKID : IsKID g₀ K₀ U N₀ Y₀)
    {Q : Set (Tower n 2 (SMat n × SMat n))} (hQ : IsCompact Q)
    (hQ_sub : Q ⊆ einsteinMetricJetDomain n 2) :
    ∃ C_lin : ℝ, 0 < C_lin ∧ ∀ {g K h k : Vec n → SMat n} {ρ : Vec n → ℝ} {J : Vec n → Vec n}
      {d M : ℝ}, 0 ≤ d → 0 ≤ M →
      (∀ x ∈ U, IsMetricAt g x) → (∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x)) →
      ContDiff ℝ ∞ h → (∀ x, IsSymm (h x)) → Off L h →
      ContDiff ℝ ∞ k → (∀ x, IsSymm (k x)) → Off L k →
      ContDiff ℝ ∞ ρ → Off L ρ → ContDiff ℝ ∞ J → Off L J →
      (∀ x ∈ U, linEinstein g K h k x = (ρ x, J x)) →
      (∀ x ∈ L, ∀ s ∈ Icc (0 : ℝ) 1,
        jet 2 (fun y => (g₀ y, K₀ y)) x +
          s • (jet 2 (fun y => (g y, K y)) x - jet 2 (fun y => (g₀ y, K₀ y)) x) ∈ Q) →
      (∀ x ∈ L, ‖jet 2 (fun y => (g y - g₀ y, K y - K₀ y)) x‖ ≤ d) →
      (∀ x ∈ L, ‖jet 2 (fun y => (h y, k y)) x‖ ≤ M) →
      |kidPairing g₀ ρ J N₀ Y₀| ≤ C_lin * d * M := by
  classical
  obtain ⟨W_L, hWL_nn, hWL⟩ := kidPairing_bound_on_compact hL hLU hg₀ hKID.1 hKID.2.1
  obtain ⟨B₂, hB2_nn, hB2⟩ := einsteinOp_fderiv_lipschitz (n := n) hQ hQ_sub
  refine ⟨W_L * B₂ + 1, by positivity, ?_⟩
  intro g K h k ρ J d M hd hM hg hK hh hhs hh_off hk hks hk_off hρ hρ_off hJ hJ_off hsolve hseg hd_le hM_le

  let f : Vec n → ℝ × Vec n := fun x =>
    if x ∈ L then linEinstein g K h k x - linEinstein g₀ K₀ h k x else 0
  have hf_eq_on_L : ∀ x ∈ L, f x = (ρ x - linHamiltonian g₀ K₀ h k x, J x - linMomentum g₀ K₀ h k x) := by
    intro x hx
    simp only [f, hx, ↓reduceIte, hsolve x (hLU hx)]
    rfl
  have hf_off : ∀ x ∉ L, f x = 0 := fun x hx => by simp [f, hx]
  have hf_cont : ContinuousOn f L := by
    have hcont_r : ContinuousOn (fun x => (ρ x, J x) - (einsteinOp n).dval (fun y => (g₀ y, K₀ y)) (fun y => (h y, k y)) x) L := by
      intro x hx
      have hρJ : ContinuousAt (fun y => (ρ y, J y)) x := hρ.continuous.continuousAt.prodMk hJ.continuous.continuousAt
      have hgK₀_reg : Reg (fun y => (g₀ y, K₀ y)) x := by
        filter_upwards [(hg₀ x (hLU hx)).1, hU.mem_nhds (hLU hx)] with y hgy hy
        exact hgy.prodMk (hK₀ y hy).1
      have hdval_cd : ContDiffAt ℝ ∞ ((einsteinOp n).dval (fun y => (g₀ y, K₀ y)) (fun y => (h y, k y))) x := by
        unfold GenOp.dval
        have hmem := jet_mem_einsteinMetricJetDomain 2 (hg₀ x (hLU hx)) (hK₀ x (hLU hx)).1
        exact (((einsteinOp n).smooth.contDiffAt ((isOpen_einsteinMetricJetDomain n 2).mem_nhds hmem)).fderiv_right
          (m := ∞) (by simp) |>.comp x (jet_smooth hgK₀_reg.atPt 2)).clm_apply
          (jet_smooth (hh.prodMk hk).contDiffAt 2)
      exact (hρJ.sub hdval_cd.continuousAt).continuousWithinAt
    refine hcont_r.congr fun x hx => ?_
    dsimp only
    rw [hf_eq_on_L x hx, einsteinOp_dval (hg₀ x (hLU hx)) (hK₀ x (hLU hx)).1 (hK₀ x (hLU hx)).2
      (Reg.of_global hh) (Eventually.of_forall hhs) (Reg.of_global hk)]
    rfl
  have hf_bound : ∀ x ∈ L, ‖f x‖ ≤ B₂ * d * M := fun x hx => by
    simp only [f, hx, ↓reduceIte]
    rw [← einsteinOp_dval (hg x (hLU hx)) (hK x (hLU hx)).1 (hK x (hLU hx)).2
        (Reg.of_global hh) (Eventually.of_forall hhs) (Reg.of_global hk),
        ← einsteinOp_dval (hg₀ x (hLU hx)) (hK₀ x (hLU hx)).1 (hK₀ x (hLU hx)).2
        (Reg.of_global hh) (Eventually.of_forall hhs) (Reg.of_global hk)]
    unfold GenOp.dval
    change ‖(fderiv ℝ (einsteinOp n).F (jet 2 (fun y => (g y, K y)) x) -
        fderiv ℝ (einsteinOp n).F (jet 2 (fun y => (g₀ y, K₀ y)) x))
        (jet 2 (fun y => (h y, k y)) x)‖ ≤ _
    have hlip := hB2 (hseg x hx)
    have hdiff : jet 2 (fun y => (g y, K y)) x - jet 2 (fun y => (g₀ y, K₀ y)) x =
        jet 2 (fun y => (g y - g₀ y, K y - K₀ y)) x := by
      have hfun : (fun y => (g y - g₀ y, K y - K₀ y)) =
          (fun y => (g y, K y)) - (fun y => (g₀ y, K₀ y)) := rfl
      rw [hfun, jet_sub ((hg x (hLU hx)).contDiffAt.prodMk (hK x (hLU hx)).1)
        ((hg₀ x (hLU hx)).contDiffAt.prodMk (hK₀ x (hLU hx)).1) 2]
    rw [hdiff] at hlip
    calc ‖(fderiv ℝ (einsteinOp n).F (jet 2 (fun y => (g y, K y)) x) -
            fderiv ℝ (einsteinOp n).F (jet 2 (fun y => (g₀ y, K₀ y)) x))
            (jet 2 (fun y => (h y, k y)) x)‖
        ≤ ‖fderiv ℝ (einsteinOp n).F (jet 2 (fun y => (g y, K y)) x) -
            fderiv ℝ (einsteinOp n).F (jet 2 (fun y => (g₀ y, K₀ y)) x)‖ *
            ‖jet 2 (fun y => (h y, k y)) x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (B₂ * ‖jet 2 (fun y => (g y - g₀ y, K y - K₀ y)) x‖) * M :=
          mul_le_mul hlip (hM_le x hx) (norm_nonneg _) (mul_nonneg hB2_nn (norm_nonneg _))
      _ ≤ (B₂ * d) * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd_le x hx) hB2_nn) hM

  have hpair_eq : kidPairing g₀ (fun x => (f x).1) (fun x => (f x).2) N₀ Y₀ =
      kidPairing g₀ ρ J N₀ Y₀ := by
    have h0 := kidPairing_linEinstein_eq_zero hU hL hLU hg₀ hK₀ hKID hh hhs hh_off hk hks hk_off
    have hsplit : (fun x => ((f x).1 * N₀ x + innerVec g₀ (f x).2 (Y₀ x) x) * volDensity g₀ x) =
        fun x => ((ρ x * N₀ x + innerVec g₀ (J x) (Y₀ x) x) * volDensity g₀ x) -
          ((linHamiltonian g₀ K₀ h k x * N₀ x +
            innerVec g₀ (linMomentum g₀ K₀ h k x) (Y₀ x) x) * volDensity g₀ x) := by
      funext x
      by_cases hx : x ∈ L
      · rw [hf_eq_on_L x hx]
        have hsub : innerVec g₀ (J x - linMomentum g₀ K₀ h k x) (Y₀ x) x =
            innerVec g₀ (J x) (Y₀ x) x - innerVec g₀ (linMomentum g₀ K₀ h k x) (Y₀ x) x := by
          unfold innerVec
          simp only [Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
        rw [hsub]; ring
      · have hfx0 : f x = 0 := hf_off x hx
        have hρ0 : ρ x = 0 := hρ_off x hx
        have hJ0 : J x = 0 := hJ_off x hx
        have hh0 : h =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem (hL.isClosed.isOpen_compl.mem_nhds hx) hh_off
        have hk0 : k =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem (hL.isClosed.isOpen_compl.mem_nhds hx) hk_off
        have hdh_ev : ∀ c p q, (fun y => covDerivMat g₀ h y c p q) =ᶠ[𝓝 x] 0 := fun c p q => by
          filter_upwards [eventually_eventually_nhds.mpr hh0] with y hy
          unfold covDerivMat
          have hp : pderiv c (fun z => h z p q) y = 0 := by
            rw [pderiv_congr c (hy.mono fun z hz => congrFun (congrFun hz p) q)]
            exact pderiv_const c (0 : ℝ) y
          simp [hp, hy.self_of_nhds]
        have hd2h0 : ∀ a b p q, covDeriv3 g₀ (covDerivMat g₀ h) x a b p q = 0 := fun a b p q => by
          unfold covDeriv3
          have hp : pderiv a (fun y => covDerivMat g₀ h y b p q) x = 0 := by
            rw [pderiv_congr a (hdh_ev b p q)]; exact pderiv_const a (0 : ℝ) x
          simp [hp, fun m => (hdh_ev m p q).self_of_nhds,
            fun m => (hdh_ev b m q).self_of_nhds, fun m => (hdh_ev b p m).self_of_nhds]
        have hdk0 : ∀ c p q, covDerivMat g₀ k x c p q = 0 := fun c p q => by
          unfold covDerivMat
          have hp : pderiv c (fun z => k z p q) x = 0 := by
            rw [pderiv_congr c (hk0.mono fun z hz => congrFun (congrFun hz p) q)]
            exact pderiv_const c (0 : ℝ) x
          simp [hp, hk0.self_of_nhds]
        have hlinH0 : linHamiltonian g₀ K₀ h k x = 0 := by
          unfold linHamiltonian linScalar innerMat; simp [hd2h0, hh0.self_of_nhds, hk0.self_of_nhds]
        have hlinM0 : linMomentum g₀ K₀ h k x = 0 := by
          funext j; unfold linMomentum
          simp [hdk0, fun a p q => (hdh_ev a p q).self_of_nhds, hh0.self_of_nhds]
        simp [hfx0, hρ0, hJ0, hlinH0, hlinM0, innerVec]

    have hint_ρJ : Integrable (fun x => (ρ x * N₀ x + innerVec g₀ (J x) (Y₀ x) x) * volDensity g₀ x) volume := by
      have hcont : ContinuousOn (fun x => (ρ x * N₀ x + innerVec g₀ (J x) (Y₀ x) x) * volDensity g₀ x) L := by
        intro x hx
        have hgx := hg₀ x (hLU hx); have hinv := invMetric_contDiffAt hgx
        exact (((hρ.contDiffAt.mul hKID.1.contDiffAt).add
          (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
            ((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul (contDiffAt_pi.mp hJ.contDiffAt i)).mul
              (contDiffAt_pi.mp hKID.2.1.contDiffAt j))).mul (volDensity_contDiffAt hgx)).continuousAt.continuousWithinAt
      have heq_ae : (fun x => (ρ x * N₀ x + innerVec g₀ (J x) (Y₀ x) x) * volDensity g₀ x) =
          L.indicator (fun x => (ρ x * N₀ x + innerVec g₀ (J x) (Y₀ x) x) * volDensity g₀ x) := by
        funext x; by_cases hx : x ∈ L <;> simp [hx]
        simp [hρ_off x hx, hJ_off x hx, innerVec]
      rw [heq_ae, integrable_indicator_iff hL.measurableSet]
      exact hcont.integrableOn_compact hL
    have hint_lin0 : Integrable (fun x => (linHamiltonian g₀ K₀ h k x * N₀ x +
        innerVec g₀ (linMomentum g₀ K₀ h k x) (Y₀ x) x) * volDensity g₀ x) volume := by
      have hcont : ContinuousOn (fun x => (linHamiltonian g₀ K₀ h k x * N₀ x +
          innerVec g₀ (linMomentum g₀ K₀ h k x) (Y₀ x) x) * volDensity g₀ x) L := by
        intro x hx
        have hgx := hg₀ x (hLU hx); have hinv := invMetric_contDiffAt hgx
        have hgK₀_reg : Reg (fun y => (g₀ y, K₀ y)) x := by
          filter_upwards [hgx.1, hU.mem_nhds (hLU hx)] with y hgy hy
          exact hgy.prodMk (hK₀ y hy).1
        have hmem := jet_mem_einsteinMetricJetDomain 2 hgx (hK₀ x (hLU hx)).1
        have hdval_cd : ContDiffAt ℝ ∞ ((einsteinOp n).dval (fun y => (g₀ y, K₀ y)) (fun y => (h y, k y))) x := by
          unfold GenOp.dval
          exact (((einsteinOp n).smooth.contDiffAt ((isOpen_einsteinMetricJetDomain n 2).mem_nhds hmem)).fderiv_right
            (m := ∞) (by simp) |>.comp x (jet_smooth hgK₀_reg.atPt 2)).clm_apply
            (jet_smooth (hh.prodMk hk).contDiffAt 2)
        have heq_ev : (fun y => (linHamiltonian g₀ K₀ h k y, linMomentum g₀ K₀ h k y)) =ᶠ[𝓝 x]
            (einsteinOp n).dval (fun y => (g₀ y, K₀ y)) (fun y => (h y, k y)) := by
          filter_upwards [hU.mem_nhds (hLU hx)] with y hy
          exact (einsteinOp_dval (hg₀ y hy) (hK₀ y hy).1 (hK₀ y hy).2
            (Reg.of_global hh) (Eventually.of_forall hhs) (Reg.of_global hk)).symm
        have hlin_cd : ContDiffAt ℝ ∞ (fun y => (linHamiltonian g₀ K₀ h k y, linMomentum g₀ K₀ h k y)) x :=
          hdval_cd.congr_of_eventuallyEq heq_ev
        exact (((hlin_cd.fst.mul hKID.1.contDiffAt).add
          (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
            ((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul (contDiffAt_pi.mp hlin_cd.snd i)).mul
              (contDiffAt_pi.mp hKID.2.1.contDiffAt j))).mul (volDensity_contDiffAt hgx)).continuousAt.continuousWithinAt
      have heq_ae : (fun x => (linHamiltonian g₀ K₀ h k x * N₀ x +
          innerVec g₀ (linMomentum g₀ K₀ h k x) (Y₀ x) x) * volDensity g₀ x) =
          L.indicator (fun x => (linHamiltonian g₀ K₀ h k x * N₀ x +
            innerVec g₀ (linMomentum g₀ K₀ h k x) (Y₀ x) x) * volDensity g₀ x) := by
        funext x; by_cases hx : x ∈ L
        · simp [hx]
        · simp only [Set.indicator_of_notMem hx]
          have h1 := congrFun hsplit x
          simp only [hf_off x hx, Prod.fst_zero, Prod.snd_zero, hρ_off x hx, hJ_off x hx] at h1
          linarith
      rw [heq_ae, integrable_indicator_iff hL.measurableSet]
      exact hcont.integrableOn_compact hL
    unfold kidPairing at h0 ⊢
    rw [hsplit, integral_sub hint_ρJ hint_lin0, h0, sub_zero]
  rw [← hpair_eq]
  have hbound := hWL hf_cont hf_off (mul_nonneg (mul_nonneg hB2_nn hd) hM) hf_bound
  have h1 : W_L * (B₂ * d * M) ≤ (W_L * B₂ + 1) * d * M := by nlinarith
  exact hbound.trans h1

theorem einstein_linear_blowup_inv_d {C_lin d M c : ℝ} (hC : 0 < C_lin) (hd : 0 < d)
    (hineq : c ≤ C_lin * d * M) :
    c / (C_lin * d) ≤ M := by
  have hpos : 0 < C_lin * d := mul_pos hC hd
  exact (div_le_iff₀ hpos).mpr (by linarith)

theorem einstein_linear_cost_tendsto_top {U L : Set (Vec n)} (hU : IsOpen U) (hL : IsCompact L)
    (hLU : L ⊆ U) {g₀ K₀ : Vec n → SMat n}
    (hg₀ : ∀ x ∈ U, IsMetricAt g₀ x) (hK₀ : ∀ x ∈ U, ContDiffAt ℝ ∞ K₀ x ∧ IsSymm (K₀ x))
    {N₀ : Vec n → ℝ} {Y₀ : Vec n → Vec n} (hKID : IsKID g₀ K₀ U N₀ Y₀)
    {ρ : Vec n → ℝ} {J : Vec n → Vec n}
    (hρ : ContDiff ℝ ∞ ρ) (hρ_off : Off L ρ) (hJ : ContDiff ℝ ∞ J) (hJ_off : Off L J)
    (hpair_ne : kidPairing g₀ ρ J N₀ Y₀ ≠ 0)
    {g_seq K_seq h_seq k_seq : ℕ → Vec n → SMat n}
    (hg_seq : ∀ m, ∀ x ∈ U, IsMetricAt (g_seq m) x)
    (hK_seq : ∀ m, ∀ x ∈ U, ContDiffAt ℝ ∞ (K_seq m) x ∧ IsSymm (K_seq m x))
    (hh_seq : ∀ m, ContDiff ℝ ∞ (h_seq m) ∧ (∀ x, IsSymm (h_seq m x)) ∧ Off L (h_seq m))
    (hk_seq : ∀ m, ContDiff ℝ ∞ (k_seq m) ∧ (∀ x, IsSymm (k_seq m x)) ∧ Off L (k_seq m))
    (hsolve : ∀ m, ∀ x ∈ U, linEinstein (g_seq m) (K_seq m) (h_seq m) (k_seq m) x = (ρ x, J x))
    (hconv : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ x ∈ L,
      ‖jet 2 (fun y => (g_seq m y - g₀ y, K_seq m y - K₀ y)) x‖ ≤ ε) :
    ∀ B : ℝ, ∃ N : ℕ, ∀ m ≥ N, ¬ (∀ x ∈ L, ‖jet 2 (fun y => (h_seq m y, k_seq m y)) x‖ ≤ B) := by
  let : ProperSpace (Tower n 2 (SMat n × SMat n)) := FiniteDimensional.proper ℝ _
  have himg_comp : IsCompact ((jet 2 (fun y => (g₀ y, K₀ y))) '' L) := by
    refine hL.image_of_continuousOn fun x hx => ?_
    exact (jet_smooth ((hg₀ x (hLU hx)).contDiffAt.prodMk (hK₀ x (hLU hx)).1) 2).continuousAt.continuousWithinAt
  have himg_sub : (jet 2 (fun y => (g₀ y, K₀ y))) '' L ⊆ einsteinMetricJetDomain n 2 := by
    rintro _ ⟨x, hx, rfl⟩
    exact jet_mem_einsteinMetricJetDomain 2 (hg₀ x (hLU hx)) (hK₀ x (hLU hx)).1
  obtain ⟨δ₀, hδ₀, hthick⟩ := himg_comp.exists_cthickening_subset_open (isOpen_einsteinMetricJetDomain n 2) himg_sub
  let Q : Set (Tower n 2 (SMat n × SMat n)) := Metric.cthickening δ₀ ((jet 2 (fun y => (g₀ y, K₀ y))) '' L)
  have hQ_comp : IsCompact Q := himg_comp.cthickening
  obtain ⟨C_lin, hClin_pos, hblow⟩ := einstein_linear_blowup_lower_bound hU hL hLU hg₀ hK₀ hKID hQ_comp hthick
  have hc_pos : 0 < |kidPairing g₀ ρ J N₀ Y₀| := abs_pos.mpr hpair_ne
  intro B
  let B' := max 1 B
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let ε := min δ₀ (|kidPairing g₀ ρ J N₀ Y₀| / (2 * C_lin * B'))
  have hε_pos : 0 < ε := lt_min hδ₀ (by positivity)
  obtain ⟨N, hN⟩ := hconv ε hε_pos
  refine ⟨N, fun m hm hle => ?_⟩
  have hseg : ∀ x ∈ L, ∀ s ∈ Icc (0 : ℝ) 1,
      jet 2 (fun y => (g₀ y, K₀ y)) x +
        s • (jet 2 (fun y => (g_seq m y, K_seq m y)) x - jet 2 (fun y => (g₀ y, K₀ y)) x) ∈ Q := fun x hx s hs => by
    apply Metric.closedBall_subset_cthickening (mem_image_of_mem _ hx) δ₀
    rw [mem_closedBall, dist_eq_norm_sub, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    have hdiff : jet 2 (fun y => (g_seq m y, K_seq m y)) x - jet 2 (fun y => (g₀ y, K₀ y)) x =
        jet 2 (fun y => (g_seq m y - g₀ y, K_seq m y - K₀ y)) x := by
      have hfun : (fun y => (g_seq m y - g₀ y, K_seq m y - K₀ y)) =
          (fun y => (g_seq m y, K_seq m y)) - (fun y => (g₀ y, K₀ y)) := rfl
      rw [hfun, jet_sub ((hg_seq m x (hLU hx)).contDiffAt.prodMk (hK_seq m x (hLU hx)).1)
        ((hg₀ x (hLU hx)).contDiffAt.prodMk (hK₀ x (hLU hx)).1) 2]
    rw [hdiff]
    calc s * ‖jet 2 (fun y => (g_seq m y - g₀ y, K_seq m y - K₀ y)) x‖
        ≤ 1 * ε := mul_le_mul hs.2 (hN m hm x hx) (norm_nonneg _) zero_le_one
      _ = ε := one_mul _
      _ ≤ δ₀ := min_le_left _ _
  have hineq := hblow hε_pos.le hB'_pos.le (hg_seq m) (hK_seq m)
    (hh_seq m).1 (hh_seq m).2.1 (hh_seq m).2.2
    (hk_seq m).1 (hk_seq m).2.1 (hk_seq m).2.2
    hρ hρ_off hJ hJ_off (hsolve m) hseg (hN m hm) fun x hx => (hle x hx).trans (le_max_right _ _)
  have hupper : C_lin * ε * B' ≤ |kidPairing g₀ ρ J N₀ Y₀| / 2 := by
    have hε2 : ε ≤ |kidPairing g₀ ρ J N₀ Y₀| / (2 * C_lin * B') := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hε2 hClin_pos.le
    have hmul2 := mul_le_mul_of_nonneg_right hmul hB'_pos.le
    have hsimp : C_lin * (|kidPairing g₀ ρ J N₀ Y₀| / (2 * C_lin * B')) * B' =
        |kidPairing g₀ ρ J N₀ Y₀| / 2 := by field_simp [hClin_pos.ne', hB'_pos.ne']
    linarith
  linarith

theorem einstein_nonlinear_blowup_lower_bound {U L : Set (Vec n)} (hU : IsOpen U) (hL : IsCompact L)
    (hLU : L ⊆ U) {g₀ K₀ : Vec n → SMat n}
    (hg₀ : ∀ x ∈ U, IsMetricAt g₀ x) (hK₀ : ∀ x ∈ U, ContDiffAt ℝ ∞ K₀ x ∧ IsSymm (K₀ x))
    {N₀ : Vec n → ℝ} {Y₀ : Vec n → Vec n} (hKID : IsKID g₀ K₀ U N₀ Y₀)
    {Q : Set (Tower n 2 (SMat n × SMat n))} (hQ : IsCompact Q)
    (hQ_sub : Q ⊆ einsteinMetricJetDomain n 2) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {g K h k : Vec n → SMat n} {ρ : Vec n → ℝ} {J : Vec n → Vec n} {d M : ℝ},
        0 ≤ d → 0 ≤ M →
        (∀ x ∈ U, IsMetricAt g x) → (∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x)) →
        (∀ x ∈ U, IsMetricAt (g + h) x) →
        ContDiff ℝ ∞ h → (∀ x, IsSymm (h x)) → Off L h →
        ContDiff ℝ ∞ k → (∀ x, IsSymm (k x)) → Off L k →
        ContDiff ℝ ∞ ρ → Off L ρ → ContDiff ℝ ∞ J → Off L J →
        (∀ x ∈ U, einsteinMap (g + h) (K + k) x = (hamiltonian g K x + ρ x, momentum g K x + J x)) →
        (∀ x ∈ L, ∀ s ∈ Icc (0 : ℝ) 1,
          jet 2 (fun y => (g₀ y, K₀ y)) x +
            s • (jet 2 (fun y => (g y, K y)) x - jet 2 (fun y => (g₀ y, K₀ y)) x) ∈ Q) →
        (∀ x ∈ L, ∀ s ∈ Icc (0 : ℝ) 1,
          jet 2 (fun y => (g y, K y)) x + s • jet 2 (fun y => (h y, k y)) x ∈ Q) →
        (∀ x ∈ L, ‖jet 2 (fun y => (g y - g₀ y, K y - K₀ y)) x‖ ≤ d) →
        (∀ x ∈ L, ‖jet 2 (fun y => (h y, k y)) x‖ ≤ M) →
        |kidPairing g₀ ρ J N₀ Y₀| ≤ C₁ * d * M + C₂ * M ^ 2 := by
  classical
  obtain ⟨W_L, hWL_nn, hWL⟩ := kidPairing_bound_on_compact hL hLU hg₀ hKID.1 hKID.2.1
  obtain ⟨⟨B₂, hB2_nn, hB2⟩, ⟨Bq, hBq_nn, hBq_bound⟩⟩ :=
    contDiffOn_fderiv_lipschitz_and_d2_bound (isOpen_einsteinMetricJetDomain n 2) hQ hQ_sub
      (einsteinOp n).smooth
  refine ⟨W_L * B₂ + 1, W_L * Bq + 1, by positivity, by positivity, ?_⟩
  intro g K h k ρ J d M hd hM hg hK hgh hh hhs hh_off hk hks hk_off hρ hρ_off hJ hJ_off
    hsolve hseg1 hseg2 hd_le hM_le
  let f : Vec n → ℝ × Vec n := fun x =>
    if x ∈ L then (ρ x - linHamiltonian g₀ K₀ h k x, J x - linMomentum g₀ K₀ h k x) else 0
  have hf_off : ∀ x ∉ L, f x = 0 := fun x hx => by simp [f, hx]
  have hf_cont : ContinuousOn f L := by
    have hcont_r : ContinuousOn (fun x => (ρ x, J x) - (einsteinOp n).dval (fun y => (g₀ y, K₀ y)) (fun y => (h y, k y)) x) L := by
      intro x hx
      have hρJ : ContinuousAt (fun y => (ρ y, J y)) x := hρ.continuous.continuousAt.prodMk hJ.continuous.continuousAt
      have hgK₀_reg : Reg (fun y => (g₀ y, K₀ y)) x := by
        filter_upwards [(hg₀ x (hLU hx)).1, hU.mem_nhds (hLU hx)] with y hgy hy
        exact hgy.prodMk (hK₀ y hy).1
      have hmem := jet_mem_einsteinMetricJetDomain 2 (hg₀ x (hLU hx)) (hK₀ x (hLU hx)).1
      have hdval_cd : ContDiffAt ℝ ∞ ((einsteinOp n).dval (fun y => (g₀ y, K₀ y)) (fun y => (h y, k y))) x := by
        unfold GenOp.dval
        exact (((einsteinOp n).smooth.contDiffAt ((isOpen_einsteinMetricJetDomain n 2).mem_nhds hmem)).fderiv_right
          (m := ∞) (by simp) |>.comp x (jet_smooth hgK₀_reg.atPt 2)).clm_apply
          (jet_smooth (hh.prodMk hk).contDiffAt 2)
      exact (hρJ.sub hdval_cd.continuousAt).continuousWithinAt
    refine hcont_r.congr fun x hx => ?_
    simp only [f, hx, ↓reduceIte]
    rw [einsteinOp_dval (hg₀ x (hLU hx)) (hK₀ x (hLU hx)).1 (hK₀ x (hLU hx)).2
      (Reg.of_global hh) (Eventually.of_forall hhs) (Reg.of_global hk)]
    rfl
  have hf_bound : ∀ x ∈ L, ‖f x‖ ≤ B₂ * d * M + Bq * M ^ 2 := fun x hx => by
    simp only [f, hx, ↓reduceIte]

    have hρJ_eq : (ρ x, J x) = einsteinMap (g + h) (K + k) x - einsteinMap g K x := by
      rw [hsolve x (hLU hx)]; ext <;> simp [einsteinMap]
    have hsplit : (ρ x - linHamiltonian g₀ K₀ h k x, J x - linMomentum g₀ K₀ h k x) =
        ((einsteinMap (g + h) (K + k) x - einsteinMap g K x - linEinstein g K h k x) +
         (linEinstein g K h k x - linEinstein g₀ K₀ h k x)) := by
      have h1 : (ρ x - linHamiltonian g₀ K₀ h k x, J x - linMomentum g₀ K₀ h k x) =
          (ρ x, J x) - linEinstein g₀ K₀ h k x := rfl
      rw [h1, hρJ_eq]; abel
    rw [hsplit]

    have hquad : ‖einsteinMap (g + h) (K + k) x - einsteinMap g K x - linEinstein g K h k x‖ ≤ Bq * M ^ 2 := by
      have hga := hg x (hLU hx); have hKa := hK x (hLU hx)
      have hgha := hgh x (hLU hx)
      have hgK_reg : Reg (fun y => (g y, K y)) x := by
        filter_upwards [hga.1, hU.mem_nhds (hLU hx)] with y hgy hy
        exact hgy.prodMk (hK y hy).1
      have hjet_add : jet 2 (fun y => ((g + h) y, (K + k) y)) x =
          jet 2 (fun y => (g y, K y)) x + jet 2 (fun y => (h y, k y)) x := by
        have hfun : (fun y => ((g + h) y, (K + k) y)) = (fun y => (g y, K y)) + (fun y => (h y, k y)) := rfl
        rw [hfun, jet_add (hga.contDiffAt.prodMk hKa.1) (hh.prodMk hk).contDiffAt 2]
      have hKk_cd : ContDiffAt ℝ ∞ (K + k) x := hKa.1.add hk.contDiffAt
      rw [← einsteinOp_eval hgha hKk_cd,
          ← einsteinOp_eval hga hKa.1,
          ← einsteinOp_dval hga hKa.1 hKa.2 (Reg.of_global hh) (Eventually.of_forall hhs) (Reg.of_global hk)]
      unfold GenOp.eval GenOp.dval
      rw [hjet_add]
      have hmvt := mvt_quad_remainder_bound (isOpen_einsteinMetricJetDomain n 2) (einsteinOp n).smooth
        (a := jet 2 (fun y => (g y, K y))) (b := jet 2 (fun y => (h y, k y)))
        (hgK_reg.jet_reg 2) ((Reg.of_global (hh.prodMk hk)).jet_reg 2)
        (fun s hs => hQ_sub (hseg2 x hx s hs)) 0 (mul_nonneg hBq_nn (sq_nonneg M)) fun s hs => by
          rw [norm_iteratedFDeriv_zero]
          calc ‖fderiv ℝ (fderiv ℝ (einsteinOp n).F)
                  (jet 2 (fun y => (g y, K y)) x + s • jet 2 (fun y => (h y, k y)) x)
                  (jet 2 (fun y => (h y, k y)) x) (jet 2 (fun y => (h y, k y)) x)‖
              ≤ Bq * ‖jet 2 (fun y => (h y, k y)) x‖ * ‖jet 2 (fun y => (h y, k y)) x‖ :=
                hBq_bound _ (hseg2 x hx s hs) _ _
            _ ≤ Bq * M * M :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hM_le x hx) hBq_nn) (hM_le x hx)
                  (norm_nonneg _) (mul_nonneg hBq_nn hM)
            _ = Bq * M ^ 2 := by ring
      rwa [norm_iteratedFDeriv_zero] at hmvt

    have hlin : ‖linEinstein g K h k x - linEinstein g₀ K₀ h k x‖ ≤ B₂ * d * M := by
      rw [← einsteinOp_dval (hg x (hLU hx)) (hK x (hLU hx)).1 (hK x (hLU hx)).2
          (Reg.of_global hh) (Eventually.of_forall hhs) (Reg.of_global hk),
          ← einsteinOp_dval (hg₀ x (hLU hx)) (hK₀ x (hLU hx)).1 (hK₀ x (hLU hx)).2
          (Reg.of_global hh) (Eventually.of_forall hhs) (Reg.of_global hk)]
      unfold GenOp.dval
      change ‖(fderiv ℝ (einsteinOp n).F (jet 2 (fun y => (g y, K y)) x) -
          fderiv ℝ (einsteinOp n).F (jet 2 (fun y => (g₀ y, K₀ y)) x))
          (jet 2 (fun y => (h y, k y)) x)‖ ≤ _
      have hlip := hB2 (hseg1 x hx)
      have hdiff : jet 2 (fun y => (g y, K y)) x - jet 2 (fun y => (g₀ y, K₀ y)) x =
          jet 2 (fun y => (g y - g₀ y, K y - K₀ y)) x := by
        have hfun : (fun y => (g y - g₀ y, K y - K₀ y)) =
            (fun y => (g y, K y)) - (fun y => (g₀ y, K₀ y)) := rfl
        rw [hfun, jet_sub ((hg x (hLU hx)).contDiffAt.prodMk (hK x (hLU hx)).1)
          ((hg₀ x (hLU hx)).contDiffAt.prodMk (hK₀ x (hLU hx)).1) 2]
      rw [hdiff] at hlip
      calc ‖(fderiv ℝ (einsteinOp n).F (jet 2 (fun y => (g y, K y)) x) -
              fderiv ℝ (einsteinOp n).F (jet 2 (fun y => (g₀ y, K₀ y)) x))
              (jet 2 (fun y => (h y, k y)) x)‖
          ≤ ‖fderiv ℝ (einsteinOp n).F (jet 2 (fun y => (g y, K y)) x) -
              fderiv ℝ (einsteinOp n).F (jet 2 (fun y => (g₀ y, K₀ y)) x)‖ *
              ‖jet 2 (fun y => (h y, k y)) x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (B₂ * ‖jet 2 (fun y => (g y - g₀ y, K y - K₀ y)) x‖) * M :=
            mul_le_mul hlip (hM_le x hx) (norm_nonneg _) (mul_nonneg hB2_nn (norm_nonneg _))
        _ ≤ (B₂ * d) * M :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd_le x hx) hB2_nn) hM
    calc ‖(einsteinMap (g + h) (K + k) x - einsteinMap g K x - linEinstein g K h k x) +
            (linEinstein g K h k x - linEinstein g₀ K₀ h k x)‖
        ≤ ‖einsteinMap (g + h) (K + k) x - einsteinMap g K x - linEinstein g K h k x‖ +
            ‖linEinstein g K h k x - linEinstein g₀ K₀ h k x‖ := norm_add_le _ _
      _ ≤ Bq * M ^ 2 + B₂ * d * M := add_le_add hquad hlin
      _ = B₂ * d * M + Bq * M ^ 2 := add_comm _ _

  have hpair_eq : kidPairing g₀ (fun x => (f x).1) (fun x => (f x).2) N₀ Y₀ =
      kidPairing g₀ ρ J N₀ Y₀ := by
    have h0 := kidPairing_linEinstein_eq_zero hU hL hLU hg₀ hK₀ hKID hh hhs hh_off hk hks hk_off
    have hsplit : (fun x => ((f x).1 * N₀ x + innerVec g₀ (f x).2 (Y₀ x) x) * volDensity g₀ x) =
        fun x => ((ρ x * N₀ x + innerVec g₀ (J x) (Y₀ x) x) * volDensity g₀ x) -
          ((linHamiltonian g₀ K₀ h k x * N₀ x +
            innerVec g₀ (linMomentum g₀ K₀ h k x) (Y₀ x) x) * volDensity g₀ x) := by
      funext x
      by_cases hx : x ∈ L
      · simp only [f, hx, ↓reduceIte]
        have hsub : innerVec g₀ (J x - linMomentum g₀ K₀ h k x) (Y₀ x) x =
            innerVec g₀ (J x) (Y₀ x) x - innerVec g₀ (linMomentum g₀ K₀ h k x) (Y₀ x) x := by
          unfold innerVec
          simp only [Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
        rw [hsub]; ring
      · have hh0 : h =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem (hL.isClosed.isOpen_compl.mem_nhds hx) hh_off
        have hk0 : k =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem (hL.isClosed.isOpen_compl.mem_nhds hx) hk_off
        have hdh_ev : ∀ c p q, (fun y => covDerivMat g₀ h y c p q) =ᶠ[𝓝 x] 0 := fun c p q => by
          filter_upwards [eventually_eventually_nhds.mpr hh0] with y hy
          unfold covDerivMat
          have hp : pderiv c (fun z => h z p q) y = 0 := by
            rw [pderiv_congr c (hy.mono fun z hz => congrFun (congrFun hz p) q)]
            exact pderiv_const c (0 : ℝ) y
          simp [hp, hy.self_of_nhds]
        have hd2h0 : ∀ a b p q, covDeriv3 g₀ (covDerivMat g₀ h) x a b p q = 0 := fun a b p q => by
          unfold covDeriv3
          have hp : pderiv a (fun y => covDerivMat g₀ h y b p q) x = 0 := by
            rw [pderiv_congr a (hdh_ev b p q)]; exact pderiv_const a (0 : ℝ) x
          simp [hp, fun m => (hdh_ev m p q).self_of_nhds,
            fun m => (hdh_ev b m q).self_of_nhds, fun m => (hdh_ev b p m).self_of_nhds]
        have hdk0 : ∀ c p q, covDerivMat g₀ k x c p q = 0 := fun c p q => by
          unfold covDerivMat
          have hp : pderiv c (fun z => k z p q) x = 0 := by
            rw [pderiv_congr c (hk0.mono fun z hz => congrFun (congrFun hz p) q)]
            exact pderiv_const c (0 : ℝ) x
          simp [hp, hk0.self_of_nhds]
        have hlinH0 : linHamiltonian g₀ K₀ h k x = 0 := by
          unfold linHamiltonian linScalar innerMat; simp [hd2h0, hh0.self_of_nhds, hk0.self_of_nhds]
        have hlinM0 : linMomentum g₀ K₀ h k x = 0 := by
          funext j; unfold linMomentum
          simp [hdk0, fun a p q => (hdh_ev a p q).self_of_nhds, hh0.self_of_nhds]
        simp [f, hx, hρ_off x hx, hJ_off x hx, hlinH0, hlinM0, innerVec]
    have hint_ρJ : Integrable (fun x => (ρ x * N₀ x + innerVec g₀ (J x) (Y₀ x) x) * volDensity g₀ x) volume := by
      have hcont : ContinuousOn (fun x => (ρ x * N₀ x + innerVec g₀ (J x) (Y₀ x) x) * volDensity g₀ x) L := by
        intro x hx
        have hgx := hg₀ x (hLU hx); have hinv := invMetric_contDiffAt hgx
        exact (((hρ.contDiffAt.mul hKID.1.contDiffAt).add
          (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
            ((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul (contDiffAt_pi.mp hJ.contDiffAt i)).mul
              (contDiffAt_pi.mp hKID.2.1.contDiffAt j))).mul (volDensity_contDiffAt hgx)).continuousAt.continuousWithinAt
      have heq_ae : (fun x => (ρ x * N₀ x + innerVec g₀ (J x) (Y₀ x) x) * volDensity g₀ x) =
          L.indicator (fun x => (ρ x * N₀ x + innerVec g₀ (J x) (Y₀ x) x) * volDensity g₀ x) := by
        funext x; by_cases hx : x ∈ L <;> simp [hx]
        simp [hρ_off x hx, hJ_off x hx, innerVec]
      rw [heq_ae, integrable_indicator_iff hL.measurableSet]
      exact hcont.integrableOn_compact hL
    have hint_lin0 : Integrable (fun x => (linHamiltonian g₀ K₀ h k x * N₀ x +
        innerVec g₀ (linMomentum g₀ K₀ h k x) (Y₀ x) x) * volDensity g₀ x) volume := by
      have hcont : ContinuousOn (fun x => (linHamiltonian g₀ K₀ h k x * N₀ x +
          innerVec g₀ (linMomentum g₀ K₀ h k x) (Y₀ x) x) * volDensity g₀ x) L := by
        intro x hx
        have hgx := hg₀ x (hLU hx); have hinv := invMetric_contDiffAt hgx
        have hgK₀_reg : Reg (fun y => (g₀ y, K₀ y)) x := by
          filter_upwards [hgx.1, hU.mem_nhds (hLU hx)] with y hgy hy
          exact hgy.prodMk (hK₀ y hy).1
        have hmem := jet_mem_einsteinMetricJetDomain 2 hgx (hK₀ x (hLU hx)).1
        have hdval_cd : ContDiffAt ℝ ∞ ((einsteinOp n).dval (fun y => (g₀ y, K₀ y)) (fun y => (h y, k y))) x := by
          unfold GenOp.dval
          exact (((einsteinOp n).smooth.contDiffAt ((isOpen_einsteinMetricJetDomain n 2).mem_nhds hmem)).fderiv_right
            (m := ∞) (by simp) |>.comp x (jet_smooth hgK₀_reg.atPt 2)).clm_apply
            (jet_smooth (hh.prodMk hk).contDiffAt 2)
        have heq_ev : (fun y => (linHamiltonian g₀ K₀ h k y, linMomentum g₀ K₀ h k y)) =ᶠ[𝓝 x]
            (einsteinOp n).dval (fun y => (g₀ y, K₀ y)) (fun y => (h y, k y)) := by
          filter_upwards [hU.mem_nhds (hLU hx)] with y hy
          exact (einsteinOp_dval (hg₀ y hy) (hK₀ y hy).1 (hK₀ y hy).2
            (Reg.of_global hh) (Eventually.of_forall hhs) (Reg.of_global hk)).symm
        have hlin_cd : ContDiffAt ℝ ∞ (fun y => (linHamiltonian g₀ K₀ h k y, linMomentum g₀ K₀ h k y)) x :=
          hdval_cd.congr_of_eventuallyEq heq_ev
        exact (((hlin_cd.fst.mul hKID.1.contDiffAt).add
          (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
            ((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul (contDiffAt_pi.mp hlin_cd.snd i)).mul
              (contDiffAt_pi.mp hKID.2.1.contDiffAt j))).mul (volDensity_contDiffAt hgx)).continuousAt.continuousWithinAt
      have heq_ae : (fun x => (linHamiltonian g₀ K₀ h k x * N₀ x +
          innerVec g₀ (linMomentum g₀ K₀ h k x) (Y₀ x) x) * volDensity g₀ x) =
          L.indicator (fun x => (linHamiltonian g₀ K₀ h k x * N₀ x +
            innerVec g₀ (linMomentum g₀ K₀ h k x) (Y₀ x) x) * volDensity g₀ x) := by
        funext x; by_cases hx : x ∈ L
        · simp [hx]
        · simp only [Set.indicator_of_notMem hx]
          have h1 := congrFun hsplit x
          simp only [hf_off x hx, Prod.fst_zero, Prod.snd_zero, hρ_off x hx, hJ_off x hx] at h1
          linarith
      rw [heq_ae, integrable_indicator_iff hL.measurableSet]
      exact hcont.integrableOn_compact hL
    unfold kidPairing at h0 ⊢
    rw [hsplit, integral_sub hint_ρJ hint_lin0, h0, sub_zero]
  rw [← hpair_eq]
  have hbound := hWL hf_cont hf_off (add_nonneg (mul_nonneg (mul_nonneg hB2_nn hd) hM)
    (mul_nonneg hBq_nn (sq_nonneg M))) hf_bound
  have h1 : W_L * (B₂ * d * M + Bq * M ^ 2) ≤ (W_L * B₂ + 1) * d * M + (W_L * Bq + 1) * M ^ 2 := by
    nlinarith [sq_nonneg M]
  exact hbound.trans h1

theorem einstein_nonlinear_blowup_min_bound {C₁ C₂ d M c : ℝ}
    (hC1 : 0 < C₁) (hC2 : 0 < C₂) (hd : 0 < d) (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hineq : c ≤ C₁ * d * M + C₂ * M ^ 2) :
    min (c / (2 * C₁ * d)) (Real.sqrt (c / (2 * C₂))) ≤ M := by
  by_contra hlt
  push Not at hlt
  have hlt' := lt_min_iff.mp hlt
  have h1 : C₁ * d * M < c / 2 := by
    have hpos : 0 < 2 * C₁ * d := by positivity
    have h := (lt_div_iff₀ hpos).mp hlt'.1
    linarith
  have h2 : C₂ * M ^ 2 < c / 2 := by
    have hsq : M ^ 2 < c / (2 * C₂) := by
      have hr : Real.sqrt (c / (2 * C₂)) ^ 2 = c / (2 * C₂) := Real.sq_sqrt (by positivity)
      rw [← hr]
      exact sq_lt_sq' (by linarith [Real.sqrt_nonneg (c / (2 * C₂))]) hlt'.2
    have hpos : 0 < 2 * C₂ := by positivity
    have h := (lt_div_iff₀ hpos).mp hsq
    linarith
  linarith

theorem einstein_nonlinear_symmetric_barrier {C₂ M c : ℝ}
    (hC2 : 0 < C₂) (hM : 0 ≤ M) (hineq : c ≤ C₂ * M ^ 2) :
    Real.sqrt (c / C₂) ≤ M := by
  rw [Real.sqrt_le_iff]
  refine ⟨hM, ?_⟩
  exact (div_le_iff₀ hC2).mpr (by linarith)

def einsteinAdjGramOpJet3 : DiffOp2Jet n 3 (SMat n × SMat n) (EAdjIdx n) (ENYIdx n) where
  c0 z :=
    Matrix.of (fun (u : ENYIdx n) (c : KIDIdx n) => (kidGramJet3 z).adjugate (kidStateIdx u) c) *
      kidGramOpJet3.c0 z
  c1 i z :=
    Matrix.of (fun (u : ENYIdx n) (c : KIDIdx n) => (kidGramJet3 z).adjugate (kidStateIdx u) c) *
      kidGramOpJet3.c1 i z
  c2 i j z :=
    Matrix.of (fun (u : ENYIdx n) (c : KIDIdx n) => (kidGramJet3 z).adjugate (kidStateIdx u) c) *
      kidGramOpJet3.c2 i j z

lemma einsteinAdjGramOpJet3_smoothOn :
    (einsteinAdjGramOpJet3 (n := n)).SmoothOn (einsteinMetricJetDomain n 3) := by
  have hG := kidGramOpJet3_smoothOn (n := n)
  refine ⟨fun u e => ?_, fun i u e => ?_, fun i j u e => ?_⟩
  · unfold einsteinAdjGramOpJet3; simp only [Matrix.mul_apply, Matrix.of_apply]
    exact ContDiffOn.sum fun c _ => (kidGramJet3_adjugate_contDiffOn (kidStateIdx u) c).mul (hG.1 c e)
  · unfold einsteinAdjGramOpJet3; simp only [Matrix.mul_apply, Matrix.of_apply]
    exact ContDiffOn.sum fun c _ => (kidGramJet3_adjugate_contDiffOn (kidStateIdx u) c).mul (hG.2.1 i c e)
  · unfold einsteinAdjGramOpJet3; simp only [Matrix.mul_apply, Matrix.of_apply]
    exact ContDiffOn.sum fun c _ => (kidGramJet3_adjugate_contDiffOn (kidStateIdx u) c).mul (hG.2.2 i j c e)

private lemma pderiv_inv_mul {D f : Vec n → ℝ} {x : Vec n} (i : Fin n)
    (hD : ContDiffAt ℝ ∞ D x) (hf : ContDiffAt ℝ ∞ f x) (hD0 : D x ≠ 0) :
    pderiv i (fun y => (D y)⁻¹ * f y) x =
      (D x)⁻¹ * pderiv i f x - ((D x) ^ 2)⁻¹ * (pderiv i D x * f x) := by
  have hD_d : DifferentiableAt ℝ D x := hD.differentiableAt (by simp)
  have hf_d : DifferentiableAt ℝ f x := hf.differentiableAt (by simp)
  have hinv_d : DifferentiableAt ℝ (fun y => (D y)⁻¹) x := hD_d.inv hD0
  have hpinv : pderiv i (fun y => (D y)⁻¹) x = -((D x) ^ 2)⁻¹ * pderiv i D x := by
    have h2 := (hasDerivAt_pderiv_line (f := fun y => (D y)⁻¹) (x := x) i hinv_d).unique
      ((hasDerivAt_pderiv_line (f := D) (x := x) i hD_d).inv (by simpa [zero_smul, add_zero] using hD0))
    simp only [zero_smul, add_zero] at h2
    rw [h2]; ring
  rw [pderiv_mul i hinv_d hf_d, hpinv]; ring

private lemma pderiv2_inv_mul {D f : Vec n → ℝ} {x : Vec n} (i j : Fin n)
    (hD : Reg D x) (hf : Reg f x) (hD0 : D x ≠ 0) :
    pderiv j (fun y => pderiv i (fun z => (D z)⁻¹ * f z) y) x =
      (D x)⁻¹ * pderiv j (pderiv i f) x -
      ((D x) ^ 2)⁻¹ * (pderiv i D x * pderiv j f x + pderiv j D x * pderiv i f x +
        pderiv j (pderiv i D) x * f x) +
      2 * ((D x) ^ 3)⁻¹ * (pderiv i D x * pderiv j D x * f x) := by
  have hD_ne : ∀ᶠ y in 𝓝 x, D y ≠ 0 := hD.atPt.continuousAt.eventually_ne hD0
  have hev : (fun y => pderiv i (fun z => (D z)⁻¹ * f z) y) =ᶠ[𝓝 x]
      fun y => (D y)⁻¹ * pderiv i f y - ((D y) ^ 2)⁻¹ * (pderiv i D y * f y) := by
    filter_upwards [hD, hf, hD_ne] with y hyD hyf hy0
    exact pderiv_inv_mul i hyD hyf hy0
  have hD_d : DifferentiableAt ℝ D x := hD.atPt.differentiableAt (by simp)
  have hf_d : DifferentiableAt ℝ f x := hf.atPt.differentiableAt (by simp)
  have hDi_d : DifferentiableAt ℝ (pderiv i D) x := (pderiv_contDiffAt i hD.atPt).differentiableAt (by simp)
  have hfi_d : DifferentiableAt ℝ (pderiv i f) x := (pderiv_contDiffAt i hf.atPt).differentiableAt (by simp)
  have hDsq_ne : (D x) ^ 2 ≠ 0 := pow_ne_zero 2 hD0
  have hDsq_d : DifferentiableAt ℝ (fun y => (D y) ^ 2) x := hD_d.pow 2
  have hDinv_d : DifferentiableAt ℝ (fun y => (D y)⁻¹) x := hD_d.inv hD0
  have hDsq_inv_d : DifferentiableAt ℝ (fun y => ((D y) ^ 2)⁻¹) x := hDsq_d.inv hDsq_ne
  have hpinv1 : pderiv j (fun y => (D y)⁻¹) x = -((D x) ^ 2)⁻¹ * pderiv j D x := by
    have h2 := (hasDerivAt_pderiv_line (f := fun y => (D y)⁻¹) (x := x) j hDinv_d).unique
      ((hasDerivAt_pderiv_line (f := D) (x := x) j hD_d).inv (by simpa [zero_smul, add_zero] using hD0))
    simp only [zero_smul, add_zero] at h2
    rw [h2]; ring
  have hpinv2 : pderiv j (fun y => ((D y) ^ 2)⁻¹) x = -2 * ((D x) ^ 3)⁻¹ * pderiv j D x := by
    have h1 := ((hasDerivAt_pderiv_line (f := D) (x := x) j hD_d).pow 2).inv
      (by simpa [zero_smul, add_zero] using hDsq_ne)
    have heq := (hasDerivAt_pderiv_line (f := fun y => ((D y) ^ 2)⁻¹) (x := x) j hDsq_inv_d).unique h1
    simp only [Pi.pow_apply, zero_smul, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at heq
    rw [heq]; field_simp [hD0]
  rw [pderiv_congr j hev,
    pderiv_sub j (hDinv_d.fun_mul hfi_d) (hDsq_inv_d.fun_mul (hDi_d.fun_mul hf_d)),
    pderiv_mul j hDinv_d hfi_d,
    pderiv_mul j hDsq_inv_d (hDi_d.fun_mul hf_d),
    pderiv_mul j hDi_d hf_d, hpinv1, hpinv2]
  field_simp [hD0]
  ring

def einsteinScaledAdjJet5 : DiffOp2Jet n 5 (SMat n × SMat n) (ENYIdx n) (EAdjIdx n) where
  c0 z a b :=
    let D : Tower n 3 (SMat n × SMat n) → ℝ := fun w => (kidGramJet3 w).det
    let P := einsteinAdjGramOpJet3 (n := n)
    let z3 := truncateTower (by omega : 3 ≤ 5) z
    let z4 := truncateTower (by omega : 4 ≤ 5) z
    let D0 := D z3
    let D1 : Fin n → ℝ := fun i => jetPDeriv i D z4
    let D2 : Fin n → Fin n → ℝ := fun i j => jetPDeriv j (jetPDeriv i D) z
    D0 ^ 2 * P.adjJet.c0 z a b +
    D0 * ((∑ i : Fin n, D1 i * P.c1 i z3 b a) -
      ∑ i : Fin n, ∑ j : Fin n,
        (D1 i * jetPDeriv j (fun w => P.c2 i j w b a) z4 +
         D1 j * jetPDeriv i (fun w => P.c2 i j w b a) z4 +
         D2 i j * P.c2 i j z3 b a)) +
    2 * ∑ i : Fin n, ∑ j : Fin n, D1 i * D1 j * P.c2 i j z3 b a
  c1 k z a b :=
    let D : Tower n 3 (SMat n × SMat n) → ℝ := fun w => (kidGramJet3 w).det
    let P := einsteinAdjGramOpJet3 (n := n)
    let z3 := truncateTower (by omega : 3 ≤ 5) z
    let z4 := truncateTower (by omega : 4 ≤ 5) z
    let D0 := D z3
    let D1 : Fin n → ℝ := fun i => jetPDeriv i D z4
    D0 ^ 2 * P.adjJet.c1 k z a b -
    D0 * ((∑ j : Fin n, D1 j * P.c2 j k z3 b a) + ∑ i : Fin n, D1 i * P.c2 k i z3 b a)
  c2 j i z a b :=
    let D0 := (kidGramJet3 (truncateTower (by omega : 3 ≤ 5) z)).det
    D0 ^ 2 * (einsteinAdjGramOpJet3 (n := n)).adjJet.c2 j i z a b

lemma einsteinScaledAdjJet5_smoothOn :
    (einsteinScaledAdjJet5 (n := n)).SmoothOn (einsteinMetricJetDomain n 5) := by
  have htr3 : ContDiff ℝ ∞ (truncateTower (n := n) (F := SMat n × SMat n) (by omega : 3 ≤ 5)) :=
    ContinuousLinearMap.contDiff _
  have htr4 : ContDiff ℝ ∞ (truncateTower (n := n) (F := SMat n × SMat n) (by omega : 4 ≤ 5)) :=
    ContinuousLinearMap.contDiff _
  have hD0 : ContDiffOn ℝ ∞ (fun z : Tower n 5 (SMat n × SMat n) =>
      (kidGramJet3 (truncateTower (by omega : 3 ≤ 5) z)).det) (einsteinMetricJetDomain n 5) :=
    kidGramJet3_det_contDiffOn.comp htr3.contDiffOn fun _ hz => hz
  have hD1 : ∀ i : Fin n, ContDiffOn ℝ ∞ (fun z : Tower n 5 (SMat n × SMat n) =>
      jetPDeriv i (fun w => (kidGramJet3 w).det) (truncateTower (by omega : 4 ≤ 5) z))
      (einsteinMetricJetDomain n 5) := fun i =>
    (contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain n 3) kidGramJet3_det_contDiffOn i).comp
      htr4.contDiffOn fun _ hz => hz
  have hD2 : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun z : Tower n 5 (SMat n × SMat n) =>
      jetPDeriv j (jetPDeriv i (fun w => (kidGramJet3 w).det)) z)
      (einsteinMetricJetDomain n 5) := fun i j =>
    contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain n 4)
      (contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain n 3) kidGramJet3_det_contDiffOn i) j
  have hP := einsteinAdjGramOpJet3_smoothOn (n := n)
  have hPadj := DiffOp2Jet.adjJet_smoothOn (isOpen_einsteinMetricJetDomain n 3) hP
  have hP1 : ∀ i b a, ContDiffOn ℝ ∞ (fun z : Tower n 5 (SMat n × SMat n) =>
      einsteinAdjGramOpJet3.c1 i (truncateTower (by omega : 3 ≤ 5) z) b a)
      (einsteinMetricJetDomain n 5) := fun i b a =>
    (hP.2.1 i b a).comp htr3.contDiffOn fun _ hz => hz
  have hP2 : ∀ i j b a, ContDiffOn ℝ ∞ (fun z : Tower n 5 (SMat n × SMat n) =>
      einsteinAdjGramOpJet3.c2 i j (truncateTower (by omega : 3 ≤ 5) z) b a)
      (einsteinMetricJetDomain n 5) := fun i j b a =>
    (hP.2.2 i j b a).comp htr3.contDiffOn fun _ hz => hz
  have hdP2 : ∀ l i j b a, ContDiffOn ℝ ∞ (fun z : Tower n 5 (SMat n × SMat n) =>
      jetPDeriv l (fun w => einsteinAdjGramOpJet3.c2 i j w b a) (truncateTower (by omega : 4 ≤ 5) z))
      (einsteinMetricJetDomain n 5) := fun l i j b a =>
    (contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain n 3) (hP.2.2 i j b a) l).comp
      htr4.contDiffOn fun _ hz => hz
  refine ⟨fun a b => ?_, fun k a b => ?_, fun j i a b => ?_⟩
  · exact (((hD0.pow 2).mul (hPadj.1 a b)).add
      (hD0.mul ((ContDiffOn.sum fun i _ => (hD1 i).mul (hP1 i b a)).sub
        (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
          (((hD1 i).mul (hdP2 j i j b a)).add ((hD1 j).mul (hdP2 i i j b a))).add
            ((hD2 i j).mul (hP2 i j b a)))))).add
      (contDiffOn_const.mul (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        ((hD1 i).mul (hD1 j)).mul (hP2 i j b a)))
  · exact ((hD0.pow 2).mul (hPadj.2.1 k a b)).sub
      (hD0.mul ((ContDiffOn.sum fun j _ => (hD1 j).mul (hP2 j k b a)).add
        (ContDiffOn.sum fun i _ => (hD1 i).mul (hP2 k i b a))))
  · exact (hD0.pow 2).mul (hPadj.2.2 j i a b)

lemma einsteinScaledAdjJet5_eval {g K : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hK : Reg K x) (hnk : NoKIDJet g K x) :
    (einsteinScaledAdjJet5.toDiffOp2 (fun y => (g y, K y))).c0 x =
      ((kidGram g K x).det ^ 3) • (einsteinLeftInv g K).adj.c0 x ∧
    (∀ k, (einsteinScaledAdjJet5.toDiffOp2 (fun y => (g y, K y))).c1 k x =
      ((kidGram g K x).det ^ 3) • (einsteinLeftInv g K).adj.c1 k x) ∧
    (∀ j i, (einsteinScaledAdjJet5.toDiffOp2 (fun y => (g y, K y))).c2 j i x =
      ((kidGram g K x).det ^ 3) • (einsteinLeftInv g K).adj.c2 j i x) := by
  let gK : Vec n → SMat n × SMat n := fun y => (g y, K y)
  have hgK_reg : Reg gK x := by
    filter_upwards [hg.1, hK] with y hgy hKy; exact hgy.prodMk hKy
  have hmem3 : jet 3 gK x ∈ einsteinMetricJetDomain n 3 := jet_mem_einsteinMetricJetDomain 3 hg hK.atPt
  have hmem4 : jet 4 gK x ∈ einsteinMetricJetDomain n 4 := jet_mem_einsteinMetricJetDomain 4 hg hK.atPt
  let D_fun : Vec n → ℝ := fun y => (kidGramJet3 (jet 3 gK y)).det
  have hD_reg : Reg D_fun x := by
    filter_upwards [hg.eventually, hK] with y hgy hKy
    exact (kidGramJet3_det_contDiffOn.contDiffAt
      ((isOpen_einsteinMetricJetDomain n 3).mem_nhds (jet_mem_einsteinMetricJetDomain 3 hgy hKy))).comp y
      (jet_smooth (hgy.contDiffAt.prodMk hKy) 3)
  have hD_at_x : D_fun x = (kidGram g K x).det := by
    dsimp only [D_fun, gK]; rw [kidGramJet3_jet hg hK]
  have hD0_ne : D_fun x ≠ 0 := by rw [hD_at_x]; exact hnk.2.2.2.ne'
  have hD1_eq : ∀ i, jetPDeriv i (fun w => (kidGramJet3 w).det) (jet 4 gK x) =
      pderiv i D_fun x := fun i =>
    jetPDeriv_eval (isOpen_einsteinMetricJetDomain n 3) kidGramJet3_det_contDiffOn hgK_reg.atPt hmem3 i
  have hD2_eq : ∀ i j, jetPDeriv j (jetPDeriv i (fun w => (kidGramJet3 w).det)) (jet 5 gK x) =
      pderiv j (pderiv i D_fun) x := fun i j => by
    rw [jetPDeriv_eval (isOpen_einsteinMetricJetDomain n 4)
      (contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain n 3) kidGramJet3_det_contDiffOn i)
      hgK_reg.atPt hmem4 j]
    refine pderiv_congr j ?_
    filter_upwards [hg.eventually, hK] with y hgy hKy
    exact jetPDeriv_eval (isOpen_einsteinMetricJetDomain n 3) kidGramJet3_det_contDiffOn
      (hgy.contDiffAt.prodMk hKy) (jet_mem_einsteinMetricJetDomain 3 hgy hKy) i
  have hPadj_eval := DiffOp2Jet.adjJet_eval (isOpen_einsteinMetricJetDomain n 3)
    (einsteinAdjGramOpJet3_smoothOn (n := n)) hgK_reg hmem3
  have hP := einsteinAdjGramOpJet3_smoothOn (n := n)
  have hP1_reg : ∀ i b a, Reg (fun y => (einsteinAdjGramOpJet3.toDiffOp2 gK).c1 i y b a) x := fun i b a => by
    filter_upwards [hg.eventually, hK] with y hgy hKy
    exact ((hP.2.1 i b a).contDiffAt
      ((isOpen_einsteinMetricJetDomain n 3).mem_nhds (jet_mem_einsteinMetricJetDomain 3 hgy hKy))).comp y
      (jet_smooth (hgy.contDiffAt.prodMk hKy) 3)
  have hP2_reg : ∀ i j b a, Reg (fun y => (einsteinAdjGramOpJet3.toDiffOp2 gK).c2 i j y b a) x := fun i j b a => by
    filter_upwards [hg.eventually, hK] with y hgy hKy
    exact ((hP.2.2 i j b a).contDiffAt
      ((isOpen_einsteinMetricJetDomain n 3).mem_nhds (jet_mem_einsteinMetricJetDomain 3 hgy hKy))).comp y
      (jet_smooth (hgy.contDiffAt.prodMk hKy) 3)
  have hdP2_eq : ∀ l i j b a,
      jetPDeriv l (fun w => einsteinAdjGramOpJet3.c2 i j w b a) (jet 4 gK x) =
      pderiv l (fun y => (einsteinAdjGramOpJet3.toDiffOp2 gK).c2 i j y b a) x := fun l i j b a =>
    jetPDeriv_eval (isOpen_einsteinMetricJetDomain n 3) (hP.2.2 i j b a) hgK_reg.atPt hmem3 l

  have hc0_near : ∀ b a, (fun y => (einsteinLeftInv g K).c0 y b a) =ᶠ[𝓝 x]
      fun y => (D_fun y)⁻¹ * (einsteinAdjGramOpJet3.toDiffOp2 gK).c0 y b a := fun b a => by
    filter_upwards [hg.eventually, eventually_eventually_nhds.mpr hK] with y hgy hKy
    rw [← (einsteinLeftInvJet3_eval hgy hKy).1]
    dsimp only [DiffOp2Jet.toDiffOp2, einsteinLeftInvJet3, einsteinAdjGramOpJet3, D_fun]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hc1_near : ∀ i b a, (fun y => (einsteinLeftInv g K).c1 i y b a) =ᶠ[𝓝 x]
      fun y => (D_fun y)⁻¹ * (einsteinAdjGramOpJet3.toDiffOp2 gK).c1 i y b a := fun i b a => by
    filter_upwards [hg.eventually, eventually_eventually_nhds.mpr hK] with y hgy hKy
    rw [← (einsteinLeftInvJet3_eval hgy hKy).2.1 i]
    dsimp only [DiffOp2Jet.toDiffOp2, einsteinLeftInvJet3, einsteinAdjGramOpJet3, D_fun]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hc2_near : ∀ i j b a, (fun y => (einsteinLeftInv g K).c2 i j y b a) =ᶠ[𝓝 x]
      fun y => (D_fun y)⁻¹ * (einsteinAdjGramOpJet3.toDiffOp2 gK).c2 i j y b a := fun i j b a => by
    filter_upwards [hg.eventually, eventually_eventually_nhds.mpr hK] with y hgy hKy
    rw [← (einsteinLeftInvJet3_eval hgy hKy).2.2 i j]
    dsimp only [DiffOp2Jet.toDiffOp2, einsteinLeftInvJet3, einsteinAdjGramOpJet3, D_fun]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  refine ⟨?_, fun k => ?_, fun j i => ?_⟩
  · ext a b
    change einsteinScaledAdjJet5.c0 (jet 5 gK x) a b = _
    dsimp only [einsteinScaledAdjJet5]
    rw [hD_at_x.symm, Matrix.smul_apply, smul_eq_mul]
    simp only [DiffOp2.adj, truncate_jet, hD1_eq, hD2_eq, hdP2_eq]
    have hPadj0 : einsteinAdjGramOpJet3.adjJet.c0 (jet 5 gK x) a b =
        (einsteinAdjGramOpJet3.toDiffOp2 gK).adj.c0 x a b := congrFun (congrFun hPadj_eval.1 a) b
    rw [hPadj0]
    simp only [DiffOp2.adj]
    have hc0x : (einsteinLeftInv g K).c0 x b a =
        (D_fun x)⁻¹ * (einsteinAdjGramOpJet3.toDiffOp2 gK).c0 x b a := (hc0_near b a).self_of_nhds
    have hpd1 : ∀ i, pderiv i (fun y => (einsteinLeftInv g K).c1 i y b a) x =
        (D_fun x)⁻¹ * pderiv i (fun y => (einsteinAdjGramOpJet3.toDiffOp2 gK).c1 i y b a) x -
        ((D_fun x) ^ 2)⁻¹ * (pderiv i D_fun x * (einsteinAdjGramOpJet3.toDiffOp2 gK).c1 i x b a) := fun i => by
      rw [pderiv_congr i (hc1_near i b a)]
      exact pderiv_inv_mul i hD_reg.atPt (hP1_reg i b a).atPt hD0_ne
    have hpd2 : ∀ i j, pderiv j (fun y => pderiv i (fun z => (einsteinLeftInv g K).c2 i j z b a) y) x =
        (D_fun x)⁻¹ * pderiv j (pderiv i (fun y => (einsteinAdjGramOpJet3.toDiffOp2 gK).c2 i j y b a)) x -
        ((D_fun x) ^ 2)⁻¹ * (pderiv i D_fun x * pderiv j (fun y => (einsteinAdjGramOpJet3.toDiffOp2 gK).c2 i j y b a) x +
          pderiv j D_fun x * pderiv i (fun y => (einsteinAdjGramOpJet3.toDiffOp2 gK).c2 i j y b a) x +
          pderiv j (pderiv i D_fun) x * (einsteinAdjGramOpJet3.toDiffOp2 gK).c2 i j x b a) +
        2 * ((D_fun x) ^ 3)⁻¹ * (pderiv i D_fun x * pderiv j D_fun x *
          (einsteinAdjGramOpJet3.toDiffOp2 gK).c2 i j x b a) := fun i j => by
      have hev1 : (fun y => pderiv i (fun z => (einsteinLeftInv g K).c2 i j z b a) y) =ᶠ[𝓝 x]
          fun y => pderiv i (fun z => (D_fun z)⁻¹ * (einsteinAdjGramOpJet3.toDiffOp2 gK).c2 i j z b a) y := by
        filter_upwards [eventually_eventually_nhds.mpr (hc2_near i j b a)] with y hy
        exact pderiv_congr i hy
      rw [pderiv_congr j hev1]
      exact pderiv2_inv_mul i j hD_reg (hP2_reg i j b a) hD0_ne
    rw [hc0x]
    simp_rw [hpd1, hpd2]
    change D_fun x ^ 2 * _ + D_fun x * _ + _ = _
    dsimp only [DiffOp2Jet.toDiffOp2]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    field_simp [hD0_ne]
    ring
  · ext a b
    change einsteinScaledAdjJet5.c1 k (jet 5 gK x) a b = _
    dsimp only [einsteinScaledAdjJet5]
    rw [hD_at_x.symm, Matrix.smul_apply, smul_eq_mul]
    simp only [DiffOp2.adj, truncate_jet, hD1_eq]
    have hPadj1 : einsteinAdjGramOpJet3.adjJet.c1 k (jet 5 gK x) a b =
        (einsteinAdjGramOpJet3.toDiffOp2 gK).adj.c1 k x a b := congrFun (congrFun (hPadj_eval.2.1 k) a) b
    rw [hPadj1]
    simp only [DiffOp2.adj]
    have hc1x : (einsteinLeftInv g K).c1 k x b a =
        (D_fun x)⁻¹ * (einsteinAdjGramOpJet3.toDiffOp2 gK).c1 k x b a := (hc1_near k b a).self_of_nhds
    have hpd : ∀ l i j, pderiv l (fun y => (einsteinLeftInv g K).c2 i j y b a) x =
        (D_fun x)⁻¹ * pderiv l (fun y => (einsteinAdjGramOpJet3.toDiffOp2 gK).c2 i j y b a) x -
        ((D_fun x) ^ 2)⁻¹ * (pderiv l D_fun x * (einsteinAdjGramOpJet3.toDiffOp2 gK).c2 i j x b a) := fun l i j => by
      rw [pderiv_congr l (hc2_near i j b a)]
      exact pderiv_inv_mul l hD_reg.atPt (hP2_reg i j b a).atPt hD0_ne
    rw [hc1x]
    simp_rw [hpd]
    change D_fun x ^ 2 * _ - D_fun x * _ = _
    dsimp only [DiffOp2Jet.toDiffOp2]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp [hD0_ne]
    ring
  · ext a b
    change einsteinScaledAdjJet5.c2 j i (jet 5 gK x) a b = _
    dsimp only [einsteinScaledAdjJet5]
    rw [hD_at_x.symm]
    simp only [Matrix.smul_apply, smul_eq_mul, truncate_jet]
    have hPadj2 : einsteinAdjGramOpJet3.adjJet.c2 j i (jet 5 gK x) a b =
        (einsteinAdjGramOpJet3.toDiffOp2 gK).adj.c2 j i x a b := congrFun (congrFun (hPadj_eval.2.2 j i) a) b
    rw [hPadj2]
    simp only [DiffOp2.adj]
    have hc2x : (einsteinLeftInv g K).c2 i j x b a =
        (D_fun x)⁻¹ * (einsteinAdjGramOpJet3.toDiffOp2 gK).c2 i j x b a := (hc2_near i j b a).self_of_nhds
    rw [hc2x]
    change D_fun x ^ 2 * (einsteinAdjGramOpJet3.toDiffOp2 gK).c2 i j x b a = _
    field_simp [hD0_ne]

def einsteinScaledRightOpJet5 : DiffOp2Jet n 5 (SMat n × SMat n) (ENYIdx n) (EAdjIdx n) where
  c0 z :=
    let Q := einsteinScaledAdjJet5 (n := n)
    let W0 : Matrix (ENYIdx n) (ENYIdx n) ℝ := einsteinInMatJet0 (truncateTower (Nat.zero_le 5) z)
    let W1 : Fin n → Matrix (ENYIdx n) (ENYIdx n) ℝ := fun i => Matrix.of fun u v =>
      jetPDeriv i (fun w => einsteinInMatJet0 w u v) (truncateTower (by omega : 1 ≤ 5) z)
    let W2 : Fin n → Fin n → Matrix (ENYIdx n) (ENYIdx n) ℝ := fun i j => Matrix.of fun u v =>
      jetPDeriv i (jetPDeriv j (fun w => einsteinInMatJet0 w u v)) (truncateTower (by omega : 2 ≤ 5) z)
    Q.c0 z * W0 + (∑ i : Fin n, Q.c1 i z * W1 i) + ∑ i : Fin n, ∑ j : Fin n, Q.c2 i j z * W2 i j
  c1 k z :=
    let Q := einsteinScaledAdjJet5 (n := n)
    let W0 : Matrix (ENYIdx n) (ENYIdx n) ℝ := einsteinInMatJet0 (truncateTower (Nat.zero_le 5) z)
    let W1 : Fin n → Matrix (ENYIdx n) (ENYIdx n) ℝ := fun i => Matrix.of fun u v =>
      jetPDeriv i (fun w => einsteinInMatJet0 w u v) (truncateTower (by omega : 1 ≤ 5) z)
    Q.c1 k z * W0 + (∑ j : Fin n, Q.c2 k j z * W1 j) + ∑ i : Fin n, Q.c2 i k z * W1 i
  c2 i j z :=
    einsteinScaledAdjJet5.c2 i j z * einsteinInMatJet0 (truncateTower (Nat.zero_le 5) z)

lemma einsteinScaledRightOpJet5_smoothOn :
    (einsteinScaledRightOpJet5 (n := n)).SmoothOn (einsteinMetricJetDomain n 5) := by
  have hQ := einsteinScaledAdjJet5_smoothOn (n := n)
  have htr0 : ContDiff ℝ ∞ (truncateTower (n := n) (F := SMat n × SMat n) (Nat.zero_le 5)) :=
    ContinuousLinearMap.contDiff _
  have htr1 : ContDiff ℝ ∞ (truncateTower (n := n) (F := SMat n × SMat n) (by omega : 1 ≤ 5)) :=
    ContinuousLinearMap.contDiff _
  have htr2 : ContDiff ℝ ∞ (truncateTower (n := n) (F := SMat n × SMat n) (by omega : 2 ≤ 5)) :=
    ContinuousLinearMap.contDiff _
  have hW0 : ∀ u v, ContDiffOn ℝ ∞ (fun z : Tower n 5 (SMat n × SMat n) =>
      einsteinInMatJet0 (truncateTower (Nat.zero_le 5) z) u v) (einsteinMetricJetDomain n 5) := fun u v =>
    (einsteinInMatJet0_contDiffOn u v).comp htr0.contDiffOn fun _ hz => hz
  have hW1 : ∀ i u v, ContDiffOn ℝ ∞ (fun z : Tower n 5 (SMat n × SMat n) =>
      jetPDeriv i (fun w => einsteinInMatJet0 w u v) (truncateTower (by omega : 1 ≤ 5) z))
      (einsteinMetricJetDomain n 5) := fun i u v =>
    (contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain n 0) (einsteinInMatJet0_contDiffOn u v) i).comp
      htr1.contDiffOn fun _ hz => hz
  have hW2 : ∀ i j u v, ContDiffOn ℝ ∞ (fun z : Tower n 5 (SMat n × SMat n) =>
      jetPDeriv i (jetPDeriv j (fun w => einsteinInMatJet0 w u v)) (truncateTower (by omega : 2 ≤ 5) z))
      (einsteinMetricJetDomain n 5) := fun i j u v =>
    (contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain n 1)
      (contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain n 0) (einsteinInMatJet0_contDiffOn u v) j) i).comp
      htr2.contDiffOn fun _ hz => hz
  refine ⟨fun e v => ?_, fun k e v => ?_, fun i j e v => ?_⟩
  · unfold einsteinScaledRightOpJet5
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply]
    exact ((ContDiffOn.sum fun u _ => (hQ.1 e u).mul (hW0 u v)).add
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun u _ => (hQ.2.1 i e u).mul (hW1 i u v))).add
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ContDiffOn.sum fun u _ =>
        (hQ.2.2 i j e u).mul (hW2 i j u v))
  · unfold einsteinScaledRightOpJet5
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply]
    exact ((ContDiffOn.sum fun u _ => (hQ.2.1 k e u).mul (hW0 u v)).add
      (ContDiffOn.sum fun j _ => ContDiffOn.sum fun u _ => (hQ.2.2 k j e u).mul (hW1 j u v))).add
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun u _ => (hQ.2.2 i k e u).mul (hW1 i u v))
  · unfold einsteinScaledRightOpJet5
    simp only [Matrix.mul_apply]
    exact ContDiffOn.sum fun u _ => (hQ.2.2 i j e u).mul (hW0 u v)

def einsteinScaledRightCLM (z : Tower n 5 (SMat n × SMat n)) :
    Lin (Tower n 2 (ℝ × Vec n)) (SMat n × SMat n) :=
  let raw : Lin (Tower n 2 (ℝ × Vec n)) (EAdjIdx n → ℝ) :=
    ContinuousLinearMap.pi fun e =>
      ∑ v : ENYIdx n,
        (einsteinScaledRightOpJet5.c0 z e v • ((enyEntry v).comp (jetVal0 2)) +
         ∑ i : Fin n, einsteinScaledRightOpJet5.c1 i z e v • ((enyEntry v).comp (jetVal1 2 (by omega) i)) +
         ∑ i : Fin n, ∑ j : Fin n,
           einsteinScaledRightOpJet5.c2 i j z e v • ((enyEntry v).comp (jetVal2 2 (by omega) i j)))
  compLin (Tower n 2 (ℝ × Vec n)) (EAdjIdx n → ℝ) (SMat n × SMat n)
    (einsteinMetricWeightCLM z) raw

lemma einsteinMetricWeightCLM_contDiffOn_metric :
    ContDiffOn ℝ ∞ (einsteinMetricWeightCLM (n := n)) (einsteinMetricJetDomain n 5) := by
  let piOuter : Lin (Fin n → Lin (EAdjIdx n → ℝ) (Vec n)) (Lin (EAdjIdx n → ℝ) (SMat n)) :=
    (ContinuousLinearMap.piEquivL ℝ (EAdjIdx n → ℝ) (fun _ : Fin n => Vec n)).toContinuousLinearMap
  let piInner : Lin (Fin n → Lin (EAdjIdx n → ℝ) ℝ) (Lin (EAdjIdx n → ℝ) (Vec n)) :=
    (ContinuousLinearMap.piEquivL ℝ (EAdjIdx n → ℝ) (fun _ : Fin n => ℝ)).toContinuousLinearMap
  let inlL : Lin (Lin (EAdjIdx n → ℝ) (SMat n)) (Lin (EAdjIdx n → ℝ) (SMat n × SMat n)) :=
    compLin (EAdjIdx n → ℝ) (SMat n) (SMat n × SMat n) (ContinuousLinearMap.inl ℝ (SMat n) (SMat n))
  let inrL : Lin (Lin (EAdjIdx n → ℝ) (SMat n)) (Lin (EAdjIdx n → ℝ) (SMat n × SMat n)) :=
    compLin (EAdjIdx n → ℝ) (SMat n) (SMat n × SMat n) (ContinuousLinearMap.inr ℝ (SMat n) (SMat n))
  have hf5 : ContDiff ℝ ∞ (fstJet (n := n) 5) := ContinuousLinearMap.contDiff _
  have hvol_inv : ContDiffOn ℝ ∞ (fun z : Tower n 5 (SMat n × SMat n) => (volDensityJet 5 (fstJet 5 z))⁻¹)
      (einsteinMetricJetDomain n 5) :=
    ((volDensityJet_contDiffOn 5).comp hf5.contDiffOn fun _ hz => hz).inv
      fun _ hz => (volDensityJet_pos hz).ne'
  let slot (sel : Fin n × Fin n → EAdjIdx n) (z : Tower n 5 (SMat n × SMat n)) :
      Lin (EAdjIdx n → ℝ) (SMat n) :=
    piOuter fun p => piInner fun q =>
      ((1 / 2 : ℝ) * (volDensityJet 5 (fstJet 5 z))⁻¹) •
        ((∑ i : Fin n, ∑ j : Fin n,
            (jetSMat0 5 p i (fstJet 5 z) * jetSMat0 5 q j (fstJet 5 z)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EAdjIdx n => ℝ) (sel (i, j))) +
         (∑ i : Fin n, ∑ j : Fin n,
            (jetSMat0 5 q i (fstJet 5 z) * jetSMat0 5 p j (fstJet 5 z)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EAdjIdx n => ℝ) (sel (i, j))))
  have hslot : ∀ sel, ContDiffOn ℝ ∞ (slot sel) (einsteinMetricJetDomain n 5) := fun sel => by
    refine piOuter.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun p =>
      piInner.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun q => ?_))
    refine (contDiffOn_const.mul hvol_inv).smul ?_
    refine (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_).add
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_)
    · exact ((((jetSMat0 5 p i).comp (fstJet 5)).contDiff.mul
        ((jetSMat0 5 q j).comp (fstJet 5)).contDiff).contDiffOn).smul contDiffOn_const
    · exact ((((jetSMat0 5 q i).comp (fstJet 5)).contDiff.mul
        ((jetSMat0 5 p j).comp (fstJet 5)).contDiff).contDiffOn).smul contDiffOn_const
  have heq : einsteinMetricWeightCLM (n := n) = fun z => inlL (slot Sum.inl z) + inrL (slot Sum.inr z) := by
    funext z
    apply ContinuousLinearMap.ext; intro w
    apply Prod.ext
    · simp only [einsteinMetricWeightCLM, ContinuousLinearMap.prod_apply, add_apply,
        inlL, inrL, compLin, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.fst_add, add_zero]
      rfl
    · simp only [einsteinMetricWeightCLM, ContinuousLinearMap.prod_apply, add_apply,
        inlL, inrL, compLin, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.snd_add, zero_add]
      rfl
  rw [heq]
  exact (inlL.contDiff.comp_contDiffOn (hslot Sum.inl)).add (inrL.contDiff.comp_contDiffOn (hslot Sum.inr))

lemma einsteinScaledRightCLM_contDiffOn :
    ContDiffOn ℝ ∞ (einsteinScaledRightCLM (n := n)) (einsteinMetricJetDomain n 5) := by
  let piL : Lin (EAdjIdx n → Lin (Tower n 2 (ℝ × Vec n)) ℝ)
      (Lin (Tower n 2 (ℝ × Vec n)) (EAdjIdx n → ℝ)) :=
    (ContinuousLinearMap.piEquivL ℝ (Tower n 2 (ℝ × Vec n)) (fun _ : EAdjIdx n => ℝ)).toContinuousLinearMap
  have hS := einsteinScaledRightOpJet5_smoothOn (n := n)
  have hraw : ContDiffOn ℝ ∞ (fun z : Tower n 5 (SMat n × SMat n) => piL fun e =>
      ∑ v : ENYIdx n,
        (einsteinScaledRightOpJet5.c0 z e v • ((enyEntry v).comp (jetVal0 2)) +
         ∑ i : Fin n, einsteinScaledRightOpJet5.c1 i z e v • ((enyEntry v).comp (jetVal1 2 (by omega) i)) +
         ∑ i : Fin n, ∑ j : Fin n,
           einsteinScaledRightOpJet5.c2 i j z e v • ((enyEntry v).comp (jetVal2 2 (by omega) i j))))
      (einsteinMetricJetDomain n 5) := by
    refine piL.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun e => ContDiffOn.sum fun v _ => ?_)
    exact (((hS.1 e v).smul contDiffOn_const).add
      (ContDiffOn.sum fun i _ => (hS.2.1 i e v).smul contDiffOn_const)).add
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hS.2.2 i j e v).smul contDiffOn_const)
  exact ((compLin (Tower n 2 (ℝ × Vec n)) (EAdjIdx n → ℝ) (SMat n × SMat n)).contDiff.comp_contDiffOn
    einsteinMetricWeightCLM_contDiffOn_metric).clm_apply hraw

lemma einsteinScaledRightCLM_eval {g K : Vec n → SMat n} {ρ : Vec n → ℝ} {J : Vec n → Vec n}
    {x : Vec n} (hg : IsMetricAt g x) (hK : Reg K x) (hnk : NoKIDJet g K x)
    (hρ : Reg ρ x) (hJ : Reg J x) :
    einsteinScaledRightCLM (jet 5 (fun y => (g y, K y)) x) (jet 2 (fun y => (ρ y, J y)) x) =
      ((kidGram g K x).det ^ 3) • einsteinRightInv g K ρ J x := by
  let gK : Vec n → SMat n × SMat n := fun y => (g y, K y)
  let ρJ : Vec n → ℝ × Vec n := fun y => (ρ y, J y)
  have hgK_reg : Reg gK x := by
    filter_upwards [hg.1, hK] with y hgy hKy; exact hgy.prodMk hKy

  have hsc := einsteinScaledAdjJet5_eval hg hK hnk
  have hmem3 : jet 3 gK x ∈ noKIDJetDomain3 n := by
    refine ⟨jet_mem_einsteinMetricJetDomain 3 hg hK.atPt, ?_⟩
    rw [kidGramJet3_jet hg hK]; exact hnk.2.2.2
  have hadj_jet := DiffOp2Jet.adjJet_eval (isOpen_noKIDJetDomain3 n)
    (einsteinLeftInvJet3_smoothOn (n := n)) hgK_reg hmem3
  have hc0_near : ∀ a b, (fun y => (einsteinLeftInvJet3.toDiffOp2 gK).c0 y a b) =ᶠ[𝓝 x]
      fun y => (einsteinLeftInv g K).c0 y a b := fun a b => by
    filter_upwards [hg.eventually, eventually_eventually_nhds.mpr hK] with y hgy hKy
    exact congrFun (congrFun (einsteinLeftInvJet3_eval hgy hKy).1 a) b
  have hc1_near : ∀ i a b, (fun y => (einsteinLeftInvJet3.toDiffOp2 gK).c1 i y a b) =ᶠ[𝓝 x]
      fun y => (einsteinLeftInv g K).c1 i y a b := fun i a b => by
    filter_upwards [hg.eventually, eventually_eventually_nhds.mpr hK] with y hgy hKy
    exact congrFun (congrFun ((einsteinLeftInvJet3_eval hgy hKy).2.1 i) a) b
  have hc2_near : ∀ i j a b, (fun y => (einsteinLeftInvJet3.toDiffOp2 gK).c2 i j y a b) =ᶠ[𝓝 x]
      fun y => (einsteinLeftInv g K).c2 i j y a b := fun i j a b => by
    filter_upwards [hg.eventually, eventually_eventually_nhds.mpr hK] with y hgy hKy
    exact congrFun (congrFun ((einsteinLeftInvJet3_eval hgy hKy).2.2 i j) a) b
  have hadj_c0 : einsteinLeftInvJet3.adjJet.c0 (jet 5 gK x) = (einsteinLeftInv g K).adj.c0 x := by
    change (einsteinLeftInvJet3.adjJet.toDiffOp2 gK).c0 x = _
    rw [hadj_jet.1]; ext a b; simp only [DiffOp2.adj]
    have h0 : (einsteinLeftInvJet3.toDiffOp2 gK).c0 x b a = (einsteinLeftInv g K).c0 x b a :=
      (hc0_near b a).self_of_nhds
    refine congrArg₂ (· + ·) (congrArg₂ (· - ·) h0
      (Finset.sum_congr rfl fun i _ => pderiv_congr i (hc1_near i b a))) ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => pderiv_congr j ?_
    filter_upwards [eventually_eventually_nhds.mpr (hc2_near i j b a)] with y hy
    exact pderiv_congr i hy
  have hadj_c1 : ∀ k, einsteinLeftInvJet3.adjJet.c1 k (jet 5 gK x) = (einsteinLeftInv g K).adj.c1 k x := fun k => by
    change (einsteinLeftInvJet3.adjJet.toDiffOp2 gK).c1 k x = _
    rw [hadj_jet.2.1 k]; ext a b; simp only [DiffOp2.adj]
    have h1 : (einsteinLeftInvJet3.toDiffOp2 gK).c1 k x b a = (einsteinLeftInv g K).c1 k x b a :=
      (hc1_near k b a).self_of_nhds
    exact congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg Neg.neg h1)
        (Finset.sum_congr rfl fun j _ => pderiv_congr j (hc2_near j k b a)))
      (Finset.sum_congr rfl fun i _ => pderiv_congr i (hc2_near k i b a))
  have hadj_c2 : ∀ i j, einsteinLeftInvJet3.adjJet.c2 i j (jet 5 gK x) = (einsteinLeftInv g K).adj.c2 i j x := fun i j => by
    change (einsteinLeftInvJet3.adjJet.toDiffOp2 gK).c2 i j x = _
    rw [hadj_jet.2.2 i j]; ext a b; exact (hc2_near j i b a).self_of_nhds
  let D3 : ℝ := (kidGram g K x).det ^ 3
  have hop_c0 : einsteinScaledRightOpJet5.c0 (jet 5 gK x) = D3 • einsteinRightOpJet5.c0 (jet 5 gK x) := by
    ext e v
    unfold einsteinScaledRightOpJet5 einsteinRightOpJet5
    change _ = D3 * _
    have h0 : einsteinScaledAdjJet5.c0 (jet 5 gK x) = D3 • einsteinLeftInvJet3.adjJet.c0 (jet 5 gK x) := by
      rw [hadj_c0]; exact hsc.1
    have h1 : ∀ i, einsteinScaledAdjJet5.c1 i (jet 5 gK x) = D3 • einsteinLeftInvJet3.adjJet.c1 i (jet 5 gK x) := fun i => by
      rw [hadj_c1 i]; exact hsc.2.1 i
    have h2 : ∀ i j, einsteinScaledAdjJet5.c2 i j (jet 5 gK x) = D3 • einsteinLeftInvJet3.adjJet.c2 i j (jet 5 gK x) := fun i j => by
      rw [hadj_c2 i j]; exact hsc.2.2 i j
    simp only [h0, h1, h2, Matrix.smul_mul, ← Finset.smul_sum, ← smul_add, Matrix.smul_apply, smul_eq_mul]
  have hop_c1 : ∀ k, einsteinScaledRightOpJet5.c1 k (jet 5 gK x) = D3 • einsteinRightOpJet5.c1 k (jet 5 gK x) := fun k => by
    ext e v
    unfold einsteinScaledRightOpJet5 einsteinRightOpJet5
    have h1 : einsteinScaledAdjJet5.c1 k (jet 5 gK x) = D3 • einsteinLeftInvJet3.adjJet.c1 k (jet 5 gK x) := by
      rw [hadj_c1 k]; exact hsc.2.1 k
    have h2 : ∀ i j, einsteinScaledAdjJet5.c2 i j (jet 5 gK x) = D3 • einsteinLeftInvJet3.adjJet.c2 i j (jet 5 gK x) := fun i j => by
      rw [hadj_c2 i j]; exact hsc.2.2 i j
    simp only [h1, h2, Matrix.smul_mul, ← Finset.smul_sum, ← smul_add, Matrix.smul_apply, smul_eq_mul]
  have hop_c2 : ∀ i j, einsteinScaledRightOpJet5.c2 i j (jet 5 gK x) = D3 • einsteinRightOpJet5.c2 i j (jet 5 gK x) := fun i j => by
    ext e v
    unfold einsteinScaledRightOpJet5 einsteinRightOpJet5
    have h2 : einsteinScaledAdjJet5.c2 i j (jet 5 gK x) = D3 • einsteinLeftInvJet3.adjJet.c2 i j (jet 5 gK x) := by
      rw [hadj_c2 i j]; exact hsc.2.2 i j
    simp only [h2, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

  rw [← einsteinMachineCoeff_eq_einsteinRightInv hg hK hnk hρ hJ]
  have h2_eq : ∀ i j, jetVal2 2 (by omega) i j (jet 2 ρJ x) = jetVal2 5 (by omega) i j (jet 5 ρJ x) :=
    fun i j => by
      rw [jetVal2_jet 2 (by omega) i j (hρ.atPt.prodMk hJ.atPt),
          jetVal2_jet 5 (by omega) i j (hρ.atPt.prodMk hJ.atPt)]
  have hraw_eq : (ContinuousLinearMap.pi fun e =>
      ∑ v : ENYIdx n,
        (einsteinScaledRightOpJet5.c0 (jet 5 gK x) e v • ((enyEntry v).comp (jetVal0 2)) +
         ∑ i : Fin n, einsteinScaledRightOpJet5.c1 i (jet 5 gK x) e v • ((enyEntry v).comp (jetVal1 2 (by omega) i)) +
         ∑ i : Fin n, ∑ j : Fin n,
           einsteinScaledRightOpJet5.c2 i j (jet 5 gK x) e v • ((enyEntry v).comp (jetVal2 2 (by omega) i j))))
      (jet 2 ρJ x) = D3 • einsteinRightCLM (jet 5 gK x) (jet 5 ρJ x) := by
    funext e
    simp only [einsteinRightCLM, ContinuousLinearMap.pi_apply, sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Pi.smul_apply, smul_eq_mul, hop_c0, hop_c1, hop_c2,
      Matrix.smul_apply, jetVal0_jet, jetVal1_jet, h2_eq]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [mul_add, Finset.mul_sum, mul_assoc]
  exact (congrArg (einsteinMetricWeightCLM (jet 5 gK x)) hraw_eq).trans (map_smul _ _ _)

theorem einsteinRightInv_cost_upper_bound {Q : Set (Tower n 5 (SMat n × SMat n))} (hQ : IsCompact Q)
    (hQ_sub : Q ⊆ einsteinMetricJetDomain n 5) :
    ∃ C_Q : ℝ, 0 ≤ C_Q ∧ ∀ {g K : Vec n → SMat n} {ρ : Vec n → ℝ} {J : Vec n → Vec n} {x : Vec n},
      IsMetricAt g x → Reg K x → NoKIDJet g K x → Reg ρ x → Reg J x →
      jet 5 (fun y => (g y, K y)) x ∈ Q →
      ‖einsteinRightInv g K ρ J x‖ ≤
        (C_Q / (kidGram g K x).det ^ 3) * ‖jet 2 (fun y => (ρ y, J y)) x‖ := by
  obtain ⟨C_Q, hCQ_nn, hC⟩ :=
    contDiffOn_norm_bound hQ hQ_sub (einsteinScaledRightCLM_contDiffOn (n := n))
  refine ⟨C_Q, hCQ_nn, ?_⟩
  intro g K ρ J x hg hK hnk hρ hJ hmem
  have hdet_pos : 0 < (kidGram g K x).det ^ 3 := pow_pos hnk.2.2.2 3
  have hev := einsteinScaledRightCLM_eval hg hK hnk hρ hJ
  have hnorm : (kidGram g K x).det ^ 3 * ‖einsteinRightInv g K ρ J x‖ ≤
      C_Q * ‖jet 2 (fun y => (ρ y, J y)) x‖ := by
    calc (kidGram g K x).det ^ 3 * ‖einsteinRightInv g K ρ J x‖
        = ‖((kidGram g K x).det ^ 3) • einsteinRightInv g K ρ J x‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdet_pos]
      _ = ‖einsteinScaledRightCLM (jet 5 (fun y => (g y, K y)) x)
            (jet 2 (fun y => (ρ y, J y)) x)‖ := by rw [hev]
      _ ≤ ‖einsteinScaledRightCLM (jet 5 (fun y => (g y, K y)) x)‖ *
            ‖jet 2 (fun y => (ρ y, J y)) x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C_Q * ‖jet 2 (fun y => (ρ y, J y)) x‖ :=
          mul_le_mul_of_nonneg_right (hC _ hmem) (norm_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hdet_pos]
  linarith

theorem einsteinRightInv_cost_upper_bound_delta {Q : Set (Tower n 5 (SMat n × SMat n))} (hQ : IsCompact Q)
    (hQ_sub : Q ⊆ einsteinMetricJetDomain n 5) :
    ∃ C_Q : ℝ, 0 ≤ C_Q ∧ ∀ {g K : Vec n → SMat n} {ρ : Vec n → ℝ} {J : Vec n → Vec n}
      {x : Vec n} {δ : ℝ}, 0 < δ → δ ≤ (kidGram g K x).det →
      IsMetricAt g x → Reg K x → IsSymm (K x) → Reg ρ x → Reg J x →
      jet 5 (fun y => (g y, K y)) x ∈ Q →
      ‖einsteinRightInv g K ρ J x‖ ≤ (C_Q / δ ^ 3) * ‖jet 2 (fun y => (ρ y, J y)) x‖ := by
  obtain ⟨C_Q, hCQ_nn, hbound⟩ := einsteinRightInv_cost_upper_bound (n := n) hQ hQ_sub
  refine ⟨C_Q, hCQ_nn, fun {g K ρ J x δ} hδ hle hg hK hKs hρ hJ hmem => ?_⟩
  have hnk : NoKIDJet g K x := ⟨hg.symm, hg.posDef, hKs, lt_of_lt_of_le hδ hle⟩
  have h1 := hbound hg hK hnk hρ hJ hmem
  have hpow : δ ^ 3 ≤ (kidGram g K x).det ^ 3 := pow_le_pow_left₀ hδ.le hle 3
  have hdiv : C_Q / (kidGram g K x).det ^ 3 ≤ C_Q / δ ^ 3 :=
    div_le_div_of_nonneg_left hCQ_nn (pow_pos hδ 3) hpow
  exact h1.trans (mul_le_mul_of_nonneg_right hdiv (norm_nonneg _))

end Gromov.Physics.Einstein
end
