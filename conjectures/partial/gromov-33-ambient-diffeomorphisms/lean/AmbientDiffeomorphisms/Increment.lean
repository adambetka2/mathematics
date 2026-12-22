module
public import AmbientDiffeomorphisms.Proof
public import GlobalEmbedding.Nash
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
@[expose] public section
noncomputable section
namespace Wave3.Ambient
open Gromov.Targets Set Filter Topology Wave3.GlobalEmbedding
open scoped ContDiff Manifold
variable {n q m k a b : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

def first (a b : ℕ) : R (a + b) →L[ℝ] R a :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd b i)

def second (a b : ℕ) : R (a + b) →L[ℝ] R b :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd a i)

def raise (a b : ℕ) : R b →L[ℝ] R (a + b) :=
  ContinuousLinearMap.pi fun i => Fin.addCases (fun _ => 0) (fun j => ContinuousLinearMap.proj j) i

@[simp] lemma first_apply (z : R (a + b)) (i : Fin a) : first a b z i = z (Fin.castAdd b i) := rfl
@[simp] lemma second_apply (z : R (a + b)) (i : Fin b) : second a b z i = z (Fin.natAdd a i) := rfl
@[simp] lemma raise_left (y : R b) (i : Fin a) : raise a b y (Fin.castAdd b i) = 0 := by
  simp [raise]
@[simp] lemma raise_right (y : R b) (i : Fin b) : raise a b y (Fin.natAdd a i) = y i := by
  simp [raise]
@[simp] lemma first_raise (y : R b) : first a b (raise a b y) = 0 := by
  ext i; simp
@[simp] lemma second_raise (y : R b) : second a b (raise a b y) = y := by
  ext i; simp

omit [TopologicalSpace M] [ChartedSpace (R n) M] in
lemma sum_shift (X : M → R a) (Y Z : M → R b) (p : M) :
    sumMap X Y p + raise a b (Z p) = sumMap X (fun p => Y p + Z p) p := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [sumMap]

omit [TopologicalSpace M] [ChartedSpace (R n) M] in
@[simp] lemma first_sum (X : M → R a) (Y : M → R b) (p : M) : first a b (sumMap X Y p) = X p := by
  ext i; simp [sumMap]

theorem extend [IsManifold 𝓘(ℝ, R n) ∞ M] [CompactSpace M] {X : M → R q} {Y : M → R m}
    (hX : Immersion n X) (he : Topology.IsEmbedding X) (hY : SmoothMap n Y) :
    ∃ u : R q → R m, ContDiff ℝ ∞ u ∧ ∀ p, u (X p) = Y p := by
  let t : R q → Set (R m) := fun y => {z | ∀ p, X p = y → z = Y p}
  have ht (y : R q) : Convex ℝ (t y) := by
    intro z hz w hw r s _ _ hrs p hp
    rw [hz p hp, hw p hp, ← add_smul, hrs, one_smul]
  obtain ⟨u, hu⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) 𝓘(ℝ, R q) ht fun y => by
    by_cases hy : y ∈ range X
    · obtain ⟨p, rfl⟩ := hy
      obtain ⟨P, hP⟩ := patches hX he p
      refine ⟨P.V, P.opened.mem_nhds hP, localMap Y P.c ∘ P.r, ?_, fun y hy p hp => ?_⟩
      · refine contMDiffOn_iff_contDiffOn.mpr ((hY P.c).comp (fun y hy => ?_) P.inside)
        exact (P.smooth y hy).contDiffWithinAt
      · subst hp
        change Y (P.c.val.symm (P.r (X p))) = Y p
        rw [P.retract p hy]
    · exact ⟨(range X)ᶜ, (isCompact_range he.continuous).isClosed.isOpen_compl.mem_nhds hy,
        fun _ => 0, contMDiffOn_const, fun y hy p hp => absurd ⟨p, hp⟩ hy⟩
  exact ⟨u, u.contMDiff.contDiff, fun p => hu (X p) p rfl⟩

def Diffeo (F : R k ≃ₜ R k) : Prop :=
  ContDiff ℝ ∞ (F : R k → R k) ∧ ContDiff ℝ ∞ (F.symm : R k → R k)

lemma diffeo_pow {F : R k ≃ₜ R k} (hF : Diffeo F) : ∀ N : ℕ, Diffeo (F ^ N)
  | 0 => ⟨contDiff_id, contDiff_id⟩
  | N + 1 => by
    have h := diffeo_pow hF N
    rw [pow_succ']
    exact ⟨hF.1.comp h.1, h.2.comp hF.2⟩

lemma support_pow {F : R k ≃ₜ R k} {K : Set (R k)} (hF : ∀ z ∉ K, F z = z) :
    ∀ (N : ℕ), ∀ z ∉ K, (F ^ N) z = z
  | 0, _, _ => rfl
  | N + 1, z, hz => by
    rw [pow_succ']
    change F ((F ^ N) z) = z
    rw [support_pow hF N z hz, hF z hz]

theorem carry [IsManifold 𝓘(ℝ, R n) ∞ M] [CompactSpace M] {X : M → R q} {Y : M → R m}
    (hX : Immersion n X) (he : Topology.IsEmbedding X) (hY : SmoothMap n Y) :
    ∃ F : R (q + m) ≃ₜ R (q + m), Diffeo F ∧ HasCompactSupport (fun z => F z - z) ∧
      F ∘ sumMap X (fun _ => 0) = sumMap X Y := by
  obtain ⟨u, hu, hXY⟩ := extend hX he hY
  have hcs : Continuous (sumMap X Y) := (smooth_iff.mp (smoothMap_sum hX.1 hY)).continuous
  obtain ⟨r, hr⟩ := isCompact_univ.exists_bound_of_continuousOn hcs.continuousOn
  let ρ : ContDiffBump (0 : R (q + m)) := ⟨|r| + 1, |r| + 2, by positivity, by linarith⟩
  let v : R (q + m) → R (q + m) := fun z => ρ z • raise q m (u (first q m z))
  have hv : ContDiff ℝ ∞ v :=
    ρ.contDiff.smul ((raise q m).contDiff.comp (hu.comp (first q m).contDiff))
  have hvs : HasCompactSupport v := ρ.hasCompactSupport.smul_right
  obtain ⟨C, hC⟩ := (hv.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hvs.fderiv ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |C| + 1)
  have hN0 : (0 : ℝ) < N := by linarith [abs_nonneg C]
  obtain ⟨G, hG, hG1, hG2⟩ := shift (u := fun z => (N : ℝ)⁻¹ • v z) (hv.const_smul _)
    fun z => by
      rw [fderiv_fun_const_smul (hv.differentiable (by simp) z), norm_smul, norm_inv, RCLike.norm_natCast,
        inv_mul_le_iff₀ hN0]
      linarith [hC z, le_abs_self C]
  have hoff : ∀ z ∉ tsupport v, G z = z := fun z hz => by
    rw [hG, image_eq_zero_of_notMem_tsupport hz, smul_zero, add_zero]
  have hstep (p : M) : ∀ j : ℕ, j ≤ N → (G ^ j) (sumMap X (fun _ => 0) p) =
      sumMap X (fun p => ((j : ℝ) * (N : ℝ)⁻¹) • Y p) p := by
    intro j
    induction j with
    | zero =>
      intro _
      change sumMap X (fun _ => 0) p = _
      simp
    | succ j ih =>
      intro hj
      rw [pow_succ']
      change G ((G ^ j) _) = _
      rw [ih (by omega), hG]
      have hone : ρ (sumMap X (fun p => ((j : ℝ) * (N : ℝ)⁻¹) • Y p) p) = 1 := by
        refine ρ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr ?_)
        change _ ≤ |r| + 1
        have hb : ‖sumMap X Y p‖ ≤ |r| := (hr p (mem_univ p)).trans (le_abs_self r)
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
        have hi := (norm_le_pi_norm (sumMap X Y p) i).trans hb
        refine Fin.addCases (fun i hi => ?_) (fun i hi => ?_) i hi
        · simp only [sumMap, Fin.addCases_left] at hi ⊢
          linarith
        · simp only [sumMap, Fin.addCases_right, Pi.smul_apply, smul_eq_mul, norm_mul] at hi ⊢
          have h1 : ‖(j : ℝ) * (N : ℝ)⁻¹‖ ≤ 1 := by
            rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_one hN0]
            exact_mod_cast (by omega : j ≤ N)
          have := mul_le_mul h1 hi (norm_nonneg _) zero_le_one
          rw [norm_mul] at this
          linarith
      simp only [v, hone, one_smul, first_sum, hXY, ← map_smul]
      refine (sum_shift X _ (fun p => (N : ℝ)⁻¹ • Y p) p).trans ?_
      refine congrArg (fun Z : M → R m => sumMap X Z p) (funext fun p => ?_)
      rw [← add_smul]
      push_cast
      ring_nf
  refine ⟨G ^ N, diffeo_pow ⟨hG1, hG2⟩ N, ?_, funext fun p => ?_⟩
  · refine HasCompactSupport.intro hvs fun z hz => ?_
    rw [support_pow hoff N z hz, sub_self]
  · refine (hstep p N le_rfl).trans ?_
    simp only [mul_inv_cancel₀ hN0.ne', one_smul]

variable [IsManifold 𝓘(ℝ, R n) ∞ M] [CompactSpace M] [T2Space M]

theorem arbitrary_increment {X : M → R q} (hX : Immersion n X) (he : Topology.IsEmbedding X)
    {g : Tensors n M} (hg : Riemannian g) :
    ∃ (m : ℕ) (F : R (q + m) ≃ₜ R (q + m)), Diffeo F ∧ HasCompactSupport (fun z => F z - z) ∧
      same (metric (F ∘ sumMap X (fun _ => 0))) (addTensor (metric X) g) := by
  obtain ⟨m, Y, hY⟩ := nash hg
  have hYs : SmoothMap n Y := smooth_iff.mpr hY.1
  obtain ⟨F, hF, hs, h⟩ := carry hX he hYs
  refine ⟨m, F, hF, hs, fun c x hx => ?_⟩
  rw [h, metric_sumMap hX.1 hYs c hx]
  funext i j
  simp only [addTensor, congrFun (congrFun (hY.2.2.2 c hx) i) j]

def gradient (f : R k → ℝ) (x : R k) : R k := fun i => fderiv ℝ f x (basisVector i)

def hamiltonian (H : R (k + k) → ℝ) (z : R (k + k)) : R (k + k) :=
  Fin.addCases (fun i => gradient H z (Fin.natAdd k i)) (fun i => -gradient H z (Fin.castAdd k i))

def symplectic (v w : R (k + k)) : ℝ :=
  ∑ i, (first k k v i * second k k w i - second k k v i * first k k w i)

structure Flow (H : R (k + k) → ℝ) (φ : ℝ → R (k + k) → R (k + k)) : Prop where
  energy : ContDiff ℝ ∞ H
  smooth : ContDiff ℝ ∞ fun p : ℝ × R (k + k) => φ p.1 p.2
  start : ∀ z, φ 0 z = z
  add : ∀ s t z, φ (s + t) z = φ s (φ t z)
  motion : ∀ t z, HasDerivAt (fun s => φ s z) (hamiltonian H (φ t z)) t
  form : ∀ t z v w, symplectic (fderiv ℝ (φ t) z v) (fderiv ℝ (φ t) z w) = symplectic v w

lemma gradient_smooth {f : R k → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (gradient f) :=
  contDiff_pi.mpr fun _ => (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma gradient_dot {f : R k → ℝ} (x v : R k) : ∑ i, v i * gradient f x i = fderiv ℝ f x v := by
  conv_rhs => rw [← basis_sum v]
  simp only [map_sum, map_smul, smul_eq_mul, gradient]

theorem kick {f : R k → ℝ} (hf : ContDiff ℝ ∞ f) :
    Flow (fun z => -f (first k k z)) (fun t z => z + t • raise k k (gradient f (first k k z))) := by
  have hg := gradient_smooth hf
  have hfix (t : ℝ) (z : R (k + k)) :
      first k k (z + t • raise k k (gradient f (first k k z))) = first k k z := by
    rw [map_add, map_smul, first_raise, smul_zero, add_zero]
  refine ⟨(hf.comp (first k k).contDiff).neg, ?_, fun z => by simp, fun s t z => ?_,
    fun t z => ?_, fun t z v w => ?_⟩
  · exact contDiff_snd.add (contDiff_fst.smul ((raise k k).contDiff.comp
      (hg.comp ((first k k).contDiff.comp contDiff_snd))))
  · rw [hfix, add_smul]
    abel
  · have h1 := ((hasDerivAt_id t).smul_const (raise k k (gradient f (first k k z)))).const_add z
    rw [one_smul] at h1
    have hd : fderiv ℝ (fun z => -f (first k k z)) (z + t • raise k k (gradient f (first k k z))) =
        -((fderiv ℝ f (first k k z)).comp (first k k)) := by
      have h2 := ((hf.differentiable (by simp) (first k k
        (z + t • raise k k (gradient f (first k k z))))).hasFDerivAt.comp _
          (first k k).hasFDerivAt).neg
      rw [hfix] at h2
      exact h2.fderiv
    refine h1.congr_deriv (Eq.symm ?_)
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [hamiltonian, gradient, hd, Fin.addCases_left, raise_left]
      change -(fderiv ℝ f (first k k z) (first k k (basisVector (Fin.natAdd k i)))) = 0
      have : first k k (basisVector (Fin.natAdd k i)) = 0 := by
        ext j
        simp [basisVector, Pi.single_apply, Fin.ext_iff]
        omega
      rw [this, map_zero, neg_zero]
    · simp only [hamiltonian, gradient, hd, Fin.addCases_right, raise_right]
      change - -(fderiv ℝ f (first k k z) (first k k (basisVector (Fin.castAdd k i)))) = _
      have : first k k (basisVector (Fin.castAdd k i)) = basisVector i := by
        ext j
        simp [basisVector, Pi.single_apply, Fin.ext_iff]
      rw [this, neg_neg]
  · let D := fderiv ℝ (gradient f) (first k k z)
    have hd (v : R (k + k)) : fderiv ℝ (fun z => z + t • raise k k (gradient f (first k k z))) z v =
        v + t • raise k k (D (first k k v)) := by
      have h1 := (hg.differentiable (by simp) (first k k z)).hasFDerivAt.comp z (first k k).hasFDerivAt
      have h2 := (hasFDerivAt_id (𝕜 := ℝ) z).add
        (((raise k k).hasFDerivAt.comp z h1).const_smul t)
      exact congrArg (fun L : R (k + k) →L[ℝ] R (k + k) => L v) h2.fderiv
    have hD (u v : R k) : ∑ i, u i * D v i = fderiv ℝ (fderiv ℝ f) (first k k z) v u := by
      have h1 (i : Fin k) : D v i = fderiv ℝ (fderiv ℝ f) (first k k z) v (basisVector i) := by
        have h2 := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
          (first k k z)).hasFDerivAt
        have h3 : HasFDerivAt (gradient f) (ContinuousLinearMap.pi fun i =>
            (ContinuousLinearMap.apply ℝ ℝ (basisVector i)).comp
              (fderiv ℝ (fderiv ℝ f) (first k k z))) (first k k z) :=
          hasFDerivAt_pi.mpr fun i =>
            (ContinuousLinearMap.apply ℝ ℝ (basisVector i)).hasFDerivAt.comp _ h2
        change fderiv ℝ (gradient f) (first k k z) v i = _
        rw [h3.fderiv]
        rfl
      simp only [h1]
      conv_rhs => rw [← basis_sum u]
      simp only [map_sum, map_smul, smul_eq_mul]
    have hsym : ∑ i, first k k v i * D (first k k w) i = ∑ i, first k k w i * D (first k k v) i := by
      rw [hD, hD]
      exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
    have h1 (u : R (k + k)) (y : R k) : first k k (u + t • raise k k y) = first k k u := by
      rw [map_add, map_smul, first_raise, smul_zero, add_zero]
    have h2 (u : R (k + k)) (y : R k) : second k k (u + t • raise k k y) = second k k u + t • y := by
      rw [map_add, map_smul, second_raise]
    have e : ∀ i, first k k v i * (second k k w i + t * D (first k k w) i) -
        (second k k v i + t * D (first k k v) i) * first k k w i =
        (first k k v i * second k k w i - second k k v i * first k k w i) +
          t * (first k k v i * D (first k k w) i - first k k w i * D (first k k v) i) :=
      fun i => by ring
    rw [hd, hd]
    simp only [symplectic, h1, h2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib (g := fun i =>
      first k k w i * D (first k k v) i), hsym, sub_self, mul_zero, add_zero]

theorem hamiltonian_increment {X : M → R q} (hX : Immersion n X) (he : Topology.IsEmbedding X)
    {g : Tensors n M} (hg : Riemannian g) :
    ∃ (m : ℕ) (H : R ((q + m) + (q + m)) → ℝ)
      (φ : ℝ → R ((q + m) + (q + m)) → R ((q + m) + (q + m))), Flow H φ ∧
      same (metric (φ 1 ∘ sumMap (sumMap X (fun _ => 0)) (fun _ => 0)))
        (addTensor (metric X) g) := by
  obtain ⟨m, Y, hY⟩ := nash hg
  have hYs : SmoothMap n Y := smooth_iff.mpr hY.1
  obtain ⟨u, hu, hXY⟩ := extend hX he hYs
  let f : R (q + m) → ℝ := fun x => ∑ r, u (first q m x) r * second q m x r
  have hf : ContDiff ℝ ∞ f := ContDiff.sum fun r _ =>
    (contDiff_pi.mp (hu.comp (first q m).contDiff) r).mul
      (contDiff_pi.mp (second q m).contDiff r)
  have hgrad (x : R (q + m)) (hx : second q m x = 0) :
      gradient f x = raise q m (u (first q m x)) := by
    have hd (r : Fin m) : HasFDerivAt (fun x => u (first q m x) r * second q m x r)
        (u (first q m x) r • (ContinuousLinearMap.proj r).comp (second q m)) x := by
      have h1 := ((contDiff_pi.mp (hu.comp (first q m).contDiff) r).differentiable (by simp) x).hasFDerivAt
      have h2 : HasFDerivAt (fun x => second q m x r)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r).comp (second q m)) x :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r).comp (second q m)).hasFDerivAt
      have h3 := h1.mul h2
      have h0 : second q m x r = 0 := congrFun hx r
      rw [h0, zero_smul, add_zero] at h3
      exact h3
    have hs := HasFDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) => hd r
    ext i
    change fderiv ℝ f x (basisVector i) = _
    rw [hs.fderiv]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [raise_left]
      refine Finset.sum_eq_zero fun r _ => ?_
      have : second q m (basisVector (Fin.castAdd m i)) r = 0 := by
        simp [basisVector, Pi.single_apply, Fin.ext_iff]
        omega
      rw [this, mul_zero]
    · rw [raise_right]
      have (r : Fin m) : second q m (basisVector (Fin.natAdd q i)) r = if r = i then 1 else 0 := by
        simp [basisVector, Pi.single_apply, Fin.ext_iff]
      simp [this]
  refine ⟨m, _, _, kick hf, fun c x hx => ?_⟩
  let O : M → R q := fun _ => 0
  have hO : SmoothMap n O := fun c => contDiffOn_const
  have hO' : SmoothMap n (fun _ : M => (0 : R m)) := fun c => contDiffOn_const
  have hz {l : ℕ} (c : Chart n M) (x : R n) : metric (fun _ : M => (0 : R l)) c x = 0 := by
    funext i j
    have hl : localMap (fun _ : M => (0 : R l)) c = fun _ => 0 := rfl
    simp [metric, partialMap, hl]
  have hmap : (fun z => z + (1 : ℝ) • raise (q + m) (q + m) (gradient f (first (q + m) (q + m) z))) ∘
      sumMap (sumMap X (fun _ => 0)) (fun _ => 0) = sumMap (sumMap X (fun _ => 0)) (sumMap O Y) := by
    funext p
    change sumMap (sumMap X (fun _ => 0)) (fun _ => 0) p + (1 : ℝ) • raise (q + m) (q + m)
      (gradient f (first (q + m) (q + m) (sumMap (sumMap X (fun _ => 0)) (fun _ => 0) p))) = _
    rw [one_smul, first_sum, hgrad _ (by ext i; simp [sumMap]), first_sum, hXY]
    refine (sum_shift _ (fun _ => 0) (fun p => raise q m (Y p)) p).trans ?_
    refine congrArg (fun Z : M → R (q + m) => sumMap (sumMap X (fun _ => 0)) Z p) (funext fun p => ?_)
    ext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [sumMap, O]
  rw [hmap, metric_sumMap (smoothMap_sum hX.1 hO') (smoothMap_sum hO hYs) c hx]
  funext i j
  simp only [addTensor, metric_sumMap hX.1 hO' c hx, metric_sumMap hO hYs c hx,
    congrFun (congrFun (hY.2.2.2 c hx) i) j]
  have h1 := congrFun (congrFun (hz (l := m) c x) i) j
  have h2 := congrFun (congrFun (hz (l := q) c x) i) j
  simp only [O]
  rw [h1, h2]
  simp

end Wave3.Ambient
