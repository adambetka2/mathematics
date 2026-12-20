module

public import gromov.lorentz.algebraic
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

/-!
# Easy Whitney Proper Embedding (`q ≥ 2n + 1`) and Unconditional Global Algebraic Embeddings

Eliminates the `∃ f₀, ProperEmbedding n f₀` assumption from `global_algebraic_embedding`
(for all `n ≥ 3, q > s_n`) and from `spacetime_4d_algebraic_embedding` (all 4-manifolds in
`ℝ^{11, 11}`):

1. `exists_smooth_proper_map`: every smooth `n`-manifold admits a smooth proper map `M → ℝ^q`
   (`q > 0`) via the smooth partition-of-unity exhaustion `h(p) = ∑ (i + 1) ρ_i(p)`.
2. `exists_proper_immersion_of_slots_lt`: for `0 < n` and `slots n < q`, Whitney-density of
   `global_linear` perturbs `f₀` within `1/4` to a smooth proper immersion `f₁ : M → ℝ^q`.
3. `exists_properEmbedding_of_proper_immersion`: **Easy Whitney Proper Embedding** (`2n + 1 ≤ q`) —
   given any smooth proper immersion `f₁ : M → ℝ^q`, locally finite chart-ball bump perturbations
   `f₁ + ∑ χ_k • v_k` avoiding the `2n`-dimensional secant/difference locus (`dimH ≤ 2n < q`)
   produce a smooth proper embedding `f : M ↪ ℝ^q`.
4. `exists_properEmbedding_of_slots_lt`: every smooth `n`-manifold (`n ≥ 3`) admits a
   `ProperEmbedding n f : M → ℝ^q` for every `q > s_n` (since `2n + 1 ≤ s_n + 1 ≤ q`).
5. `global_algebraic_embedding_unconditional` & `spacetime_4d_algebraic_embedding_unconditional`:
   unconditional global proper smooth isometric embeddings of EVERY smooth `n`-manifold (`n ≥ 3`)
   and EVERY smooth 4-manifold into `ℝ^{q, q}` / `ℝ^{11, 11}`, with ZERO `ProperEmbedding` assumption.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Metric Module Gromov.Targets Gromov.Nash Gromov.Universal Gromov.Lifting

namespace Gromov.Lorentz

/-! ### 1. Smooth proper exhaustion map `M → ℝ^q` (`0 < q`) -/

section ProperExhaustion

variable {n q : ℕ} {M : Type} [Nonempty M] [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]

/-- Every smooth `n`-manifold admits a smooth proper map `M → ℝ^q` whenever `0 < q`,
constructed from the partition-of-unity exhaustion `h(p) = ∑ (i + 1) ρ_i(p)`. -/
theorem exists_smooth_proper_map (hq : 0 < q) :
    ∃ f₀ : M → R q, SmoothMap n f₀ ∧ IsProperMap f₀ := by
  obtain ⟨C⟩ := Cover.exists_cover n M
  obtain ⟨ρ, hρ⟩ := C.split
  let h : M → ℝ := fun p => ∑ i ∈ ρ.fintsupport p, ((i : ℝ) + 1) * ρ i p
  have hh_sm : ∀ c : Chart n M, ContDiffOn ℝ ∞ (h ∘ c.val.symm) c.val.target := by
    intro c x hx
    have hnear := sum_near ρ (c.val.symm.continuousAt hx)
      (fun i y => ((i : ℝ) + 1) * ρ i (c.val.symm y)) fun i _ =>
        Eventually.of_forall fun y hi => by
          have hz : ρ i (c.val.symm y) = 0 := (absent hi).eq_of_nhds
          simp [hz]
    have hsm : ContDiffAt ℝ ∞
        (fun y => ∑ i ∈ ρ.fintsupport (c.val.symm x), ((i : ℝ) + 1) * ρ i (c.val.symm y)) x :=
      ContDiffAt.sum fun i _ =>
        contDiffAt_const.mul (scalar_of_smooth (ρ i).contMDiff c ⟨x, hx⟩)
    exact (hsm.congr_of_eventuallyEq hnear).contDiffWithinAt
  let f₀ : M → R q := fun p r => if r.val = 0 then h p else 0
  have hf₀_sm : SmoothMap n f₀ := by
    intro c
    refine contDiffOn_pi.mpr fun r => ?_
    by_cases hr : r.val = 0
    · change ContDiffOn ℝ ∞ (fun x => if r.val = 0 then h (c.val.symm x) else 0) c.val.target
      simp only [hr, ↓reduceIte]
      exact hh_sm c
    · change ContDiffOn ℝ ∞ (fun x => if r.val = 0 then h (c.val.symm x) else 0) c.val.target
      simp only [hr, ↓reduceIte]
      exact contDiffOn_const
  have hf₀_cont : Continuous f₀ := smoothMap_continuous hf₀_sm
  have hf₀_prop : IsProperMap f₀ := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hf₀_cont, fun K hK => ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : R q)
    let N : ℕ := Nat.ceil (max R 0)
    have hRN : R ≤ (N : ℝ) := (le_max_left R 0).trans (Nat.le_ceil _)
    have hsub : f₀ ⁻¹' K ⊆ ⋃ i ∈ Finset.range N, C.K i := by
      intro p hp
      by_contra hnot
      have hge : ∀ i ∈ ρ.fintsupport p, N ≤ i := by
        intro i hi
        by_contra hlt
        push Not at hlt
        apply hnot
        exact mem_biUnion (Finset.mem_range.mpr hlt) (interior_subset (hρ.mem hi))
      have hsum_one : ∑ i ∈ ρ.fintsupport p, ρ i p = 1 :=
        ρ.sum_finsupport' _ (mem_univ p) (ρ.finsupport_subset_fintsupport _)
      have hbound : (N : ℝ) + 1 ≤ h p := by
        calc
          (N : ℝ) + 1 = ((N : ℝ) + 1) * ∑ i ∈ ρ.fintsupport p, ρ i p := by rw [hsum_one, mul_one]
          _ = ∑ i ∈ ρ.fintsupport p, ((N : ℝ) + 1) * ρ i p := Finset.mul_sum _ _ _
          _ ≤ ∑ i ∈ ρ.fintsupport p, ((i : ℝ) + 1) * ρ i p := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hni : (N : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (hge i hi)
              exact mul_le_mul_of_nonneg_right (by linarith) (ρ.nonneg i p)
          _ = h p := rfl
      have hnorm : ‖f₀ p‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hp
      have hcoord : |h p| ≤ ‖f₀ p‖ := by
        have := norm_le_pi_norm (f₀ p) ⟨0, hq⟩
        simpa [f₀, Real.norm_eq_abs] using this
      have hhp_le : h p ≤ R := (le_abs_self (h p)).trans (hcoord.trans hnorm)
      linarith
    have hcomp : IsCompact (⋃ i ∈ Finset.range N, C.K i) :=
      (Finset.finite_toSet _).isCompact_biUnion fun i _ => C.compact i
    exact hcomp.of_isClosed_subset (hK.isClosed.preimage hf₀_cont) hsub
  exact ⟨f₀, hf₀_sm, hf₀_prop⟩

/-- For `0 < n` and `slots n < q`, every smooth `n`-manifold admits a smooth proper immersion
into `ℝ^q`, obtained by perturbing `exists_smooth_proper_map` into `global_linear`'s `GoodSet`. -/
theorem exists_proper_immersion_of_slots_lt (hn : 0 < n) (hq : slots n < q) :
    ∃ f₁ : M → R q, Immersion n f₁ ∧ IsProperMap f₁ := by
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
  obtain ⟨f₀, hf₀_sm, hf₀_prop⟩ := exists_smooth_proper_map (n := n) (M := M) hq0
  obtain ⟨C, _, A, b, _, hA, hgood, _⟩ := global_linear hn hq M
  let w : Window n M := C.window 0 (fun _ => 1 / 4) (fun _ => by norm_num)
  obtain ⟨f₁, hf₁U, hclose⟩ := hgood.2.2 f₀ hf₀_sm w
  have hf₁_imm : Immersion n f₁ := admissible_immersion hA hf₁U
  have hdist : ∀ p : M, ‖f₀ p - f₁ p‖ < 1 / 4 := by
    intro p
    obtain ⟨i, hi⟩ := C.covers p
    have hcl : ‖jet 0 (localMap f₀ (C.chart i)) ((C.chart i).val p) -
        jet 0 (localMap f₁ (C.chart i)) ((C.chart i).val p)‖ < 1 / 4 :=
      hclose i p (interior_subset hi)
    have h0 : ‖jet 0 (localMap f₀ (C.chart i)) ((C.chart i).val p) ⟨0, Nat.zero_lt_succ 0⟩ -
        jet 0 (localMap f₁ (C.chart i)) ((C.chart i).val p) ⟨0, Nat.zero_lt_succ 0⟩‖ < 1 / 4 :=
      (pi_norm_lt_iff (by norm_num)).mp hcl ⟨0, Nat.zero_lt_succ 0⟩
    have hpx : (C.chart i).val p ∈ (C.chart i).val.target :=
      (C.chart i).val.map_source (C.small_inside i (interior_subset hi))
    have hsm0 := patch_of_map hf₀_sm (C.chart i) ⟨_, hpx⟩
    have hsm1 := patch_of_map hf₁_imm.1 (C.chart i) ⟨_, hpx⟩
    have heq : ‖localMap f₀ (C.chart i) ((C.chart i).val p) -
        localMap f₁ (C.chart i) ((C.chart i).val p)‖ =
        ‖iteratedFDeriv ℝ 0 (localMap f₀ (C.chart i)) ((C.chart i).val p) -
         iteratedFDeriv ℝ 0 (localMap f₁ (C.chart i)) ((C.chart i).val p)‖ := by
      rw [← iteratedFDeriv_sub_apply (hsm0.of_le (by simp)) (hsm1.of_le (by simp)),
        norm_iteratedFDeriv_zero, Pi.sub_apply]
    have hlp : localMap f₀ (C.chart i) ((C.chart i).val p) = f₀ p := by
      simp [localMap, (C.chart i).val.left_inv (C.small_inside i (interior_subset hi))]
    have hlp1 : localMap f₁ (C.chart i) ((C.chart i).val p) = f₁ p := by
      simp [localMap, (C.chart i).val.left_inv (C.small_inside i (interior_subset hi))]
    rw [hlp, hlp1] at heq
    simpa [jet, heq] using h0
  have hf₁_cont : Continuous f₁ := smoothMap_continuous hf₁_imm.1
  have hf₁_prop : IsProperMap f₁ := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hf₁_cont, fun K hK => ?_⟩
    obtain ⟨radK, hradK⟩ := hK.isBounded.subset_closedBall (0 : R q)
    have hsub : f₁ ⁻¹' K ⊆ f₀ ⁻¹' closedBall (0 : R q) (radK + 1) := by
      intro p hp
      have hfp : ‖f₁ p‖ ≤ radK := by simpa [mem_closedBall, dist_zero_right] using hradK hp
      have htri : ‖f₀ p‖ ≤ ‖f₀ p - f₁ p‖ + ‖f₁ p‖ := by
        simpa using norm_add_le (f₀ p - f₁ p) (f₁ p)
      simpa [mem_closedBall, dist_zero_right] using (by linarith [hdist p] : ‖f₀ p‖ ≤ radK + 1)
    exact (hf₀_prop.isCompact_preimage (isCompact_closedBall 0 (radK + 1))).of_isClosed_subset
      (hK.isClosed.preimage hf₁_cont) hsub
  exact ⟨f₁, hf₁_imm, hf₁_prop⟩

end ProperExhaustion

/-! ### 2. Easy Whitney Proper Embedding (`2n + 1 ≤ q`) -/

section EasyWhitney

variable {n q : ℕ} {M : Type} [Nonempty M] [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]

/-- Local immersion ball around a point of an annulus `A_m = {m ≤ ‖f₁ p‖ ≤ m + 1}`. -/
private structure ImmBall (n q : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M]
    (f₁ : M → R q) (m : ℕ) where
  chart : Chart n M
  center : R n
  rad : ℝ
  alpha : ℝ
  rad_pos : 0 < rad
  alpha_pos : 0 < alpha
  ball_in_target : closedBall center (2 * rad) ⊆ chart.val.target
  low_bound : ∀ v : R n, alpha * ‖v‖ ≤ ‖fderiv ℝ (localMap f₁ chart) center v‖
  osc_bound : ∀ y ∈ closedBall center (2 * rad),
    ‖fderiv ℝ (localMap f₁ chart) y - fderiv ℝ (localMap f₁ chart) center‖ ≤ alpha / 4
  annulus_bound : ∀ y ∈ closedBall center (2 * rad),
    (m : ℝ) - 1 / 2 < ‖f₁ (chart.val.symm y)‖ ∧ ‖f₁ (chart.val.symm y)‖ < (m : ℝ) + 3 / 2

omit [Nonempty M] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, R n) ∞ M] in
private lemma exists_immBall {f₁ : M → R q} (hf₁ : Immersion n f₁)
    (m : ℕ) {p : M} (hp : (m : ℝ) ≤ ‖f₁ p‖ ∧ ‖f₁ p‖ ≤ (m : ℝ) + 1) :
    ∃ b : ImmBall n q M f₁ m, p ∈ b.chart.val.symm '' ball b.center b.rad := by
  let c : Chart n M := ⟨chartAt (R n) p, chart_mem_atlas _ _⟩
  have hps : p ∈ c.val.source := mem_chart_source _ _
  have hxt : c.val p ∈ c.val.target := c.val.map_source hps
  obtain ⟨α, hα, hlow⟩ := clm_lower_bound (hf₁.2 c (c.val p) hxt)
  have hsm : ContDiffAt ℝ ∞ (localMap f₁ c) (c.val p) := patch_of_map hf₁.1 c ⟨c.val p, hxt⟩
  have hcont_fd : ContinuousAt (fderiv ℝ (localMap f₁ c)) (c.val p) :=
    hsm.continuousAt_fderiv (by simp)
  have hcont_f : ContinuousAt (localMap f₁ c) (c.val p) := hsm.continuousAt
  have hmem1 : c.val.target ∈ 𝓝 (c.val p) := c.val.open_target.mem_nhds hxt
  have hmem2 : {y | ‖fderiv ℝ (localMap f₁ c) y - fderiv ℝ (localMap f₁ c) (c.val p)‖ < α / 4} ∈
      𝓝 (c.val p) :=
    (hcont_fd.sub continuousAt_const).norm.eventually
      (gt_mem_nhds (by simpa using (by linarith : (0 : ℝ) < α / 4)))
  have hmem3 : {y | ‖localMap f₁ c y - localMap f₁ c (c.val p)‖ < 1 / 2} ∈ 𝓝 (c.val p) :=
    (hcont_f.sub continuousAt_const).norm.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem hmem1 (Filter.inter_mem hmem2 hmem3))
  let r := ρ / 3
  have hr : 0 < r := by positivity
  have hsub : closedBall (c.val p) (2 * r) ⊆ ball (c.val p) ρ :=
    closedBall_subset_ball (by unfold r; linarith)
  refine ⟨⟨c, c.val p, r, α, hr, hα,
    hsub.trans (fun y hy => (hball hy).1),
    hlow,
    fun y hy => ((hball (hsub hy)).2.1).le,
    fun y hy => ?_⟩,
    ⟨c.val p, mem_ball_self hr, c.val.left_inv hps⟩⟩
  have hclose : ‖f₁ (c.val.symm y) - f₁ p‖ < 1 / 2 := by
    have h := (hball (hsub hy)).2.2
    simpa [localMap, c.val.left_inv hps] using h
  have htri1 : ‖f₁ p‖ - ‖f₁ (c.val.symm y)‖ ≤ ‖f₁ (c.val.symm y) - f₁ p‖ := by
    rw [norm_sub_rev]; exact norm_sub_norm_le _ _
  have htri2 : ‖f₁ (c.val.symm y)‖ - ‖f₁ p‖ ≤ ‖f₁ (c.val.symm y) - f₁ p‖ :=
    norm_sub_norm_le _ _
  constructor <;> linarith [hp.1, hp.2]

private lemma geom_half_sum_lt (m : ℕ) :
    ∑ j : Fin m, (1 / 2 : ℝ) ^ (j.val + 2) < 1 / 2 := by
  have heq : ∑ j : Fin m, (1 / 2 : ℝ) ^ (j.val + 2) =
      ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 2) :=
    Fin.sum_univ_eq_sum_range (fun j => (1 / 2 : ℝ) ^ (j + 2)) m
  rw [heq]
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hclosed : ∀ k : ℕ, ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (j + 2) =
        1 / 2 - (1 / 2 : ℝ) ^ (k + 1) := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ihk =>
        rw [Finset.sum_range_succ, ihk]; ring
    rw [hclosed]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1 + 1) := by positivity
    linarith

private lemma opNorm_smulRight_le {L : R n →L[ℝ] ℝ} {v : R q} :
    ‖L.smulRight v‖ ≤ ‖L‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  simp only [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
  calc
    |L w| * ‖v‖ = ‖L w‖ * ‖v‖ := by rw [Real.norm_eq_abs]
    _ ≤ (‖L‖ * ‖w‖) * ‖v‖ := mul_le_mul_of_nonneg_right (L.le_opNorm w) (norm_nonneg v)
    _ = ‖L‖ * ‖v‖ * ‖w‖ := by ring

omit [Nonempty M] [SecondCountableTopology M] in
/-- **Easy Whitney Proper Embedding** (`2n + 1 ≤ q`):
every smooth proper immersion `f₁ : M^n → ℝ^q` with `2 * n + 1 ≤ q` can be perturbed within `1/2`
in `C⁰` to a smooth proper embedding `f : M^n ↪ ℝ^q`. -/
theorem exists_properEmbedding_of_proper_immersion (hq : 2 * n + 1 ≤ q)
    {f₁ : M → R q} (hf₁_imm : Immersion n f₁) (hf₁_prop : IsProperMap f₁) :
    ∃ f : M → R q, ProperEmbedding n f := by
  classical
  have hcont₁ : Continuous f₁ := smoothMap_continuous hf₁_imm.1
  -- Step 1: Cover compact annuli `A m` by finitely many `ImmBall`s and enumerate via `Nat.unpair`.
  let A : ℕ → Set M := fun m => {p : M | (m : ℝ) ≤ ‖f₁ p‖ ∧ ‖f₁ p‖ ≤ (m : ℝ) + 1}
  have hA_comp (m : ℕ) : IsCompact (A m) := by
    have hcl : IsClosed (A m) :=
      (isClosed_le continuous_const hcont₁.norm).inter
        (isClosed_le hcont₁.norm continuous_const)
    have hsub : A m ⊆ f₁ ⁻¹' closedBall 0 ((m : ℝ) + 1) := fun p hp => by
      simpa [mem_closedBall, dist_zero_right] using hp.2
    exact (hf₁_prop.isCompact_preimage (isCompact_closedBall 0 _)).of_isClosed_subset hcl hsub
  have hfin_cover (m : ℕ) : ∃ l : List (ImmBall n q M f₁ m),
      A m ⊆ ⋃ b ∈ l, b.chart.val.symm '' ball b.center b.rad := by
    choose b hb using fun p : A m => exists_immBall hf₁_imm m p.property
    have hopen (p : A m) : IsOpen ((b p).chart.val.symm '' ball (b p).center (b p).rad) :=
      (b p).chart.val.symm.isOpen_image_of_subset_source isOpen_ball
        ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [(b p).rad_pos]))).trans
          (b p).ball_in_target)
    have hcov : A m ⊆ ⋃ p : A m, (b p).chart.val.symm '' ball (b p).center (b p).rad :=
      fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hb ⟨p, hp⟩⟩
    obtain ⟨t, ht⟩ := (hA_comp m).elim_finite_subcover _ hopen hcov
    refine ⟨t.toList.map b, fun p hp => ?_⟩
    obtain ⟨p', hp', hpp'⟩ := mem_iUnion₂.mp (ht hp)
    exact mem_iUnion₂.mpr ⟨b p', List.mem_map.mpr ⟨p', Finset.mem_toList.mpr hp', rfl⟩, hpp'⟩
  choose L hL using hfin_cover
  -- Enumerate into a single countable sequence `B k : Option (Σ m, ImmBall n q M f₁ m)`.
  let B : ℕ → Option (Σ m : ℕ, ImmBall n q M f₁ m) := fun idx =>
    let p := Nat.unpair idx
    match (L p.1)[p.2]? with
    | some b => some ⟨p.1, b⟩
    | none => none
  let D : ℕ → Set M := fun idx =>
    match B idx with
    | some ⟨_, b⟩ => b.chart.val.symm '' closedBall b.center (2 * b.rad)
    | none => ∅
  let K : ℕ → Set M := fun idx =>
    match B idx with
    | some ⟨_, b⟩ => b.chart.val.symm '' closedBall b.center b.rad
    | none => ∅
  let Ssupp : ℕ → Set M := fun idx =>
    match B idx with
    | some ⟨_, b⟩ => b.chart.val.symm '' closedBall b.center ((3 / 2 : ℝ) * b.rad)
    | none => ∅
  have hK_sub_S (idx : ℕ) : K idx ⊆ Ssupp idx := by
    dsimp only [K, Ssupp]
    cases B idx with
    | none => exact empty_subset _
    | some sb =>
      exact image_mono (closedBall_subset_closedBall (by linarith [sb.2.rad_pos]))
  have hS_sub_D (idx : ℕ) : Ssupp idx ⊆ D idx := by
    dsimp only [Ssupp, D]
    cases B idx with
    | none => exact empty_subset _
    | some sb =>
      exact image_mono (closedBall_subset_closedBall (by linarith [sb.2.rad_pos]))
  have hK_sub_D (idx : ℕ) : K idx ⊆ D idx := (hK_sub_S idx).trans (hS_sub_D idx)
  have hD_comp (idx : ℕ) : IsCompact (D idx) := by
    dsimp only [D]
    cases B idx with
    | none => exact isCompact_empty
    | some sb =>
      exact (isCompact_closedBall sb.2.center (2 * sb.2.rad)).image_of_continuousOn
        (sb.2.chart.val.symm.continuousOn.mono sb.2.ball_in_target)
  have hS_comp (idx : ℕ) : IsCompact (Ssupp idx) := by
    dsimp only [Ssupp]
    cases B idx with
    | none => exact isCompact_empty
    | some sb =>
      have hsub : closedBall sb.2.center ((3 / 2 : ℝ) * sb.2.rad) ⊆ sb.2.chart.val.target :=
        (closedBall_subset_closedBall (by linarith [sb.2.rad_pos])).trans sb.2.ball_in_target
      exact (isCompact_closedBall sb.2.center _).image_of_continuousOn
        (sb.2.chart.val.symm.continuousOn.mono hsub)
  have hK_cover : ∀ p : M, ∃ idx : ℕ, p ∈ K idx := by
    intro p
    let m := Nat.floor ‖f₁ p‖
    have hpA : p ∈ A m := ⟨Nat.floor_le (norm_nonneg _), (Nat.lt_floor_add_one _).le⟩
    obtain ⟨b, hb_mem, y, hy, hpy⟩ := mem_iUnion₂.mp (hL m hpA)
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hb_mem
    refine ⟨Nat.pair m j, ?_⟩
    have hB : B (Nat.pair m j) = some ⟨m, b⟩ := by
      dsimp only [B]
      rw [Nat.unpair_pair]
      simp [List.getElem?_eq_getElem hj, hget]
    dsimp only [K]
    rw [hB]
    exact ⟨y, ball_subset_closedBall hy, hpy⟩
  have hD_lf : LocallyFinite D := by
    intro p
    let N : ℕ := Nat.floor ‖f₁ p‖ + 3
    let O : Set M := f₁ ⁻¹' ball (f₁ p) 1
    refine ⟨O, (isOpen_ball.preimage hcont₁).mem_nhds (mem_ball_self one_pos), ?_⟩
    let S : Finset ℕ := (Finset.range N).biUnion fun m =>
      (Finset.range (L m).length).image fun j => Nat.pair m j
    refine S.finite_toSet.subset fun idx hidx => ?_
    obtain ⟨p', hp'D, hp'O⟩ := hidx
    dsimp only [D, B] at hp'D
    cases hget : (L (Nat.unpair idx).1)[(Nat.unpair idx).2]? with
    | none => simp [hget] at hp'D
    | some b =>
      simp only [hget] at hp'D
      obtain ⟨y, hy, rfl⟩ := hp'D
      have hbnd := (b.annulus_bound y hy).1
      have hdist : ‖f₁ (b.chart.val.symm y) - f₁ p‖ < 1 := by
        simpa [O, mem_ball, dist_eq_norm] using hp'O
      have htri : ‖f₁ (b.chart.val.symm y)‖ - ‖f₁ p‖ ≤ ‖f₁ (b.chart.val.symm y) - f₁ p‖ :=
        norm_sub_norm_le _ _
      have hm_lt : (Nat.unpair idx).1 < N := by
        have hfl : ‖f₁ p‖ < (Nat.floor ‖f₁ p‖ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hreal : ((Nat.unpair idx).1 : ℝ) < (N : ℝ) := by
          simp only [N, Nat.cast_add, Nat.cast_ofNat]; linarith
        exact_mod_cast hreal
      have hj_lt : (Nat.unpair idx).2 < (L (Nat.unpair idx).1).length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
        cases hget
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨(Nat.unpair idx).1, Finset.mem_range.mpr hm_lt, Finset.mem_image.mpr ?_⟩
      exact ⟨(Nat.unpair idx).2, Finset.mem_range.mpr hj_lt, Nat.pair_unpair idx⟩
  -- Step 2: Smooth bumps `χ idx : M → ℝ` equal to `1` on `K idx` and `0` on `(Ssupp idx)ᶜ`.
  let bumpOf (m : ℕ) (b : ImmBall n q M f₁ m) : ContDiffBump b.center :=
    ⟨b.rad, (3 / 2 : ℝ) * b.rad, b.rad_pos, by linarith [b.rad_pos]⟩
  let χ : ℕ → M → ℝ := fun idx p =>
    match B idx with
    | none => 0
    | some ⟨m, b⟩ =>
      if p ∈ b.chart.val.source then (bumpOf m b) (b.chart.val p) else 0
  have hχ_bounds (idx : ℕ) (p : M) : 0 ≤ χ idx p ∧ χ idx p ≤ 1 := by
    dsimp only [χ]
    cases hB : B idx with
    | none => exact ⟨le_rfl, zero_le_one⟩
    | some sb =>
      dsimp only
      split_ifs
      · exact ⟨(bumpOf sb.1 sb.2).nonneg, (bumpOf sb.1 sb.2).le_one⟩
      · exact ⟨le_rfl, zero_le_one⟩
  have hχ_one (idx : ℕ) {p : M} (hp : p ∈ K idx) : χ idx p = 1 := by
    dsimp only [χ, K] at hp ⊢
    cases hB : B idx with
    | none => rw [hB] at hp; exact False.elim hp
    | some sb =>
      rw [hB] at hp
      obtain ⟨y, hy, rfl⟩ := hp
      have hy_t : y ∈ sb.2.chart.val.target :=
        (closedBall_subset_closedBall (by linarith [sb.2.rad_pos])).trans sb.2.ball_in_target hy
      have hsrc : sb.2.chart.val.symm y ∈ sb.2.chart.val.source := sb.2.chart.val.map_target hy_t
      simp only [hsrc, ↓reduceIte, sb.2.chart.val.right_inv hy_t]
      exact (bumpOf sb.1 sb.2).one_of_mem_closedBall hy
  have hχ_zero_outside (idx : ℕ) {p : M} (hp : p ∉ Ssupp idx) : χ idx p = 0 := by
    dsimp only [χ, Ssupp] at hp ⊢
    cases hB : B idx with
    | none => rfl
    | some sb =>
      rw [hB] at hp
      dsimp only
      split_ifs with hsrc
      · apply (bumpOf sb.1 sb.2).zero_of_le_dist
        by_contra hlt
        push Not at hlt
        apply hp
        exact ⟨sb.2.chart.val p, mem_closedBall.mpr hlt.le, sb.2.chart.val.left_inv hsrc⟩
      · rfl
  have hχ_zero_outside_D (idx : ℕ) {p : M} (hp : p ∉ D idx) : χ idx p = 0 :=
    hχ_zero_outside idx fun h => hp (hS_sub_D idx h)
  have hχ_sm (idx : ℕ) (c : Chart n M) : ContDiffOn ℝ ∞ (χ idx ∘ c.val.symm) c.val.target := by
    intro x hx
    by_cases hS : c.val.symm x ∈ Ssupp idx
    · dsimp only [Ssupp] at hS
      cases hB : B idx with
      | none => rw [hB] at hS; exact False.elim hS
      | some sb =>
        rw [hB] at hS
        obtain ⟨y, hy, hxy⟩ := hS
        have hy_t : y ∈ sb.2.chart.val.target :=
          (closedBall_subset_closedBall (by linarith [sb.2.rad_pos])).trans sb.2.ball_in_target hy
        have hsrc : c.val.symm x ∈ sb.2.chart.val.source := by
          rw [← hxy]; exact sb.2.chart.val.map_target hy_t
        have ho : x ∈ overlap c sb.2.chart := ⟨hx, hsrc⟩
        have heq : (χ idx ∘ c.val.symm) =ᶠ[𝓝 x]
            fun z => (bumpOf sb.1 sb.2) (changeCoord c sb.2.chart z) := by
          filter_upwards [(overlap_open c sb.2.chart).eventually_mem ho] with z hz
          have hzs : c.val.symm z ∈ sb.2.chart.val.source := hz.2
          simp only [Function.comp_apply, χ, hB, hzs, ↓reduceIte, changeCoord]
        have hcd : ContDiffAt ℝ ∞ (fun z => (bumpOf sb.1 sb.2) (changeCoord c sb.2.chart z)) x :=
          (bumpOf sb.1 sb.2).contDiff.contDiffAt.comp x (change_smooth ho)
        exact (hcd.congr_of_eventuallyEq heq).contDiffWithinAt
    · have hopen : IsOpen (Ssupp idx)ᶜ := (hS_comp idx).isClosed.isOpen_compl
      have hev : (χ idx ∘ c.val.symm) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(c.val.symm.continuousAt hx).eventually (hopen.mem_nhds hS)] with z hz
        exact hχ_zero_outside idx hz
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  -- Step 3: For each `k`, finitely many `i` have `D i ∩ D k` nonempty; compute derivative budget `ε k`.
  have htouch_fin (k : ℕ) : {i : ℕ | (D i ∩ D k).Nonempty}.Finite := by
    have hcover : ∀ p ∈ D k, ∃ U ∈ 𝓝 p, {i : ℕ | (D i ∩ U).Nonempty}.Finite := fun p _ => hD_lf p
    obtain ⟨t, _, ht_sub⟩ :=
      (hD_comp k).elim_nhds_subcover (fun p => Classical.choose (hD_lf p))
        (fun p _ => (Classical.choose_spec (hD_lf p)).1)
    have hsub : {i : ℕ | (D i ∩ D k).Nonempty} ⊆
        ⋃ p ∈ t, {i : ℕ | (D i ∩ Classical.choose (hD_lf p)).Nonempty} := by
      intro i ⟨q, hqi, hqk⟩
      obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.mp (ht_sub hqk)
      exact mem_iUnion₂.mpr ⟨p, hp, q, hqi, hqp⟩
    exact (t.finite_toSet.biUnion fun p _ => (Classical.choose_spec (hD_lf p)).2).subset hsub
  let touch (k : ℕ) : Finset ℕ := (htouch_fin k).toFinset
  have hmem_touch {k i : ℕ} : i ∈ touch k ↔ (D i ∩ D k).Nonempty :=
    Set.Finite.mem_toFinset _
  -- Uniform C¹ derivative bound `Mki k i` of `χ k` on `D i`.
  have hMki (k i : ℕ) : ∃ Mki : ℝ, 1 ≤ Mki ∧
      ∀ (m : ℕ) (bi : ImmBall n q M f₁ m), B i = some ⟨m, bi⟩ →
        ∀ y ∈ closedBall bi.center (2 * bi.rad),
          ‖fderiv ℝ (χ k ∘ bi.chart.val.symm) y‖ ≤ Mki := by
    cases hBi : B i with
    | none =>
      exact ⟨1, le_rfl, fun _ _ h => by simp at h⟩
    | some sb =>
      have hcont : ContinuousOn (fun y => ‖fderiv ℝ (χ k ∘ sb.2.chart.val.symm) y‖)
          (closedBall sb.2.center (2 * sb.2.rad)) := by
        intro y hy
        have hcd : ContDiffAt ℝ ∞ (χ k ∘ sb.2.chart.val.symm) y :=
          (hχ_sm k sb.2.chart).contDiffAt (sb.2.chart.val.open_target.mem_nhds (sb.2.ball_in_target hy))
        exact (hcd.continuousAt_fderiv (by simp)).norm.continuousWithinAt
      obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall sb.2.center (2 * sb.2.rad)).exists_bound_of_continuousOn hcont
      refine ⟨max C₀ 1, le_max_right _ _, fun m bi hbi y hy => ?_⟩
      have hpair : (⟨m, bi⟩ : Σ m, ImmBall n q M f₁ m) = sb := Option.some.inj hbi.symm
      cases hpair
      have hb := hC₀ y hy
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
      exact hb.trans (le_max_left _ _)
  choose Mki hMki_ge hMki_le using hMki
  -- Positive step radius `ε k` keeping C⁰ perturbation < 1/2 and every ball's C¹ error < α_i / 4.
  have hε_exists (k : ℕ) : ∃ εk : ℝ, 0 < εk ∧ εk ≤ (1 / 2 : ℝ) ^ (k + 2) ∧
      ∀ i ∈ touch k, ∀ (m : ℕ) (bi : ImmBall n q M f₁ m), B i = some ⟨m, bi⟩ →
        εk * Mki k i ≤ (bi.alpha / 4) * (1 / 2 : ℝ) ^ (k + 2) := by
    let term (i : ℕ) : ℝ :=
      match B i with
      | none => 1
      | some sb => (sb.2.alpha / 4) * (1 / 2 : ℝ) ^ (k + 2) / Mki k i
    have hterm_pos (i : ℕ) : 0 < term i := by
      dsimp only [term]
      cases B i with
      | none => exact one_pos
      | some sb =>
        have h1 : 0 < sb.2.alpha / 4 := by linarith [sb.2.alpha_pos]
        have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := by positivity
        have h3 : 0 < Mki k i := lt_of_lt_of_le one_pos (hMki_ge k i)
        positivity
    let εk : ℝ := (touch k).toList.foldr (fun i acc => min (term i) acc) ((1 / 2 : ℝ) ^ (k + 2))
    have hfold_pos : ∀ l : List ℕ, 0 < l.foldr (fun i acc => min (term i) acc) ((1 / 2 : ℝ) ^ (k + 2)) := by
      intro l; induction l with
      | nil => exact pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 2)
      | cons a as ih => exact lt_min (hterm_pos a) ih
    have hfold_base : ∀ l : List ℕ,
        l.foldr (fun i acc => min (term i) acc) ((1 / 2 : ℝ) ^ (k + 2)) ≤ (1 / 2 : ℝ) ^ (k + 2) := by
      intro l; induction l with
      | nil => exact le_rfl
      | cons a as ih => exact (min_le_right _ _).trans ih
    have hfold_mem : ∀ (l : List ℕ) (i : ℕ), i ∈ l →
        l.foldr (fun j acc => min (term j) acc) ((1 / 2 : ℝ) ^ (k + 2)) ≤ term i := by
      intro l i hi
      induction l with
      | nil => cases hi
      | cons a as ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hmem)
    refine ⟨εk, hfold_pos _, hfold_base _, fun i hi m bi hbi => ?_⟩
    have hle : εk ≤ term i := hfold_mem _ i (Finset.mem_toList.mpr hi)
    dsimp only [term] at hle
    rw [hbi] at hle
    have hMpos : 0 < Mki k i := lt_of_lt_of_le one_pos (hMki_ge k i)
    exact (le_div_iff₀ hMpos).mp hle
  choose ε hε_pos hε_half hε_deriv using hε_exists
  -- Helper: any finite prefix `v : Fin m → R q` with `‖v j‖ < ε j` yields a smooth map `g_v`
  -- that is an immersion AND injective on every ball `D i`.
  let partialMapOf {m : ℕ} (v : Fin m → R q) : M → R q :=
    fun p => f₁ p + ∑ j : Fin m, χ j.val p • v j
  have hpartial_sm {m : ℕ} (v : Fin m → R q) : SmoothMap n (partialMapOf v) := by
    intro c
    have heq : localMap (partialMapOf v) c =
        fun x => localMap f₁ c x + ∑ j : Fin m, (χ j.val ∘ c.val.symm) x • v j := by
      funext x; rfl
    rw [heq]
    exact (hf₁_imm.1 c).add (ContDiffOn.sum fun j _ => (hχ_sm j.val c).smul contDiffOn_const)
  have hpartial_ball {m : ℕ} {v : Fin m → R q} (hv : ∀ j : Fin m, ‖v j‖ < ε j.val)
      (i : ℕ) (mi : ℕ) (bi : ImmBall n q M f₁ mi) (hbi : B i = some ⟨mi, bi⟩) :
      Set.InjOn (localMap (partialMapOf v) bi.chart) (closedBall bi.center (2 * bi.rad)) ∧
      ∀ y ∈ closedBall bi.center (2 * bi.rad),
        Function.Injective (fderiv ℝ (localMap (partialMapOf v) bi.chart) y) := by
    refine ball_injective_and_immersion bi.rad_pos bi.alpha_pos bi.low_bound
      (fun y hy => patch_of_map (hpartial_sm v) bi.chart ⟨y, bi.ball_in_target hy⟩)
      bi.osc_bound fun y hy => ?_
    have hy_t : y ∈ bi.chart.val.target := bi.ball_in_target hy
    have hsm_f1 : DifferentiableAt ℝ (localMap f₁ bi.chart) y :=
      (patch_of_map hf₁_imm.1 bi.chart ⟨y, hy_t⟩).differentiableAt (by simp)
    have hsm_term (j : Fin m) :
        HasFDerivAt (fun x => (χ j.val ∘ bi.chart.val.symm) x • v j)
          ((fderiv ℝ (χ j.val ∘ bi.chart.val.symm) y).smulRight (v j)) y := by
      have hd : HasFDerivAt (χ j.val ∘ bi.chart.val.symm)
          (fderiv ℝ (χ j.val ∘ bi.chart.val.symm) y) y :=
        (((hχ_sm j.val bi.chart).contDiffAt (bi.chart.val.open_target.mem_nhds hy_t)).differentiableAt
          (by simp)).hasFDerivAt
      exact hd.smul_const (v j)
    have hfd_sum : fderiv ℝ (localMap (partialMapOf v) bi.chart) y -
        fderiv ℝ (localMap f₁ bi.chart) y =
        ∑ j : Fin m, (fderiv ℝ (χ j.val ∘ bi.chart.val.symm) y).smulRight (v j) := by
      have hfd_eq : fderiv ℝ (localMap (partialMapOf v) bi.chart) y =
          fderiv ℝ (localMap f₁ bi.chart) y +
          ∑ j : Fin m, (fderiv ℝ (χ j.val ∘ bi.chart.val.symm) y).smulRight (v j) := by
        have hhas : HasFDerivAt (localMap (partialMapOf v) bi.chart)
            (fderiv ℝ (localMap f₁ bi.chart) y +
             ∑ j : Fin m, (fderiv ℝ (χ j.val ∘ bi.chart.val.symm) y).smulRight (v j)) y := by
          have heq : localMap (partialMapOf v) bi.chart =
              fun x => localMap f₁ bi.chart x + ∑ j : Fin m, (χ j.val ∘ bi.chart.val.symm) x • v j := rfl
          rw [heq]
          exact hsm_f1.hasFDerivAt.add (HasFDerivAt.fun_sum fun j _ => hsm_term j)
        exact hhas.fderiv
      rw [hfd_eq, add_sub_cancel_left]
    rw [hfd_sum]
    calc
      ‖∑ j : Fin m, (fderiv ℝ (χ j.val ∘ bi.chart.val.symm) y).smulRight (v j)‖
        ≤ ∑ j : Fin m, ‖(fderiv ℝ (χ j.val ∘ bi.chart.val.symm) y).smulRight (v j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : Fin m, (bi.alpha / 4) * (1 / 2 : ℝ) ^ (j.val + 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hti : i ∈ touch j.val
          · calc
              ‖(fderiv ℝ (χ j.val ∘ bi.chart.val.symm) y).smulRight (v j)‖
                ≤ ‖fderiv ℝ (χ j.val ∘ bi.chart.val.symm) y‖ * ‖v j‖ := opNorm_smulRight_le
              _ ≤ Mki j.val i * ε j.val :=
                  mul_le_mul (hMki_le j.val i mi bi hbi y hy) (hv j).le (norm_nonneg _)
                    (le_trans zero_le_one (hMki_ge j.val i))
              _ = ε j.val * Mki j.val i := mul_comm _ _
              _ ≤ (bi.alpha / 4) * (1 / 2 : ℝ) ^ (j.val + 2) :=
                  hε_deriv j.val i hti mi bi hbi
          · -- `D i ∩ D j = ∅`, so `bi.chart.symm y ∈ D i ⊆ (Ssupp j)ᶜ` (open), hence `fderiv = 0`.
            have hnotS : bi.chart.val.symm y ∉ Ssupp j.val := by
              intro hmemS
              apply hti
              rw [hmem_touch]
              refine ⟨bi.chart.val.symm y, ?_, hS_sub_D j.val hmemS⟩
              dsimp only [D]; rw [hbi]; exact ⟨y, hy, rfl⟩
            have hopen : IsOpen (Ssupp j.val)ᶜ := (hS_comp j.val).isClosed.isOpen_compl
            have hev : (χ j.val ∘ bi.chart.val.symm) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
              filter_upwards [(bi.chart.val.symm.continuousAt hy_t).eventually (hopen.mem_nhds hnotS)]
                with z hz
              exact hχ_zero_outside j.val hz
            have hfd0 : fderiv ℝ (χ j.val ∘ bi.chart.val.symm) y = 0 := by
              rw [hev.fderiv_eq, fderiv_const_apply]
            rw [hfd0]
            have hsr0 : ((0 : R n →L[ℝ] ℝ).smulRight (v j)) = 0 := by ext w; simp
            rw [hsr0, norm_zero]
            have : 0 < bi.alpha / 4 := by linarith [bi.alpha_pos]
            positivity
      _ = (bi.alpha / 4) * ∑ j : Fin m, (1 / 2 : ℝ) ^ (j.val + 2) := (Finset.mul_sum _ _ _).symm
      _ < (bi.alpha / 4) * (1 / 2) :=
          mul_lt_mul_of_pos_left (geom_half_sum_lt m) (by linarith [bi.alpha_pos])
      _ < bi.alpha / 4 := by linarith [bi.alpha_pos]
  have hpartial_inj_D {m : ℕ} {v : Fin m → R q} (hv : ∀ j : Fin m, ‖v j‖ < ε j.val)
      (i : ℕ) : Set.InjOn (partialMapOf v) (D i) := by
    dsimp only [D]
    cases hBi : B i with
    | none => exact Set.injOn_empty _
    | some sb =>
      rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ heq
      have hinj := (hpartial_ball hv i sb.1 sb.2 hBi).1
      have hy_eq : y₁ = y₂ := hinj hy₁ hy₂ heq
      rw [hy_eq]
  -- Step 4: One inductive step `m → m + 1` choosing `v_m ∈ ball 0 (ε m)` avoiding the `2n`-dim secant set.
  have hstep : ∀ (m : ℕ) (vPrev : Fin m → R q),
      (∀ j : Fin m, ‖vPrev j‖ < ε j.val) →
      Set.InjOn (partialMapOf vPrev) (⋃ j : Fin m, K j.val) →
      ∃ vm : R q, ‖vm‖ < ε m ∧
        Set.InjOn (partialMapOf (Fin.snoc (α := fun _ => R q) vPrev vm)) (⋃ j : Fin (m + 1), K j.val) := by
    intro m vPrev hvPrev hinjPrev
    let g := partialMapOf vPrev
    have hg_sm : SmoothMap n g := hpartial_sm vPrev
    -- Define the bad set in `R q` from pairs `(x, y) ∈ K i × K j` (`i, j ≤ m`) with `χ m x ≠ χ m y`.
    let badPair (i j : Fin (m + 1)) : Set (R q) :=
      match B i.val, B j.val with
      | some sbi, some sbj =>
        let O : Set (R n × R n) :=
          {z | z.1 ∈ sbi.2.chart.val.target ∧ z.2 ∈ sbj.2.chart.val.target ∧
            χ m (sbi.2.chart.val.symm z.1) ≠ χ m (sbj.2.chart.val.symm z.2)}
        let Φ : R n × R n → R q := fun z =>
          (χ m (sbj.2.chart.val.symm z.2) - χ m (sbi.2.chart.val.symm z.1))⁻¹ •
            (g (sbi.2.chart.val.symm z.1) - g (sbj.2.chart.val.symm z.2))
        Φ '' O
      | _, _ => ∅
    have hbadPair_dim (i j : Fin (m + 1)) : dimH (badPair i j) ≤ (2 * n : ℕ) := by
      dsimp only [badPair]
      cases hBi : B i.val with
      | none => simp
      | some sbi =>
        cases hBj : B j.val with
        | none => simp
        | some sbj =>
          let O : Set (R n × R n) :=
            {z | z.1 ∈ sbi.2.chart.val.target ∧ z.2 ∈ sbj.2.chart.val.target ∧
              χ m (sbi.2.chart.val.symm z.1) ≠ χ m (sbj.2.chart.val.symm z.2)}
          let Φ : R n × R n → R q := fun z =>
            (χ m (sbj.2.chart.val.symm z.2) - χ m (sbi.2.chart.val.symm z.1))⁻¹ •
              (g (sbi.2.chart.val.symm z.1) - g (sbj.2.chart.val.symm z.2))
          have hdiff : DifferentiableOn ℝ Φ O := by
            intro z hz
            have h1 : DifferentiableAt ℝ (fun w : R n × R n => χ m (sbi.2.chart.val.symm w.1)) z :=
              (((hχ_sm m sbi.2.chart).contDiffAt (sbi.2.chart.val.open_target.mem_nhds hz.1)).differentiableAt
                (by simp)).comp z differentiableAt_fst
            have h2 : DifferentiableAt ℝ (fun w : R n × R n => χ m (sbj.2.chart.val.symm w.2)) z :=
              (((hχ_sm m sbj.2.chart).contDiffAt (sbj.2.chart.val.open_target.mem_nhds hz.2.1)).differentiableAt
                (by simp)).comp z differentiableAt_snd
            have h3 : DifferentiableAt ℝ (fun w : R n × R n => g (sbi.2.chart.val.symm w.1)) z :=
              ((patch_of_map hg_sm sbi.2.chart ⟨z.1, hz.1⟩).differentiableAt (by simp)).comp z
                differentiableAt_fst
            have h4 : DifferentiableAt ℝ (fun w : R n × R n => g (sbj.2.chart.val.symm w.2)) z :=
              ((patch_of_map hg_sm sbj.2.chart ⟨z.2, hz.2.1⟩).differentiableAt (by simp)).comp z
                differentiableAt_snd
            have hne : χ m (sbj.2.chart.val.symm z.2) - χ m (sbi.2.chart.val.symm z.1) ≠ 0 :=
              sub_ne_zero.mpr (Ne.symm hz.2.2)
            exact (((h2.sub h1).inv hne).smul (h3.sub h4)).differentiableWithinAt
          refine hdiff.dimH_image_le.trans ((dimH_mono (subset_univ O)).trans ?_)
          rw [Real.dimH_univ_eq_finrank, finrank_prod, finrank_pi, Fintype.card_fin]
          have : n + n = 2 * n := by omega
          rw [this]
    let Bad : Set (R q) := ⋃ i : Fin (m + 1), ⋃ j : Fin (m + 1), badPair i j
    have hBad_dim : dimH Bad < (finrank ℝ (R q) : ENNReal) := by
      rw [dimH_iUnion]
      refine lt_of_le_of_lt (b := ((2 * n : ℕ) : ENNReal)) ?_ ?_
      · refine iSup_le fun i => ?_
        rw [dimH_iUnion]
        exact iSup_le fun j => hbadPair_dim i j
      · rw [finrank_pi, Fintype.card_fin]
        exact Nat.cast_lt.mpr (by omega)
    have hdense : Dense Badᶜ := dense_compl_of_dimH_lt_finrank hBad_dim
    obtain ⟨vm, hvm_ball, hvm_notBad⟩ :=
      hdense.inter_open_nonempty (ball (0 : R q) (ε m)) isOpen_ball ⟨0, mem_ball_self (hε_pos m)⟩
    have hvm_norm : ‖vm‖ < ε m := by simpa [mem_ball, dist_zero_right] using hvm_ball
    refine ⟨vm, hvm_norm, ?_⟩
    -- Prove injectivity of `partialMapOf (Fin.snoc vPrev vm)` on `⋃ j : Fin (m + 1), K j.val`.
    have hsnoc_eq (p : M) : partialMapOf (Fin.snoc (α := fun _ => R q) vPrev vm) p = g p + χ m p • vm := by
      dsimp only [partialMapOf, g]
      rw [Fin.sum_univ_castSucc, Fin.snoc_last]
      have hsum : ∑ j : Fin m, χ j.castSucc.val p • Fin.snoc (α := fun _ => R q) vPrev vm j.castSucc =
          ∑ j : Fin m, χ j.val p • vPrev j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fin.snoc_castSucc]; rfl
      rw [hsum, Fin.val_last, add_assoc]
    intro x hx y hy heq
    by_contra hxy
    rw [hsnoc_eq x, hsnoc_eq y] at heq
    by_cases hχeq : χ m x = χ m y
    · -- Same bump value: then `g x = g y`!
      have hgeq : g x = g y := by
        rw [hχeq] at heq
        exact add_right_cancel heq
      obtain ⟨ix, hix⟩ := mem_iUnion.mp hx
      obtain ⟨iy, hiy⟩ := mem_iUnion.mp hy
      by_cases hx_last : ix = Fin.last m
      · subst hx_last
        have hχx : χ m x = 1 := hχ_one m hix
        have hχy : χ m y = 1 := hχeq.symm.trans hχx
        have hyD : y ∈ D m := by
          by_contra hnotD
          have h0 := hχ_zero_outside_D m hnotD
          linarith
        exact hxy (hpartial_inj_D hvPrev m (hK_sub_D m hix) hyD hgeq)
      · by_cases hy_last : iy = Fin.last m
        · subst hy_last
          have hχy : χ m y = 1 := hχ_one m hiy
          have hχx : χ m x = 1 := hχeq.trans hχy
          have hxD : x ∈ D m := by
            by_contra hnotD
            have h0 := hχ_zero_outside_D m hnotD
            linarith
          exact hxy (hpartial_inj_D hvPrev m hxD (hK_sub_D m hiy) hgeq)
        · have hix_lt : ix.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp ix.isLt) fun h =>
            hx_last (Fin.ext h)
          have hiy_lt : iy.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp iy.isLt) fun h =>
            hy_last (Fin.ext h)
          have hx_prev : x ∈ ⋃ j : Fin m, K j.val := mem_iUnion.mpr ⟨⟨ix.val, hix_lt⟩, hix⟩
          have hy_prev : y ∈ ⋃ j : Fin m, K j.val := mem_iUnion.mpr ⟨⟨iy.val, hiy_lt⟩, hiy⟩
          exact hxy (hinjPrev hx_prev hy_prev hgeq)
    · -- Different bump values: `vm ∈ Bad`, contradiction!
      apply hvm_notBad
      obtain ⟨ix, hix⟩ := mem_iUnion.mp hx
      obtain ⟨iy, hiy⟩ := mem_iUnion.mp hy
      refine mem_iUnion.mpr ⟨ix, mem_iUnion.mpr ⟨iy, ?_⟩⟩
      dsimp only [K] at hix hiy
      dsimp only [badPair]
      cases hBx : B ix.val with
      | none => rw [hBx] at hix; exact False.elim hix
      | some sbx =>
        cases hBy : B iy.val with
        | none => rw [hBy] at hiy; exact False.elim hiy
        | some sby =>
          rw [hBx] at hix; rw [hBy] at hiy
          obtain ⟨ux, hux, rfl⟩ := hix
          obtain ⟨uy, huy, rfl⟩ := hiy
          have hux_t : ux ∈ sbx.2.chart.val.target :=
            (closedBall_subset_closedBall (by linarith [sbx.2.rad_pos])).trans sbx.2.ball_in_target hux
          have huy_t : uy ∈ sby.2.chart.val.target :=
            (closedBall_subset_closedBall (by linarith [sby.2.rad_pos])).trans sby.2.ball_in_target huy
          refine ⟨(ux, uy), ⟨hux_t, huy_t, hχeq⟩, ?_⟩
          have hne : χ m (sby.2.chart.val.symm uy) - χ m (sbx.2.chart.val.symm ux) ≠ 0 :=
            sub_ne_zero.mpr (Ne.symm hχeq)
          have hdiff : g (sbx.2.chart.val.symm ux) - g (sby.2.chart.val.symm uy) =
              (χ m (sby.2.chart.val.symm uy) - χ m (sbx.2.chart.val.symm ux)) • vm := by
            rw [sub_smul]
            have hsub := congrArg (fun z => z - g (sby.2.chart.val.symm uy) -
                χ m (sbx.2.chart.val.symm ux) • vm) heq
            simpa only [add_sub_cancel_right, add_sub_cancel_left] using
              (by
                calc
                  g (sbx.2.chart.val.symm ux) - g (sby.2.chart.val.symm uy)
                    = (g (sbx.2.chart.val.symm ux) + χ m (sbx.2.chart.val.symm ux) • vm) -
                        g (sby.2.chart.val.symm uy) - χ m (sbx.2.chart.val.symm ux) • vm := by abel
                  _ = (g (sby.2.chart.val.symm uy) + χ m (sby.2.chart.val.symm uy) • vm) -
                        g (sby.2.chart.val.symm uy) - χ m (sbx.2.chart.val.symm ux) • vm := by rw [heq]
                  _ = χ m (sby.2.chart.val.symm uy) • vm - χ m (sbx.2.chart.val.symm ux) • vm := by abel)
          dsimp only
          rw [hdiff, inv_smul_smul₀ hne]
  -- Step 5: Build the coherent sequence `vs m : Fin m → R q` by recursion on `m`.
  let State (m : ℕ) :=
    { v : Fin m → R q //
      (∀ j : Fin m, ‖v j‖ < ε j.val) ∧
      Set.InjOn (partialMapOf v) (⋃ j : Fin m, K j.val) }
  let vs : ∀ m : ℕ, State m := fun m =>
    Nat.rec
      ⟨Fin.elim0, fun j => j.elim0, by
        have : (⋃ j : Fin 0, K j.val) = ∅ := by simp
        rw [this]; exact Set.injOn_empty _⟩
      (fun k st =>
        let vm := Classical.choose (hstep k st.val st.property.1 st.property.2)
        let hvm := Classical.choose_spec (hstep k st.val st.property.1 st.property.2)
        ⟨Fin.snoc (α := fun _ => R q) st.val vm,
          fun j => by
            refine Fin.lastCases ?_ (fun j' => ?_) j
            · simpa using hvm.1
            · simpa using st.property.1 j',
          hvm.2⟩)
      m
  have hvs_cohere : ∀ (m : ℕ) (j : Fin m), (vs (m + 1)).val j.castSucc = (vs m).val j := by
    intro m j
    change Fin.snoc (α := fun _ => R q) (vs m).val _ j.castSucc = (vs m).val j
    exact Fin.snoc_castSucc _ _ _
  have hvs_eq : ∀ (m₁ m₂ : ℕ) (k : ℕ) (h₁ : k < m₁) (h₂ : k < m₂),
      (vs m₁).val ⟨k, h₁⟩ = (vs m₂).val ⟨k, h₂⟩ := by
    have hle : ∀ (a b : ℕ) (hab : a ≤ b) (k : ℕ) (ha : k < a),
        (vs b).val ⟨k, lt_of_lt_of_le ha hab⟩ = (vs a).val ⟨k, ha⟩ := by
      intro a b hab
      induction hab with
      | refl => intro k ha; rfl
      | @step b' hab' ih =>
        intro k ha
        have h1 := hvs_cohere b' ⟨k, lt_of_lt_of_le ha hab'⟩
        exact h1.trans (ih k ha)
    intro m₁ m₂ k h₁ h₂
    rcases le_total m₁ m₂ with h12 | h21
    · exact (hle m₁ m₂ h12 k h₁).symm
    · exact hle m₂ m₁ h21 k h₂
  let vSeq : ℕ → R q := fun k => (vs (k + 1)).val (Fin.last k)
  have hvSeq_eq (m : ℕ) (j : Fin m) : (vs m).val j = vSeq j.val :=
    hvs_eq m (j.val + 1) j.val j.isLt (Nat.lt_succ_self _)
  -- Step 6: Define the locally finite global map `f p = f₁ p + ∑' k, χ k p • vSeq k`.
  let f : M → R q := fun p => f₁ p + ∑' k : ℕ, χ k p • vSeq k
  have hf_local_eq (p : M) :
      ∃ U ∈ 𝓝 p, ∃ N : ℕ, ∀ q' ∈ U, f q' = partialMapOf (vs N).val q' := by
    obtain ⟨U, hU, hfin⟩ := hD_lf p
    let S : Finset ℕ := hfin.toFinset
    let N : ℕ := S.sup id + 1
    refine ⟨U, hU, N, fun q' hq' => ?_⟩
    dsimp only [f, partialMapOf]
    congr 1
    have hsupp : Function.support (fun k : ℕ => χ k q' • vSeq k) ⊆ Finset.range N := by
      intro k hk
      rw [Function.mem_support] at hk
      have hq'D : q' ∈ D k := by
        by_contra hnotD
        exact hk (by rw [hχ_zero_outside_D k hnotD, zero_smul])
      have hkS : k ∈ S := (Set.Finite.mem_toFinset hfin).mpr ⟨q', hq'D, hq'⟩
      have hkle : k ≤ S.sup id := Finset.le_sup (f := id) hkS
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
    rw [tsum_eq_sum (s := Finset.range N) fun k hk => by
      by_contra hne
      exact hk (hsupp (Function.mem_support.mpr hne))]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hvSeq_eq N j]
  -- Smoothness & immersion from local equality with `partialMapOf (vs N).val`.
  have hf_sm : SmoothMap n f := by
    intro c x hx
    obtain ⟨U, hU, N, heq⟩ := hf_local_eq (c.val.symm x)
    have hev : localMap f c =ᶠ[𝓝 x] localMap (partialMapOf (vs N).val) c := by
      filter_upwards [(c.val.symm.continuousAt hx).eventually hU] with y hy
      exact heq (c.val.symm y) hy
    exact ((patch_of_map (hpartial_sm (vs N).val) c ⟨x, hx⟩).congr_of_eventuallyEq hev).contDiffWithinAt
  have hf_imm : Immersion n f := by
    refine ⟨hf_sm, fun c x hx => ?_⟩
    let p := c.val.symm x
    obtain ⟨U, hU, N, heq⟩ := hf_local_eq p
    obtain ⟨i, hiK⟩ := hK_cover p
    have hpD : p ∈ D i := hK_sub_D i hiK
    dsimp only [D] at hpD
    cases hBi : B i with
    | none => rw [hBi] at hpD; exact False.elim hpD
    | some sb =>
      rw [hBi] at hpD
      obtain ⟨y, hy, hpy⟩ := hpD
      have hfd_local : fderiv ℝ (localMap f c) x =
          fderiv ℝ (localMap (partialMapOf (vs N).val) c) x := by
        have hev : localMap f c =ᶠ[𝓝 x] localMap (partialMapOf (vs N).val) c := by
          filter_upwards [(c.val.symm.continuousAt hx).eventually hU] with z hz
          exact heq (c.val.symm z) hz
        exact hev.fderiv_eq
      rw [hfd_local]
      have ho : x ∈ overlap c sb.2.chart := ⟨hx, by
        change p ∈ sb.2.chart.val.source
        rw [← hpy]; exact sb.2.chart.val.map_target (sb.2.ball_in_target hy)⟩
      have hch : changeCoord c sb.2.chart x = y := by
        change sb.2.chart.val p = y
        rw [← hpy, sb.2.chart.val.right_inv (sb.2.ball_in_target hy)]
      rw [deriv_change ho (hpartial_sm (vs N).val), hch]
      exact ((hpartial_ball (vs N).property.1 i sb.1 sb.2 hBi).2 y hy).comp (change_injective ho)
  -- Injectivity: for any `x ≠ y`, take `N` larger than all active indices at `x` and `y`.
  have hf_inj : Function.Injective f := by
    intro x y hxy
    obtain ⟨Ux, hUx, Nx, hfx⟩ := hf_local_eq x
    obtain ⟨Uy, hUy, Ny, hfy⟩ := hf_local_eq y
    obtain ⟨ix, hix⟩ := hK_cover x
    obtain ⟨iy, hiy⟩ := hK_cover y
    -- Better: take `N` greater than `ix`, `iy`, and all `k` with `x ∈ D k` or `y ∈ D k`.
    have hfin_x : {k : ℕ | x ∈ D k}.Finite := by
      obtain ⟨V, hV, hVf⟩ := hD_lf x
      exact hVf.subset fun k hk => ⟨x, hk, mem_of_mem_nhds hV⟩
    have hfin_y : {k : ℕ | y ∈ D k}.Finite := by
      obtain ⟨V, hV, hVf⟩ := hD_lf y
      exact hVf.subset fun k hk => ⟨y, hk, mem_of_mem_nhds hV⟩
    let N : ℕ := max (max ix iy) (max (hfin_x.toFinset.sup id) (hfin_y.toFinset.sup id)) + 1
    have hf_eq_N (z : M) (hfin_z : {k : ℕ | z ∈ D k}.Finite)
        (hN_z : ∀ k ∈ hfin_z.toFinset, k < N) :
        f z = partialMapOf (vs N).val z := by
      dsimp only [f, partialMapOf]
      congr 1
      have hsupp : Function.support (fun k : ℕ => χ k z • vSeq k) ⊆ Finset.range N := by
        intro k hk
        rw [Function.mem_support] at hk
        have hzD : z ∈ D k := by
          by_contra hnotD
          exact hk (by rw [hχ_zero_outside_D k hnotD, zero_smul])
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hN_z k ((Set.Finite.mem_toFinset hfin_z).mpr hzD)))
      rw [tsum_eq_sum (s := Finset.range N) fun k hk => by
        by_contra hne
        exact hk (hsupp (Function.mem_support.mpr hne))]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hvSeq_eq N j]
    have hNx_le : ∀ k ∈ hfin_x.toFinset, k < N := fun k hk => by
      have : k ≤ hfin_x.toFinset.sup id := Finset.le_sup (f := id) hk
      omega
    have hNy_le : ∀ k ∈ hfin_y.toFinset, k < N := fun k hk => by
      have : k ≤ hfin_y.toFinset.sup id := Finset.le_sup (f := id) hk
      omega
    have hx_eq : f x = partialMapOf (vs N).val x := hf_eq_N x hfin_x hNx_le
    have hy_eq : f y = partialMapOf (vs N).val y := hf_eq_N y hfin_y hNy_le
    rw [hx_eq, hy_eq] at hxy
    have hx_in : x ∈ ⋃ j : Fin N, K j.val := mem_iUnion.mpr ⟨⟨ix, by omega⟩, hix⟩
    have hy_in : y ∈ ⋃ j : Fin N, K j.val := mem_iUnion.mpr ⟨⟨iy, by omega⟩, hiy⟩
    exact (vs N).property.2 hx_in hy_in hxy
  -- Properness: `‖f p - f₁ p‖ < 1/2` everywhere!
  have hf_close (p : M) : ‖f p - f₁ p‖ < 1 / 2 := by
    obtain ⟨U, hU, N, hfp⟩ := hf_local_eq p
    rw [hfp p (mem_of_mem_nhds hU)]
    dsimp only [partialMapOf]
    rw [add_sub_cancel_left]
    calc
      ‖∑ j : Fin N, χ j.val p • (vs N).val j‖
        ≤ ∑ j : Fin N, ‖χ j.val p • (vs N).val j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin N, (1 / 2 : ℝ) ^ (j.val + 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (hχ_bounds j.val p).1]
          calc
            χ j.val p * ‖(vs N).val j‖ ≤ 1 * ε j.val :=
              mul_le_mul (hχ_bounds j.val p).2 ((vs N).property.1 j).le (norm_nonneg _) zero_le_one
            _ = ε j.val := one_mul _
            _ ≤ (1 / 2 : ℝ) ^ (j.val + 2) := hε_half j.val
      _ < 1 / 2 := geom_half_sum_lt N
  have hf_cont : Continuous f := smoothMap_continuous hf_sm
  have hf_prop : IsProperMap f := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hf_cont, fun K_c hKc => ?_⟩
    obtain ⟨radK, hradK⟩ := hKc.isBounded.subset_closedBall (0 : R q)
    have hsub : f ⁻¹' K_c ⊆ f₁ ⁻¹' closedBall (0 : R q) (radK + 1) := by
      intro p hp
      have hfp : ‖f p‖ ≤ radK := by simpa [mem_closedBall, dist_zero_right] using hradK hp
      have htri : ‖f₁ p‖ ≤ ‖f p - f₁ p‖ + ‖f p‖ := by
        have := norm_add_le (f₁ p - f p) (f p)
        rw [sub_add_cancel, norm_sub_rev] at this
        exact this
      simpa [mem_closedBall, dist_zero_right] using (by linarith [hf_close p] : ‖f₁ p‖ ≤ radK + 1)
    exact (hf₁_prop.isCompact_preimage (isCompact_closedBall 0 (radK + 1))).of_isClosed_subset
      (hKc.isClosed.preimage hf_cont) hsub
  exact ⟨f, hf_imm, hf_inj, hf_prop⟩

/-- For every `n ≥ 3` and every `q > s_n`, we have `2n + 1 ≤ s_n + 1 ≤ q`, hence EVERY
smooth `n`-manifold admits a smooth proper embedding into `ℝ^q`. -/
theorem exists_properEmbedding_of_slots_lt (hn : 3 ≤ n) (hq : slots n < q) :
    ∃ f : M → R q, ProperEmbedding n f := by
  have h2n : 2 * n + 1 ≤ q := by
    unfold slots at hq
    have : 2 * n ≤ n * (n + 1) / 2 := by
      have hmul : 4 * n ≤ n * (n + 1) := by nlinarith
      omega
    omega
  obtain ⟨f₁, hf₁_imm, hf₁_prop⟩ := exists_proper_immersion_of_slots_lt (n := n) (M := M) (by omega) hq
  exact exists_properEmbedding_of_proper_immersion h2n hf₁_imm hf₁_prop

end EasyWhitney

/-! ### 3. Unconditional Global Algebraic Embeddings (`n ≥ 3`) and 4D Spacetimes (`ℝ^{11, 11}`) -/

/-- **Unconditional global algebraic embedding for all `n ≥ 3` and `q > s_n`** (eliminating the
`ProperEmbedding` hypothesis from `global_algebraic_embedding`): EVERY smooth `n`-manifold `M`
(`n ≥ 3`) admits a fixed proper smooth embedding `f : M ↪ ℝ^q` and linear right inverse `inv`
such that EVERY smooth symmetric 2-tensor `g` on `M` is realized by the proper smooth isometric
embedding `F(g) = (f + inv (g - Φ(f)), inv (g - Φ(f))) : M ↪ ℝ^{q, q}`. -/
theorem global_algebraic_embedding_unconditional (n q : ℕ) (hn : 3 ≤ n) (hq : slots n < q)
    (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M] :
    ∃ (f : M → R q) (inv : Tensors n M → (M → R q)),
      ProperEmbedding n f ∧
      ∀ g : Tensors n M, SmoothTensor g →
        let F := splitAnsatz f (inv (g - metric f))
        ProperEmbedding n F ∧ same (metricSig (splitSig q) F) g := by
  obtain ⟨f₀, hf₀⟩ := exists_properEmbedding_of_slots_lt (n := n) (q := q) (M := M) hn hq
  obtain ⟨_, _, inv, _, hprop_ex⟩ := global_algebraic_embedding n q (by omega) hq M
  obtain ⟨f, _, hf_prop, hsolve⟩ := hprop_ex f₀ hf₀
  exact ⟨f, inv f, hf_prop, hsolve⟩

/-- **Unconditional 4D spacetime algebraic embedding into `ℝ^{11, 11}`** (eliminating the
`∃ f₀, ProperEmbedding 4 f₀` hypothesis from `spacetime_4d_algebraic_embedding`): EVERY smooth
4-manifold `M` admits a fixed proper smooth embedding `f : M ↪ ℝ^{11}` and linear right inverse
`inv` realizing EVERY smooth 4D Lorentzian spacetime metric `g` as a global proper smooth
isometric embedding into `ℝ^{11, 11}`. -/
theorem spacetime_4d_algebraic_embedding_unconditional
    (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R 4) M] [IsManifold 𝓘(ℝ, R 4) ∞ M] :
    ∃ (f : M → R 11) (inv : Tensors 4 M → (M → R 11)),
      ProperEmbedding 4 f ∧
      ∀ g : Tensors 4 M, SmoothTensor g → IsSpacetime4 g →
        let F := splitAnsatz f (inv (g - metric f))
        ProperEmbedding 4 F ∧ same (metricSig (splitSig 11) F) g := by
  obtain ⟨f, inv, hf_prop, hsolve⟩ :=
    global_algebraic_embedding_unconditional 4 11 (by decide) (by decide) M
  exact ⟨f, inv, hf_prop, fun g hg _ => hsolve g hg⟩

end Gromov.Lorentz
end
