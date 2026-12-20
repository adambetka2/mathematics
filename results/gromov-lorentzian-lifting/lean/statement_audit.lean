import gromov.lorentz.statement
import gromov.atlas
import gromov.quadratic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
Independent audit of the new definitions in `Gromov.Lorentz.Statement` against Mathlib.
Run BEFORE proving the main theorems:
  `lake env lean --root=lorentz/lean lorentz/lean/statement_audit.lean`
No proof module from `lorentzian-lifting` is imported here.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold Matrix
open Filter Topology Set Matrix Gromov Gromov.Targets Gromov.Lorentz

namespace LorentzStatementAudit

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

/-! ### 1. Signature algebra and exact agreement with Mathlib calculus -/

theorem stdSig_isUnit (qp qm : ℕ) : IsUnitSig (stdSig qp qm) := by
  intro r
  unfold stdSig
  split <;> norm_num

theorem splitSig_isUnit (q : ℕ) : IsUnitSig (splitSig q) := stdSig_isUnit q q

theorem minkowskiSig_isUnit (qp : ℕ) : IsUnitSig (minkowskiSig qp) := stdSig_isUnit qp 1

theorem diagSig_mul_self {η : Sig q} (hη : IsUnitSig η) :
    diagSig η * diagSig η = 1 := by
  ext i j
  simp only [diagSig, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
  split
  · subst j; simpa [sq] using hη i
  · rfl

theorem flipSig_involutive {η : Sig q} (hη : IsUnitSig η) (v : R q) :
    flipSig η (flipSig η v) = v := by
  funext r
  simp only [flipSig, ← mul_assoc, ← sq, hη r, one_mul]

theorem metricSig_euclid (X : M → R (q + 0)) :
    metricSig (stdSig q 0) X = metric (n := n) X := by
  funext c x i j
  refine Finset.sum_congr rfl fun r _ => ?_
  have hr : r.val < q := by omega
  simp [stdSig, hr]

theorem linearizedSig_euclid (X Y : M → R (q + 0)) :
    linearizedSig (stdSig q 0) X Y = linearized (n := n) X Y := by
  funext c x i j
  refine Finset.sum_congr rfl fun r _ => ?_
  have hr : r.val < q := by omega
  simp [stdSig, hr]

theorem metricSig_pullback (η : Sig q) (X : M → R q) (c : Chart n M) (x v w : R n) :
    bilinForm (metricSig η X c x) v w =
      ∑ r, η r * fderiv ℝ (localMap X c) x v r * fderiv ℝ (localMap X c) x w r := by
  let D := fderiv ℝ (localMap X c) x
  have hv (z : R n) (r : Fin q) : D z r = ∑ i, z i * D (basisVector i) r := by
    conv_lhs => rw [← basis_sum z]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ i, ∑ j, v i * w j * ∑ r, η r * D (basisVector i) r * D (basisVector j) r) =
    ∑ r, η r * D v r * D w r
  simp only [Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (f := fun i r => ∑ j, v i * w j *
    (η r * D (basisVector i) r * D (basisVector j) r))]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 : η r * D v r = ∑ i, η r * (v i * D (basisVector i) r) := by
    rw [hv v, Finset.mul_sum]
  rw [h1, hv w, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem metricSig_sum {η : Sig q} {X Y : M → R q} {c : Chart n M} {x : R n}
    (hX : SmoothMap n X) (hY : SmoothMap n Y) (hx : x ∈ c.val.target) (i j : Fin n) :
    metricSig η (X + Y) c x i j =
      metricSig η X c x i j + linearizedSig η X Y c x i j + metricSig η Y c x i j := by
  have dX : DifferentiableAt ℝ (localMap X c) x :=
    (patch_of_map hX c ⟨_, hx⟩).differentiableAt (by simp)
  have dY : DifferentiableAt ℝ (localMap Y c) x :=
    (patch_of_map hY c ⟨_, hx⟩).differentiableAt (by simp)
  have hP (k : Fin n) : partialMap (X + Y) c x k = partialMap X c x k + partialMap Y c x k := by
    unfold partialMap
    rw [show localMap (X + Y) c = localMap X c + localMap Y c from rfl, fderiv_add dX dY]
    rfl
  simp only [metricSig, linearizedSig, hP, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => by ring

/-- First variation of Φ_η is a genuine Mathlib `HasDerivAt` derivative at t = 0. -/
theorem metricSig_first_variation {η : Sig q} {X Y : M → R q} {c : Chart n M} {x : R n}
    (hX : SmoothMap n X) (hY : SmoothMap n Y) (hx : x ∈ c.val.target) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => metricSig η (X + t • Y) c x i j)
      (linearizedSig η X Y c x i j) 0 := by
  let a := metricSig η X c x i j
  let b := linearizedSig η X Y c x i j
  let e := metricSig η Y c x i j
  have ht := hasDerivAt_id' (0 : ℝ)
  have he : HasDerivAt (fun t : ℝ => a + t * b + t * t * e) b 0 := by
    simpa using ((hasDerivAt_const (0 : ℝ) a).fun_add (ht.mul_const b)).fun_add
      ((ht.fun_mul ht).mul_const e)
  apply he.congr_of_eventuallyEq
  filter_upwards with t
  have hS : SmoothMap n (t • Y) := fun d => (hY d).const_smul t
  have hD (k : Fin n) : partialMap (t • Y) c x k = t • partialMap Y c x k := by
    unfold partialMap
    rw [show localMap (t • Y) c = t • localMap Y c from rfl,
      fderiv_const_smul ((patch_of_map hY c ⟨_, hx⟩).differentiableAt (by simp))]
    rfl
  rw [metricSig_sum hX hS hx]
  simp only [a, b, e, metricSig, linearizedSig, hD, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Pair map into ℝ^{q, q} computes the exact difference of Euclidean pullback metrics. -/
theorem metricSig_pairMap {f₁ f₂ : M → R q} {c : Chart n M} {x : R n}
    (hf₁ : SmoothMap n f₁) (hf₂ : SmoothMap n f₂) (hx : x ∈ c.val.target) (i j : Fin n) :
    metricSig (splitSig q) (pairMap f₁ f₂) c x i j =
      metric f₁ c x i j - metric f₂ c x i j := by
  have hdp : ∀ k (r : Fin (q + q)),
      partialMap (pairMap f₁ f₂) c x k r =
        if h : r.val < q then partialMap f₁ c x k ⟨r.val, h⟩
        else partialMap f₂ c x k ⟨r.val - q, by omega⟩ := by
    intro k r
    unfold partialMap
    have hcomp : localMap (pairMap f₁ f₂) c =
        fun y (s : Fin (q + q)) =>
          if h : s.val < q then localMap f₁ c y ⟨s.val, h⟩
          else localMap f₂ c y ⟨s.val - q, by omega⟩ := rfl
    rw [hcomp, fderiv_pi]
    · simp only [ContinuousLinearMap.pi_apply]
      split_ifs with h
      · have e := fderiv_pi (φ := fun (s : Fin q) y => localMap f₁ c y s)
          (fun s => ((contDiffAt_pi.mp (patch_of_map hf₁ c ⟨_, hx⟩)) s).differentiableAt (by simp))
        exact (congrFun (congrArg (fun L => L (basisVector k)) e) ⟨r.val, h⟩).symm
      · have e := fderiv_pi (φ := fun (s : Fin q) y => localMap f₂ c y s)
          (fun s => ((contDiffAt_pi.mp (patch_of_map hf₂ c ⟨_, hx⟩)) s).differentiableAt (by simp))
        exact (congrFun (congrArg (fun L => L (basisVector k)) e) ⟨r.val - q, by omega⟩).symm
    · intro s
      split_ifs with h
      · exact ((contDiffAt_pi.mp (patch_of_map hf₁ c ⟨_, hx⟩)) ⟨s.val, h⟩).differentiableAt (by simp)
      · exact ((contDiffAt_pi.mp (patch_of_map hf₂ c ⟨_, hx⟩)) ⟨s.val - q, by omega⟩).differentiableAt (by simp)
  simp only [metricSig, hdp, splitSig, stdSig]
  rw [Fin.sum_univ_add]
  have h1 : (∑ r : Fin q,
      (if (Fin.castAdd q r).val < q then (1 : ℝ) else -1) *
        (if h : (Fin.castAdd q r).val < q then partialMap f₁ c x i ⟨(Fin.castAdd q r).val, h⟩
          else partialMap f₂ c x i ⟨(Fin.castAdd q r).val - q, by omega⟩) *
        (if h : (Fin.castAdd q r).val < q then partialMap f₁ c x j ⟨(Fin.castAdd q r).val, h⟩
          else partialMap f₂ c x j ⟨(Fin.castAdd q r).val - q, by omega⟩)) =
      metric f₁ c x i j := by
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Fin.is_lt]
  have h2 : (∑ r : Fin q,
      (if (Fin.natAdd q r).val < q then (1 : ℝ) else -1) *
        (if h : (Fin.natAdd q r).val < q then partialMap f₁ c x i ⟨(Fin.natAdd q r).val, h⟩
          else partialMap f₂ c x i ⟨(Fin.natAdd q r).val - q, by omega⟩) *
        (if h : (Fin.natAdd q r).val < q then partialMap f₁ c x j ⟨(Fin.natAdd q r).val, h⟩
          else partialMap f₂ c x j ⟨(Fin.natAdd q r).val - q, by omega⟩)) =
      -metric f₂ c x i j := by
    unfold metric
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hlt : ¬ (q + r.val < q) := by omega
    simp only [Fin.val_natAdd, hlt, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left]
    ring
  rw [h1, h2, sub_eq_add_neg]

/-- Exact quadratic cancellation of Gromov's split-signature ansatz F = (f + v, v). -/
theorem metricSig_splitAnsatz {f v : M → R q} {c : Chart n M} {x : R n}
    (hf : SmoothMap n f) (hv : SmoothMap n v) (hx : x ∈ c.val.target) (i j : Fin n) :
    metricSig (splitSig q) (splitAnsatz f v) c x i j =
      metric f c x i j + linearized f v c x i j := by
  have hfv : SmoothMap n (f + v) := fun d => (hf d).add (hv d)
  rw [splitAnsatz, metricSig_pairMap hfv hv hx, metric_sum hf hv hx]
  ring

/-! ### 2. Proper smooth embeddings validated against Mathlib -/

section ProperAudit
variable [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M]

omit [T2Space M] in
private theorem smooth_iff_contMDiff {X : M → R q} :
    SmoothMap n X ↔ ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ X := by
  constructor
  · intro h p
    let d : Chart n M := ⟨chartAt (R n) p, chart_mem_atlas _ _⟩
    have hp : p ∈ d.val.source := mem_chart_source _ _
    have hd : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ d.val p :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas d.property) hp
    have hf := contMDiffAt_iff_contDiffAt.mpr
      (show ContDiffAt ℝ ∞ (localMap X d) (d.val p) from
        patch_of_map h d ⟨_, d.val.map_source hp⟩)
    apply (hf.comp p hd).congr_of_eventuallyEq
    filter_upwards [d.val.open_source.mem_nhds hp] with u hu
    exact congrArg X (d.val.left_inv hu).symm
  · intro h d u hu
    exact (contMDiffAt_iff_contDiffAt.mp
      ((h (d.val.symm u)).comp u (inv_chart (c := d) hu))).contDiffWithinAt

omit [T2Space M] in
private theorem immersion_iff_mfderiv {X : M → R q} :
    Immersion n X ↔
      ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ X ∧
      ∀ p : M, Function.Injective (mfderiv 𝓘(ℝ, R n) 𝓘(ℝ, R q) X p) := by
  constructor
  · intro h
    refine ⟨smooth_iff_contMDiff.mp h.1, fun p => ?_⟩
    have hd := (smooth_iff_contMDiff.mp h.1 p).mdifferentiableAt (by simp)
    let d : Chart n M := ⟨chartAt (R n) p, chart_mem_atlas _ _⟩
    have hp : p ∈ d.val.source := mem_chart_source _ _
    rw [mfderiv, ite_eq_left hd, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    have hj : Function.Injective (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, R n) 𝓘(ℝ, R q) p X)
        (extChartAt 𝓘(ℝ, R n) p p)) := by
      simpa [writtenInExtChartAt, localMap, d, extChartAt] using h.2 d _ (d.val.map_source hp)
    exact (tangentSpaceCastModel 𝓘(ℝ, R q) (X p)).symm.injective.comp
      (hj.comp (tangentSpaceCastModel 𝓘(ℝ, R n) p).injective)
  · rintro ⟨hX, H⟩
    have hs := smooth_iff_contMDiff.mpr hX
    refine ⟨hs, fun c x hx => ?_⟩
    let p := c.val.symm x
    let d : Chart n M := ⟨chartAt (R n) p, chart_mem_atlas _ _⟩
    have hp : p ∈ d.val.source := mem_chart_source _ _
    have ho : x ∈ overlap c d := ⟨hx, hp⟩
    have hinj := H p
    rw [mfderiv, ite_eq_left ((hX p).mdifferentiableAt (by simp)),
      modelWithCornersSelf_coe, range_id, fderivWithin_univ] at hinj
    have hj : Function.Injective (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, R n) 𝓘(ℝ, R q) p X)
        (extChartAt 𝓘(ℝ, R n) p p)) := by
      intro v w he
      let T := tangentSpaceCastModel 𝓘(ℝ, R n) p
      have e : T.symm v = T.symm w := by
        apply hinj
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          T, ContinuousLinearEquiv.apply_symm_apply, he]
      exact T.symm.injective e
    have hd : Function.Injective (fderiv ℝ (localMap X d) (d.val p)) := by
      simpa [writtenInExtChartAt, localMap, d, extChartAt] using hj
    rw [deriv_change ho hs]
    exact hd.comp (change_injective ho)

omit [T2Space M] in
/-- `ProperEmbedding` matches Mathlib's `ContMDiff`, injective `mfderiv`, `IsClosedEmbedding`,
and `IsProperMap`. -/
theorem properEmbedding_iff_mathlib {X : M → R q} :
    ProperEmbedding n X ↔
      ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ X ∧
      (∀ p : M, Function.Injective (mfderiv 𝓘(ℝ, R n) 𝓘(ℝ, R q) X p)) ∧
      Topology.IsClosedEmbedding X ∧
      IsProperMap X := by
  constructor
  · rintro ⟨himm, hinj, hprop⟩
    obtain ⟨hsm, hmf⟩ := immersion_iff_mfderiv.mp himm
    refine ⟨hsm, hmf, ?_, hprop⟩
    exact Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      hprop.continuous hinj hprop.isClosedMap
  · rintro ⟨hsm, hmf, hce, hprop⟩
    exact ⟨immersion_iff_mfderiv.mpr ⟨hsm, hmf⟩, hce.injective, hprop⟩

end ProperAudit

/-- Concrete witness: ℝ⁴ embeds properly into ℝ¹¹ (so `Spacetime4DAlgebraicEmbedding` is non-vacuous). -/
theorem r4_properEmbedding_r11 :
    ∃ f₀ : R 4 → R 11, ProperEmbedding 4 f₀ := by
  let L : R 4 →L[ℝ] R 11 := ContinuousLinearMap.pi fun r : Fin 11 =>
    if h : r.val < 4 then ContinuousLinearMap.proj ⟨r.val, h⟩ else 0
  have hL_inj : Function.Injective L := by
    intro x y hxy
    funext i
    have hi := congrFun hxy ⟨i.val, by omega⟩
    simpa [L, ContinuousLinearMap.pi_apply, i.isLt] using hi
  refine ⟨L, ?_, hL_inj, ?_⟩
  · refine ⟨smooth_iff_contMDiff.mpr L.contDiff.contMDiff, fun c x _ => ?_⟩
    have hc : c.val = OpenPartialHomeomorph.refl (R 4) := Set.mem_singleton_iff.mp c.property
    have hloc : localMap (L : R 4 → R 11) c = L := by
      funext y; simp [localMap, hc]
    rw [hloc, L.fderiv]
    exact hL_inj
  · refine isProperMap_iff_isCompact_preimage.mpr ⟨L.continuous, fun K hK => ?_⟩
    let P : R 11 →L[ℝ] R 4 := ContinuousLinearMap.pi fun i : Fin 4 =>
      ContinuousLinearMap.proj ⟨i.val, by omega⟩
    have hPL : ∀ x : R 4, P (L x) = x := by
      intro x; funext i; simp [P, L, ContinuousLinearMap.pi_apply, i.isLt]
    have hsub : L ⁻¹' K ⊆ P '' K := by
      intro x hx
      exact ⟨L x, hx, hPL x⟩
    exact (hK.image P.continuous).of_isClosed_subset (hK.isClosed.preimage L.continuous) hsub

/-! ### 3. Matrix signature: Sylvester's law of inertia, chart-invariance, and openness -/

/-- Matrix formulation of `bilinForm`: vᵀ G w = bilinForm G v w. -/
lemma bilinForm_eq_dotProduct (g : Mat n) (v w : R n) :
    bilinForm g v w = dotProduct v (Matrix.of g *ᵥ w) := by
  simp only [bilinForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    simp [Matrix.of_apply]; ring

private lemma dotProduct_mulVec_left {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (u z : R m) :
    dotProduct (M *ᵥ u) z = dotProduct u (Mᵀ *ᵥ z) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma bilinForm_cols (g : Mat n) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    bilinForm g (fun k => A k i) (fun k => A k j) = (Aᵀ * Matrix.of g * A) i j := by
  simp only [bilinForm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

private lemma matrix_of_congruence (K : Matrix (Fin n) (Fin n) ℝ) (g : Mat n) :
    Matrix.of (fun i j => ∑ a, ∑ b, K i a * K j b * g a b) = K * Matrix.of g * Kᵀ := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private lemma bilinForm_linearCombination (g : Mat n) (col : Fin n → R n) (c : Fin n →₀ ℝ) :
    bilinForm g (Finsupp.linearCombination ℝ col c) (Finsupp.linearCombination ℝ col c) =
      ∑ i ∈ c.support, ∑ j ∈ c.support, c i * c j * bilinForm g (col i) (col j) := by
  have hL : ∀ u₁ u₂ : Fin n → R n, ∀ s : Finset (Fin n),
      bilinForm g (∑ i ∈ s, u₁ i) (∑ j ∈ s, u₂ j) =
        ∑ i ∈ s, ∑ j ∈ s, bilinForm g (u₁ i) (u₂ j) := by
    intro u₁ u₂ s
    simp only [bilinForm, Finset.sum_apply]
    have h1 (x y : Fin n) : (∑ i ∈ s, u₁ i x) * (∑ j ∈ s, u₂ j y) * g x y =
        ∑ i ∈ s, ∑ j ∈ s, u₁ i x * u₂ j y * g x y := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [h1]
    calc ∑ x : Fin n, ∑ y : Fin n, ∑ i ∈ s, ∑ j ∈ s, u₁ i x * u₂ j y * g x y
        = ∑ x : Fin n, ∑ i ∈ s, ∑ y : Fin n, ∑ j ∈ s, u₁ i x * u₂ j y * g x y :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ i ∈ s, ∑ x : Fin n, ∑ y : Fin n, ∑ j ∈ s, u₁ i x * u₂ j y * g x y :=
          Finset.sum_comm
      _ = ∑ i ∈ s, ∑ x : Fin n, ∑ j ∈ s, ∑ y : Fin n, u₁ i x * u₂ j y * g x y :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ i ∈ s, ∑ j ∈ s, ∑ x : Fin n, ∑ y : Fin n, u₁ i x * u₂ j y * g x y :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hL (fun i => c i • col i) (fun j => c j • col j) c.support]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [bilinForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- Sylvester's Law of Inertia: the signature (p, m) in `HasMatSignature` is unique. -/
theorem hasMatSignature_unique {p₁ m₁ p₂ m₂ : ℕ} {h₁ : p₁ + m₁ = n} {h₂ : p₂ + m₂ = n}
    {g : Mat n} (H₁ : HasMatSignature p₁ m₁ h₁ g) (H₂ : HasMatSignature p₂ m₂ h₂ g) :
    p₁ = p₂ ∧ m₁ = m₂ := by
  suffices hle : ∀ (a₁ b₁ a₂ b₂ : ℕ) (ha : a₁ + b₁ = n) (hb : a₂ + b₂ = n),
      HasMatSignature a₁ b₁ ha g → HasMatSignature a₂ b₂ hb g → a₁ ≤ a₂ by
    have h12 := hle p₁ m₁ p₂ m₂ h₁ h₂ H₁ H₂
    have h21 := hle p₂ m₂ p₁ m₁ h₂ h₁ H₂ H₁
    omega
  intro a₁ b₁ a₂ b₂ ha hb ⟨_, A₁, hA₁, hd₁⟩ ⟨_, A₂, hA₂, hd₂⟩
  let col₁ : Fin n → R n := fun i k => A₁ k i
  let col₂ : Fin n → R n := fun i k => A₂ k i
  have hli₁ : LinearIndependent ℝ col₁ :=
    Matrix.linearIndependent_col_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A₁).mpr hA₁)
  have hli₂ : LinearIndependent ℝ col₂ :=
    Matrix.linearIndependent_col_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A₂).mpr hA₂)
  let S₁ : Set (Fin n) := {i | i.val < a₁}
  let S₂ : Set (Fin n) := {i | a₂ ≤ i.val}
  let V₁ : Submodule ℝ (R n) := Submodule.span ℝ (col₁ '' S₁)
  let V₂ : Submodule ℝ (R n) := Submodule.span ℝ (col₂ '' S₂)
  have hpos : ∀ v ∈ V₁, v ≠ 0 → 0 < bilinForm g v v := by
    intro v hv hne
    rw [Finsupp.mem_span_image_iff_linearCombination] at hv
    obtain ⟨c, hc, rfl⟩ := hv
    have hcalc : bilinForm g (Finsupp.linearCombination ℝ col₁ c)
        (Finsupp.linearCombination ℝ col₁ c) =
        ∑ i ∈ c.support, (c i)^2 * (if i.val < a₁ then (1 : ℝ) else -1) := by
      rw [bilinForm_linearCombination]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_eq_single_of_mem i hi]
      · rw [hd₁ i i, ite_eq_left rfl]; ring
      · intro j _ hji
        rw [hd₁ i j, ite_eq_right hji.symm, mul_zero]
    rw [hcalc]
    have hcs : c.support.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
      exact hne (by simp [h])
    obtain ⟨i₀, hi₀⟩ := hcs
    refine Finset.sum_pos' (fun i hi => ?_) ⟨i₀, hi₀, ?_⟩
    · have hi' : i.val < a₁ := hc hi
      simp only [hi', ↓reduceIte, mul_one]; positivity
    · have hi' : i₀.val < a₁ := hc hi₀
      have hc0 : c i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀
      simp only [hi', ↓reduceIte, mul_one]; positivity
  have hneg : ∀ v ∈ V₂, v ≠ 0 → bilinForm g v v < 0 := by
    intro v hv hne
    rw [Finsupp.mem_span_image_iff_linearCombination] at hv
    obtain ⟨c, hc, rfl⟩ := hv
    have hcalc : bilinForm g (Finsupp.linearCombination ℝ col₂ c)
        (Finsupp.linearCombination ℝ col₂ c) =
        ∑ i ∈ c.support, (c i)^2 * (if i.val < a₂ then (1 : ℝ) else -1) := by
      rw [bilinForm_linearCombination]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_eq_single_of_mem i hi]
      · rw [hd₂ i i, ite_eq_left rfl]; ring
      · intro j _ hji
        rw [hd₂ i j, ite_eq_right hji.symm, mul_zero]
    rw [hcalc]
    have hcs : c.support.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
      exact hne (by simp [h])
    obtain ⟨i₀, hi₀⟩ := hcs
    have hpos_neg : 0 < ∑ i ∈ c.support, (c i)^2 := by
      refine Finset.sum_pos' (fun i _ => by positivity) ⟨i₀, hi₀, ?_⟩
      have hc0 : c i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀
      positivity
    have heq : (∑ i ∈ c.support, (c i)^2 * (if i.val < a₂ then (1 : ℝ) else -1)) =
        -(∑ i ∈ c.support, (c i)^2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : ¬ i.val < a₂ := not_lt.mpr (hc hi)
      simp only [hi', ↓reduceIte]; ring
    linarith
  have hdisj : V₁ ⊓ V₂ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v ⟨hv1, hv2⟩
    by_contra hne
    linarith [hpos v hv1 hne, hneg v hv2 hne]
  have hr1 : Module.finrank ℝ V₁ = a₁ := by
    have hliS : LinearIndependent ℝ (fun i : S₁ => col₁ i.val) := hli₁.comp Subtype.val Subtype.val_injective
    have heq : V₁ = Submodule.span ℝ (Set.range (fun i : S₁ => col₁ i.val)) :=
      congrArg (Submodule.span ℝ) (by ext x; simp)
    rw [heq, finrank_span_eq_card hliS, Fintype.card_subtype]
    refine (Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin a₁))
      (fun _ _ => Finset.mem_univ _)
      (fun i _ j _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun k _ => ⟨⟨k.val, by omega⟩, by simp [S₁, k.isLt], rfl⟩)).trans (by simp)
  have hr2 : Module.finrank ℝ V₂ = b₂ := by
    have hliS : LinearIndependent ℝ (fun i : S₂ => col₂ i.val) := hli₂.comp Subtype.val Subtype.val_injective
    have heq : V₂ = Submodule.span ℝ (Set.range (fun i : S₂ => col₂ i.val)) :=
      congrArg (Submodule.span ℝ) (by ext x; simp)
    rw [heq, finrank_span_eq_card hliS, Fintype.card_subtype]
    refine (Finset.card_bij (fun i hi => (⟨i.val - a₂, by
        have : a₂ ≤ i.val := (Finset.mem_filter.mp hi).2; omega⟩ : Fin b₂))
      (fun _ _ => Finset.mem_univ _)
      (fun i hi j hj h => by
        have hi' : a₂ ≤ i.val := (Finset.mem_filter.mp hi).2
        have hj' : a₂ ≤ j.val := (Finset.mem_filter.mp hj).2
        have hv : i.val - a₂ = j.val - a₂ := by simpa using congrArg Fin.val h
        exact Fin.ext (by omega))
      (fun k _ => ⟨⟨a₂ + k.val, by omega⟩, by simp [S₂], by ext; simp⟩)).trans (by simp)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
  rw [hdisj, finrank_bot, add_zero, hr1, hr2] at hsum
  have hle_n : Module.finrank ℝ ↥(V₁ ⊔ V₂) ≤ n := by
    have := Submodule.finrank_le (V₁ ⊔ V₂)
    simpa [Module.finrank_fin_fun] using this
  omega

/-- Congruence (chart transition) invariance of `HasMatSignature`. -/
theorem hasMatSignature_congruent {p m : ℕ} {hpm : p + m = n}
    {g : Mat n} {J : Matrix (Fin n) (Fin n) ℝ} (hJ : IsUnit J.det) :
    HasMatSignature p m hpm g ↔
      HasMatSignature p m hpm (fun i j => ∑ a, ∑ b, J i a * J j b * g a b) := by
  have hinv_det : ∀ (K : Matrix (Fin n) (Fin n) ℝ), IsUnit K.det → IsUnit K⁻¹.det := by
    intro K hK
    refine isUnit_iff_exists_inv.mpr ⟨K.det, ?_⟩
    rw [← Matrix.det_mul, Matrix.nonsing_inv_mul K hK, Matrix.det_one]
  have hfwd : ∀ (g₁ : Mat n) (K : Matrix (Fin n) (Fin n) ℝ), IsUnit K.det →
      HasMatSignature p m hpm g₁ →
      HasMatSignature p m hpm (fun i j => ∑ a, ∑ b, K i a * K j b * g₁ a b) := by
    intro g₁ K hK ⟨hsym, A, hA, hdiag⟩
    have hKT : IsUnit Kᵀ.det := by simpa [Matrix.det_transpose] using hK
    let B : Matrix (Fin n) (Fin n) ℝ := Kᵀ⁻¹ * A
    have hmul : Kᵀ * B = A := by
      dsimp [B]
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv Kᵀ hKT, Matrix.one_mul]
    refine ⟨fun i j => ?_, B, ?_, fun i j => ?_⟩
    · dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      rw [hsym a b]; ring
    · dsimp [B]
      rw [Matrix.det_mul]
      exact (hinv_det Kᵀ hKT).mul hA
    · rw [bilinForm_cols, matrix_of_congruence]
      have hmat : Bᵀ * (K * Matrix.of g₁ * Kᵀ) * B = Aᵀ * Matrix.of g₁ * A := by
        calc Bᵀ * (K * Matrix.of g₁ * Kᵀ) * B
            = (Bᵀ * K) * Matrix.of g₁ * (Kᵀ * B) := by simp only [Matrix.mul_assoc]
          _ = (Kᵀ * B)ᵀ * Matrix.of g₁ * (Kᵀ * B) := by
              have hBK : (Kᵀ * B)ᵀ = Bᵀ * K := by
                rw [Matrix.transpose_mul Kᵀ B, Matrix.transpose_transpose]
              rw [hBK]
          _ = Aᵀ * Matrix.of g₁ * A := by rw [hmul]
      rw [hmat, ← bilinForm_cols]
      exact hdiag i j
  constructor
  · exact hfwd g J hJ
  · intro H
    have hback := hfwd _ J⁻¹ (hinv_det J hJ) H
    have heq : (fun i j => ∑ a, ∑ b, J⁻¹ i a * J⁻¹ j b * ∑ c, ∑ d, J a c * J b d * g c d) = g := by
      have hmat : Matrix.of (fun i j => ∑ a, ∑ b, J⁻¹ i a * J⁻¹ j b * ∑ c, ∑ d, J a c * J b d * g c d) =
          Matrix.of g := by
        rw [matrix_of_congruence, matrix_of_congruence]
        have h1 : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJ
        have h2 : Jᵀ * (J⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
        calc J⁻¹ * (J * Matrix.of g * Jᵀ) * (J⁻¹)ᵀ
            = (J⁻¹ * J) * Matrix.of g * (Jᵀ * (J⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
          _ = Matrix.of g := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
      funext i j
      exact congrFun (congrFun hmat i) j
    rwa [heq] at hback

/-- Symmetric congruence diagonalization near any ±1 diagonal matrix, by induction on n. -/
private theorem exists_congruent_near_diag : ∀ {k : ℕ} (σ : Fin k → ℝ) (_ : ∀ i, σ i ^ 2 = 1),
    ∃ δ > 0, ∀ M : Mat k, (∀ i j, M i j = M j i) →
      (∀ i j, |M i j - (if i = j then σ i else 0)| < δ) →
      ∃ B : Matrix (Fin k) (Fin k) ℝ, IsUnit B.det ∧
        ∀ i j, bilinForm M (fun r => B r i) (fun r => B r j) =
          if i = j then σ i else 0
  | 0, _, _ => ⟨1, one_pos, fun _ _ _ => ⟨1, by simp, fun i => Fin.elim0 i⟩⟩
  | k + 1, σ, hσ => by
    obtain ⟨δ₁, hδ₁, ih⟩ := exists_congruent_near_diag (fun i : Fin k => σ i.succ)
      (fun i => hσ i.succ)
    let δ : ℝ := min (1 / 2) (min (δ₁ / 2) (Real.sqrt (δ₁ / 4)))
    have hδ : 0 < δ := by
      dsimp [δ]
      positivity
    refine ⟨δ, hδ, fun M hMs hM => ?_⟩
    have h00_err : |M 0 0 - σ 0| < 1 / 2 := by
      simpa using (hM 0 0).trans_le (min_le_left _ _)
    have hσ0sq : σ 0 ^ 2 = 1 := hσ 0
    have hσ0abs : |σ 0| = 1 := by
      have : σ 0 = 1 ∨ σ 0 = -1 := sq_eq_one_iff.mp hσ0sq
      rcases this with h | h <;> simp [h]
    have hpos : 1 / 2 < σ 0 * M 0 0 := by
      have h1 : |σ 0 * M 0 0 - 1| < 1 / 2 := by
        have : σ 0 * M 0 0 - 1 = σ 0 * (M 0 0 - σ 0) := by nlinarith
        rw [this, abs_mul, hσ0abs, one_mul]
        exact h00_err
      linarith [(abs_lt.mp h1).1]
    let s : ℝ := Real.sqrt (σ 0 * M 0 0)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : s * s = σ 0 * M 0 0 := Real.mul_self_sqrt (by linarith)
    have hM00_ne : M 0 0 ≠ 0 := by
      intro h; rw [h, mul_zero] at hpos; linarith
    -- Schur complement N : Mat k on Fin k
    let N : Mat k := fun i j => M i.succ j.succ - (M 0 i.succ * M 0 j.succ) / M 0 0
    have hNs : ∀ i j, N i j = N j i := by
      intro i j; dsimp [N]; rw [hMs i.succ j.succ]; ring
    have hNnear : ∀ i j, |N i j - (if i = j then σ i.succ else 0)| < δ₁ := by
      intro i j
      have h1 : |M i.succ j.succ - (if i = j then σ i.succ else 0)| < δ₁ / 2 := by
        have := (hM i.succ j.succ).trans_le ((min_le_right _ _).trans (min_le_left _ _))
        simpa [Fin.succ_inj] using this
      have h2i : |M 0 i.succ| < Real.sqrt (δ₁ / 4) := by
        have := (hM 0 i.succ).trans_le ((min_le_right _ _).trans (min_le_right _ _))
        simpa [(Fin.succ_ne_zero i).symm] using this
      have h2j : |M 0 j.succ| < Real.sqrt (δ₁ / 4) := by
        have := (hM 0 j.succ).trans_le ((min_le_right _ _).trans (min_le_right _ _))
        simpa [(Fin.succ_ne_zero j).symm] using this
      have hM00_abs : 1 / 2 < |M 0 0| := by
        have : |σ 0 * M 0 0| = |M 0 0| := by rw [abs_mul, hσ0abs, one_mul]
        rw [← this, abs_of_pos (by linarith)]
        exact hpos
      have hprod : |M 0 i.succ * M 0 j.succ| < δ₁ / 4 := by
        rw [abs_mul]
        have := mul_lt_mul'' h2i h2j (abs_nonneg _) (abs_nonneg _)
        rwa [Real.mul_self_sqrt (by linarith)] at this
      have hdiv : |(M 0 i.succ * M 0 j.succ) / M 0 0| < δ₁ / 2 := by
        rw [abs_div]
        have hlt : |M 0 i.succ * M 0 j.succ| / |M 0 0| < (δ₁ / 4) / (1 / 2) := by
          calc |M 0 i.succ * M 0 j.succ| / |M 0 0|
              < (δ₁ / 4) / |M 0 0| := div_lt_div_of_pos_right hprod (by linarith)
            _ < (δ₁ / 4) / (1 / 2) := div_lt_div_of_pos_left (by linarith) (by norm_num) hM00_abs
        linarith
      have htri : |N i j - (if i = j then σ i.succ else 0)| ≤
          |M i.succ j.succ - (if i = j then σ i.succ else 0)| +
            |(M 0 i.succ * M 0 j.succ) / M 0 0| := by
        have heq : N i j - (if i = j then σ i.succ else 0) =
            (M i.succ j.succ - (if i = j then σ i.succ else 0)) -
              (M 0 i.succ * M 0 j.succ) / M 0 0 := by dsimp [N]; ring
        rw [heq]
        exact abs_sub _ _
      linarith
    obtain ⟨B₁, hB₁, hdiag₁⟩ := ih N hNs hNnear
    -- Upper block-triangular congruence matrix U * blockDiag(1/s, B₁)
    let U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.of fun r c =>
        Fin.cases (Fin.cases (1 / s) (fun j => -(M 0 j.succ / M 0 0)) c)
          (fun i => Fin.cases 0 (fun j => if i = j then 1 else 0) c) r
    let BD : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.of fun r c =>
        Fin.cases (Fin.cases 1 (fun _ => 0) c)
          (fun i => Fin.cases 0 (fun j => B₁ i j) c) r
    let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := U * BD
    have hUdet : IsUnit U.det := by
      have hUtri : U.BlockTriangular id := by
        intro r c hrc
        induction r using Fin.cases with
        | zero => exact absurd hrc (by simp)
        | succ i =>
          induction c using Fin.cases with
          | zero => simp [U]
          | succ j =>
            have hij : i ≠ j := fun h => by subst h; exact lt_irrefl _ hrc
            simp [U, hij]
      rw [Matrix.det_of_isUpperTriangular hUtri, Fin.prod_univ_succ]
      have hrest : (∏ i : Fin k, U i.succ i.succ) = 1 :=
        Finset.prod_eq_one fun i _ => by simp [U]
      rw [hrest, mul_one]
      have h0 : U 0 0 = 1 / s := by simp [U]
      rw [h0]
      exact isUnit_iff_ne_zero.mpr (by positivity)
    have hBDdet : IsUnit BD.det := by
      rw [Matrix.det_succ_row_zero]
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0)]
      · have h0 : BD 0 0 = 1 := by simp [BD]
        have hsub : BD.submatrix Fin.succ (Fin.succAbove 0) = B₁ := by
          ext i j; simp [BD, Fin.succAbove_zero]
        rw [h0, hsub]; simpa using hB₁
      · intro c _ hc
        induction c using Fin.cases with
        | zero => exact absurd rfl hc
        | succ j => simp [BD]
    refine ⟨B, by rw [Matrix.det_mul]; exact hUdet.mul hBDdet, fun i j => ?_⟩
    -- Compute bilinear form directly via explicit column formulas of B
    have hB0 : ∀ r : Fin (k + 1), B r 0 = Fin.cases (1 / s) (fun _ => 0) r := by
      intro r
      simp only [B, Matrix.mul_apply, Fin.sum_univ_succ]
      induction r using Fin.cases with
      | zero => simp [U, BD]
      | succ a => simp [U, BD]
    have hBs : ∀ (c : Fin k) (r : Fin (k + 1)),
        B r c.succ = Fin.cases (-(∑ a : Fin k, (M 0 a.succ / M 0 0) * B₁ a c))
          (fun i => B₁ i c) r := by
      intro c r
      simp only [B, Matrix.mul_apply, Fin.sum_univ_succ]
      induction r using Fin.cases with
      | zero =>
        simp only [U, BD, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add,
          neg_mul, Finset.sum_neg_distrib]
      | succ a =>
        simp only [U, BD, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero =>
        simp only [bilinForm, hB0, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
          zero_mul, mul_zero, Finset.sum_const_zero, add_zero, ↓reduceIte]
        have h1 : (1 / s) * (1 / s) * M 0 0 = σ 0 := by
          field_simp [hs_pos.ne']
          rw [show s ^ 2 = s * s by ring, hs_sq]
          calc M 0 0 = 1 * M 0 0 := (one_mul _).symm
            _ = σ 0 ^ 2 * M 0 0 := by rw [hσ0sq]
            _ = σ 0 * M 0 0 * σ 0 := by ring
        exact h1
      | succ j =>
        simp only [bilinForm, hB0, hBs, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
          zero_mul, Finset.sum_const_zero, add_zero, (Fin.succ_ne_zero j).symm]
        have hsum : (1 / s) * (-(∑ a : Fin k, M 0 a.succ / M 0 0 * B₁ a j)) * M 0 0 +
            ∑ b : Fin k, 1 / s * B₁ b j * M 0 b.succ = 0 := by
          rw [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
          have : -(∑ a : Fin k, 1 / s * (M 0 a.succ / M 0 0 * B₁ a j) * M 0 0) =
              -(∑ b : Fin k, 1 / s * B₁ b j * M 0 b.succ) := by
            congr 1
            refine Finset.sum_congr rfl fun b _ => ?_
            field_simp [hM00_ne]
          linarith
        exact hsum
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        simp only [bilinForm, hB0, hBs, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
          zero_mul, mul_zero, Finset.sum_const_zero, add_zero, Fin.succ_ne_zero, ↓reduceIte]
        have hsum : (-(∑ a : Fin k, M 0 a.succ / M 0 0 * B₁ a i)) * (1 / s) * M 0 0 +
            ∑ a : Fin k, B₁ a i * (1 / s) * M a.succ 0 = 0 := by
          rw [neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul]
          have : -(∑ a : Fin k, M 0 a.succ / M 0 0 * B₁ a i * (1 / s) * M 0 0) =
              -(∑ a : Fin k, B₁ a i * (1 / s) * M a.succ 0) := by
            congr 1
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hMs a.succ 0]
            field_simp [hM00_ne]
          linarith
        exact hsum
      | succ j =>
        let α := ∑ a : Fin k, M 0 a.succ * B₁ a i
        let β := ∑ b : Fin k, M 0 b.succ * B₁ b j
        have hα : -(∑ a : Fin k, M 0 a.succ / M 0 0 * B₁ a i) = -(α / M 0 0) := by
          dsimp [α]; rw [Finset.sum_div]; congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
        have hβ : -(∑ b : Fin k, M 0 b.succ / M 0 0 * B₁ b j) = -(β / M 0 0) := by
          dsimp [β]; rw [Finset.sum_div]; congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
        have hcalc : bilinForm M (fun r => B r i.succ) (fun r => B r j.succ) =
            bilinForm N (fun a => B₁ a i) (fun b => B₁ b j) := by
          simp only [bilinForm, hBs, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, hα, hβ]
          have t1 : (∑ b : Fin k, -(α / M 0 0) * B₁ b j * M 0 b.succ) = -(α * β / M 0 0) := by
            have : (∑ b : Fin k, -(α / M 0 0) * B₁ b j * M 0 b.succ) =
                -(α / M 0 0) * ∑ b : Fin k, M 0 b.succ * B₁ b j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            rw [this]; dsimp [β]; ring
          have t2 : (∑ a : Fin k, B₁ a i * -(β / M 0 0) * M a.succ 0) = -(α * β / M 0 0) := by
            have : (∑ a : Fin k, B₁ a i * -(β / M 0 0) * M a.succ 0) =
                -(β / M 0 0) * ∑ a : Fin k, M 0 a.succ * B₁ a i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by rw [hMs a.succ 0]; ring
            rw [this]; dsimp [α]; ring
          have t3 : -(α / M 0 0) * -(β / M 0 0) * M 0 0 = α * β / M 0 0 := by
            field_simp [hM00_ne]
          have t4 : (∑ a : Fin k, ∑ b : Fin k, B₁ a i * B₁ b j * N a b) =
              (∑ a : Fin k, ∑ b : Fin k, B₁ a i * B₁ b j * M a.succ b.succ) - α * β / M 0 0 := by
            dsimp [N]
            simp only [mul_sub, Finset.sum_sub_distrib]
            congr 1
            have : (∑ a : Fin k, ∑ b : Fin k, B₁ a i * B₁ b j * (M 0 a.succ * M 0 b.succ / M 0 0)) =
                (∑ a : Fin k, M 0 a.succ * B₁ a i) * (∑ b : Fin k, M 0 b.succ * B₁ b j) / M 0 0 := by
              rw [Finset.sum_mul_sum, Finset.sum_div]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun b _ => by ring
            exact this
          rw [Finset.sum_add_distrib, t1, t2, t3, t4]
          ring
        rw [hcalc, hdiag₁ i j]
        simp [Fin.succ_inj]

/-- Openness of `HasMatSignature p m` in the space of symmetric n×n matrices. -/
theorem hasMatSignature_open {p m : ℕ} {hpm : p + m = n} {g : Mat n}
    (hg : HasMatSignature p m hpm g) :
    ∃ ε > 0, ∀ g' : Mat n, (∀ i j, g' i j = g' j i) →
      (∀ i j, |g' i j - g i j| < ε) → HasMatSignature p m hpm g' := by
  obtain ⟨hsym, A, hA, hdiag⟩ := hg
  let σ : Fin n → ℝ := fun i => if i.val < p then 1 else -1
  have hσ : ∀ i, σ i ^ 2 = 1 := fun i => by dsimp [σ]; split <;> norm_num
  obtain ⟨δ, hδ, hnear⟩ := exists_congruent_near_diag σ hσ
  let C : ℝ := ∑ a : Fin n, ∑ b : Fin n, |A a b|
  let K : ℝ := (C + 1) ^ 2
  have hK : 0 < K := by dsimp [K, C]; positivity
  refine ⟨δ / K, div_pos hδ hK, fun g' hg's hg' => ?_⟩
  let M : Mat n := fun i j => bilinForm g' (fun a => A a i) (fun b => A b j)
  have hMs : ∀ i j, M i j = M j i := by
    intro i j; dsimp [M, bilinForm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [hg's a b]; ring
  have hMnear : ∀ i j, |M i j - (if i = j then σ i else 0)| < δ := by
    intro i j
    rw [← hdiag i j]
    have hdiff : M i j - bilinForm g (fun a => A a i) (fun b => A b j) =
        ∑ a, ∑ b, A a i * A b j * (g' a b - g a b) := by
      dsimp [M, bilinForm]
      simp only [← Finset.sum_sub_distrib, mul_sub]
    rw [hdiff]
    have hsum_le : |∑ a, ∑ b, A a i * A b j * (g' a b - g a b)| ≤
        (∑ a : Fin n, |A a i|) * (∑ b : Fin n, |A b j|) * (δ / K) := by
      calc |∑ a, ∑ b, A a i * A b j * (g' a b - g a b)|
          ≤ ∑ a, |∑ b, A a i * A b j * (g' a b - g a b)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a, ∑ b, |A a i * A b j * (g' a b - g a b)| :=
            Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a, ∑ b, |A a i| * |A b j| * (δ / K) := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (hg' a b).le (by positivity)
        _ = (∑ a : Fin n, |A a i|) * (∑ b : Fin n, |A b j|) * (δ / K) := by
            rw [Finset.sum_mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]
    have hci : ∑ a : Fin n, |A a i| ≤ C :=
      Finset.sum_le_sum fun a _ =>
        Finset.single_le_sum (f := fun b' => |A a b'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have hcj : ∑ b : Fin n, |A b j| ≤ C :=
      Finset.sum_le_sum fun b _ =>
        Finset.single_le_sum (f := fun b' => |A b b'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hprod_lt : (∑ a : Fin n, |A a i|) * (∑ b : Fin n, |A b j|) < K := by
      have h1 : (∑ a : Fin n, |A a i|) * (∑ b : Fin n, |A b j|) ≤ C * C :=
        mul_le_mul hci hcj (Finset.sum_nonneg fun _ _ => abs_nonneg _) hC0
      dsimp [K]; nlinarith
    calc |∑ a, ∑ b, A a i * A b j * (g' a b - g a b)|
        ≤ (∑ a : Fin n, |A a i|) * (∑ b : Fin n, |A b j|) * (δ / K) := hsum_le
      _ < K * (δ / K) := mul_lt_mul_of_pos_right hprod_lt (div_pos hδ hK)
      _ = δ := mul_div_cancel₀ δ hK.ne'
  obtain ⟨B, hB, hBdiag⟩ := hnear M hMs hMnear
  refine ⟨hg's, A * B, by rw [Matrix.det_mul]; exact hA.mul hB, fun i j => ?_⟩
  have hMmat : Matrix.of M = Aᵀ * Matrix.of g' * A := by
    ext x y
    exact bilinForm_cols g' A x y
  rw [bilinForm_cols, Matrix.transpose_mul]
  have hassoc : Bᵀ * Aᵀ * Matrix.of g' * (A * B) = Bᵀ * Matrix.of M * B := by
    rw [hMmat]; simp only [Matrix.mul_assoc]
  rw [hassoc, ← bilinForm_cols]
  exact hBdiag i j

/-- Flat Minkowski metric on ℝ⁴ satisfies `SmoothTensor` and `IsSpacetime4`. -/
theorem minkowski4_isSpacetime4 :
    let g : Tensors 4 (R 4) := fun _ _ i j => if i = j then (if i.val < 3 then 1 else -1) else 0
    SmoothTensor g ∧ IsSpacetime4 g := by
  intro g
  refine ⟨⟨fun _ => contDiffOn_const, fun _ _ _ i j => ?_, fun c d x hx _ i j => ?_⟩,
    fun _ _ _ _ => ⟨fun i j => ?_, 1, by simp, fun i j => ?_⟩⟩
  · by_cases h : i = j
    · subst h; rfl
    · simp [g, h, Ne.symm h]
  · have hcd : c.val = OpenPartialHomeomorph.refl (R 4) := Set.mem_singleton_iff.mp c.property
    have hdd : d.val = OpenPartialHomeomorph.refl (R 4) := Set.mem_singleton_iff.mp d.property
    have hJ (a b : Fin 4) : Gromov.Targets.J c d x a b = if a = b then 1 else 0 := by
      simp only [Gromov.Targets.J, hcd, hdd]
      have : (OpenPartialHomeomorph.refl (R 4) ∘ (OpenPartialHomeomorph.refl (R 4)).symm) = id := rfl
      rw [this, fderiv_id, ContinuousLinearMap.id_apply, basisVector, Pi.single_apply]
      by_cases h : b = a
      · subst h; simp
      · simp [h, Ne.symm h]
    simp only [hJ]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp [g]
      · intro b _ hb; simp [hb.symm]
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [ha.symm]
  · by_cases h : i = j
    · subst h; rfl
    · simp [g, h, Ne.symm h]
  · simp only [bilinForm, g, Matrix.one_apply]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp
      · intro b _ hb; simp [hb]
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [ha]

/-! ### 4. Pseudo-orthogonal matrices preserve indefinite bilinear forms -/

theorem pseudoOrth_preserves_bilin {η : Sig q} (_hη : IsUnitSig η)
    {B : Matrix (Fin q) (Fin q) ℝ} (hB : Bᵀ * diagSig η * B = diagSig η) (v w : R q) :
    (∑ r, η r * (B *ᵥ v) r * (B *ᵥ w) r) = ∑ r, η r * v r * w r := by
  have h1 : dotProduct (B *ᵥ v) (diagSig η *ᵥ (B *ᵥ w)) = dotProduct v (diagSig η *ᵥ w) := by
    calc dotProduct (B *ᵥ v) (diagSig η *ᵥ (B *ᵥ w))
        = dotProduct v (Bᵀ *ᵥ (diagSig η *ᵥ (B *ᵥ w))) :=
          dotProduct_mulVec_left B v (diagSig η *ᵥ (B *ᵥ w))
      _ = dotProduct v ((Bᵀ * diagSig η * B) *ᵥ w) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct v (diagSig η *ᵥ w) := by rw [hB]
  have h2 (u z : R q) : dotProduct u (diagSig η *ᵥ z) = ∑ r, η r * u r * z r := by
    simp only [dotProduct, diagSig, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun r _ => by ring
  simpa only [h2] using h1

theorem pseudoOrth_isUnit_det {η : Sig q} (hη : IsUnitSig η)
    {B : Matrix (Fin q) (Fin q) ℝ} (hB : Bᵀ * diagSig η * B = diagSig η) :
    IsUnit B.det := by
  have hdet : (Bᵀ * diagSig η * B).det = (diagSig η).det := congrArg Matrix.det hB
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  have hηdet : (diagSig η).det ^ 2 = 1 := by
    have := congrArg Matrix.det (diagSig_mul_self hη)
    rw [Matrix.det_mul, Matrix.det_one] at this
    nlinarith
  have hηne : (diagSig η).det ≠ 0 := by intro h; rw [h] at hηdet; norm_num at hηdet
  have hBsq : B.det * B.det = 1 := by
    apply mul_left_cancel₀ hηne
    nlinarith
  exact isUnit_iff_exists_inv.mpr ⟨B.det, hBsq⟩

/-! ### 5. Tangent splitting induces a genuine Mathlib `IsCompl` direct-sum decomposition -/

theorem tangentSplitting_isCompl {η : Sig q} {X : M → R q} (hS : TangentSplitting (n := n) η X) :
    ∃ (E B : Submodule ℝ (SmoothMapSubmodule n q M)),
      IsCompl E B ∧
      (∀ V : SmoothMapSubmodule n q M, V ∈ B ↔ BendsOnSig η n X V.val univ) := by
  obtain ⟨inv, hadd, hsmul, hsame, _, _, _, hsplit⟩ := hS
  have hinv0 : inv 0 = 0 := by
    have := hsmul 0 0
    simpa using this
  have hlin_add (u v : SmoothMapSubmodule n q M) :
      same (linearizedSig (n := n) η X (u.val + v.val))
        (linearizedSig (n := n) η X u.val + linearizedSig (n := n) η X v.val) := by
    intro c x hx
    have du := (patch_of_map u.property c ⟨_, hx⟩).differentiableAt (by simp)
    have dv := (patch_of_map v.property c ⟨_, hx⟩).differentiableAt (by simp)
    have hP (k : Fin n) : partialMap (u.val + v.val) c x k =
        partialMap u.val c x k + partialMap v.val c x k := by
      unfold partialMap
      rw [show localMap (u.val + v.val) c = localMap u.val c + localMap v.val c from rfl,
        fderiv_add du dv]
      rfl
    funext i j
    simp only [linearizedSig, Pi.add_apply, hP, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hlin_smul (a : ℝ) (u : SmoothMapSubmodule n q M) :
      same (linearizedSig (n := n) η X (a • u.val)) (a • linearizedSig (n := n) η X u.val) := by
    intro c x hx
    have du := (patch_of_map u.property c ⟨_, hx⟩).differentiableAt (by simp)
    have hP (k : Fin n) : partialMap (a • u.val) c x k = a • partialMap u.val c x k := by
      unfold partialMap
      rw [show localMap (a • u.val) c = a • localMap u.val c from rfl, fderiv_const_smul du]
      rfl
    funext i j
    simp only [linearizedSig, Pi.smul_apply, smul_eq_mul, hP, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hlin_zero : same (linearizedSig (n := n) η X 0) 0 := by
    intro c x _
    funext i j
    have hP (k : Fin n) : partialMap (0 : M → R q) c x k = 0 := by
      unfold partialMap
      rw [show localMap (0 : M → R q) c = fun _ => 0 from rfl, fderiv_const_apply]
      rfl
    simp [linearizedSig, hP]
  let E : Submodule ℝ (SmoothMapSubmodule n q M) :=
    { carrier := {V | inv (linearizedSig (n := n) η X V.val) = V.val}
      add_mem' := fun {u v} hu hv => by
        change inv (linearizedSig (n := n) η X (u.val + v.val)) = u.val + v.val
        rw [hsame _ _ (hlin_add u v), hadd, hu, hv]
      zero_mem' := by
        change inv (linearizedSig (n := n) η X 0) = 0
        rw [hsame _ _ hlin_zero, hinv0]
      smul_mem' := fun a {u} hu => by
        change inv (linearizedSig (n := n) η X (a • u.val)) = a • u.val
        rw [hsame _ _ (hlin_smul a u), hsmul, hu] }
  let B : Submodule ℝ (SmoothMapSubmodule n q M) :=
    { carrier := {V | BendsOnSig η n X V.val univ}
      add_mem' := fun {u v} hu hv c x hx _ => by
        refine ⟨patch_of_map (u + v).property c ⟨_, hx⟩, ?_⟩
        change linearizedSig (n := n) η X (u.val + v.val) c x = 0
        rw [hlin_add u v c hx]
        simp only [Pi.add_apply, (hu c x hx trivial).2, (hv c x hx trivial).2, add_zero]
      zero_mem' := fun c x hx _ =>
        ⟨patch_of_map (0 : SmoothMapSubmodule n q M).property c ⟨_, hx⟩, hlin_zero c hx⟩
      smul_mem' := fun a {u} hu c x hx _ => by
        refine ⟨patch_of_map (a • u).property c ⟨_, hx⟩, ?_⟩
        change linearizedSig (n := n) η X (a • u.val) c x = 0
        rw [hlin_smul a u c hx]
        simp only [Pi.smul_apply, (hu c x hx trivial).2, smul_zero] }
  refine ⟨E, B, ⟨?_, ?_⟩, fun _ => Iff.rfl⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    intro V ⟨hVE, hVB⟩
    apply Subtype.ext
    have h0 : same (linearizedSig (n := n) η X V.val) 0 := fun c x hx => (hVB c x hx trivial).2
    change V.val = 0
    rw [← hVE, hsame _ _ h0, hinv0]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro V
    obtain ⟨heq, hsmE, hsmB, _, hbendB, hidem, _, _⟩ := hsplit V.val V.property
    let vE : SmoothMapSubmodule n q M := ⟨inv (linearizedSig (n := n) η X V.val), hsmE⟩
    let vB : SmoothMapSubmodule n q M := ⟨V.val - inv (linearizedSig (n := n) η X V.val), hsmB⟩
    have hvE : vE ∈ E := hidem
    have hvB : vB ∈ B := hbendB
    have hsum : vE + vB = V := Subtype.ext heq.symm
    rw [← hsum]
    exact Submodule.add_mem_sup hvE hvB

end LorentzStatementAudit

#print axioms LorentzStatementAudit.stdSig_isUnit
#print axioms LorentzStatementAudit.diagSig_mul_self
#print axioms LorentzStatementAudit.flipSig_involutive
#print axioms LorentzStatementAudit.metricSig_euclid
#print axioms LorentzStatementAudit.linearizedSig_euclid
#print axioms LorentzStatementAudit.metricSig_pullback
#print axioms LorentzStatementAudit.metricSig_first_variation
#print axioms LorentzStatementAudit.metricSig_pairMap
#print axioms LorentzStatementAudit.metricSig_splitAnsatz
#print axioms LorentzStatementAudit.properEmbedding_iff_mathlib
#print axioms LorentzStatementAudit.r4_properEmbedding_r11
#print axioms LorentzStatementAudit.hasMatSignature_unique
#print axioms LorentzStatementAudit.hasMatSignature_congruent
#print axioms LorentzStatementAudit.hasMatSignature_open
#print axioms LorentzStatementAudit.minkowski4_isSpacetime4
#print axioms LorentzStatementAudit.pseudoOrth_preserves_bilin
#print axioms LorentzStatementAudit.pseudoOrth_isUnit_det
#print axioms LorentzStatementAudit.tangentSplitting_isCompl
