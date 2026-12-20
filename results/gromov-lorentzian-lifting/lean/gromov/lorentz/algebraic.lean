module

public import gromov.lorentz.statement
public import gromov.glue
public import gromov.machine
public import gromov.atlas
public import gromov.quadratic
public import gromov.lifting.charts
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

@[expose] public section

/-!
Objective 1, Part A: Global algebraic embeddings into ℝ^{q, q} (Gromov p. 38 Remark (b)).

For any smooth n-manifold M (n > 0) and any q > s_n (in particular q = s_n + 1, e.g. n = 4, q = 11),
the split-signature ansatz
  F(g) = (f + R_f(g - Φ(f)), R_f(g - Φ(f))) : M → ℝ^{q, q}
produces a global smooth isometric immersion for every smooth symmetric 2-tensor g whenever f lies
in the Whitney-open dense regular class U, and a global proper smooth embedding whenever f is a
proper smooth embedding (which is Whitney C¹-open, so every manifold properly embedding in ℝ^q
admits a regular proper smooth embedding f ∈ U).
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Metric Gromov.Targets Gromov.Nash Gromov.Universal Gromov.Lifting

namespace Gromov.Lorentz

/-! ### 1. Split-signature algebraic metric identity and immersion/embedding preservation -/

section SplitIdentity

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

/-- The projection P(z₁, z₂) = z₁ - z₂ : ℝ^{q+q} →L[ℝ] ℝ^q recovering f from (f + v, v). -/
def splitDiffProj (q : ℕ) : R (q + q) →L[ℝ] R q :=
  ContinuousLinearMap.pi fun r =>
    (ContinuousLinearMap.proj ⟨r.val, by omega⟩ : R (q + q) →L[ℝ] ℝ) -
    (ContinuousLinearMap.proj ⟨q + r.val, by omega⟩ : R (q + q) →L[ℝ] ℝ)

omit [TopologicalSpace M] [ChartedSpace (R n) M] in
lemma splitDiffProj_splitAnsatz (f v : M → R q) (p : M) :
    splitDiffProj q (splitAnsatz f v p) = f p := by
  funext r
  simp [splitDiffProj, splitAnsatz, pairMap, r.isLt]

/-- Continuous linear map assembling a pair `(R q × R q)` into `R (q + q)`. -/
def pairMapCLM (q : ℕ) : (R q × R q) →L[ℝ] R (q + q) :=
  ContinuousLinearMap.pi fun r =>
    if h : r.val < q then
      (ContinuousLinearMap.proj ⟨r.val, h⟩ : R q →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ (R q) (R q))
    else
      (ContinuousLinearMap.proj ⟨r.val - q, by omega⟩ : R q →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ (R q) (R q))

omit [TopologicalSpace M] [ChartedSpace (R n) M] in
lemma pairMap_eq_clm (f g : M → R q) (p : M) :
    pairMap f g p = pairMapCLM q (f p, g p) := by
  funext r
  simp only [pairMap, pairMapCLM, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

lemma pairMap_smooth {f g : M → R q} (hf : SmoothMap n f) (hg : SmoothMap n g) :
    SmoothMap n (pairMap f g) := by
  intro c
  have h : localMap (pairMap f g) c = fun x => pairMapCLM q (localMap f c x, localMap g c x) :=
    funext fun x => pairMap_eq_clm f g (c.val.symm x)
  rw [h]
  exact (pairMapCLM q).contDiff.comp_contDiffOn ((hf c).prodMk (hg c))

lemma splitAnsatz_smooth {f v : M → R q} (hf : SmoothMap n f) (hv : SmoothMap n v) :
    SmoothMap n (splitAnsatz f v) :=
  pairMap_smooth (fun c => (hf c).add (hv c)) hv

lemma partialMap_pairMap {f g : M → R q} {c : Chart n M} {x : R n}
    (hf : ContDiffAt ℝ ∞ (localMap f c) x) (hg : ContDiffAt ℝ ∞ (localMap g c) x)
    (i : Fin n) (r : Fin (q + q)) :
    partialMap (pairMap f g) c x i r =
      if h : r.val < q then partialMap f c x i ⟨r.val, h⟩
      else partialMap g c x i ⟨r.val - q, by omega⟩ := by
  have heq : localMap (pairMap f g) c = fun y => pairMapCLM q (localMap f c y, localMap g c y) :=
    funext fun y => pairMap_eq_clm f g (c.val.symm y)
  have hdf := (hf.differentiableAt (by simp)).hasFDerivAt
  have hdg := (hg.differentiableAt (by simp)).hasFDerivAt
  have hcomp : HasFDerivAt (fun y => pairMapCLM q (localMap f c y, localMap g c y))
      ((pairMapCLM q).comp ((fderiv ℝ (localMap f c) x).prod (fderiv ℝ (localMap g c) x))) x :=
    (pairMapCLM q).hasFDerivAt.comp x (hdf.prodMk hdg)
  unfold partialMap
  rw [heq, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, pairMapCLM,
    ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

/-- Exact algebraic metric identity for Gromov's split-signature ansatz:
  Φ_{split}(f + v, v) = Φ(f) + L_f(v). -/
theorem metricSig_splitAnsatz {f v : M → R q} (hf : SmoothMap n f) (hv : SmoothMap n v) :
    same (metricSig (n := n) (splitSig q) (splitAnsatz f v))
      (metric (n := n) f + linearized (n := n) f v) := by
  intro c x hx
  have hfc := patch_of_map hf c ⟨x, hx⟩
  have hvc := patch_of_map hv c ⟨x, hx⟩
  have hfvc := hfc.add hvc
  have hpart_add (k : Fin n) (r : Fin q) :
      partialMap (f + v) c x k r = partialMap f c x k r + partialMap v c x k r := by
    unfold partialMap
    rw [show localMap (f + v) c = localMap f c + localMap v c from rfl,
      fderiv_add (hfc.differentiableAt (by simp)) (hvc.differentiableAt (by simp))]
    rfl
  funext i j
  simp only [metricSig, splitAnsatz, Pi.add_apply, metric, linearized]
  rw [Fin.sum_univ_add]
  have h1 : ∑ r : Fin q,
      splitSig q (Fin.castAdd q r) *
        partialMap (pairMap (f + v) v) c x i (Fin.castAdd q r) *
        partialMap (pairMap (f + v) v) c x j (Fin.castAdd q r) =
      ∑ r : Fin q,
        (partialMap f c x i r + partialMap v c x i r) *
        (partialMap f c x j r + partialMap v c x j r) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [partialMap_pairMap hfvc hvc i (Fin.castAdd q r),
      partialMap_pairMap hfvc hvc j (Fin.castAdd q r)]
    simp only [splitSig, stdSig, Fin.val_castAdd, r.isLt, ↓reduceDIte, ↓reduceIte, one_mul,
      Fin.eta, hpart_add]
  have h2 : ∑ r : Fin q,
      splitSig q (Fin.natAdd q r) *
        partialMap (pairMap (f + v) v) c x i (Fin.natAdd q r) *
        partialMap (pairMap (f + v) v) c x j (Fin.natAdd q r) =
      ∑ r : Fin q, -(partialMap v c x i r * partialMap v c x j r) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [partialMap_pairMap hfvc hvc i (Fin.natAdd q r),
      partialMap_pairMap hfvc hvc j (Fin.natAdd q r)]
    have hnot : ¬(q + r.val < q) := by omega
    have hsub : (⟨q + r.val - q, by omega⟩ : Fin q) = r := Fin.ext (by simp)
    simp only [splitSig, stdSig, Fin.val_natAdd, hnot, ↓reduceDIte, ↓reduceIte, hsub]
    ring
  rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => by ring

/-- `splitAnsatz f v` is an immersion whenever `f` is an immersion and `v` is smooth. -/
theorem splitAnsatz_immersion {f v : M → R q} (hf : Immersion n f) (hv : SmoothMap n v) :
    Immersion n (splitAnsatz f v) := by
  refine ⟨splitAnsatz_smooth hf.1 hv, fun c x hx w₁ w₂ heq => ?_⟩
  have hsm := patch_of_map (splitAnsatz_smooth hf.1 hv) c ⟨x, hx⟩
  have hcomp : localMap f c = (splitDiffProj q) ∘ localMap (splitAnsatz f v) c := by
    funext y
    exact (splitDiffProj_splitAnsatz f v (c.val.symm y)).symm
  have hfd : fderiv ℝ (localMap f c) x =
      (splitDiffProj q).comp (fderiv ℝ (localMap (splitAnsatz f v) c) x) := by
    rw [hcomp]
    exact ((splitDiffProj q).hasFDerivAt.comp x (hsm.differentiableAt (by simp)).hasFDerivAt).fderiv
  apply hf.2 c x hx
  rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, heq]

omit [TopologicalSpace M] [ChartedSpace (R n) M] in
/-- `splitAnsatz f v` is injective whenever `f` is injective. -/
theorem splitAnsatz_injective {f v : M → R q} (hf : Function.Injective f) :
    Function.Injective (splitAnsatz f v) := by
  intro p₁ p₂ h
  apply hf
  rw [← splitDiffProj_splitAnsatz f v p₁, ← splitDiffProj_splitAnsatz f v p₂, h]

/-- Any `SmoothMap n f` is continuous on `M`. -/
lemma smoothMap_continuous {f : M → R q} (hf : SmoothMap n f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro p
  let c : Chart n M := ⟨chartAt (R n) p, chart_mem_atlas _ _⟩
  have hp : p ∈ c.val.source := mem_chart_source _ _
  have hsm : ContDiffAt ℝ ∞ (localMap f c) (c.val p) :=
    patch_of_map hf c ⟨c.val p, c.val.map_source hp⟩
  have h1 : ContinuousAt (localMap f c ∘ c.val) p :=
    hsm.continuousAt.comp (c.val.continuousAt hp)
  refine h1.congr ?_
  filter_upwards [c.val.open_source.mem_nhds hp] with y hy
  simp [localMap, c.val.left_inv hy]

/-- `splitAnsatz f v` is proper whenever `f` is proper and `v` is smooth. -/
theorem splitAnsatz_proper [T2Space M]
    {f v : M → R q} (hf : SmoothMap n f) (hv : SmoothMap n v) (hprop : IsProperMap f) :
    IsProperMap (splitAnsatz f v) := by
  have hcontF : Continuous (splitAnsatz f v) := smoothMap_continuous (splitAnsatz_smooth hf hv)
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hcontF, fun K hK => ?_⟩
  have hsub : splitAnsatz f v ⁻¹' K ⊆ f ⁻¹' (splitDiffProj q '' K) := by
    intro p hp
    exact ⟨splitAnsatz f v p, hp, splitDiffProj_splitAnsatz f v p⟩
  have hcomp : IsCompact (f ⁻¹' (splitDiffProj q '' K)) :=
    hprop.isCompact_preimage (hK.image (splitDiffProj q).continuous)
  exact hcomp.of_isClosed_subset (hK.isClosed.preimage hcontF) hsub

/-- `splitAnsatz f v` is a proper smooth embedding whenever `f` is and `v` is smooth. -/
theorem splitAnsatz_properEmbedding [T2Space M]
    {f v : M → R q} (hf : ProperEmbedding n f) (hv : SmoothMap n v) :
    ProperEmbedding n (splitAnsatz f v) :=
  ⟨splitAnsatz_immersion hf.1 hv, splitAnsatz_injective hf.2.1,
    splitAnsatz_proper hf.1.1 hv hf.2.2⟩

/-- The Euclidean pullback metric of a smooth map is a `SmoothTensor`. -/
lemma metric_smoothTensor [IsManifold 𝓘(ℝ, R n) ∞ M] {f : M → R q} (hf : SmoothMap n f) :
    SmoothTensor (metric (n := n) f) := by
  refine ⟨fun c => ?_, fun c x _ i j => by
    simp only [metric]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _,
    fun c d x hx hd i j => ?_⟩
  · refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
    have hpart (k : Fin n) (r : Fin q) :
        ContDiffOn ℝ ∞ (fun x => partialMap f c x k r) c.val.target := by
      have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (localMap f c)) c.val.target :=
        fun x hx => ((patch_of_map hf c ⟨x, hx⟩).fderiv_right (by simp)).contDiffWithinAt
      have hev : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (localMap f c) x (basisVector k)) c.val.target :=
        hfd.clm_apply contDiffOn_const
      exact (ContinuousLinearMap.proj r : R q →L[ℝ] ℝ).contDiff.comp_contDiffOn hev
    exact ContDiffOn.sum fun r _ => (hpart i r).mul (hpart j r)
  · have ho : x ∈ overlap c d := ⟨hx, hd⟩
    have htr := metric_transport ho (patch_of_map hf d ⟨changeCoord c d x, (switched ho).1⟩) i j
    apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
    rw [htr]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    change J c d x i a * J c d x j b * (2 * metric f d (changeCoord c d x) a b) =
      2 * (J c d x i a * J c d x j b * metric f d (d.val (c.val.symm x)) a b)
    simp only [changeCoord, Function.comp_apply]
    ring

end SplitIdentity

/-! ### 2. Admissible maps with an infinitesimal right inverse are immersions -/

section AdmissibleImmersion

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M]

omit [T2Space M] in
/-- Any map in `C.admissible b (Expr.budget A b)` (where `Plan.Inverts A b`) is an immersion. -/
theorem admissible_immersion {C : Cover n M} {A : Plan.System n q} {b : RingX n q}
    (hA : Plan.Inverts A b) {f : M → R q} (hf : f ∈ C.admissible b (Expr.budget A b)) :
    Immersion n f := by
  refine ⟨hf.1, fun c x hx v₁ v₂ hv_eq => ?_⟩
  apply sub_eq_zero.mp
  set v : R n := v₁ - v₂
  have hv : fderiv ℝ (localMap f c) x v = 0 := by
    simp only [v, map_sub, hv_eq, sub_self]
  obtain ⟨i, hi⟩ := C.covers (c.val.symm x)
  let d := C.chart i
  have ho : x ∈ overlap c d := ⟨hx, C.small_inside i (interior_subset hi)⟩
  let y := changeCoord c d x
  have hy_mem : y ∈ d.val '' C.K i := ⟨c.val.symm x, interior_subset hi, rfl⟩
  let S := fromPlan hA
  have hy_dom : jet (Expr.budget A b) (localMap f d) y ∈ S.domain := hf.2 i y hy_mem
  have hreg_f : Reg (localMap f d) y := by
    filter_upwards [d.val.open_target.mem_nhds (switched ho).1] with z hz
    exact patch_of_map hf.1 d ⟨z, hz⟩
  let idMat : R n → Mat n := fun _ a b' => if a = b' then 1 else 0
  have hsol : variation (localMap f d)
      (fun z => S.coeff (jet (Expr.budget A b) (localMap f d) z) (jet (Expr.budget A b) idMat z)) y =
      idMat y :=
    S.solves hreg_f hy_dom (Reg.of_global contDiff_const)
      (Eventually.of_forall fun _ a b' => by simp only [idMat]; split_ifs <;> simp_all [eq_comm])
  let Y := fun z => S.coeff (jet (Expr.budget A b) (localMap f d) z) (jet (Expr.budget A b) idMat z)
  let w : R n := fderiv ℝ (changeCoord c d) x v
  have hfw : fderiv ℝ (localMap f d) y w = 0 := by
    have hch := deriv_change ho hf.1
    change (fderiv ℝ (localMap f d) y).comp (fderiv ℝ (changeCoord c d) x) v = 0
    rw [← hch]
    exact hv
  have hsum_zero : ∑ a : Fin n, ∑ b' : Fin n, w a * w b' * variation (localMap f d) Y y a b' = 0 := by
    have hexp : ∀ a b' : Fin n,
        w a * w b' * variation (localMap f d) Y y a b' =
          ∑ r : Fin q,
            ((w a * fderiv ℝ (localMap f d) y (basisVector a) r) *
              (w b' * fderiv ℝ Y y (basisVector b') r) +
            (w b' * fderiv ℝ (localMap f d) y (basisVector b') r) *
              (w a * fderiv ℝ Y y (basisVector a) r)) := by
      intro a b'
      simp only [variation, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have hswap1 :
        ∑ a : Fin n, ∑ b' : Fin n, ∑ r : Fin q,
          (w a * fderiv ℝ (localMap f d) y (basisVector a) r) *
            (w b' * fderiv ℝ Y y (basisVector b') r) = 0 := by
      calc ∑ a, ∑ b', ∑ r, (w a * fderiv ℝ (localMap f d) y (basisVector a) r) *
              (w b' * fderiv ℝ Y y (basisVector b') r)
          = ∑ a, ∑ r, ∑ b', (w a * fderiv ℝ (localMap f d) y (basisVector a) r) *
              (w b' * fderiv ℝ Y y (basisVector b') r) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ r, ∑ a, ∑ b', (w a * fderiv ℝ (localMap f d) y (basisVector a) r) *
              (w b' * fderiv ℝ Y y (basisVector b') r) := Finset.sum_comm
        _ = ∑ r, (∑ a, w a * fderiv ℝ (localMap f d) y (basisVector a) r) *
              (∑ b', w b' * fderiv ℝ Y y (basisVector b') r) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
        _ = 0 := by
            refine Finset.sum_eq_zero fun r _ => ?_
            have hlin : ∑ a : Fin n, w a * fderiv ℝ (localMap f d) y (basisVector a) r =
                fderiv ℝ (localMap f d) y w r := by
              conv_rhs => rw [← basis_sum w]
              simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [hlin, hfw, Pi.zero_apply, zero_mul]
    have hswap2 :
        ∑ a : Fin n, ∑ b' : Fin n, ∑ r : Fin q,
          (w b' * fderiv ℝ (localMap f d) y (basisVector b') r) *
            (w a * fderiv ℝ Y y (basisVector a) r) = 0 := by
      rw [Finset.sum_comm]
      exact hswap1
    rw [hswap1, hswap2, add_zero]
  have hsum_sq : ∑ a : Fin n, w a ^ 2 = 0 := by
    have h1 : ∑ a : Fin n, ∑ b' : Fin n, w a * w b' * idMat y a b' = ∑ a : Fin n, w a ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [idMat, sq]
    rw [← h1, ← hsol]
    exact hsum_zero
  have hw0 : w = 0 := by
    funext a
    have hge : ∀ i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ w i ^ 2 := fun i _ => sq_nonneg _
    have ha := (Finset.sum_eq_zero_iff_of_nonneg hge).mp hsum_sq a (Finset.mem_univ a)
    exact sq_eq_zero_iff.mp ha
  exact change_injective ho (by simpa [w] using hw0)

end AdmissibleImmersion

/-! ### 3. Whitney C¹-openness of proper smooth embeddings -/

section ProperEmbeddingOpen

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]

/-- An injective linear map on `R n` has a positive lower bound `α * ‖v‖ ≤ ‖L v‖`. -/
lemma clm_lower_bound {L : R n →L[ℝ] R q} (hL : Function.Injective L) :
    ∃ α : ℝ, 0 < α ∧ ∀ v : R n, α * ‖v‖ ≤ ‖L v‖ := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, one_pos, fun v => ?_⟩
    have hv : v = 0 := Subsingleton.elim v 0
    rw [hv, norm_zero, mul_zero]
    exact norm_nonneg _
  · have hne : (Metric.sphere (0 : R n) 1).Nonempty := by
      have i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      refine ⟨basisVector i0, ?_⟩
      simp only [mem_sphere_zero_iff_norm]
      rw [Pi.norm_def]
      have hsup : Finset.univ.sup (fun j : Fin n => ‖basisVector i0 j‖₊) = 1 := by
        apply le_antisymm
        · refine Finset.sup_le fun j _ => ?_
          by_cases hj : j = i0 <;> simp [basisVector, hj]
        · refine le_trans ?_ (Finset.le_sup (Finset.mem_univ i0))
          simp [basisVector]
      simp [hsup]
    have hcomp : IsCompact (Metric.sphere (0 : R n) 1) := isCompact_sphere 0 1
    obtain ⟨u, hu, hmin⟩ := hcomp.exists_isMinOn hne (L.continuous.norm.continuousOn)
    have hu_norm : ‖u‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hu
    have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
    have hα : 0 < ‖L u‖ := norm_pos_iff.mpr fun h => hu_ne (hL (by simpa using h))
    refine ⟨‖L u‖, hα, fun v => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w : R n := (‖v‖⁻¹) • v
      have hw : w ∈ Metric.sphere (0 : R n) 1 := by
        simp [w, norm_smul, inv_mul_cancel₀ hvpos.ne']
      have hle : ‖L u‖ ≤ ‖L w‖ := hmin hw
      have hLw : ‖L w‖ = ‖v‖⁻¹ * ‖L v‖ := by
        simp [w, map_smul, norm_smul]
      rw [hLw] at hle
      have hmul := mul_le_mul_of_nonneg_right hle hvpos.le
      rw [mul_assoc, mul_comm ‖L v‖ ‖v‖, ← mul_assoc, inv_mul_cancel₀ hvpos.ne', one_mul] at hmul
      exact hmul

/-- Local injectivity and immersion on a closed ball via MVT. -/
lemma ball_injective_and_immersion {f₀ f : R n → R q} {x : R n} {r α : ℝ}
    (_hr : 0 < r) (hα : 0 < α)
    (hlow : ∀ v : R n, α * ‖v‖ ≤ ‖fderiv ℝ f₀ x v‖)
    (hf : ∀ y ∈ closedBall x (2 * r), ContDiffAt ℝ ∞ f y)
    (hosc : ∀ y ∈ closedBall x (2 * r), ‖fderiv ℝ f₀ y - fderiv ℝ f₀ x‖ ≤ α / 4)
    (hclose : ∀ y ∈ closedBall x (2 * r), ‖fderiv ℝ f y - fderiv ℝ f₀ y‖ < α / 4) :
    Set.InjOn f (closedBall x (2 * r)) ∧
      ∀ y ∈ closedBall x (2 * r), Function.Injective (fderiv ℝ f y) := by
  let L := fderiv ℝ f₀ x
  have hdiff_bound : ∀ y ∈ closedBall x (2 * r), ‖fderiv ℝ f y - L‖ ≤ α / 2 := by
    intro y hy
    calc ‖fderiv ℝ f y - L‖
        = ‖(fderiv ℝ f y - fderiv ℝ f₀ y) + (fderiv ℝ f₀ y - L)‖ := by abel_nf
      _ ≤ ‖fderiv ℝ f y - fderiv ℝ f₀ y‖ + ‖fderiv ℝ f₀ y - L‖ := norm_add_le _ _
      _ ≤ α / 4 + α / 4 := add_le_add (hclose y hy).le (hosc y hy)
      _ = α / 2 := by ring
  constructor
  · intro u hu v hv heq
    let g : R n → R q := fun z => f z - L z
    have hdg : ∀ y ∈ closedBall x (2 * r), DifferentiableAt ℝ g y := fun y hy =>
      ((hf y hy).differentiableAt (by simp)).sub L.differentiableAt
    have hfdg : ∀ y ∈ closedBall x (2 * r), fderiv ℝ g y = fderiv ℝ f y - L := by
      intro y hy
      exact (((hf y hy).differentiableAt (by simp)).hasFDerivAt.sub L.hasFDerivAt).fderiv
    have hmvt : ‖g u - g v‖ ≤ (α / 2) * ‖u - v‖ :=
      (convex_closedBall x (2 * r)).norm_image_sub_le_of_norm_fderiv_le hdg
        (fun y hy => by rw [hfdg y hy]; exact hdiff_bound y hy) hv hu
    have hguv : g u - g v = -(L (u - v)) := by
      simp only [g, heq, map_sub]
      abel
    rw [hguv, norm_neg] at hmvt
    have hle : α * ‖u - v‖ ≤ (α / 2) * ‖u - v‖ := (hlow (u - v)).trans hmvt
    have hzero : ‖u - v‖ = 0 := by nlinarith [norm_nonneg (u - v)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  · intro y hy v₁ v₂ hv_eq
    apply sub_eq_zero.mp
    set v : R n := v₁ - v₂
    have hv' : fderiv ℝ f y v = 0 := by simp only [v, map_sub, hv_eq, sub_self]
    have h1 : ‖L v‖ ≤ (α / 2) * ‖v‖ := by
      have heq : L v = -((fderiv ℝ f y - L) v) := by
        change L v = -(fderiv ℝ f y v - L v)
        rw [hv', zero_sub, neg_neg]
      rw [heq, norm_neg]
      exact ((fderiv ℝ f y - L).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hdiff_bound y hy) (norm_nonneg v))
    have hle : α * ‖v‖ ≤ (α / 2) * ‖v‖ := (hlow v).trans h1
    have hzero : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
    exact norm_eq_zero.mp hzero

/-- Extract 0-th and 1-st order closeness from `‖jet 1 f₀ x - jet 1 f x‖ < ε`. -/
private lemma jet1_bounds {f₀ f : R n → R q} {x : R n} {ε : ℝ} (hε : 0 < ε)
    (hf₀ : ContDiffAt ℝ ∞ f₀ x) (hf : ContDiffAt ℝ ∞ f x)
    (h : ‖jet 1 f₀ x - jet 1 f x‖ < ε) :
    ‖f₀ x - f x‖ < ε ∧ ‖fderiv ℝ f x - fderiv ℝ f₀ x‖ < ε := by
  let i0 : Fin (1 + 1) := ⟨0, by decide⟩
  let i1 : Fin (1 + 1) := ⟨1, by decide⟩
  constructor
  · have h0 : ‖jet 1 f₀ x i0 - jet 1 f x i0‖ < ε :=
      (pi_norm_lt_iff hε).mp h i0
    have heq : ‖f₀ x - f x‖ = ‖iteratedFDeriv ℝ 0 f₀ x - iteratedFDeriv ℝ 0 f x‖ := by
      rw [← iteratedFDeriv_sub_apply (hf₀.of_le (by simp)) (hf.of_le (by simp)),
        norm_iteratedFDeriv_zero, Pi.sub_apply]
    simpa [jet, i0, heq] using h0
  · have h1 : ‖jet 1 f₀ x i1 - jet 1 f x i1‖ < ε :=
      (pi_norm_lt_iff hε).mp h i1
    have heq : ‖fderiv ℝ f x - fderiv ℝ f₀ x‖ =
        ‖iteratedFDeriv ℝ 1 f₀ x - iteratedFDeriv ℝ 1 f x‖ := by
      rw [norm_sub_rev,
        ← fderiv_sub (hf₀.differentiableAt (by simp)) (hf.differentiableAt (by simp)),
        ← norm_iteratedFDeriv_one,
        iteratedFDeriv_sub_apply (hf₀.of_le (by simp)) (hf.of_le (by simp))]
    simpa [jet, i1, heq] using h1

/-- Data of a single good local chart ball around a point of an annulus `A_m`. -/
private structure GoodBall (n q : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M]
    (f₀ : M → R q) (m : ℕ) where
  chart : Chart n M
  center : R n
  rad : ℝ
  alpha : ℝ
  rad_pos : 0 < rad
  alpha_pos : 0 < alpha
  ball_in_target : closedBall center (2 * rad) ⊆ chart.val.target
  low_bound : ∀ v : R n, alpha * ‖v‖ ≤ ‖fderiv ℝ (localMap f₀ chart) center v‖
  osc_bound : ∀ y ∈ closedBall center (2 * rad),
    ‖fderiv ℝ (localMap f₀ chart) y - fderiv ℝ (localMap f₀ chart) center‖ ≤ alpha / 4
  annulus_bound : ∀ y ∈ closedBall center (2 * rad),
    (m : ℝ) - 1 / 2 < ‖f₀ (chart.val.symm y)‖ ∧ ‖f₀ (chart.val.symm y)‖ < (m : ℝ) + 3 / 2

omit [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, R n) ∞ M] in
private lemma exists_goodBall {f₀ : M → R q} (hf₀ : ProperEmbedding n f₀)
    (m : ℕ) {p : M} (hp : (m : ℝ) ≤ ‖f₀ p‖ ∧ ‖f₀ p‖ ≤ (m : ℝ) + 1) :
    ∃ b : GoodBall n q M f₀ m, p ∈ b.chart.val.symm '' ball b.center b.rad := by
  let c : Chart n M := ⟨chartAt (R n) p, chart_mem_atlas _ _⟩
  have hps : p ∈ c.val.source := mem_chart_source _ _
  have hxt : c.val p ∈ c.val.target := c.val.map_source hps
  obtain ⟨α, hα, hlow⟩ := clm_lower_bound (hf₀.1.2 c (c.val p) hxt)
  have hsm : ContDiffAt ℝ ∞ (localMap f₀ c) (c.val p) := patch_of_map hf₀.1.1 c ⟨c.val p, hxt⟩
  have hcont_fd : ContinuousAt (fderiv ℝ (localMap f₀ c)) (c.val p) :=
    hsm.continuousAt_fderiv (by simp)
  have hcont_f : ContinuousAt (localMap f₀ c) (c.val p) := hsm.continuousAt
  have hmem1 : c.val.target ∈ 𝓝 (c.val p) := c.val.open_target.mem_nhds hxt
  have hmem2 : {y | ‖fderiv ℝ (localMap f₀ c) y - fderiv ℝ (localMap f₀ c) (c.val p)‖ < α / 4} ∈
      𝓝 (c.val p) :=
    (hcont_fd.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simpa using (by linarith : (0 : ℝ) < α / 4)))
  have hmem3 : {y | ‖localMap f₀ c y - localMap f₀ c (c.val p)‖ < 1 / 2} ∈ 𝓝 (c.val p) :=
    (hcont_f.sub continuousAt_const).norm.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hmem1 (Filter.inter_mem hmem2 hmem3))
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
  have hclose : ‖f₀ (c.val.symm y) - f₀ p‖ < 1 / 2 := by
    have h := (hball (hsub hy)).2.2
    simpa [localMap, c.val.left_inv hps] using h
  have htri1 : ‖f₀ p‖ - ‖f₀ (c.val.symm y)‖ ≤ ‖f₀ (c.val.symm y) - f₀ p‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le _ _
  have htri2 : ‖f₀ (c.val.symm y)‖ - ‖f₀ p‖ ≤ ‖f₀ (c.val.symm y) - f₀ p‖ :=
    norm_sub_norm_le _ _
  constructor <;> linarith [hp.1, hp.2]

omit [T2Space M] [SecondCountableTopology M] in
/-- Whitney C¹-openness of `ProperEmbedding n`: every proper smooth embedding has a
Whitney C¹-neighborhood consisting entirely of proper smooth embeddings. -/
theorem properEmbedding_open [Nonempty M] {f₀ : M → R q} (hf₀ : ProperEmbedding n f₀) :
    ∃ w : Window n M, ∀ f : M → R q, SmoothMap n f →
      Close w (localMap f₀) (localMap f) → ProperEmbedding n f := by
  have hcont₀ : Continuous f₀ := smoothMap_continuous hf₀.1.1
  let A : ℕ → Set M := fun m => {p : M | (m : ℝ) ≤ ‖f₀ p‖ ∧ ‖f₀ p‖ ≤ (m : ℝ) + 1}
  let B : ℕ → Set M := fun m => {p : M | (m : ℝ) - 1 ≤ ‖f₀ p‖ ∧ ‖f₀ p‖ ≤ (m : ℝ) + 2}
  have hA_comp (m : ℕ) : IsCompact (A m) := by
    have hcl : IsClosed (A m) :=
      (isClosed_le continuous_const hcont₀.norm).inter
        (isClosed_le hcont₀.norm continuous_const)
    have hsub : A m ⊆ f₀ ⁻¹' closedBall 0 ((m : ℝ) + 1) := fun p hp => by
      simpa [mem_closedBall, dist_zero_right] using hp.2
    exact (hf₀.2.2.isCompact_preimage (isCompact_closedBall 0 _)).of_isClosed_subset hcl hsub
  have hB_comp (m : ℕ) : IsCompact (B m) := by
    have hcl : IsClosed (B m) :=
      (isClosed_le continuous_const hcont₀.norm).inter
        (isClosed_le hcont₀.norm continuous_const)
    have hsub : B m ⊆ f₀ ⁻¹' closedBall 0 ((m : ℝ) + 2) := fun p hp => by
      simpa [mem_closedBall, dist_zero_right] using hp.2
    exact (hf₀.2.2.isCompact_preimage (isCompact_closedBall 0 _)).of_isClosed_subset hcl hsub
  -- Cover each compact annulus A m by finitely many GoodBalls.
  have hfin_cover (m : ℕ) : ∃ l : List (GoodBall n q M f₀ m),
      A m ⊆ ⋃ b ∈ l, b.chart.val.symm '' ball b.center b.rad := by
    choose b hb using fun p : A m => exists_goodBall hf₀ m p.property
    have hopen (p : A m) : IsOpen ((b p).chart.val.symm '' ball (b p).center (b p).rad) :=
      (b p).chart.val.symm.isOpen_image_of_subset_source isOpen_ball
        ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [(b p).rad_pos]))).trans
          (b p).ball_in_target)
    have hcov : A m ⊆ ⋃ p : A m, (b p).chart.val.symm '' ball (b p).center (b p).rad :=
      fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hb ⟨p, hp⟩⟩
    obtain ⟨t, ht⟩ := (hA_comp m).elim_finite_subcover _ hopen hcov
    refine ⟨t.toList.map b, fun p hp => ?_⟩
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (ht hp)
    exact mem_iUnion₂.mpr ⟨b q, List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, rfl⟩, hpq⟩
  choose L hL using hfin_cover
  -- For each m and b ∈ L m, compute a positive separation distance d_{m, b} between
  -- D = b.chart.symm '' closedBall b.center b.rad and B m \ (b.chart.symm '' ball b.center (2 * b.rad)).
  have hsep (m : ℕ) (b : GoodBall n q M f₀ m) :
      ∃ d : ℝ, 0 < d ∧ ∀ p ∈ b.chart.val.symm '' closedBall b.center b.rad,
        ∀ q ∈ B m, q ∉ b.chart.val.symm '' ball b.center (2 * b.rad) → d ≤ ‖f₀ p - f₀ q‖ := by
    let D := b.chart.val.symm '' closedBall b.center b.rad
    let U := b.chart.val.symm '' ball b.center (2 * b.rad)
    have hD_sub_t : closedBall b.center b.rad ⊆ b.chart.val.target :=
      (closedBall_subset_closedBall (by linarith [b.rad_pos])).trans b.ball_in_target
    have hD_comp : IsCompact D :=
      (isCompact_closedBall b.center b.rad).image_of_continuousOn
        (b.chart.val.symm.continuousOn.mono hD_sub_t)
    have hU_open : IsOpen U :=
      b.chart.val.symm.isOpen_image_of_subset_source isOpen_ball
        (ball_subset_closedBall.trans b.ball_in_target)
    have hS_comp : IsCompact (D ×ˢ (B m \ U)) := hD_comp.prod ((hB_comp m).diff hU_open)
    by_cases hne : (D ×ˢ (B m \ U)).Nonempty
    · have hcont_dist : Continuous (fun z : M × M => ‖f₀ z.1 - f₀ z.2‖) :=
        ((hcont₀.comp continuous_fst).sub (hcont₀.comp continuous_snd)).norm
      obtain ⟨⟨p₀, q₀⟩, hpq₀, hmin⟩ := hS_comp.exists_isMinOn hne hcont_dist.continuousOn
      have hne_pq : p₀ ≠ q₀ := by
        intro heq
        subst heq
        apply hpq₀.2.2
        obtain ⟨y, hy, rfl⟩ := hpq₀.1
        exact ⟨y, mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hy) (by linarith [b.rad_pos])), rfl⟩
      have hd_pos : 0 < ‖f₀ p₀ - f₀ q₀‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hne_pq (hf₀.2.1 h))
      exact ⟨‖f₀ p₀ - f₀ q₀‖, hd_pos, fun p hp q hqB hqU =>
        hmin (show (p, q) ∈ D ×ˢ (B m \ U) from ⟨hp, hqB, hqU⟩)⟩
    · refine ⟨1, one_pos, fun p hp q hqB hqU => False.elim (hne ⟨(p, q), hp, hqB, hqU⟩)⟩
  choose sep hsep_pos hsep_le using hsep
  -- Positive safety margin η m on annulus B m.
  let η : ℕ → ℝ := fun m =>
    (L m).foldr (fun b acc => min (sep m b / 2) acc) (1 / 4)
  have hη_pos (m : ℕ) : 0 < η m := by
    change 0 < (L m).foldr (fun b acc => min (sep m b / 2) acc) (1 / 4)
    induction (L m) with
    | nil => norm_num
    | cons b bs ih => exact lt_min (by linarith [hsep_pos m b]) ih
  have hη_le_quarter (m : ℕ) : η m ≤ 1 / 4 := by
    change (L m).foldr (fun b acc => min (sep m b / 2) acc) (1 / 4) ≤ 1 / 4
    induction (L m) with
    | nil => exact le_rfl
    | cons b bs ih => exact (min_le_right _ _).trans ih
  have hη_le_sep (m : ℕ) {b : GoodBall n q M f₀ m} (hb : b ∈ L m) : η m ≤ sep m b / 2 := by
    have : ∀ l : List (GoodBall n q M f₀ m), b ∈ l →
        l.foldr (fun x acc => min (sep m x / 2) acc) (1 / 4) ≤ sep m b / 2 := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons a as ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hl with rfl | hmem
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hmem)
    exact this (L m) hb
  -- Minimum of η m' over m' < m + 3.
  let ηMin : ℕ → ℝ := fun m =>
    (List.range (m + 3)).foldr (fun m' acc => min (η m') acc) (1 / 4)
  have hηMin_pos (m : ℕ) : 0 < ηMin m := by
    have : ∀ l : List ℕ, 0 < l.foldr (fun m' acc => min (η m') acc) (1 / 4) := by
      intro l
      induction l with
      | nil => norm_num
      | cons a as ih => exact lt_min (hη_pos a) ih
    exact this _
  have hηMin_le (m m' : ℕ) (hm' : m' < m + 3) : ηMin m ≤ η m' := by
    have : ∀ l : List ℕ, m' ∈ l → l.foldr (fun k acc => min (η k) acc) (1 / 4) ≤ η m' := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons a as ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hl with rfl | hmem
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hmem)
    exact this (List.range (m + 3)) (List.mem_range.mpr hm')
  have hηMin_le_quarter (m : ℕ) : ηMin m ≤ 1 / 4 :=
    (hηMin_le m 0 (by omega)).trans (hη_le_quarter 0)
  obtain ⟨p_base⟩ := ‹Nonempty M›
  let c_base : Chart n M := ⟨chartAt (R n) p_base, chart_mem_atlas _ _⟩
  let chartWp : ℕ × ℕ → Chart n M := fun p =>
    match (L p.1)[p.2]? with
    | some b => b.chart
    | none => c_base
  let KWp : ℕ × ℕ → Set M := fun p =>
    match (L p.1)[p.2]? with
    | some b => b.chart.val.symm '' closedBall b.center (2 * b.rad)
    | none => ∅
  let epsWp : ℕ × ℕ → ℝ := fun p =>
    match (L p.1)[p.2]? with
    | some b => min (b.alpha / 4) (ηMin p.1)
    | none => 1
  let chartW : ℕ → Chart n M := fun idx => chartWp (Nat.unpair idx)
  let KW : ℕ → Set M := fun idx => KWp (Nat.unpair idx)
  let epsW : ℕ → ℝ := fun idx => epsWp (Nat.unpair idx)
  have hKW_comp (idx : ℕ) : IsCompact (KW idx) := by
    dsimp only [KW, KWp]
    split
    · rename_i b _
      exact (isCompact_closedBall b.center (2 * b.rad)).image_of_continuousOn
        (b.chart.val.symm.continuousOn.mono b.ball_in_target)
    · exact isCompact_empty
  have hKW_in (idx : ℕ) : KW idx ⊆ (chartW idx).val.source := by
    dsimp only [KW, KWp, chartW, chartWp]
    split
    · rename_i b _
      rintro _ ⟨y, hy, rfl⟩
      exact b.chart.val.map_target (b.ball_in_target hy)
    · exact empty_subset _
  have hKW_lf : LocallyFinite KW := by
    intro p
    let N : ℕ := Nat.floor ‖f₀ p‖ + 3
    let O : Set M := f₀ ⁻¹' ball (f₀ p) 1
    refine ⟨O, (isOpen_ball.preimage hcont₀).mem_nhds (mem_ball_self one_pos), ?_⟩
    let S : Finset ℕ := (Finset.range N).biUnion fun m =>
      (Finset.range (L m).length).image fun j => Nat.pair m j
    refine S.finite_toSet.subset fun idx hidx => ?_
    obtain ⟨q, hqK, hqO⟩ := hidx
    dsimp only [KW, KWp] at hqK
    cases hget : (L (Nat.unpair idx).1)[(Nat.unpair idx).2]? with
    | none => rw [hget] at hqK; exact False.elim hqK
    | some b =>
      rw [hget] at hqK
      obtain ⟨y, hy, rfl⟩ := hqK
      have hbnd := (b.annulus_bound y hy).1
      have hdist : ‖f₀ (b.chart.val.symm y) - f₀ p‖ < 1 := by
        simpa [O, mem_ball, dist_eq_norm] using hqO
      have htri : ‖f₀ (b.chart.val.symm y)‖ - ‖f₀ p‖ ≤ ‖f₀ (b.chart.val.symm y) - f₀ p‖ :=
        norm_sub_norm_le _ _
      have hm_lt : (Nat.unpair idx).1 < N := by
        have hfl : ‖f₀ p‖ < (Nat.floor ‖f₀ p‖ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hreal : ((Nat.unpair idx).1 : ℝ) < (N : ℝ) := by
          simp only [N, Nat.cast_add, Nat.cast_ofNat]
          linarith
        exact_mod_cast hreal
      have hj_lt : (Nat.unpair idx).2 < (L (Nat.unpair idx).1).length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
        cases hget
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨(Nat.unpair idx).1, Finset.mem_range.mpr hm_lt, Finset.mem_image.mpr ?_⟩
      exact ⟨(Nat.unpair idx).2, Finset.mem_range.mpr hj_lt, Nat.pair_unpair idx⟩
  have hepsW_pos (idx : ℕ) : 0 < epsW idx := by
    dsimp only [epsW, epsWp]
    split
    · rename_i b _
      exact lt_min (by linarith [b.alpha_pos]) (hηMin_pos _)
    · exact one_pos
  let w : Window n M := ⟨1, chartW, KW, hKW_comp, hKW_in, hKW_lf, epsW, hepsW_pos⟩
  refine ⟨w, fun f hf hclose => ?_⟩
  have hball_close (m j : ℕ) (b : GoodBall n q M f₀ m) (hget : (L m)[j]? = some b) :
      ∀ y ∈ closedBall b.center (2 * b.rad),
        ‖f₀ (b.chart.val.symm y) - f (b.chart.val.symm y)‖ < min (b.alpha / 4) (ηMin m) ∧
        ‖fderiv ℝ (localMap f b.chart) y - fderiv ℝ (localMap f₀ b.chart) y‖ <
          min (b.alpha / 4) (ηMin m) := by
    intro y hy
    let idx := Nat.pair m j
    have hch : w.chart idx = b.chart := by
      change chartWp (Nat.unpair (Nat.pair m j)) = b.chart
      rw [Nat.unpair_pair]
      simp [chartWp, hget]
    have heps : w.eps idx = min (b.alpha / 4) (ηMin m) := by
      change epsWp (Nat.unpair (Nat.pair m j)) = min (b.alpha / 4) (ηMin m)
      rw [Nat.unpair_pair]
      simp [epsWp, hget]
    have hpK : b.chart.val.symm y ∈ w.K idx := by
      change b.chart.val.symm y ∈ KWp (Nat.unpair (Nat.pair m j))
      rw [Nat.unpair_pair]
      simp only [KWp, hget]
      exact ⟨y, hy, rfl⟩
    have hcl := hclose idx (b.chart.val.symm y) hpK
    have hcy : b.chart.val (b.chart.val.symm y) = y := b.chart.val.right_inv (b.ball_in_target hy)
    rw [hch, heps, hcy] at hcl
    exact jet1_bounds (lt_min (by linarith [b.alpha_pos]) (hηMin_pos m))
      (patch_of_map hf₀.1.1 b.chart ⟨y, b.ball_in_target hy⟩)
      (patch_of_map hf b.chart ⟨y, b.ball_in_target hy⟩) hcl
  have hpoint_close (p : M) (m : ℕ) (hp : p ∈ A m) : ‖f₀ p - f p‖ < ηMin m := by
    obtain ⟨b, hb_mem, y, hy, rfl⟩ := mem_iUnion₂.mp (hL m hp)
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hb_mem
    have hget' : (L m)[j]? = some b := by rw [List.getElem?_eq_getElem hj, hget]
    have hy2 : y ∈ closedBall b.center (2 * b.rad) :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [b.rad_pos]))) hy
    exact ((hball_close m j b hget' y hy2).1).trans_le (min_le_right _ _)
  have hglobal_quarter (p : M) : ‖f₀ p - f p‖ < 1 / 4 := by
    let m := Nat.floor ‖f₀ p‖
    have hpA : p ∈ A m := ⟨Nat.floor_le (norm_nonneg _), (Nat.lt_floor_add_one _).le⟩
    exact (hpoint_close p m hpA).trans_le (hηMin_le_quarter m)
  have himm : Immersion n f := by
    refine ⟨hf, fun c x hx => ?_⟩
    let p := c.val.symm x
    let m := Nat.floor ‖f₀ p‖
    have hpA : p ∈ A m := ⟨Nat.floor_le (norm_nonneg _), (Nat.lt_floor_add_one _).le⟩
    obtain ⟨b, hb_mem, y, hy, hpy⟩ := mem_iUnion₂.mp (hL m hpA)
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hb_mem
    have hget' : (L m)[j]? = some b := by rw [List.getElem?_eq_getElem hj, hget]
    have hy2 : y ∈ closedBall b.center (2 * b.rad) :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [b.rad_pos]))) hy
    have hbi := (ball_injective_and_immersion b.rad_pos b.alpha_pos b.low_bound
      (fun z hz => patch_of_map hf b.chart ⟨z, b.ball_in_target hz⟩) b.osc_bound
      (fun z hz => ((hball_close m j b hget' z hz).2).trans_le (min_le_left _ _))).2 y hy2
    have hpy' : b.chart.val.symm y = c.val.symm x := hpy
    have ho : x ∈ overlap c b.chart :=
      ⟨hx, show c.val.symm x ∈ b.chart.val.source by
        rw [← hpy']; exact b.chart.val.map_target (b.ball_in_target hy2)⟩
    have hch_eq : changeCoord c b.chart x = y := by
      change b.chart.val (c.val.symm x) = y
      rw [← hpy', b.chart.val.right_inv (b.ball_in_target hy2)]
    rw [deriv_change ho hf, hch_eq]
    exact hbi.comp (change_injective ho)
  have hinj : Function.Injective f := by
    intro p₁ p₂ heq
    let m := Nat.floor ‖f₀ p₁‖
    have hp₁A : p₁ ∈ A m := ⟨Nat.floor_le (norm_nonneg _), (Nat.lt_floor_add_one _).le⟩
    obtain ⟨b, hb_mem, y₁, hy₁, hp₁y⟩ := mem_iUnion₂.mp (hL m hp₁A)
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hb_mem
    have hget' : (L m)[j]? = some b := by rw [List.getElem?_eq_getElem hj, hget]
    have hy₁2 : y₁ ∈ closedBall b.center (2 * b.rad) :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [b.rad_pos]))) hy₁
    have hdist_f₀ : ‖f₀ p₁ - f₀ p₂‖ < 1 / 2 := by
      have h1 := hglobal_quarter p₁
      have h2 := hglobal_quarter p₂
      calc ‖f₀ p₁ - f₀ p₂‖
          = ‖(f₀ p₁ - f p₁) - (f₀ p₂ - f p₂)‖ := by rw [heq]; abel_nf
        _ ≤ ‖f₀ p₁ - f p₁‖ + ‖f₀ p₂ - f p₂‖ := norm_sub_le _ _
        _ < 1 / 4 + 1 / 4 := add_lt_add h1 h2
        _ = 1 / 2 := by ring
    have hp₂B : p₂ ∈ B m := by
      have htri1 : ‖f₀ p₁‖ - ‖f₀ p₂‖ ≤ ‖f₀ p₁ - f₀ p₂‖ := norm_sub_norm_le _ _
      have htri2 : ‖f₀ p₂‖ - ‖f₀ p₁‖ ≤ ‖f₀ p₁ - f₀ p₂‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      exact ⟨by linarith [hp₁A.1], by linarith [hp₁A.2]⟩
    by_cases hp₂U : p₂ ∈ b.chart.val.symm '' ball b.center (2 * b.rad)
    · obtain ⟨y₂, hy₂, hp₂y⟩ := hp₂U
      have hball_inj := (ball_injective_and_immersion b.rad_pos b.alpha_pos b.low_bound
        (fun z hz => patch_of_map hf b.chart ⟨z, b.ball_in_target hz⟩) b.osc_bound
        (fun z hz => ((hball_close m j b hget' z hz).2).trans_le (min_le_left _ _))).1
      have hyeq : y₁ = y₂ := hball_inj hy₁2 (ball_subset_closedBall hy₂) (by
        change f (b.chart.val.symm y₁) = f (b.chart.val.symm y₂)
        rw [hp₁y, hp₂y, heq])
      rw [← hp₁y, ← hp₂y, hyeq]
    · exfalso
      have hsep_p : sep m b ≤ ‖f₀ p₁ - f₀ p₂‖ :=
        hsep_le m b p₁ ⟨y₁, ball_subset_closedBall hy₁, hp₁y⟩ p₂ hp₂B hp₂U
      let m₂ := Nat.floor ‖f₀ p₂‖
      have hp₂A : p₂ ∈ A m₂ := ⟨Nat.floor_le (norm_nonneg _), (Nat.lt_floor_add_one _).le⟩
      have hm_lt : m < m₂ + 3 := by
        have hfl : ‖f₀ p₂‖ < (m₂ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hreal : (m : ℝ) < (m₂ : ℝ) + 3 := by linarith [hp₂B.1]
        exact_mod_cast hreal
      have h1 : ‖f₀ p₁ - f p₁‖ < η m :=
        (hpoint_close p₁ m hp₁A).trans_le (hηMin_le m m (by omega))
      have h2 : ‖f₀ p₂ - f p₂‖ < η m :=
        (hpoint_close p₂ m₂ hp₂A).trans_le (hηMin_le m₂ m hm_lt)
      have hsum : ‖f₀ p₁ - f₀ p₂‖ < 2 * η m := by
        calc ‖f₀ p₁ - f₀ p₂‖
            = ‖(f₀ p₁ - f p₁) - (f₀ p₂ - f p₂)‖ := by rw [heq]; abel_nf
          _ ≤ ‖f₀ p₁ - f p₁‖ + ‖f₀ p₂ - f p₂‖ := norm_sub_le _ _
          _ < η m + η m := add_lt_add h1 h2
          _ = 2 * η m := by ring
      linarith [hη_le_sep m hb_mem]
  have hprop : IsProperMap f := by
    have hcont : Continuous f := smoothMap_continuous hf
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hcont, fun K hK => ?_⟩
    obtain ⟨radK, hradK⟩ := hK.isBounded.subset_closedBall (0 : R q)
    have hsub : f ⁻¹' K ⊆ f₀ ⁻¹' closedBall (0 : R q) (radK + 1) := by
      intro p hp
      have hfp : ‖f p‖ ≤ radK := by simpa [mem_closedBall, dist_zero_right] using hradK hp
      have hq : ‖f₀ p - f p‖ < 1 / 4 := hglobal_quarter p
      have htri : ‖f₀ p‖ ≤ ‖f₀ p - f p‖ + ‖f p‖ := by
        simpa using norm_add_le (f₀ p - f p) (f p)
      simpa [mem_closedBall, dist_zero_right] using (by linarith : ‖f₀ p‖ ≤ radK + 1)
    exact (hf₀.2.2.isCompact_preimage (isCompact_closedBall 0 (radK + 1))).of_isClosed_subset
      (hK.isClosed.preimage hcont) hsub
  exact ⟨himm, hinj, hprop⟩

end ProperEmbeddingOpen

/-! ### 4. Main Theorems: Global Algebraic Embeddings into ℝ^{q, q} and 4D Spacetimes in ℝ^{11, 11} -/

theorem global_algebraic_embedding : GlobalAlgebraicEmbedding := by
  intro n q hn hq M _ _ _ _ _ _
  obtain ⟨C, ρ, A, b, hρ, hA, hgood, hsolve⟩ := global_linear hn hq M
  let U := C.admissible b (Expr.budget A b)
  let inv : (M → R q) → Tensors n M → (M → R q) := fun f h => glue C ρ A b f h
  have hpart1 : ∀ f ∈ U, ∀ g : Tensors n M, SmoothTensor g →
      let F := splitAnsatz f (inv f (g - metric f))
      Immersion n F ∧ same (metricSig (splitSig q) F) g ∧
      (ProperEmbedding n f → ProperEmbedding n F) := by
    intro f hf g hg
    have hmf : SmoothTensor (metric (n := n) f) := metric_smoothTensor hf.1
    have hdiff : SmoothTensor (g - metric (n := n) f) := by
      change (g - metric (n := n) f) ∈ SmoothTensorSubmodule n M
      exact (SmoothTensorSubmodule n M).sub_mem hg hmf
    obtain ⟨hv_sm, hv_inv⟩ := hsolve f hf (g - metric (n := n) f) hdiff
    have hf_imm : Immersion n f := admissible_immersion hA hf
    have hmetric : same (metricSig (n := n) (splitSig q) (splitAnsatz f (inv f (g - metric f)))) g := by
      intro c x hx
      have h1 := metricSig_splitAnsatz hf.1 hv_sm c hx
      have h2 := hv_inv c hx
      rw [h1]
      change metric f c x + linearized f (inv f (g - metric f)) c x = g c x
      rw [h2]
      change metric f c x + (g c x - metric f c x) = g c x
      abel
    exact ⟨splitAnsatz_immersion hf_imm hv_sm, hmetric,
      fun hprop => splitAnsatz_properEmbedding hprop hv_sm⟩
  refine ⟨U, hgood, inv, hpart1, ?_⟩
  intro f₀ hf₀
  obtain ⟨w, hw⟩ := properEmbedding_open hf₀
  obtain ⟨f, hfU, hclose⟩ := hgood.2.2 f₀ hf₀.1.1 w
  have hf_prop : ProperEmbedding n f := hw f (hgood.1 f hfU).1 hclose
  refine ⟨f, hfU, hf_prop, fun g hg => ?_⟩
  obtain ⟨_, hmet, hprop_imp⟩ := hpart1 f hfU g hg
  exact ⟨hprop_imp hf_prop, hmet⟩

theorem spacetime_4d_algebraic_embedding : Spacetime4DAlgebraicEmbedding := by
  intro M _ _ _ _ _ _ ⟨f₀, hf₀⟩
  obtain ⟨U, _, inv, _, hprop_ex⟩ :=
    global_algebraic_embedding 4 11 (by decide) (by decide) M
  obtain ⟨f, _, hf_prop, hsolve⟩ := hprop_ex f₀ hf₀
  exact ⟨f, inv f, hf_prop, fun g hg _ => hsolve g hg⟩

end Gromov.Lorentz
end
