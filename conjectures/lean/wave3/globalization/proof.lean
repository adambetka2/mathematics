module
public import wave3.globalization.glue
@[expose] public section
noncomputable section
namespace Wave3.Global
open scoped ContDiff Manifold
open Topology
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {p : ℕ}

theorem gromov54_compact {g : TM I M → ℝ} (hp : 2 ≤ p) (ho : Odd p) (hg : Tensor I p g) :
    Embedded I p g := by
  have roots (a : ℝ) : ∃ c : ℝ, c^p = a := by
    have hn : p ≠ 0 := by omega
    by_cases ha : 0 ≤ a
    · exact ⟨a ^ ((p:ℝ)⁻¹),Real.rpow_inv_natCast_pow ha hn⟩
    exact ⟨-((-a) ^ ((p:ℝ)⁻¹)),by
      rw [ho.neg_pow,Real.rpow_inv_natCast_pow (neg_nonneg.mpr (le_of_not_ge ha)) hn,neg_neg]⟩
  obtain ⟨m,l,hl⟩ := unpack roots (glue hp hg)
  have ex (i : Fin m) : ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ d I f = (l i).val :=
    (l i).property
  choose f hf ef using ex
  obtain ⟨n,e,he,ei,ed⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  let Z (i : Fin n) : M → ℝ := EuclideanSpace.proj i ∘ e
  have hz (i : Fin n) : ContMDiff I 𝓘(ℝ) ∞ (Z i) :=
    ((EuclideanSpace.proj i).contDiff.contMDiff).comp he
  have dz (i : Fin n) (w : TM I M) : d I (Z i) w =
      mvfderiv I e w.1 w.2 i := by
    let P : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hP : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ P := P.contDiff.contMDiff
    change mvfderiv I (P ∘ e) w.1 w.2 = _
    rw [mvfderiv_comp_apply w.1 (hP.mdifferentiable (by simp) _) (he.mdifferentiable (by simp) _),
      mvfderiv_eq_fderiv,P.fderiv]
    rfl
  let F : Fin (n+(n+m)) → M → ℝ := Fin.append Z (Fin.append (-Z) f)
  have hF (i) : ContMDiff I 𝓘(ℝ) ∞ (F i) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [F] using hz j
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simp only [F,Fin.append_right,Fin.append_left,Pi.neg_apply]; exact (hz k).neg
      · simpa [F] using hf k
  refine ⟨_,F,hF,?_,?_,?_⟩
  · refine ((continuous_pi fun i => (hF i).continuous).isClosedEmbedding ?_).isEmbedding
    intro x y heq
    apply ei.injective
    ext i
    simpa [F,Z] using congrFun heq (Fin.castAdd (n+m) i)
  · intro x v w heq
    apply ed x
    change mvfderiv I e x v = mvfderiv I e x w
    ext i
    have hh : d I (Z i) ⟨x,v⟩ = d I (Z i) ⟨x,w⟩ := by
      simpa [F] using congrFun heq (Fin.castAdd (n+m) i)
    rw [dz,dz] at hh
    exact hh
  · intro w
    have neg (j : Fin n) : d I (-Z j) w = -d I (Z j) w := by simp [d,mvfderiv_neg]
    simp only [F,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Pi.neg_apply,neg,
      ho.neg_pow,Finset.sum_neg_distrib,ef,hl]
    abel
end Wave3.Global
