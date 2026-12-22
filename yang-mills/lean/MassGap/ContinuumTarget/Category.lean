module

public import MassGap.ContinuumTarget.Probe
public import Mathlib.Topology.Baire.Lemmas

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter

namespace YMMassGap.ContinuumTarget
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {E : Type*} [TopologicalSpace E]

def LocallyTotal (A : E → H) : Prop :=
  ∀ U : Set E, IsOpen U → U.Nonempty → Dense (Submodule.span ℂ (A '' U) : Set H)

theorem locallyTotal_of_dense [AddCommGroup E] [ContinuousAdd E]
    [Module ℂ E] [ContinuousSMul ℂ E] {A : E →L[ℂ] H} (hd : DenseRange A) :
    LocallyTotal A := by
  intro U hu hn
  let V := Submodule.span ℂ (A '' U)
  let W := V.comap A.toLinearMap
  have hw : U ⊆ (W : Set E) :=
    fun x hx => Submodule.subset_span (mem_image_of_mem A hx)
  have he : W = ⊤ := W.eq_top_of_nonempty_interior'
    (hn.mono (hu.subset_interior_iff.mpr hw))
  refine Dense.mono (s₁ := range A) ?_ hd
  rintro _ ⟨x,rfl⟩
  exact Submodule.eq_top_iff'.mp he x

namespace Sector
variable [CompleteSpace H] (S : Sector H) {A : E → H} {Δ : ℝ}

theorem sparse_closed (hA : Continuous A) (Δ : ℝ) :
    IsClosed {u | S.Sparse (S.center (A u)) Δ} := by
  let B (u : E) := S.center (A u)
  have hc : Continuous B :=
    hA.sub ((continuous_const.inner (𝕜 := ℂ) hA).smul continuous_const)
  have he : {u | S.Sparse (S.center (A u)) Δ} =
      ⋂ t : Ici (0:ℝ), {u | (inner ℂ (B u) (S.T t (B u))).re ≤ Real.exp (-Δ*t) * ‖B u‖^2} := by
    ext u
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h t => S.decay_of_support (S.support_of_sparse h) t.property,
      fun h => ⟨‖B u‖^2,fun R => ⟨max 0 R,le_max_right _ _,h ⟨_,le_max_left _ _⟩⟩⟩⟩
  rw [he]
  exact isClosed_iInter fun t =>
    isClosed_le (Complex.continuous_re.comp (hc.inner (𝕜 := ℂ) ((S.T t).continuous.comp hc)))
      (continuous_const.mul (hc.norm.pow 2))

theorem gap_of_nonmeagre (hA : Continuous A) (ht : LocallyTotal A)
    (h : ¬ IsMeagre {u | ∃ Δ : ℝ, 0 < Δ ∧ S.Sparse (S.center (A u)) Δ}) :
    ∃ Δ, S.HasGap Δ := by
  let d (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  let P (n : ℕ) := {u | S.Sparse (S.center (A u)) (d n)}
  have sub : {u | ∃ Δ : ℝ, 0 < Δ ∧ S.Sparse (S.center (A u)) Δ} ⊆ ⋃ n, P n := by
    rintro u ⟨b,hb,hs⟩
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hb
    refine mem_iUnion.mpr ⟨n,‖S.center (A u)‖^2,fun R =>
      ⟨max 0 R,le_max_right _ _,S.decay_of_support ?_ (le_max_left _ _)⟩⟩
    filter_upwards [S.support_of_sparse hs] with p hp using hn.le.trans hp
  obtain ⟨n,hn⟩ : ∃ n, (interior (P n)).Nonempty := by
    by_contra! hh
    refine h (IsMeagre.mono sub (isMeagre_iUnion fun n => IsNowhereDense.isMeagre ?_))
    rw [IsNowhereDense, (show IsClosed (P n) from S.sparse_closed hA (d n)).closure_eq]
    exact hh n
  refine ⟨d n, (S.gap_iff_total (ht _ isOpen_interior hn)).mpr ⟨by unfold d; positivity,?_⟩⟩
  rintro _ ⟨u,hu,rfl⟩
  exact interior_subset hu

theorem gap_iff_nonmeagre [BaireSpace E] [Nonempty E]
    (hA : Continuous A) (ht : LocallyTotal A) :
    (∃ Δ, S.HasGap Δ) ↔ ¬ IsMeagre {u | ∃ Δ : ℝ, 0 < Δ ∧ S.Sparse (S.center (A u)) Δ} := by
  refine ⟨fun ⟨Δ,hg⟩ hm => not_isMeagre_of_isOpen isOpen_univ
    (univ_nonempty (α := E)) (IsMeagre.mono ?_ hm),S.gap_of_nonmeagre hA ht⟩
  intro u _
  exact ⟨Δ,hg.1,‖S.center (A u)‖^2,fun R =>
    ⟨max 0 R,le_max_right _ _,(S.gap_iff_decay.mp hg).2 _ (le_max_left _ _) _ (S.centered _)⟩⟩

end Sector
end YMMassGap.ContinuumTarget
