module
public import wave3.analytic_targets.align
@[expose] public section
noncomputable section
namespace Wave3.AnalyticTargets
open Gromov Gromov.Targets Gromov.Curved Gromov.Curved.Conormal.Analytic
open scoped Manifold ContDiff
open Topology Set Filter
variable {q : ℕ} {N : Type} [TopologicalSpace N] {A : ChartedSpace (R q) N}
    [B : ChartedSpace (R q) N] (hs : A.atlas ⊆ B.atlas) {h : @Tensors q N _ A}
    [IsManifold 𝓘(ℝ,R q) ∞ N]

omit B [IsManifold 𝓘(ℝ,R q) ∞ N] in
lemma target_eq {e : OpenPartialHomeomorph N (R q)} {d : @Chart q N _ A}
    (ht : @Translation q N _ A h e d) : e.target = d.val.target := by
  obtain ⟨f,_,rfl⟩ := ht
  rfl

include hs in
theorem metric (hh : @SmoothTensor q N _ A h)
    (ht : ∀ e : Chart q N, ∃ d, @Translation q N _ A h e.val d) :
    ∃ H : Tensors q N, SmoothTensor H ∧
      ∀ e : Chart q N, ∀ d, @Translation q N _ A h e.val d →
      ∀ x ∈ e.val.target, H e x = h d x := by
  choose D hD using ht
  let H : Tensors q N := fun e => h (D e)
  have he (e) : @Aligned q N _ A h e.val (H e) := @align q N _ A h _ _ (hD e)
  refine ⟨H,⟨?_,?_,?_⟩,fun e d hd =>
    unique hs (he e) (@align q N _ A h _ _ hd)⟩
  · intro e
    rw [target_eq (hD e)]
    exact hh.1 (D e)
  · intro e
    rw [target_eq (hD e)]
    exact hh.2.1 (D e)
  · intro d e x hx hy i j
    have hg := compare hs (he d) (he e) (d.val.symm x) (d.val.map_target hx) hy
      (basisVector i) (basisVector j)
    rw [d.val.right_inv hx] at hg
    have hl : contract (H d x) (basisVector i) (basisVector j) = H d x i j := by
      simp [contract,basisVector,Pi.single_apply,mul_ite]
    rw [← hl,hg]
    unfold contract J changeCoord
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end Wave3.AnalyticTargets
