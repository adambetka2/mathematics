module

public import Gromov.Physics.Shrinking

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Scaling
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash

variable {E F P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem iterated_comp_at (j : ℕ) {f : E → F} (B : P →L[ℝ] E)
    {x : P} (hf : ContDiffAt ℝ ∞ f (B x)) :
    iteratedFDeriv ℝ j (f ∘ B) x =
      (iteratedFDeriv ℝ j f (B x)).compContinuousLinearMap (fun _ => B) := by
  obtain ⟨U,hu,hx,hs⟩ := hf.contDiffOn' (m := (j : ℕ∞ω)) (by simp) (by simp)
  simp at hs
  have ho := (hu.preimage B.continuous).uniqueDiffOn (𝕜 := ℝ)
  have hi : x ∈ B ⁻¹' U := hx
  have he := B.iteratedFDerivWithin_comp_right hs hu.uniqueDiffOn ho hx (i := j) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv ho ((hf.comp x B.contDiff.contDiffAt).of_le (by simp)) hi,
    iteratedFDerivWithin_eq_iteratedFDeriv hu.uniqueDiffOn (hf.of_le (by simp)) hx] at he
  exact he

theorem fiber_at (j : ℕ) {f : P × E → F} {p : P} {x : E}
    (hf : ContDiffAt ℝ ∞ f (p,x)) :
    iteratedFDeriv ℝ j (fun y => f (p,y)) x =
      (iteratedFDeriv ℝ j f (p,x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ P E) := by
  let B := ContinuousLinearMap.inr ℝ P E
  let g (w : P × E) := f ((p,0) + w)
  have hh : ContDiffAt ℝ ∞ g (B x) := by
    have hc : ContDiffAt ℝ ∞ f ((p,0) + B x) := by simpa [B] using hf
    exact hc.comp (f := fun w => (p,0) + w) (B x) (contDiffAt_const.add contDiffAt_id)
  have he := iterated_comp_at j B hh
  have hg : g ∘ B = fun y => f (p,y) := by ext y; simp [g,B]
  rw [hg] at he
  unfold g at he
  rw [iteratedFDeriv_comp_add_left] at he
  simpa only [B, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero,zero_add] using he

theorem spatial_smooth (k : ℕ) {f : P × Vec 3 → F} {U : Set (P × Vec 3)}
    (hu : IsOpen U) (hf : ∀ p ∈ U, ContDiffAt ℝ ∞ f p) {p : P × Vec 3} (hp : p ∈ U) :
    ContDiffAt ℝ ∞ (fun w : P × Vec 3 => Gromov.Targets.jet k (fun y => f (w.1,y)) w.2) p := by
  apply contDiffAt_pi.mpr
  intro i
  let T := ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
    (fun _ : Fin i.val => ContinuousLinearMap.inr ℝ P (Vec 3))
  have hs : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ i.val f) p :=
    (hf _ hp).iteratedFDeriv_right (by simp)
  apply (T.contDiff.contDiffAt.comp p hs).congr_of_eventuallyEq
  filter_upwards [hu.mem_nhds hp] with w hw
  exact fiber_at i.val (hf _ hw)

end Gromov.Physics.Scaling
