module
public import wave3.center_symmetry.box
@[expose] public section
noncomputable section
namespace Wave3.Center
open YMMassGap MeasureTheory Filter Topology Set

namespace Box
variable {N r R : ℕ} [Fintype (Inside N R)] [Fintype (Inside N r)] {f : Obs}

lemma avg_mul (U : ConfigZ4) (f : Obs) :
    avg N R f U = ∫ X, f (U * fill 1 X) ∂piHaar (Inside N R) := by
  let a : Sample N R := fun i => U i.val
  have he (X : Sample N R) : U * fill 1 X = fill U (piMulEquiv a 1 X) := by
    funext l
    rw [Pi.mul_apply]
    by_cases h : active 0 N R l
    · rw [fill_of _ _ _ h,fill_of _ _ _ h]
      simp [piMulEquiv,a]
    · rw [fill_off _ _ _ h,fill_off _ _ _ h,Pi.one_apply,mul_one]
  simp only [he]
  exact ((measurePreserving_piHaar_mul a 1).integral_comp' (fun X => f (fill U X))).symm

omit [Fintype (Inside N r)] in
lemma avg_small_mul (h : r ≤ R) (U : ConfigZ4) (f : Obs) (Y : Sample N r) :
    (∫ X, f (fill U X * fill 1 Y) ∂piHaar (Inside N R)) = avg N R f U := by
  let b : Sample N R := fun i => fill 1 Y i.val
  have he (X : Sample N R) : fill U X * fill 1 Y = fill U (piMulEquiv 1 b X) := by
    funext l
    rw [Pi.mul_apply]
    by_cases ha : active 0 N R l
    · rw [fill_of _ _ _ ha,fill_of _ _ _ ha]
      simp [piMulEquiv,b]
    · have h' : ¬ active 0 N r l := fun e => ha (nested h e)
      rw [fill_off _ _ _ ha,fill_off _ _ _ h',fill_off _ _ _ ha,Pi.one_apply,mul_one]
  simp only [he]
  exact (measurePreserving_piHaar_mul 1 b).integral_comp' (fun X => f (fill U X))

theorem avg_tower (h : r ≤ R) (hf : Continuous f) (U : ConfigZ4) :
    avg N R (avg N r f) U = avg N R f U := by
  let F (X : Sample N R) (Y : Sample N r) := f (fill U X * fill 1 Y)
  have hc : Continuous (Function.uncurry F) :=
    hf.comp (((fill_right U).comp continuous_fst).mul ((fill_right 1).comp continuous_snd))
  have hi : Integrable (Function.uncurry F)
      ((piHaar (Inside N R)).prod (piHaar (Inside N r))) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : avg N R (avg N r f) U =
      ∫ X, ∫ Y, F X Y ∂piHaar (Inside N r) ∂piHaar (Inside N R) := by
    exact integral_congr_ae (Eventually.of_forall fun X => avg_mul (fill U X) f)
  rw [he,integral_integral_swap hi]
  unfold F
  simp [avg_small_mul h]

end Box
end Wave3.Center
