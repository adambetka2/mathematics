module

public import MassGap.Lattice.Slab.Patch

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

open Excitation

namespace Patch
variable {K : ℕ} {e f : CubeLink K} {q : Face K} {F : Field K → ℝ} {b : ℝ}

lemma cross_sum (b : ℝ) (e f : CubeLink K) (hm : Measurable F) (hu : ∀ W, |F W| ≤ 1) :
    gibbsExpect (exterior e f b) (fun W => F W * energy (faces e f) W) =
      ∑ q ∈ faces e f, gibbsExpect (exterior e f b) (fun W => F W * cubePlaqVal K q W) := by
  unfold gibbsExpect
  have hi (q : Face K) :
      Integrable (fun W => F W * cubePlaqVal K q W * gibbsWeight (exterior e f b) W)
        (piHaar (CubeLink K)) := by
    refine integrable_mul_gibbsWeight (F := fun W => F W * cubePlaqVal K q W)
      (exterior_meas _ _ _) (exterior_bound _ _ _) (hm.mul (measurable_cubePlaqVal _ _))
        ⟨1,fun W => ?_⟩
    rw [abs_mul]
    exact (mul_le_mul (hu W) (abs_cubePlaqVal_le_one _ q W) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have eq (W : Field K) : F W * energy (faces e f) W * gibbsWeight (exterior e f b) W =
      ∑ q ∈ faces e f, F W * cubePlaqVal K q W * gibbsWeight (exterior e f b) W := by
    rw [energy,Finset.mul_sum,Finset.sum_mul]
  simp_rw [eq]
  rw [integral_finsetSum _ (fun q _ => hi q),Finset.mul_sum]

lemma local_bound (hb : Window b) (he : e.2 = 0) (hf : f.2 = 0)
    (hm : Measurable F) (hu : ∀ W, |F W| ≤ 1) (ho : OddOn e F)
    {l : ℝ} (hl : |l| ≤ 1)
    (hfirst : (∑ q ∈ faces e f,
       gibbsExpect (exterior e f b) (fun W => F W * cubePlaqVal K q W)) = l) :
    |gibbsExpect (wilsonCubeAction K b) F - b*l| ≤ 256*b^2 := by
  rw [split_action e f]
  refine first_order hb (exterior_meas _ _ _) (exterior_bound _ _ _)
    (energy_meas _) (fun W => (energy_abs _ W).trans ?_) hm hu
    (vanishes _ (Or.inl rfl) ho) ((cross_sum b e f hm hu).trans hfirst) hl
  exact_mod_cast faces_card he hf

lemma odd_face (hq : q ∈ cubePlaqSet K) (he : rooted e ∈ cubePlaqLinks K q) :
    OddOn e (cubePlaqVal K q) := by
  intro W
  rw [flip, cubePlaqVal_update_negOne hq]
  exact ite_eq_left he

theorem separated_estimate (hb : Window b) (he : e.2 = 0) (hf : f.2 = 0)
    (hm : Measurable F) (hu : ∀ W, |F W| ≤ 1) (ho : OddOn e F) (ho' : OddOn f F)
    (hs : ∀ q ∈ cubePlaqSet K, ¬ (rooted e ∈ cubePlaqLinks K q ∧ rooted f ∈ cubePlaqLinks K q)) :
    |gibbsExpect (wilsonCubeAction K b) F| ≤ 256*b^2 := by
  have hz := local_bound hb he hf hm hu ho (l := 0) (by norm_num)
    (Finset.sum_eq_zero fun q hq =>
      cross b ho ho' (faces_sub e f hq) (hs q (faces_sub e f hq)))
  simpa only [mul_zero,sub_zero] using hz

end Patch

end YMMassGap.Slab
end
