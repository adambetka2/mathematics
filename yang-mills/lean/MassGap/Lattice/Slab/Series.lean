module

public import MassGap.Lattice.Slab.Join

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

open Excitation Patch
namespace Strip

variable {K : ℕ} (h : 2 ≤ K)

variable (b : ℝ)

lemma insert_energy {F : Patch.Field K → ℝ} (hm : Measurable F) {M : ℝ}
    (hu : ∀ W, |F W| ≤ M) :
    gibbsExpect (outside h b) (fun W => F W * energy (nearby h) W) =
      ∑ q ∈ nearby h, gibbsExpect (outside h b) (fun W => F W * cubePlaqVal K q W) := by
  unfold gibbsExpect
  have hi (q : Face K) :
      Integrable (fun W => F W * cubePlaqVal K q W * gibbsWeight (outside h b) W)
        (piHaar (CubeLink K)) := by
    refine integrable_mul_gibbsWeight (F := fun W => F W * cubePlaqVal K q W)
      (measurable h b) (bounded h b) (hm.mul (measurable_cubePlaqVal _ _))
        ⟨M,fun W => ?_⟩
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cubePlaqVal_le_one _ q W)).trans (hu W)
  have eq (W : Patch.Field K) : F W * energy (nearby h) W * gibbsWeight (outside h b) W =
      ∑ q ∈ nearby h, F W * cubePlaqVal K q W * gibbsWeight (outside h b) W := by
    rw [energy,Finset.mul_sum,Finset.sum_mul]
  simp_rw [eq]
  rw [integral_finsetSum _ (fun q _ => hi q),Finset.mul_sum]

lemma linear_zero :
    gibbsExpect (outside h b) (fun W => loop K W * energy (nearby h) W) = 0 := by
  rw [insert_energy h b loop_meas loop_abs]
  refine Finset.sum_eq_zero fun q hq => ?_
  have hq' := sub h hq
  have avoid {l : CubeLink K} (hl : l ∈ links h) (ho : OddOn l (loop K))
      (hm : rooted l ∉ cubePlaqLinks K q) :
      gibbsExpect (outside h b) (fun W => loop K W * cubePlaqVal K q W) = 0 := by
    refine zero_of_odd h b hl fun W => ?_
    rw [ho,Patch.flip,cubePlaqVal_update_negOne hq']
    simp only [rooted,cubePlaqLinks] at hm
    simp [hm]
  by_cases he : rooted (low h) ∈ cubePlaqLinks K q
  · apply avoid (l := high h) (by simp [links]) (rect_flip_high _)
    rw [(roots h).2.2.1]
    rw [(roots h).1] at he
    exact fun hh => no_span _ _ _ ⟨he,hh⟩
  · exact avoid (l := low h) (by simp [links]) (rect_flip_low _) he

lemma sum_pairs :
    (∑ q ∈ nearby h, ∑ r ∈ nearby h, pair h b q r) = 1/8 := by
  have row (q : Face K) (hq : q ∈ nearby h) :
      (∑ r ∈ nearby h, pair h b q r) =
        (if q = a h then 1/16 else 0) + (if q = c h then 1/16 else 0) := by
    have d := distinct h
    by_cases ha : q = a h
    · subst q
      rw [Finset.sum_eq_single_of_mem (c h) (cnear h),pair_value]
      · simp [d]
      · intro r hr hn
        by_contra hh
        rcases classification h b (amem h) (sub h hr) hh with hk | hk
        · exact hn hk.2
        · exact d hk.2
    by_cases hc : q = c h
    · subst q
      rw [Finset.sum_eq_single_of_mem (a h) (anear h),pair_symm,pair_value]
      · simp [d.symm]
      · intro r hr hn
        by_contra hh
        rcases classification h b (cmem h) (sub h hr) hh with hk | hk
        · exact d.symm hk.1
        · exact hn hk.1
    rw [ite_eq_right ha,ite_eq_right hc,add_zero]
    refine Finset.sum_eq_zero fun r hr => ?_
    by_contra hh
    rcases classification h b (sub h hq) (sub h hr) hh with hk | hk
    · exact ha hk.1
    · exact hc hk.2
  rw [Finset.sum_congr rfl row,Finset.sum_add_distrib]
  simp [anear,cnear]
  norm_num

lemma quadratic :
    gibbsExpect (outside h b) (fun W => loop K W * energy (nearby h) W * energy (nearby h) W) =
      1/8 := by
  have hu (W : Patch.Field K) : |loop K W * energy (nearby h) W| ≤ ((nearby h).card : ℝ) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (loop_abs W)).trans (energy_abs _ W)
  rw [insert_energy h b (F := fun W => loop K W * energy (nearby h) W)
    (loop_meas.mul (energy_meas _)) hu]
  refine (Finset.sum_congr rfl ?_).trans (sum_pairs h b)
  intro q _
  have eq (W) : loop K W * energy (nearby h) W * cubePlaqVal K q W =
      loop K W * cubePlaqVal K q W * energy (nearby h) W := by ring
  simp_rw [eq]
  refine insert_energy h b (F := fun W => loop K W * cubePlaqVal K q W)
    (loop_meas.mul (measurable_cubePlaqVal _ _)) (M := 1) (fun W => ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cubePlaqVal_le_one _ _ W)).trans (loop_abs W)

include h in
theorem rectangle_cube {d : ℝ} (hd : 0 < d) (hs : d ≤ 1/120) :
    |wilsonCubeExpect K d rectangle - d^2/16| ≤ 60000*d^3 := by
  change |gibbsExpect (wilsonCubeAction K d) (loop K) - d^2/16| ≤ _
  rw [split h]
  refine second_order hd hs (measurable h d) (bounded h d) (energy_meas _)
    (fun W => (energy_abs _ W).trans ?_) loop_meas loop_abs
    (zero_of_odd h d (l := low h) (by simp [links]) (rect_flip_low _))
    (linear_zero h d) (quadratic h d)
  exact_mod_cast local_card h

end Strip

end YMMassGap.Slab
end
