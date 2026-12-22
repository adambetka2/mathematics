module

public import MassGap.Lattice.Slab.Cover

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

open Excitation Patch
namespace Fit

variable {K : ℕ} {e f : CubeLink K} {q : Face K}

def sum (w : Face K → ℝ) (s : Finset (Face K)) (W : Patch.Field K) :=
  ∑ r ∈ s, w r * cubePlaqVal K r W

lemma meas (w : Face K → ℝ) (s : Finset (Face K)) : Measurable (sum w s) :=
  Finset.measurable_sum _ fun r _ => measurable_const.mul (measurable_cubePlaqVal K r)

lemma bound (w : Face K → ℝ) (s : Finset (Face K)) (W : Patch.Field K) :
    |sum w s W| ≤ ∑ r ∈ s, |w r| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cubePlaqVal_le_one K r W)

def rest (w : Face K → ℝ) (e f : CubeLink K) := sum w (cubePlaqSet K \ faces e f)

variable (w : Face K → ℝ)

lemma rest_meas (e f : CubeLink K) : Measurable (rest w e f) := meas _ _
lemma rest_bound (e f : CubeLink K) : ∃ B, ∀ U, |rest w e f U| ≤ B :=
  ⟨_,bound _ _⟩

lemma free {l : CubeLink K} (hl : l = e ∨ l = f) (W : Patch.Field K) (u : SU2) :
    rest w e f (Function.update W l u) = rest w e f W := by
  unfold rest sum
  refine Finset.sum_congr rfl fun r hr => congrArg (w r * ·) (cubePlaqVal_update_indep (e := l) ?_ W u)
  obtain ⟨hr,hn⟩ := Finset.mem_sdiff.mp hr
  intro h
  have ht : r ∈ touches l := Finset.mem_filter.mpr ⟨hr,h⟩
  rcases hl with rfl | rfl
  · exact hn (Finset.mem_union.mpr (Or.inl ht))
  · exact hn (Finset.mem_union.mpr (Or.inr ht))

lemma odd {l : CubeLink K} {F : Patch.Field K → ℝ}
    (hl : l = e ∨ l = f) (ho : OddOn l F) : gibbsExpect (rest w e f) F = 0 := by
  unfold gibbsExpect
  have hh : ∫ W, F W * gibbsWeight (rest w e f) W ∂piHaar (CubeLink K) = 0 := by
    refine integral_piHaar_eq_zero_of_negOne_flip l fun W => ?_
    change F (Patch.flip l W) * gibbsWeight _ _ = _
    rw [ho,gibbsWeight,free w hl,neg_mul]; rfl
  rw [hh,mul_zero]

lemma square (hq : q ∈ cubePlaqSet K) (he : rooted e ∈ cubePlaqLinks K q) :
    gibbsExpect (rest w e f) (fun W => cubePlaqVal K q W * cubePlaqVal K q W) = 1/4 := by
  let S := rest w e f
  let p := cubePlaqVal K q
  obtain ⟨B,hB⟩ := rest_bound w e f
  have hp := measurable_cubePlaqVal K q
  let J := fun W => p W * p W * gibbsWeight S W
  have hm : Measurable J :=
    (hp.mul hp).mul (Real.continuous_exp.measurable.comp (rest_meas w e f))
  have hbd (W) : |J W| ≤ Real.exp B := by
    have hu := abs_cubePlaqVal_le_one K q W
    unfold J gibbsWeight
    rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_left (Real.exp_pos _).le ?_).trans
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB W)))
    exact (mul_le_mul hu hu (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hav (W : Patch.Field K) :
      ∫ u, J (Function.update W e u) ∂su2Haar = (1/4:ℝ) * gibbsWeight S W := by
    have hh := integral_su2Haar_cubePlaqVal_pow hq (e := e) he W (fun x => x^2)
    rw [integral_su2Haar_normTrace_sq] at hh
    simp only [J, S, gibbsWeight,free (e := e) (f := f) w (Or.inl rfl),
      ← sq, integral_mul_const, p]
    exact congrArg (· * Real.exp (S W)) hh
  change (gibbsPartition S)⁻¹ * (∫ W, J W ∂piHaar (CubeLink K)) = _
  rw [integral_piHaar_single_link e J hm hbd]
  simp_rw [hav]
  rw [integral_const_mul]
  change (gibbsPartition S)⁻¹ * (1/4 * gibbsPartition S) = _
  have hz : 0 < gibbsPartition S := gibbsPartition_pos (rest_meas _ _ _) ⟨B,hB⟩
  field_simp [hz.ne']

lemma cross_zero {r : Face K} (hq : q ∈ cubePlaqSet K) (hr : r ∈ cubePlaqSet K)
    (hne : rooted e ≠ rooted f) (he : rooted e ∈ cubePlaqLinks K q)
    (hf : rooted f ∈ cubePlaqLinks K q) (h : r ≠ q) :
    gibbsExpect (rest w e f) (fun W => cubePlaqVal K q W * cubePlaqVal K r W) = 0 := by
  have avoid {l : CubeLink K} (hl : l = e ∨ l = f)
      (hm : rooted l ∈ cubePlaqLinks K q) (hn : rooted l ∉ cubePlaqLinks K r) :
      gibbsExpect (rest w e f) (fun W => cubePlaqVal K q W * cubePlaqVal K r W) = 0 := by
    refine odd w hl fun W => ?_
    rw [odd_face hq hm,Patch.flip,cubePlaqVal_update_negOne hr]
    simp only [rooted,cubePlaqLinks] at hn
    simp [hn]
  by_cases hh : rooted e ∈ cubePlaqLinks K r
  · exact avoid (Or.inr rfl) hf (fun h' => h (Strip.identify hr hq hne hh h' he hf))
  · exact avoid (Or.inl rfl) he hh

lemma response (u : Face K → ℝ) (hq : q ∈ cubePlaqSet K)
    (hne : rooted e ≠ rooted f) (he : rooted e ∈ cubePlaqLinks K q)
    (hf : rooted f ∈ cubePlaqLinks K q) :
    gibbsExpect (rest w e f) (fun W => cubePlaqVal K q W * sum u (faces e f) W) =
      u q * (1/4) := by
  let F := fun r W => u r * (cubePlaqVal K q W * cubePlaqVal K r W)
  let S := rest w e f
  have hi (r : Face K) :
      Integrable (fun W => F r W * gibbsWeight S W) (piHaar (CubeLink K)) := by
    refine integrable_mul_gibbsWeight (F := F r) (rest_meas _ _ _) (rest_bound _ _ _)
      (measurable_const.mul ((measurable_cubePlaqVal _ _).mul (measurable_cubePlaqVal _ _)))
      ⟨|u r|,fun W => ?_⟩
    unfold F
    rw [abs_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((mul_le_of_le_one_right (abs_nonneg _) (abs_cubePlaqVal_le_one _ _ W)).trans
        (abs_cubePlaqVal_le_one _ _ W))
  have eq (W : Patch.Field K) : cubePlaqVal K q W * sum u (faces e f) W * gibbsWeight S W =
      ∑ r ∈ faces e f, F r W * gibbsWeight S W := by
    rw [sum,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by unfold F; ring
  have hm : q ∈ faces e f := Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hq,he⟩))
  have hh : gibbsExpect S (fun W => cubePlaqVal K q W * sum u (faces e f) W) =
      ∑ r ∈ faces e f, gibbsExpect S (F r) := by
    unfold gibbsExpect
    simp_rw [eq]
    rw [integral_finsetSum _ (fun r _ => hi r),Finset.mul_sum]
  change gibbsExpect S _ = _
  rw [hh,Finset.sum_eq_single_of_mem q hm]
  · unfold F S
    rw [gibbsExpect_const_mul,square w hq he]
  · intro r hr hn
    unfold F S
    rw [gibbsExpect_const_mul,cross_zero w hq (faces_sub e f hr) hne he hf hn,mul_zero]

theorem local_square {b : ℝ} (hb : Window b) (hs : (faces e f).card ≤ 12)
    (hq : q ∈ cubePlaqSet K) (hne : rooted e ≠ rooted f)
    (he : rooted e ∈ cubePlaqLinks K q) (hf : rooted f ∈ cubePlaqLinks K q)
    (hw : ∀ r ∈ faces e f, |w r| ≤ b) (hval : w q = b) :
    |gibbsExpect (sum w (cubePlaqSet K)) (cubePlaqVal K q) - b*(1/4)| ≤ 256*b^2 := by
  let u := fun r => w r / b
  have hsplit : sum w (cubePlaqSet K) = fun W => rest w e f W + b * sum u (faces e f) W := by
    funext W
    have heq : b * sum u (faces e f) W = sum w (faces e f) W := by
      rw [sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by
        rw [← mul_assoc,show b * u r = w r from mul_div_cancel₀ _ hb.1.ne']
    rw [heq]
    exact (Finset.sum_sdiff (faces_sub e f)).symm
  rw [hsplit]
  refine first_order hb (rest_meas _ _ _) (rest_bound _ _ _) (meas _ _) ?_
    (measurable_cubePlaqVal K q) (abs_cubePlaqVal_le_one K q)
    (odd w (Or.inl rfl) (odd_face hq he)) ?_ (by norm_num)
  · intro W
    refine (bound _ _ W).trans ((Finset.sum_le_sum (g := fun _ => 1) ?_).trans ?_)
    · intro r hr
      rw [show u r = w r/b from rfl,abs_div,abs_of_pos hb.1]
      exact (div_le_one hb.1).mpr (hw r hr)
    · simpa using (show ((faces e f).card : ℝ) ≤ 12 by exact_mod_cast hs)
  · rw [response w u hq hne he hf,show u q = 1 by unfold u; rw [hval,div_self hb.1.ne'],one_mul]

end Fit

end YMMassGap.Slab
end
