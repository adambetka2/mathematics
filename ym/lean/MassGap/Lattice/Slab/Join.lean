module

public import MassGap.Lattice.Slab.Cover

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

open Excitation Patch
namespace Strip

variable {K : ℕ} (h : 2 ≤ K)

lemma update (e : CubeLink K) (W : Patch.Field K) (l : LinkZ4) (u : SU2) :
    extendCubeConfig K (Function.update W e u) l =
      if l = rooted e then u else extendCubeConfig K W l := by
  by_cases hl : l = rooted e
  · subst l
    have hnorm := siteZ4Norm_cubeToZ4_le K e.1
    simp only [extendCubeConfig, rooted, hnorm, ↓reduceDIte, ↓reduceIte]
    rw [z4ToCube_cubeToZ4 K e.1 hnorm]
    exact Function.update_self _ _ _
  · rw [ite_eq_right hl]
    by_cases hn : siteZ4Norm l.1 ≤ K
    · simp only [extendCubeConfig, hn, ↓reduceDIte]
      have hne : (z4ToCube K l.1 hn, l.2) ≠ e := by
        intro he
        apply hl
        rw [← he]; simp [rooted,cubeToZ4_z4ToCube]
      simp [Function.update,hne]
    · simp only [extendCubeConfig,hn,↓reduceDIte]

lemma average (b : ℝ) {l : CubeLink K} (hl : l ∈ links h)
    {F G : Patch.Field K → ℝ} (hf : Measurable F) (hu : ∀ W, |F W| ≤ 1)
    (he : ∀ W, (∫ u, F (Function.update W l u) ∂su2Haar) = G W) :
    gibbsExpect (outside h b) F = gibbsExpect (outside h b) G := by
  let S := outside h b
  obtain ⟨B,hB⟩ := bounded h b
  let J := fun W => F W * gibbsWeight S W
  have hm : Measurable J :=
    hf.mul (Real.continuous_exp.measurable.comp (measurable h b))
  have hbd (W) : |J W| ≤ Real.exp B := by
    unfold J gibbsWeight
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (hu W)).trans
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB W)))
  have hav (W : Patch.Field K) :
      ∫ u, J (Function.update W l u) ∂su2Haar = G W * gibbsWeight S W := by
    simp only [J,S,gibbsWeight,free h hl,integral_mul_const,he]
  unfold gibbsExpect
  rw [integral_piHaar_single_link l J hm hbd]
  simp_rw [hav]
  rfl

lemma join_haar (x y z t u v : SU2) :
    (∫ g, SU2.normTrace (x*y*g⁻¹*u⁻¹) * SU2.normTrace (g*z*t⁻¹*v⁻¹) ∂su2Haar) =
      1/4 * SU2.normTrace (x*(y*z)*t⁻¹*(u*v)⁻¹) := by
  let A := z*t⁻¹*v⁻¹
  let B := u⁻¹*x*y
  have he (g : SU2) : SU2.normTrace (x*y*g⁻¹*u⁻¹) * SU2.normTrace (g*z*t⁻¹*v⁻¹) =
      SU2.normTrace (A*g) * SU2.normTrace (g⁻¹*B) := by
    rw [mul_comm,show g*z*t⁻¹*v⁻¹ = g*A by unfold A; group,SU2.normTrace_mul_comm g A,
      show x*y*g⁻¹*u⁻¹ = (x*y)*(g⁻¹*u⁻¹) by group,SU2.normTrace_mul_comm (x*y)]
    simp only [B,mul_assoc]
  simp_rw [he]
  rw [integral_su2Haar_normTrace_mul_mul,
    show A*B = (z*t⁻¹*v⁻¹*u⁻¹)*(x*y) by unfold A B; group,
    SU2.normTrace_mul_comm _ (x*y)]
  simp only [mul_inv_rev,mul_assoc]

lemma common (W : Patch.Field K) :
    (∫ g, loop K (Function.update W (mid h) g) *
      cubePlaqVal K (a h) (Function.update W (mid h) g) *
      cubePlaqVal K (c h) (Function.update W (mid h) g) ∂su2Haar) =
      1/4 * (loop K W)^2 := by
  simp only [loop, rectangle_product, cubePlaqVal, a,c,unitSide1,mkCubePlaq,
    cubeToZ4_z4ToCube,plaquetteHolZ4,update,(roots h).2.1]
  norm_num [originZ4,topSite,middle,stepSiteZ4]
  simp only [mul_assoc,integral_const_mul]
  have hu := join_haar (extendCubeConfig K W ((0,0,0,0),0))
    (extendCubeConfig K W ((1,0,0,0),3)) (extendCubeConfig K W ((1,0,0,1),3))
    (extendCubeConfig K W ((0,0,0,2),0)) (extendCubeConfig K W ((0,0,0,0),3))
    (extendCubeConfig K W ((0,0,0,1),3))
  simp only [mul_inv_rev,mul_assoc] at hu
  rw [hu]
  ring

lemma boundary (W : Patch.Field K) :
    (∫ u, (loop K (Function.update W (low h) u))^2 ∂su2Haar) = 1/4 := by
  simp only [loop,rectangle_product,update,(roots h).1]
  norm_num [originZ4,topSite]
  simp only [mul_assoc]
  exact (integral_su2Haar_mul_right _ (fun g => SU2.normTrace g ^ 2)).trans
    integral_su2Haar_normTrace_sq

theorem pair_value (b : ℝ) : pair h b (a h) (c h) = 1/16 := by
  have hm := loop_meas (K := K)
  have he : gibbsExpect (outside h b) (fun W => (loop K W)^2) = 1/4 := by
    refine (average h b (l := low h) (G := fun _ => 1/4) (by simp [links])
      (hm.pow_const 2) ?_ (boundary h)).trans (gibbsExpect_const (measurable h b) (bounded h b) _)
    intro W
    rw [abs_pow]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (loop_abs W) 2
  unfold pair
  refine (average h b (l := mid h) (G := fun W => 1/4 * (loop K W)^2) (by simp [links])
    (F := fun W => loop K W * cubePlaqVal K (a h) W * cubePlaqVal K (c h) W)
    ((hm.mul (measurable_cubePlaqVal _ _)).mul (measurable_cubePlaqVal _ _)) ?_
    (common h)).trans ?_
  · intro W
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (abs_cubePlaqVal_le_one _ _ W)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (abs_cubePlaqVal_le_one _ _ W)).trans (loop_abs W))
  · rw [gibbsExpect_const_mul,he]
    norm_num

end Strip

end YMMassGap.Slab
end
