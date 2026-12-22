module

public import MassGap.Lattice.Slab.Block

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

variable {E : Type*} [Fintype E]
    {S A F : (E → SU2) → ℝ} {b l : ℝ}

lemma reweight (hs : Measurable S) (hsb : ∃ B, ∀ U, |S U| ≤ B)
    (ht : Measurable A) (htb : ∃ B, ∀ U, |A U| ≤ B) :
    gibbsExpect (fun U => S U + A U) F * gibbsExpect S (gibbsWeight A) =
      gibbsExpect S (fun U => F U * gibbsWeight A U) := by
  have ht' : ∃ B, ∀ U, |S U + A U| ≤ B := by
    obtain ⟨B,hB⟩ := hsb
    obtain ⟨C,hC⟩ := htb
    exact ⟨B+C,fun U => (abs_add_le _ _).trans (add_le_add (hB U) (hC U))⟩
  have hp := gibbsPartition_pos (hs.add ht) ht'
  have he : (fun U => gibbsWeight A U * gibbsWeight S U) =
      gibbsWeight (fun U => S U + A U) := by
    funext U
    simp only [gibbsWeight, Real.exp_add, mul_comm]
  have hf : (fun U => F U * gibbsWeight A U * gibbsWeight S U) =
      fun U => F U * gibbsWeight (fun V => S V + A V) U := by
    funext U
    rw [mul_assoc, show gibbsWeight A U * gibbsWeight S U = _ from congrFun he U]
  unfold gibbsExpect
  rw [he, hf]
  have hn : (∫ U, gibbsWeight (fun V => S V + A V) U ∂piHaar E) =
      gibbsPartition (fun U => S U + A U) := rfl
  rw [hn]
  change 0 < gibbsPartition (fun U => S U + A U) at hp
  field_simp [hp.ne']

lemma exp_weight_error {x y : ℝ} (hx : |x| ≤ y) (hy : y ≤ 1) :
    |Real.exp x - 1| ≤ 2*y ∧ |Real.exp x - 1 - x| ≤ y^2 := by
  exact ⟨(Real.abs_exp_sub_one_le (hx.trans hy)).trans
            (mul_le_mul_of_nonneg_left hx (by norm_num)),
    (Real.abs_exp_sub_one_sub_id_le (hx.trans hy)).trans (by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2)⟩

theorem first_order (hb : Window b)
    (hs : Measurable S) (hsb : ∃ B, ∀ U, |S U| ≤ B)
    (ha : Measurable A) (ha' : ∀ U, |A U| ≤ 12)
    (hf : Measurable F) (hf' : ∀ U, |F U| ≤ 1)
    (h0 : gibbsExpect S F = 0)
    (h1 : gibbsExpect S (fun U => F U * A U) = l) (hl : |l| ≤ 1) :
    |gibbsExpect (fun U => S U + b * A U) F - b*l| ≤ 256*b^2 := by
  have bp := hb.1
  let w := gibbsWeight (fun U => b*A U)
  have hw : Measurable w := Real.continuous_exp.measurable.comp (measurable_const.mul ha)
  have ht (U) : |b * A U| ≤ 12*b := by
    rw [abs_mul, abs_of_pos bp, mul_comm]
    exact mul_le_mul_of_nonneg_right (ha' U) bp.le
  have he (U) : |w U - 1| ≤ 2*(12*b) ∧ |w U - 1 - b*A U| ≤ (12*b)^2 :=
    exp_weight_error (ht U) (by linarith [hb.2])
  have hw' (U) : |w U| ≤ 2 := by
    have hu := abs_le.mp (he U).1
    exact abs_le.mpr ⟨by linarith [hb.2],by linarith [hb.2]⟩
  let Z := gibbsExpect S w
  have hz : |Z - 1| ≤ 24*b := by
    have h := abs_gibbsExpect_le hs hsb (hw.sub (measurable_const (a := (1:ℝ))))
      (M := 2*(12*b)) (fun U => (he U).1)
    change |gibbsExpect S (fun U => w U - 1)| ≤ _ at h
    rw [gibbsExpect_sub hs hsb hw ⟨2,hw'⟩ (measurable_const (a := (1:ℝ))) ⟨1,fun _ => by norm_num⟩,
      gibbsExpect_const hs hsb] at h
    exact h.trans_eq (by ring)
  have hz' : 2/3 ≤ Z := by linarith [(abs_le.mp hz).1,hb.2]
  let g := fun U => F U * w U
  let u := fun U => F U * A U
  have hg (U) : |g U| ≤ 2 := by
    unfold g
    rw [abs_mul]
    exact (mul_le_mul (hf' U) (hw' U) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hu (U) : |b * u U| ≤ 12*b := by
    unfold u
    rw [mul_left_comm, abs_mul]
    exact (mul_le_mul (hf' U) (ht U) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hn : |gibbsExpect S g - b*l| ≤ (12*b)^2 := by
    have hc : Measurable (fun U => g U - F U) := (hf.mul hw).sub hf
    have hk : Measurable (fun U => b*u U) := measurable_const.mul (hf.mul ha)
    have h := abs_gibbsExpect_le hs hsb (hc.sub hk) (M := (12*b)^2) (fun U => by
      change |F U * w U - F U - b * (F U * A U)| ≤ _
      rw [show F U * w U - F U - b * (F U * A U) = F U * (w U - 1 - b*A U) by ring, abs_mul]
      exact (mul_le_mul (hf' U) (he U).2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    change |gibbsExpect S (fun U => (g U - F U) - b*u U)| ≤ _ at h
    rw [gibbsExpect_sub hs hsb hc
        ⟨2+1,fun U => (abs_sub _ _).trans (add_le_add (hg U) (hf' U))⟩ hk ⟨_,hu⟩,
      gibbsExpect_sub (F := g) hs hsb (hf.mul hw) ⟨_,hg⟩ hf ⟨_,hf'⟩,
      h0, sub_zero, gibbsExpect_const_mul] at h
    change gibbsExpect S u = l at h1
    rw [h1] at h
    exact h
  have hzerr : |b*l*(Z-1)| ≤ 24*b^2 := by
    rw [abs_mul,abs_mul,abs_of_pos bp]
    exact (mul_le_mul (mul_le_of_le_one_right bp.le hl) hz
      (abs_nonneg _) bp.le).trans_eq (by ring)
  have hrew : gibbsExpect (fun U => S U + b*A U) F * Z = gibbsExpect S g :=
    reweight hs hsb (measurable_const.mul ha) ⟨_,ht⟩
  apply le_of_mul_le_mul_right _ (show 0 < Z by linarith)
  rw [← abs_of_pos (show 0 < Z by linarith), ← abs_mul, sub_mul, hrew,
    abs_of_pos (show 0 < Z by linarith)]
  rw [show gibbsExpect S g - b*l*Z = (gibbsExpect S g - b*l) - b*l*(Z-1) by ring]
  refine (abs_sub _ _).trans ((add_le_add hn hzerr).trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_right hz' (sq_nonneg b), sq_nonneg b]

end YMMassGap.Slab
end
