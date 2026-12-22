module

public import MassGap.Lattice.Slab.LocalWeight

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

variable {E : Type*} [Fintype E] {S A F : (E → SU2) → ℝ}

lemma taylor2 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x^2/2)| ≤ |x|^3 := by
  have h := Real.exp_bound hx (n := 3) (by norm_num)
  have he : ∑ i ∈ Finset.range 3, x^i / (i.factorial : ℝ) = 1 + x + x^2/2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [he] at h
  refine h.trans (mul_le_of_le_one_right (by positivity) ?_)
  norm_num [Nat.factorial]

lemma quadratic_numerator {b : ℝ} (hp : 0 < b) (hb : b ≤ 1/120)
    (hs : Measurable S) (hsb : ∃ B, ∀ U, |S U| ≤ B)
    (ha : Measurable A) (ha' : ∀ U, |A U| ≤ 30)
    (hf : Measurable F) (hf' : ∀ U, |F U| ≤ 1)
    (h0 : gibbsExpect S F = 0)
    (h1 : gibbsExpect S (fun U => F U * A U) = 0)
    (h2 : gibbsExpect S (fun U => F U * A U * A U) = 1/8) :
    |gibbsExpect S (fun U => F U * Real.exp (b * A U)) - b^2/16| ≤ (30*b)^3 := by
  let G := fun U => F U * Real.exp (b*A U)
  let H := fun U => b * (F U * A U)
  let J := fun U => (b^2/2) * (F U * A U * A U)
  have hg : Measurable G := hf.mul (Real.continuous_exp.measurable.comp (measurable_const.mul ha))
  have hh : Measurable H := measurable_const.mul (hf.mul ha)
  have hj : Measurable J := measurable_const.mul ((hf.mul ha).mul ha)
  have ht (U) : |b * A U| ≤ 30*b := by
    rw [abs_mul,abs_of_pos hp,mul_comm]
    exact mul_le_mul_of_nonneg_right (ha' U) hp.le
  have hg' (U) : |G U| ≤ Real.exp (30*b) := by
    unfold G
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (hf' U)).trans
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (ht U)))
  have ha1 (U) : |F U * A U| ≤ 30 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf' U)).trans (ha' U)
  have hh' (U) : |H U| ≤ b*30 := by
    unfold H
    rw [abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (ha1 U) hp.le
  have hj' (U) : |J U| ≤ b^2/2*(30*30) := by
    unfold J
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ b^2/2),abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (ha1 U) (ha' U) (abs_nonneg _) (by norm_num))
      (by positivity)
  have hfh (U) : |F U + H U| ≤ 1 + b*30 := (abs_add_le _ _).trans (add_le_add (hf' U) (hh' U))
  have hfhj (U) : |F U + H U + J U| ≤ 1 + b*30 + b^2/2*(30*30) :=
    (abs_add_le _ _).trans (add_le_add (hfh U) (hj' U))
  have h := abs_gibbsExpect_le hs hsb (hg.sub ((hf.add hh).add hj)) (M := (30*b)^3) (fun U => by
    change |G U - (F U + H U + J U)| ≤ _
    rw [show G U - (F U + H U + J U) =
      F U * (Real.exp (b*A U) - (1 + b*A U + (b*A U)^2/2)) by unfold G H J; ring, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf' U)).trans
      ((taylor2 ((ht U).trans (by linarith))).trans (pow_le_pow_left₀ (abs_nonneg _) (ht U) 3)))
  change |gibbsExpect S (fun U => G U - (F U + H U + J U))| ≤ _ at h
  rw [gibbsExpect_sub (G := fun U => F U + H U + J U) hs hsb hg ⟨_,hg'⟩ ((hf.add hh).add hj) ⟨_,hfhj⟩,
    gibbsExpect_add (F := fun U => F U + H U) hs hsb (hf.add hh) ⟨_,hfh⟩ hj ⟨_,hj'⟩,
    gibbsExpect_add hs hsb hf ⟨_,hf'⟩ hh ⟨_,hh'⟩,h0] at h
  unfold H J at h
  rw [gibbsExpect_const_mul,gibbsExpect_const_mul,h1,h2,
    show 0+b*0+b^2/2*(1/8) = b^2/16 by ring] at h
  exact h

theorem second_order {b : ℝ} (hp : 0 < b) (hb : b ≤ 1/120)
    (hs : Measurable S) (hsb : ∃ B, ∀ U, |S U| ≤ B)
    (ha : Measurable A) (ha' : ∀ U, |A U| ≤ 30)
    (hf : Measurable F) (hf' : ∀ U, |F U| ≤ 1)
    (h0 : gibbsExpect S F = 0)
    (h1 : gibbsExpect S (fun U => F U * A U) = 0)
    (h2 : gibbsExpect S (fun U => F U * A U * A U) = 1/8) :
    |gibbsExpect (fun U => S U + b*A U) F - b^2/16| ≤ 60000*b^3 := by
  let w := gibbsWeight (fun U => b*A U)
  have hw : Measurable w := Real.continuous_exp.measurable.comp (measurable_const.mul ha)
  have ht (U) : |b * A U| ≤ 30*b := by
    rw [abs_mul,abs_of_pos hp,mul_comm]
    exact mul_le_mul_of_nonneg_right (ha' U) hp.le
  have he (U) : |w U - 1| ≤ 2*(30*b) :=
    (exp_weight_error (ht U) (by linarith)).1
  have hw' (U) : |w U| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (he U)]
  let Z := gibbsExpect S w
  have hz : |Z-1| ≤ 60*b := by
    have h := abs_gibbsExpect_le hs hsb (hw.sub (measurable_const (a := (1:ℝ))))
      (M := 2*(30*b)) he
    change |gibbsExpect S (fun U => w U - 1)| ≤ _ at h
    rw [gibbsExpect_sub hs hsb hw ⟨2,hw'⟩ (measurable_const (a := (1:ℝ))) ⟨1,fun _ => by norm_num⟩,
      gibbsExpect_const hs hsb] at h
    exact h.trans_eq (by ring)
  have hz' : 1/2 ≤ Z := by linarith [(abs_le.mp hz).1]
  have hzerr : |b^2/16*(Z-1)| ≤ b^2/16*(60*b) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ b^2/16)]
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  let G := gibbsExpect S (fun U => F U * w U)
  have hn : |G-b^2/16| ≤ (30*b)^3 := quadratic_numerator hp hb hs hsb ha ha' hf hf' h0 h1 h2
  have hr : gibbsExpect (fun U => S U + b*A U) F * Z = G :=
    reweight hs hsb (measurable_const.mul ha) ⟨_,ht⟩
  apply le_of_mul_le_mul_right _ (show 0 < Z by linarith)
  rw [← abs_of_pos (show 0 < Z by linarith), ← abs_mul, sub_mul, hr,
    abs_of_pos (show 0 < Z by linarith),
    show G - b^2/16*Z = (G-b^2/16) - b^2/16*(Z-1) by ring]
  refine (abs_sub _ _).trans ((add_le_add hn hzerr).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hz' (pow_pos hp 3).le,pow_pos hp 3]

end YMMassGap.Slab
end
