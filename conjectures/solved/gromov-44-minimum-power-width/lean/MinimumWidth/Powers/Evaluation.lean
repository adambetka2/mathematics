module

public import MinimumWidth.Powers.AnalyticSeries

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

def value (x : ℝ × ℝ) (f : Sheet) := beval (rows f) x

def Valid (x : ℝ × ℝ) (f : Sheet) :=
  ∃ r ε, GeoBound (rows f) r ε ∧ |x.1| < ε ∧ |x.2| < r

variable {x : ℝ × ℝ} {a b : Sheet}

namespace Valid

lemma common (ha : Valid x a) (hb : Valid x b) :
    ∃ r ε, GeoBound (rows a) r ε ∧ GeoBound (rows b) r ε ∧ |x.1| < ε ∧ |x.2| < r := by
  obtain ⟨r,t,h,ht,hr⟩ := ha
  obtain ⟨s,u,g,hu,hs⟩ := hb
  have hr' := lt_min h.1 g.1
  have ht' := lt_min h.2.1 g.2.1
  exact ⟨_,_,geoBound_mono hr' (min_le_left _ _) ht' (min_le_left _ _) h,
    geoBound_mono hr' (min_le_right _ _) ht' (min_le_right _ _) g,lt_min ht hu,lt_min hr hs⟩

lemma add (ha : Valid x a) (hb : Valid x b) : Valid x (a+b) := by
  obtain ⟨r,t,⟨hr,ht,m,hm,hf⟩,⟨_,_,n,hn,hg⟩,h₁,h₂⟩ := ha.common hb
  rw [Valid, rows_add]
  refine ⟨r,t,⟨hr,ht,m+n,add_nonneg hm hn,?_⟩,h₁,h₂⟩
  intro i
  exact ⟨wmem_add hr.le (hf i).1 (hg i).1, (mul_le_mul_of_nonneg_right
    (wnorm_add hr.le (hf i).1 (hg i).1) (pow_nonneg ht.le i)).trans
      (by rw [add_mul]; exact add_le_add (hf i).2 (hg i).2)⟩

lemma neg (ha : Valid x a) : Valid x (-a) := by
  obtain ⟨r,t,⟨hr,ht,m,hm,hf⟩,h₁,h₂⟩ := ha
  rw [Valid, rows_neg]
  refine ⟨r,t,⟨hr,ht,m,hm,?_⟩,h₁,h₂⟩
  intro i
  exact ⟨wmem_neg (hf i).1, by rw [Pi.neg_apply, wnorm_neg]; exact (hf i).2⟩

lemma sub (ha : Valid x a) (hb : Valid x b) : Valid x (a-b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

lemma mul (ha : Valid x a) (hb : Valid x b) : Valid x (a*b) := by
  obtain ⟨r,t,h,g,h₁,h₂⟩ := ha.common hb
  obtain ⟨u,hu,hut⟩ := exists_between h₁
  rw [Valid, rows_mul]
  exact ⟨r,u,geoBound_bmul (lt_of_le_of_lt (abs_nonneg _) hu) hut h g,hu,h₂⟩

lemma constant {f : Curve} {r : ℝ} (h : WMem r (series f)) (hr : |x.2| < r) :
    Valid x (C f) := by
  have hr0 := lt_of_le_of_lt (abs_nonneg _) hr
  rw [Valid, rows_C]
  refine ⟨r,|x.1|+1,⟨hr0, by positivity, _, wnorm_nonneg hr0.le (series f), ?_⟩,by linarith,hr⟩
  rintro (_|n)
  · simpa [bconstS] using h
  simp [bconstS, wmem_zero, wnorm_zero, wnorm_nonneg hr0.le]

lemma scalar (c : ℝ) : Valid x (real c) :=
  constant (f := C c) (by rw [series_C]; exact wmem_sconst _ _) (lt_add_one _)

lemma var : Valid x z :=
  constant (f := X) (by rw [series_X]; exact wmem_svar _) (lt_add_one _)

lemma one : Valid x 1 := by simpa using scalar (x := x) 1
lemma zero : Valid x 0 := by simpa using scalar (x := x) 0

lemma pow (ha : Valid x a) (n : ℕ) : Valid x (a^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul ha

lemma deriv (ha : Valid x a) : Valid x (Ds a) := by
  obtain ⟨r,t,h,h₁,h₂⟩ := ha
  obtain ⟨s,hs,hsr⟩ := exists_between h₂
  rw [Valid, rows_Ds]
  exact ⟨s,t,geoBound_bsderiv (lt_of_le_of_lt (abs_nonneg _) hs) hsr h,h₁,hs⟩

lemma primitive (ha : Valid x a) : Valid x (along a) := by
  obtain ⟨r,t,h,h₁,h₂⟩ := ha
  exact ⟨r,t,bound_along h,h₁,h₂⟩

lemma initial (ha : Valid x a) : Valid x (C (initial a)) := by
  obtain ⟨r,t,h,_,hr⟩ := ha
  exact constant (by rw [← rows_zero_index]; exact (h.2.2.choose_spec.2 0).1) hr

lemma analytic (ha : Valid x a) : AnalyticAt ℝ (fun y => value y a) x := by
  obtain ⟨r,t,h,h₁,h₂⟩ := ha
  exact analytic_eval h h₁ h₂

lemma deriv_value (ha : Valid x a) :
    HasFDerivAt (fun y => value y a) (value x (Dx a) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      value x (Ds a) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  obtain ⟨r,t,h,h₁,h₂⟩ := ha
  simp only [value, rows_Dx, rows_Ds]
  exact hasFDerivAt_beval h h₁ h₂

end Valid

@[simp] lemma value_real (x : ℝ × ℝ) (c : ℝ) : value x (real c) = c := by simp [value,beval_bconst]
@[simp] lemma value_z (x : ℝ × ℝ) : value x z = x.2 := by
  rw [value, z, rows_C, series_X]
  exact beval_bsvar x

@[simp] lemma value_one (x : ℝ × ℝ) : value x 1 = 1 := by simpa using value_real x 1
@[simp] lemma value_zero (x : ℝ × ℝ) : value x 0 = 0 := by simpa using value_real x 0

lemma value_add (ha : Valid x a) (hb : Valid x b) : value x (a+b) = value x a + value x b := by
  obtain ⟨_,_,h,g,h₁,h₂⟩ := ha.common hb
  rw [value,rows_add]
  exact beval_add h g h₁ h₂.le

lemma value_sub (ha : Valid x a) (hb : Valid x b) : value x (a-b) = value x a - value x b := by
  obtain ⟨_,_,h,g,h₁,h₂⟩ := ha.common hb
  rw [value,rows_sub]
  exact beval_sub h g h₁ h₂.le

lemma value_mul (ha : Valid x a) (hb : Valid x b) : value x (a*b) = value x a * value x b := by
  obtain ⟨_,_,h,g,h₁,h₂⟩ := ha.common hb
  rw [value, rows_mul]
  exact beval_bmul h g h₁ h₂.le

lemma value_pow (ha : Valid x a) (n : ℕ) : value x (a^n) = value x a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, value_mul (ha.pow n) ha, ih, pow_succ]

lemma value_sum {ι : Type} [Fintype ι] {f : ι → Sheet} (h : ∀ i, Valid x (f i)) :
    value x (∑ i, f i) = ∑ i, value x (f i) := by
  classical
  suffices hh : ∀ t : Finset ι, Valid x (∑ i ∈ t, f i) ∧
      value x (∑ i ∈ t, f i) = ∑ i ∈ t, value x (f i) from (hh _).2
  intro t
  induction t using Finset.induction_on with
  | empty => simp [Valid.zero]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, value_add (h i) ih.1, ih.2]
    exact ⟨(h i).add ih.1,rfl⟩

lemma value_initial (x : ℝ × ℝ) (a : Sheet) :
    value x (C (initial a)) = value (0,x.2) a := by
  rw [value, value, rows_C, beval, beval, tsum_eq_single 0, tsum_eq_single 0]
  · simp [bconstS, rows_zero_index]
  · intro n hn
    simp [zero_pow hn]
  · intro n hn
    simp [bconstS, hn, seval_zero]

end Wave3.Width.Powers
end
