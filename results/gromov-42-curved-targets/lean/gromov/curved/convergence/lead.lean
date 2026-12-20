module

public import gromov.curved.convergence.product

@[expose] public section

/-! A uniform geometric bound on the tail after extracting the least
monomial. Only finitely many generators will need a common radius. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPowerSeries

namespace Gromov.Curved.Convergence

variable {n k l : ℕ} {a b : Multi n} {f g : Series n} {c d : ℝ}

open Filter

def Initial (f : Series n) (a : Multi n) : Prop :=
  coeff a f ≠ 0 ∧ ∀ b, coeff b f ≠ 0 → weight a ≤ weight b

lemma initial_exists (h : f ≠ 0) : ∃ a, Initial f a := by
  classical
  have hex : ∃ j : ℕ, ∃ a, coeff a f ≠ 0 ∧ weight a = j := by
    by_contra! h'
    exact h (MvPowerSeries.ext fun a => by
      rw [map_zero]; exact by_contra fun ha => h' (weight a) a ha rfl)
  obtain ⟨a,ha,he⟩ := Nat.find_spec hex
  refine ⟨a,ha,fun b hb => ?_⟩
  rw [he]
  exact Nat.find_min' hex ⟨b,hb,rfl⟩

lemma Initial.lt (h : Initial f a) (hb : coeff b f ≠ 0) (hne : b ≠ a) :
    weight a < weight b := (h.2 b hb).lt_of_ne (fun he => hne (weight_inj he.symm))

lemma rad_step (k l : ℕ) (a : Multi n) : rad (k+l) a = rad k a * rad l a := by
  simp [rad,pow_add,mul_comm]

lemma mass_step (k l : ℕ) (f : Series n) (a : Multi n) :
    mass (k+l) f a = mass k f a * rad l a := by
  rw [mass,rad_step,mass,mul_assoc]

def rest (f : Series n) (a : Multi n) := f - monomial a (coeff a f)

lemma rest_same (f : Series n) (a : Multi n) : coeff a (rest f a) = 0 := by
  simp [rest]

lemma rest_ne (h : b ≠ a) (f : Series n) : coeff b (rest f a) = coeff b f := by
  simp [rest,coeff_monomial,h]

def ratio (a : Multi n) : ℝ := (weight a : ℝ) / (weight a + 1)

lemma ratio_nonneg (a : Multi n) : 0 ≤ ratio a := by unfold ratio; positivity

lemma ratio_lt (a : Multi n) : ratio a < 1 := by
  unfold ratio
  rw [div_lt_one (by positivity)]
  exact lt_add_one _

lemma rad_fall (h : weight a < weight b) (l : ℕ) :
    rad l b ≤ ratio a ^ l * rad l a := by
  have ha : 0 < (weight a : ℝ) := by exact_mod_cast weight_pos a
  have hh : (weight a : ℝ)+1 ≤ weight b := by exact_mod_cast h
  have hb : (weight b : ℝ)⁻¹ ≤ ratio a * (weight a : ℝ)⁻¹ := by
    rw [ratio,div_mul_eq_mul_div, mul_inv_cancel₀ ha.ne',one_div]
    exact (inv_le_inv₀ (by linarith) (by linarith)).mpr hh
  simpa only [rad,mul_pow,inv_pow] using pow_le_pow_left₀ (by positivity) hb l

lemma Initial.tail (h : Initial f a) (hf : Bound f k c) (l : ℕ) :
    Bound (rest f a) (k+l) (c * (ratio a ^ l * rad l a)) := by
  intro s
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hf s)
    (mul_nonneg (pow_nonneg (ratio_nonneg a) _) (rad_pos _ _).le))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro b _
  by_cases hb : b = a
  · subst b
    rw [mass,rest_same,abs_zero,zero_mul]
    exact mul_nonneg (mass_nonneg _ _ _) (mul_nonneg (pow_nonneg (ratio_nonneg a) _) (rad_pos _ _).le)
  rw [mass_step,show mass k (rest f a) b = mass k f b by rw [mass,mass,rest_ne hb]]
  by_cases hz : coeff b f = 0
  · simp [mass,hz]
  exact mul_le_mul_of_nonneg_left (rad_fall (h.lt hz hb) _) (mass_nonneg _ _ _)

theorem dominates (h : Initial f a) (hf : Converges f) :
    ∀ᶠ k in atTop, Bound (rest f a) k (mass k f a / 2) := by
  obtain ⟨k,c,hc⟩ := hf
  have hd : Tendsto (fun l : ℕ => c * ratio a ^ l) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_nonneg a) (ratio_lt a)).const_mul c
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hd.eventually
    (gt_mem_nhds (half_pos (mass_pos k h.1))))
  apply eventually_atTop.mpr
  refine ⟨k+m,fun j hj => ?_⟩
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ j by omega)
  apply (h.tail hc l).weaken
  rw [mass_step,← mul_assoc,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (hm l (by omega)).le (rad_pos _ _).le

end Gromov.Curved.Convergence
