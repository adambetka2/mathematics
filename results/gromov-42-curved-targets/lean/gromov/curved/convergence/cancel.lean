module

public import gromov.curved.convergence.lead

@[expose] public section

/-! Cancel the lowest term using a generator with smaller exponent.
At least half its weighted mass is available to pay for the quotient. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPowerSeries

namespace Gromov.Curved.Convergence

variable {n k l : ℕ} {a b : Multi n} {f g : Series n} {c d : ℝ}

lemma Bound.rest_bound (h : Bound f k c) (a : Multi n) :
    Bound (rest f a) k (c - mass k f a) := by
  classical
  intro s
  rw [le_sub_iff_add_le]
  have hi := h (insert a s)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_insert_self _ _),Finset.erase_insert_eq_erase] at hi
  suffices ∑ b ∈ s, mass k (rest f a) b = ∑ b ∈ s.erase a, mass k f b by rwa [this]
  by_cases ha : a ∈ s
  · rw [← Finset.sum_erase_add _ _ ha,
      show mass k (rest f a) a = 0 by simp [mass,rest_same],add_zero]
    exact Finset.sum_congr rfl fun b hb => by rw [mass,rest_ne (Finset.mem_erase.mp hb).1,mass]
  · rw [Finset.erase_eq_of_notMem ha]
    exact Finset.sum_congr rfl fun b hb => by
      rw [mass,rest_ne (show b ≠ a by rintro rfl; contradiction),mass]

def divider (f g : Series n) (a b : Multi n) := monomial (a-b) (coeff a f / coeff b g)

def price (k : ℕ) (g : Series n) (b : Multi n) := mass k g b / 2

lemma price_pos (k : ℕ) (hg : Initial g b) : 0 < price k g b := half_pos (mass_pos k hg.1)

lemma divider_bound (k : ℕ) (f : Series n) (hg : Initial g b) (hb : b ≤ a) :
    Bound (divider f g a b) k ((mass k f a / 2) / price k g b) := by
  apply (bound_monomial _ _ _).weaken
  have he : rad k a = rad k (a-b) * rad k b := by
    rw [← rad_mul,tsub_add_cancel_of_le hb]
  rw [price,mass,mass,he,abs_div]
  have hp := abs_pos.mpr hg.1
  have hr := rad_pos k b
  exact le_of_eq (by field_simp)

lemma cancels (f : Series n) (hg : Initial g b) (hb : b ≤ a) :
    f - divider f g a b * g = rest f a - divider f g a b * rest g b := by
  have he : divider f g a b * monomial b (coeff b g) = monomial a (coeff a f) := by
    rw [divider,monomial_mul_monomial,tsub_add_cancel_of_le hb,div_mul_cancel₀ _ hg.1]
  rw [rest,rest,mul_sub,he]
  abel

lemma division_decreases (hf : Bound f k c) (hg : Initial g b) (hb : b ≤ a)
    (ht : Bound (rest g b) k (price k g b)) :
    Bound (f - divider f g a b * g) k (c - mass k f a / 2) := by
  rw [cancels f hg hb]
  apply ((hf.rest_bound a).sub ((divider_bound k f hg hb).mul ht)).weaken
  rw [div_mul_cancel₀ _ (price_pos k hg).ne']
  linarith

lemma division_advances (hf : Initial f a) (hg : Initial g b) (hb : b ≤ a)
    (x : Multi n) (hx : weight x ≤ weight a) :
    coeff x (f - divider f g a b * g) = 0 := by
  rw [cancels f hg hb,map_sub,divider,coeff_monomial_mul]
  have he : coeff x (rest f a) = 0 := by
    by_cases h : x = a
    · subst x; exact rest_same _ _
    · rw [rest_ne h]
      exact by_contra fun hu => hx.not_gt (hf.lt hu h)
  rw [he]
  split
  · rename_i h
    let y := x - (a-b)
    have hxy : y+(a-b) = x := tsub_add_cancel_of_le h
    have hh : weight y ≤ weight b := by
      apply le_of_mul_le_mul_right _ (weight_pos (a-b))
      rw [← weight_add,← weight_add,hxy,add_tsub_cancel_of_le hb]
      exact hx
    have hz : coeff y (rest g b) = 0 := by
      by_cases hy : y = b
      · rw [hy,rest_same]
      · rw [rest_ne hy]
        exact by_contra fun hn => hh.not_gt (hg.lt hn hy)
    rw [hz,mul_zero,sub_zero]
  · exact sub_zero _

end Gromov.Curved.Convergence
