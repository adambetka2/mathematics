module

public import Gromov.Physics.Projected.Observable
public import Gromov.Physics.Projected.Rays

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Projected.Dipole
open MomentTable Measurements Observable Weight

def polynomial (v : Fin 82 → ℝ) (i : Fin 10) (s t : ℝ) :=
  evaluate (coeff addr v i) s t

def rest (v : Fin 82 → ℝ) (l : Fin 82) : ℝ :=
  if l = 8 ∨ l = 9 then 0 else v l

def slope (f : Source) (i : Fin 10) : ℝ :=
  (if i = 8 then -f 0 2 / 3 else 0) +
  (if i = 9 then -f 1 3 / 3 + f 3 1 / 3 else 0)

set_option maxHeartbeats 1500000 in
theorem grade_five (l : Fin 82) : grade (addr l) = 5 ↔ l = 8 ∨ l = 9 := by
  fin_cases l <;> decide

theorem remainder (f : Source) (hf : Eight f) :
    Bounded addr (rest (raw f)) 4 := by
  rw [bounded_iff addr_injective _ _ (by decide)]
  intro l hl
  unfold rest
  split
  · rfl
  · rename_i h
    have hh := mt (grade_five l).mp h
    exact (bounded_iff addr_injective _ _ (by decide : 5 ≤ 8)).mp
      ((half_power f).mpr hf) l (by omega)

theorem split_terms (f : Source) (i : Fin 10) (s t : ℝ) :
    polynomial (raw f) i s t - polynomial (rest (raw f)) i s t =
      slope f i * t * s^4 := by
  unfold polynomial
  rw [evaluation, evaluation, ← Finset.sum_sub_distrib]
  let term (j : Fin 82) :=
    if (addr j).mode = i then raw f j * t^(addr j).parameter.val * s^(addr j).radius.val else 0
  trans ∑ j : Fin 82, ((if j = 8 then term 8 else 0) + (if j = 9 then term 9 else 0))
  · apply Finset.sum_congr rfl
    intro l _
    by_cases h : l = 8
    · subst l; simp [term, rest]
    by_cases k : l = 9
    · subst l; simp [term, rest]
    simp [term, rest, h, k]
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    change (if (8 : Fin 10) = i then -f 0 2/3 * t^1 * s^4 else 0) +
      (if (9 : Fin 10) = i then (-f 1 3/3 + f 3 1/3) * t^1 * s^4 else 0) = _
    simp [slope, eq_comm, add_mul, ite_mul]

theorem fixed_background (f : Source) (hf : Eight f) (t : ℝ) (ht : |t| ≤ 1) (i : Fin 10) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℝ, 0 < s → s ≤ δ →
        |polynomial (raw f) i s t| ≤ C * s^4 * (|t|^power i + s^2) := by
  obtain ⟨D,hD,δ,hδ,h⟩ := remainder f hf i
  have hb : ∃ K : ℝ, 0 ≤ K ∧ |slope f i * t| ≤ K * |t|^power i := by
    by_cases hz : t = 0
    · exact ⟨0,le_rfl,by simp [hz]⟩
    have ha := pow_pos (abs_pos.mpr hz) (power i)
    exact ⟨|slope f i * t| / |t|^power i, by positivity, by rw [div_mul_cancel₀ _ ha.ne']⟩
  obtain ⟨K,hK,hb⟩ := hb
  refine ⟨K+D,by positivity,δ,hδ,?_⟩
  intro s hs hs'
  have he : |polynomial (rest (raw f)) i s t| ≤ D * s^4 * (|t|^power i + s^2) :=
    h s hs hs' t ht
  have hl := abs_sub_le (polynomial (raw f) i s t) (polynomial (rest (raw f)) i s t) 0
  rw [sub_zero, sub_zero, split_terms, abs_mul, abs_of_pos (pow_pos hs 4)] at hl
  apply hl.trans
  calc
    _ ≤ K * (|t|^power i + s^2) * s^4 + D*s^4*(|t|^power i + s^2) := by
      exact add_le_add (mul_le_mul_of_nonneg_right
        (hb.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hK))
          (by positivity)) he
    _ = _ := by ring

theorem along_diagonal (f : Source) (hf : Eight f) (i : Fin 10) (hi : power i = 2)
    (hn : slope f i ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s ≤ δ →
      |slope f i| / 4 ≤ s^5 *
        |polynomial (raw f) i s s / (s^8 * (|s|^power i + s^2))| := by
  obtain ⟨D,hD,δ,hδ,h⟩ := remainder f hf i
  have hn' := abs_pos.mpr hn
  refine ⟨min (min δ 1) (|slope f i|/(4*D)), by positivity,?_⟩
  intro s hs hs'
  have hd := (hs'.trans (min_le_left _ _)).trans (min_le_left _ _)
  have ho := (hs'.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hc : s * (4*D) ≤ |slope f i| :=
    (le_div_iff₀ (by positivity : 0 < 4*D)).mp (hs'.trans (min_le_right _ _))
  have he : |polynomial (rest (raw f)) i s s| ≤ D * s^4 * (|s|^power i + s^2) :=
    h s hs hd s (by rwa [abs_of_pos hs])
  rw [hi, abs_of_pos hs] at he
  have hl := abs_sub (polynomial (raw f) i s s) (polynomial (rest (raw f)) i s s)
  rw [split_terms, abs_mul, abs_mul, abs_of_pos hs, abs_of_pos (pow_pos hs 4)] at hl
  rw [hi, abs_of_pos hs, abs_div, abs_of_pos (by positivity : 0 < s^8*(s^2+s^2))]
  have hh : |slope f i| * s^5 ≤ 2 * |polynomial (raw f) i s s| := by
    linarith only [he,hl,mul_le_mul_of_nonneg_right hc (pow_pos hs 5).le]
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by positivity : 0 < s^8*(s^2+s^2))).mpr
  linarith only [mul_le_mul_of_nonneg_right hh (pow_pos hs 5).le]

theorem dipole_lower (f : Source) (hf : Eight f) (hy : f 0 2 = -1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s ≤ δ →
      1/12 ≤ s^5 * |polynomial (raw f) 8 s s / (s^8 * (|s|^2+s^2))| := by
  have he : slope f 8 = 1/3 := by norm_num [slope, hy]
  have h := along_diagonal f hf 8 (by decide) (by rw [he]; norm_num)
  rw [he] at h
  norm_num at h
  exact h

end Gromov.Physics.Projected.Dipole
