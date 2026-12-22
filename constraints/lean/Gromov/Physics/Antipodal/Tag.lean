module

public import Gromov.Physics.Antipodal.Spheres
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Antipodal

variable {m : ℕ} [NeZero m]

def pick (y : Fin m → ℝ) : Fin m :=
  Classical.choose (Finset.univ.exists_max_image y Finset.univ_nonempty)

def idx (y : Fin m → ℝ) := pick (fun i => |y i|)
def tag (y : Fin m → ℝ) : Color m := (idx y,decide (0 < y (idx y)))

theorem peak (y : Fin m → ℝ) : ‖y‖ ≤ |y (idx y)| := by
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact (Classical.choose_spec (Finset.univ.exists_max_image (fun j => |y j|)
    Finset.univ_nonempty)).2 i (Finset.mem_univ _)

theorem tag_neg {y : Fin m → ℝ} (hy : y ≠ 0) : tag (-y) = turn (tag y) := by
  have he : idx (-y) = idx y := by simp [idx]
  have hp := (norm_pos_iff.mpr hy).trans_le (peak y)
  rcases lt_or_gt_of_ne (abs_pos.mp hp) with h|h
  · simp [tag,he,turn,h,not_lt.mpr h.le]
  · simp [tag,he,turn,h,not_lt.mpr h.le]

theorem tag_agree {y z : Fin m → ℝ} (hd : dist y z < ‖y‖)
    (hi : (tag y).1 = (tag z).1) : tag y = tag z := by
  change idx y = idx z at hi
  rw [dist_eq_norm] at hd
  have hh := (norm_le_pi_norm (y-z) (idx y)).trans_lt (hd.trans_le (peak y))
  rw [Pi.sub_apply,Real.norm_eq_abs] at hh
  have he : 0 < y (idx y) ↔ 0 < z (idx y) := by
    obtain ⟨hl,hu⟩ := abs_lt.mp hh
    by_cases h : 0 < y (idx y)
    · rw [abs_of_pos h] at hu
      exact iff_of_true h (by linarith)
    · rw [abs_of_nonpos (not_lt.mp h)] at hl
      exact iff_of_false h (by linarith)
  simp only [tag,← hi,he]

variable {X : Type} [NormedAddCommGroup X] {K : Set X}

theorem obstruction (hw : Witness m K) (hc : IsCompact K) (hn : K.Nonempty)
    {g : X → Fin m → ℝ} (hg : ContinuousOn g K) (ho : ∀ x ∈ K, g (-x) = -g x) :
    ∃ x ∈ K, g x = 0 := by
  by_contra! h
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hn hg.norm
  have hp := norm_pos_iff.mpr (h x hx)
  obtain ⟨ε,hε,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hg) _ hp
  apply impossible hw hε (tag ∘ g) (fun y hy => by
    rw [Function.comp_apply,ho y hy,tag_neg (h y hy)];rfl)
  intro l hl a ha b hb
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
  exact tag_agree ((hd (x := u) (y := v) (hl.1 _ hu) (hl.1 _ hv) (hl.2 _ hu _ hv)).trans_le (hmin (hl.1 _ hu)))

end Gromov.Physics.Antipodal
