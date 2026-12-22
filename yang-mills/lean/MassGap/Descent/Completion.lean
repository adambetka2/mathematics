module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Set

namespace YMMassGap.Descent.Completion
variable {V : Type*} [NormedAddCommGroup V]

def radius (l : ℝ) (x : V) := √(l^2 + ‖x‖^2)

theorem rad_space (l : ℝ) (x : V) : ‖x‖ ≤ radius l x :=
  le_sqrt_of_sq_le (by nlinarith [sq_nonneg l])

theorem rad_mass (l : ℝ) (x : V) : l ≤ radius l x :=
  le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])

theorem rad_zero {l : ℝ} (hl : 0 ≤ l) : radius l (0 : V) = l := by
  simp [radius, sqrt_sq hl]

def Admits (a g : ℝ) (p : V) (u l : ℝ) (v : V) : Prop :=
  0 ≤ l ∧ ∀ k : V, u - radius l (k-v) ≤ a - ‖k-p‖ ∧ g ≤ u + radius l (k-v)

def Inside (a g : ℝ) (p : V) (w : ℝ) (k : V) : Prop :=
  ∀ (u l : ℝ) (v : V), Admits a g p u l v →
    u - radius l (k-v) < w ∧ w < u + radius l (k-v)

variable [NormedSpace ℝ V] [Nontrivial V] {a g u l : ℝ} {p v : V}

theorem far_point (p v : V) (R : ℝ) :
    ∃ k : V, R < ‖k-v‖ ∧ ‖k-p‖ = ‖k-v‖ + ‖v-p‖ := by
  by_cases hv : v = p
  · subst v
    obtain ⟨x,hx⟩ := NormedSpace.exists_lt_norm ℝ V R
    exact ⟨x+p,by simpa using hx,by simp⟩
  let t := (|R|+1)/‖v-p‖
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t • (v-p)+v,?_,?_⟩
  · rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg ht.le]
    unfold t
    rw [div_mul_cancel₀ _ hn.ne']
    linarith [le_abs_self R]
  · rw [add_sub_cancel_right,add_sub_assoc,show t • (v-p)+(v-p) = (t+1) • (v-p) by rw [add_smul, one_smul],
        norm_smul,norm_smul,Real.norm_of_nonneg ht.le,Real.norm_of_nonneg (by linarith : 0 ≤ t+1)]
    ring

theorem admissible_iff :
    Admits a g p u l v ↔ 0 ≤ l ∧ u + ‖v-p‖ ≤ a ∧ g ≤ u+l := by
  constructor
  · rintro ⟨hl,h⟩
    refine ⟨hl,?_,by simpa [rad_zero hl] using (h v).2⟩
    by_contra! hfail
    let d := u + ‖v-p‖ - a
    have hd : 0 < d := sub_pos.mpr hfail
    obtain ⟨k,hk,hline⟩ := far_point p v (l^2/d)
    have hfast := (div_lt_iff₀ hd).mp hk
    have hslow := (h k).1
    rw [hline] at hslow
    have hh : d + ‖k-v‖ ≤ radius l (k-v) := by unfold d; linarith
    have hh' := pow_le_pow_left₀ (by positivity) hh 2
    unfold radius at hh'
    rw [Real.sq_sqrt (by positivity)] at hh'
    nlinarith [mul_nonneg hd.le (norm_nonneg (k-v))]
  · rintro ⟨hl,hu,hg⟩
    refine ⟨hl,fun k => ⟨?_,?_⟩⟩
    · linarith only [hu,norm_sub_le_norm_sub_add_norm_sub k v p,rad_space l (k-v)]
    · linarith only [hg,rad_mass l (k-v)]

omit [NormedSpace ℝ V] [Nontrivial V] in
theorem radius_shift {m : ℝ} (hm : 0 ≤ m) (h : m ≤ l) (k p v : V) :
    radius m (k-p) ≤ radius l (k-v) + ‖v-p‖ := by
  have hk := norm_sub_le_norm_sub_add_norm_sub k v p
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hk 2
  have hrad := rad_space l (k-v)
  have he : radius l (k-v)^2 = l^2 + ‖k-v‖^2 := Real.sq_sqrt (by positivity)
  have hpos : 0 ≤ radius l (k-v) := (norm_nonneg _).trans hrad
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  nlinarith only [he,hsq,pow_le_pow_left₀ hm h 2,
    mul_le_mul_of_nonneg_right hrad (norm_nonneg (v-p))]

theorem exact (hag : a < g) (p k : V) (w : ℝ) :
    Inside a g p w k ↔ a - radius (g-a) (k-p) < w ∧ w < g := by
  constructor
  · intro h
    have h₁ := (h a (g-a) p (admissible_iff.mpr
      ⟨by linarith,by simp,by linarith⟩)).1
    have hx : 0 ≤ g-(a-‖k-p‖) := by linarith [norm_nonneg (k-p)]
    have h₂ := (h (a-‖k-p‖) (g-(a-‖k-p‖)) k
      (admissible_iff.mpr ⟨hx,by linarith,by linarith⟩)).2
    rw [sub_self,rad_zero hx] at h₂
    exact ⟨h₁,by linarith⟩
  · rintro ⟨hw,hg⟩ u l v h
    obtain ⟨hl,hu,hb⟩ := admissible_iff.mp h
    have hm : g-a ≤ l := by linarith [norm_nonneg (v-p)]
    exact ⟨by linarith only [hw,hu,radius_shift (sub_nonneg.mpr hag.le) hm k p v],
      hg.trans_le (h.2 k).2⟩

theorem strip (hag : a < g) (p k : V) {w : ℝ} (hl : 2*a-g < w) (hh : w < g) :
    Inside a g p w k :=
  (exact hag p k w).2 ⟨by linarith only [hl,rad_mass (g-a) (k-p)],hh⟩

end YMMassGap.Descent.Completion
