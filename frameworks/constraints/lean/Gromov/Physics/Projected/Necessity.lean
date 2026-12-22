module

public import Gromov.Physics.Projected.Taylor
public import Mathlib.Tactic.Abel

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Projected
open Finset

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ}

def HasOrder (L : ℝ → X →L[ℝ] Y) (m : ℕ) (y : Y) : Prop :=
  ∃ D > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ δ →
    ∃ x, L r x = y ∧ r^m * ‖x‖ ≤ D

def NeedsOrder (L : ℝ → X →L[ℝ] Y) (m : ℕ) (y : Y) : Prop :=
  ∃ d > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ δ →
    ∀ x, L r x = y → d ≤ r^m * ‖x‖

theorem NeedsOrder.not_lower {L : ℝ → X →L[ℝ] Y} {m : ℕ} {y : Y}
    (h : NeedsOrder L (m+1) y) : ¬ HasOrder L m y := by
  obtain ⟨d, hd, δ, hδ, hl⟩ := h
  rintro ⟨D, hD, η, hη, hu⟩
  let r := min (min δ η) (d / (2 * D))
  have hr : 0 < r := by unfold r; positivity
  have hrδ : r ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hrη : r ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have hr' : r ≤ d / (2 * D) := min_le_right _ _
  have hrd := (le_div_iff₀ (by positivity : 0 < 2*D)).mp hr'
  obtain ⟨x, hx, hb⟩ := hu r hr hrη
  have ht := hl r hr hrδ x hx
  rw [pow_succ'] at ht
  linarith only [ht, hd, hrd, mul_le_mul_of_nonneg_left hb hr.le]

def initial (k n : ℕ) (r : ℝ) (y : Y) : Jet k Y :=
  fun i => if i.val ≤ n then r^(n-i.val) • y else 0

theorem initial_top (r : ℝ) (y : Y) :
    initial k k r y = reversePowers k r y := by
  funext i
  exact ite_eq_left (by omega)

theorem initial_step {n : ℕ} (hn : n+1 ≤ k) (r : ℝ) (y : Y) :
    initial k (n+1) r y = slot ⟨n+1, by omega⟩ y + r • initial k n r y := by
  funext i
  rw [Pi.add_apply, Pi.smul_apply, slot_apply, initial, initial]
  by_cases he : i.val = n+1
  · have hh : i = (⟨n+1, by omega⟩ : Fin (k+1)) := Fin.ext he
    rw [ite_eq_left he.le, ite_eq_left hh, ite_eq_right (by omega : ¬i.val ≤ n), he]
    simp
  · have hh : i ≠ (⟨n+1, by omega⟩ : Fin (k+1)) := fun h => he (congrArg Fin.val h)
    rw [ite_eq_right hh, zero_add]
    by_cases h : i.val ≤ n
    · rw [ite_eq_left (by omega : i.val ≤ n+1), ite_eq_left h, smul_smul,
        show n+1-i.val = n-i.val+1 by omega, pow_succ']
    · rw [ite_eq_right (by omega : ¬i.val ≤ n+1), ite_eq_right h, smul_zero]

theorem initial_close (i : Fin (k+1)) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (y : Y) :
    ‖initial k i.val r y - slot i y‖ ≤ r * ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [Pi.sub_apply, slot_apply, initial]
  by_cases he : j = i
  · subst j
    simp
    positivity
  rw [ite_eq_right he, sub_zero]
  split
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hr _)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg y)
    simpa only [pow_one] using pow_le_pow_of_le_one hr.le hr'
      (by omega : 1 ≤ i.val-j.val)
  · rw [norm_zero]
    positivity

private theorem slot_gap (P : Submodule ℝ (Jet k Y)) (hP : IsClosed (P : Set (Jet k Y)))
    (i : Fin (k+1)) (y : Y) (hi : slot i y ∉ P) :
    ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ δ →
      ∀ z ∈ P, c ≤ ‖initial k i.val r y - z‖ := by
  have hn : slot i y ∉ closure (P : Set (Jet k Y)) := by rw [hP.closure_eq]; exact hi
  rw [Metric.mem_closure_iff] at hn
  push Not at hn
  obtain ⟨a, ha, h⟩ := hn
  refine ⟨a/2, by positivity, min 1 (a / (2 * (‖y‖+1))), by positivity, ?_⟩
  intro r hr hr' z hz
  have hlo := h z hz
  rw [dist_eq_norm] at hlo
  have hδ := (le_div_iff₀ (by positivity : 0 < 2 * (‖y‖+1))).mp
    (hr'.trans (min_le_right _ _))
  have hc := initial_close i hr (hr'.trans (min_le_left _ _)) y
  have hb := norm_sub_le_norm_sub_add_norm_sub (slot i y) (initial k i.val r y) z
  rw [norm_sub_rev (slot i y) (initial k i.val r y)] at hb
  linarith only [hb, hc, hδ, hlo, hr]

theorem reversed_gap (P : Submodule ℝ (Jet k Y)) (hP : IsClosed (P : Set (Jet k Y)))
    (m : Fin (k+1)) (y : Y) (hm : slot m y ∉ P) :
    ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ δ →
      ∀ z ∈ P, c * r^(k-m.val) ≤ ‖reversePowers k r y - z‖ := by
  suffices hh : ∀ n : ℕ, m.val ≤ n → n ≤ k →
      ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ δ →
        ∀ z ∈ P, c * r^(n-m.val) ≤ ‖initial k n r y - z‖ by
    simpa only [initial_top] using hh k (by omega) le_rfl
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro _
    simpa only [Nat.sub_self, pow_zero, mul_one] using slot_gap P hP m y hm
  | succ n hn ih =>
    intro hk
    let i : Fin (k+1) := ⟨n+1, by omega⟩
    by_cases hi : slot i y ∈ P
    · obtain ⟨c, hc, δ, hδ, h⟩ := ih (by omega)
      refine ⟨c, hc, δ, hδ, ?_⟩
      intro r hr hr' z hz
      let v := r⁻¹ • (z - slot i y)
      have hv : v ∈ P := P.smul_mem _ (P.sub_mem hz hi)
      have he : initial k (n+1) r y - z = r • (initial k n r y - v) := by
        rw [initial_step hk, smul_sub]
        unfold v
        rw [smul_inv_smul₀ hr.ne']
        change slot i y + r • initial k n r y - z = _
        abel
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        show n+1-m.val = n-m.val+1 by omega, pow_succ, ← mul_assoc, mul_comm _ r]
      exact mul_le_mul_of_nonneg_left (h r hr hr' v hv) hr.le
    · obtain ⟨c, hc, δ, hδ, h⟩ := slot_gap P hP i y hi
      refine ⟨c, hc, min δ 1, by positivity, ?_⟩
      intro r hr hr' z hz
      exact (mul_le_of_le_one_right hc.le (pow_le_one₀ hr.le (hr'.trans (min_le_right _ _)))).trans
        (h r hr (hr'.trans (min_le_left _ _)) z hz)

def obstacles (A : ℕ → X →L[ℝ] Y) (m : Fin (k+1)) : Submodule ℝ (Module.Dual ℝ Y) :=
  defect (block k A).toLinearMap (slot m).toLinearMap

theorem neutral_iff (A : ℕ → X →L[ℝ] Y) (m : Fin (k+1)) (y : Y) :
    y ∈ (obstacles A m).dualCoannihilator ↔ ∃ u, block k A u = slot m y :=
  test_iff (block k A).toLinearMap (slot m).toLinearMap y

theorem Expansion.lower {A : ℕ → X →L[ℝ] Y} {L : ℝ → X →L[ℝ] Y} {C : ℝ}
    (h : Expansion k L A C) (hc : 0 < C)
    (hP : IsClosed (Set.range (block k A))) (m : Fin (k+1)) {y : Y}
    (hy : y ∉ (obstacles A m).dualCoannihilator) :
    NeedsOrder L (m.val+1) y := by
  let P := LinearMap.range (block k A).toLinearMap
  have hn : slot m y ∉ P := fun hs => hy ((neutral_iff A m y).mpr hs)
  obtain ⟨c, hcp, δ, hδ, he⟩ := reversed_gap P hP m y hn
  refine ⟨c/C, by positivity, min δ 1, by positivity, ?_⟩
  intro r hr hr' x hx
  have hb := h.backward hc.le hr (hr'.trans (min_le_right _ _)) x
  rw [hx] at hb
  have hd := (he r hr (hr'.trans (min_le_left _ _)) _ ⟨reversePowers k r x, rfl⟩).trans hb
  have hpow : r^(k+1) = r^(k-m.val) * r^(m.val+1) := by
    rw [← pow_add, show k-m.val + (m.val+1) = k+1 by omega]
  rw [hpow] at hd
  apply (div_le_iff₀ hc).mpr
  apply le_of_mul_le_mul_right _ (pow_pos hr (k-m.val))
  linarith only [hd]

end Gromov.Physics.Projected
