module

public import Gromov.Physics.Projected.Convergence

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Projected
open Finset

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ}

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {L : ℝ → X →L[ℝ] Y} {A : ℕ → X →L[ℝ] Y} {B : Z →L[ℝ] Y}
  {C : ℝ}

private theorem rescale_error (F : X →L[ℝ] Y) {r D : ℝ} (hr : 0 < r)
    (hs : 2*D*r ≤ 1) (y : Y) (v : X)
    (he : ‖F v - r^k • y‖ ≤ D * r^(k+1) * ‖y‖) (hv : ‖v‖ ≤ D * ‖y‖) :
    ∃ x, ‖y - F x‖ ≤ (1/2 : ℝ) * ‖y‖ ∧ ‖x‖ ≤ D / r^k * ‖y‖ := by
  refine ⟨(r^k)⁻¹ • v, ?_, ?_⟩
  · rw [norm_sub_rev, map_smul]
    apply le_of_mul_le_mul_left _ (pow_pos hr k)
    have hi (w : Y) : r^k * ‖w‖ = ‖r^k • w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hr k)]
    rw [hi, smul_sub, smul_inv_smul₀ (pow_pos hr k).ne']
    refine he.trans ?_
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hs
      (by positivity : 0 ≤ r^k * ‖y‖)]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (r^k)⁻¹)]
    exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (r^k)⁻¹)).trans (by
      rw [div_eq_mul_inv]; exact le_of_eq (by ring))

private theorem correct_error [CompleteSpace X] (F : X →L[ℝ] Y) {r D : ℝ} (hr : 0 < r)
    (hd : 0 < D) (hs : 2*D*r ≤ 1)
    (ha : ∀ y, ∃ v, ‖F v - r^k • y‖ ≤ D * r^(k+1) * ‖y‖ ∧ ‖v‖ ≤ D * ‖y‖)
    (m : ℕ) (y : Y) (v : X)
    (he : ‖F v - r^m • y‖ ≤ D * r^(k+1) * ‖y‖) (hv : ‖v‖ ≤ D * ‖y‖) :
    ∃ x, F x = y ∧ r^m * ‖x‖ ≤ 2*D * ‖y‖ := by
  have ht (w : Y) : ∃ x, ‖w - F x‖ ≤ (1/2 : ℝ) * ‖w‖ ∧ ‖x‖ ≤ D / r^k * ‖w‖ := by
    obtain ⟨u, hu, hb⟩ := ha w
    exact rescale_error F hr hs w u hu hb
  obtain ⟨z, hz, hb⟩ := sum_corrections F (by positivity : 0 ≤ D/r^k) ht (r^m • y - F v)
  rw [norm_sub_rev] at hb
  have hc : ‖z‖ ≤ D * ‖y‖ := by
    refine hb.trans ?_
    calc
      _ ≤ 2 * (D / r^k) * (D * r^(k+1) * ‖y‖) := by gcongr
      _ = (2*D*r) * (D * ‖y‖) := by rw [pow_succ]; field_simp
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hs
  refine ⟨(r^m)⁻¹ • (z + v), ?_, ?_⟩
  · rw [map_smul, map_add, hz, sub_add_cancel, inv_smul_smul₀ (pow_pos hr m).ne']
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (r^m)⁻¹),
      ← mul_assoc, mul_inv_cancel₀ (pow_pos hr m).ne', one_mul]
    linarith only [norm_add_le z v, hc, hv]

theorem Expansion.upper [CompleteSpace X] [CompleteSpace Y]
    (h : Expansion k L A C) (hc : 0 < C)
    (hP : IsClosed (Set.range (block k A)))
    (htop : obstacles A (Fin.last k) = ⊥) :
    ∃ D > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ δ →
      ∀ (m : Fin (k+1)) (y : Y), y ∈ (obstacles A m).dualCoannihilator →
        ∃ x, L r x = y ∧ r^m.val * ‖x‖ ≤ D * ‖y‖ := by
  obtain ⟨D,hd,ha⟩ := h.approximate hc hP
  refine ⟨2*D, by positivity, min 1 (1/(2*D)), by positivity, ?_⟩
  intro r hr hr' m y hy
  have hs : 2*D*r ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 2*D)).mp (hr'.trans (min_le_right _ _))
  have hi := ha r hr (hr'.trans (min_le_left _ _))
  have hall (w : Y) : ∃ v, ‖L r v - r^k • w‖ ≤ D * r^(k+1) * ‖w‖ ∧ ‖v‖ ≤ D * ‖w‖ :=
    hi (Fin.last k) w (by rw [htop, Submodule.dualCoannihilator_bot]; exact Submodule.mem_top)
  obtain ⟨v,he,hv⟩ := hi m y hy
  exact correct_error (L r) hr hd hs hall m.val y v he hv

theorem fixed_source [CompleteSpace X] [CompleteSpace Y] [FiniteDimensional ℝ Z]
    (h : Expansion k L A C) (hc : 0 < C) (hflat : Completes (A 0) B)
    (htop : obstacles A (Fin.last k) = ⊥) (m : Fin (k+1)) (y : Y) :
    (HasOrder L m.val y ↔ ∀ ℓ ∈ obstacles A m, ℓ y = 0) ∧
    (¬ HasOrder L m.val y → NeedsOrder L (m.val+1) y) := by
  have hP := (hflat.block k).closed
  obtain ⟨D,hd,δ,hδ,hu⟩ := h.upper hc hP htop
  have good (hy : y ∈ (obstacles A m).dualCoannihilator) : HasOrder L m.val y := by
    refine ⟨D*‖y‖+1, by positivity, δ, hδ, fun r hr hr' => ?_⟩
    obtain ⟨x,hx,hb⟩ := hu r hr hr' m y hy
    exact ⟨x,hx,by linarith only [hb]⟩
  rw [← Submodule.mem_dualCoannihilator]
  exact ⟨⟨fun ho => Classical.byContradiction fun hn => (h.lower hc hP m hn).not_lower ho, good⟩,
    fun hn => h.lower hc hP m (fun hy => hn (good hy))⟩

theorem order_iff_jet [CompleteSpace X] [CompleteSpace Y] [FiniteDimensional ℝ Z]
    (h : Expansion k L A C) (hc : 0 < C) (hflat : Completes (A 0) B)
    (htop : obstacles A (Fin.last k) = ⊥) (m : Fin (k+1)) (y : Y) :
    HasOrder L m.val y ↔ ∃ u, block k A u = slot m y := by
  rw [← neutral_iff, Submodule.mem_dualCoannihilator]
  exact (fixed_source h hc hflat htop m y).1

end Gromov.Physics.Projected
