module

public import Gromov.Physics.Projected.Range
public import Gromov.Physics.Projected.Necessity
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Projected
open Finset

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ}

open Filter Topology Function

theorem sum_corrections [CompleteSpace X] (F : X →L[ℝ] Y) {M : ℝ} (hM : 0 ≤ M)
    (approx : ∀ y, ∃ x, ‖y - F x‖ ≤ (1/2 : ℝ) * ‖y‖ ∧ ‖x‖ ≤ M * ‖y‖) (y : Y) :
    ∃ x, F x = y ∧ ‖x‖ ≤ 2*M*‖y‖ := by
  choose step herr hstep using approx
  let next := fun z => z - F (step z)
  let e (i : ℕ) := next^[i] y
  let u (i : ℕ) := step (e i)
  have he (n : ℕ) : ‖e n‖ ≤ (1/2 : ℝ)^n * ‖y‖ := by
    induction n with
    | zero => simp [e]
    | succ n ih =>
      change ‖next^[n+1] y‖ ≤ _
      rw [iterate_succ_apply', pow_succ', mul_assoc]
      exact (herr _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hu (n : ℕ) : ‖u n‖ ≤ (1/2 : ℝ)^n * (M * ‖y‖) := by
    refine (hstep _).trans ?_
    exact (mul_le_mul_of_nonneg_left (he n) hM).trans (by ring_nf; exact le_rfl)
  have hs : Summable (fun n => ‖u n‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) hu
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
  have hsum : Summable u := hs.of_norm
  refine ⟨∑' i, u i, ?_, ?_⟩
  · have hh (n : ℕ) : F (∑ i ∈ range n, u i) = y - e n := by
      induction n with
      | zero => simp [e]
      | succ n ih =>
        rw [sum_range_succ, map_add, ih]
        have heq : e (n+1) = e n - F (u n) := by unfold e; rw [iterate_succ_apply']
        rw [heq]
        abel
    have ht : Tendsto (fun n => F (∑ i ∈ range n, u i)) atTop (𝓝 (F (∑' i, u i))) :=
      (F.continuous.tendsto _).comp hsum.hasSum.tendsto_sum_nat
    simp only [hh] at ht
    have hz : Tendsto e atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) he ?_
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
          (by norm_num : (1/2 : ℝ) < 1)).mul_const ‖y‖
    simpa only [sub_zero] using tendsto_nhds_unique ht (tendsto_const_nhds.sub hz)
  · refine (norm_tsum_le_tsum_norm hs).trans ?_
    refine (hs.tsum_le_tsum hu (summable_geometric_two.mul_right _)).trans ?_
    rw [tsum_mul_right, tsum_geometric_two, mul_assoc]

theorem norm_slot_le (i : Fin (k+1)) (y : Y) : ‖slot i y‖ ≤ ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  rw [slot_apply]
  split <;> simp

theorem bounded_jets [CompleteSpace X] [CompleteSpace Y] {A : ℕ → X →L[ℝ] Y}
    (hP : IsClosed (Set.range (block k A))) :
    ∃ B > (0 : ℝ), ∀ (m : Fin (k+1)) (y : Y), y ∈ (obstacles A m).dualCoannihilator →
      ∃ u : Jet k X, block k A u = slot m y ∧ ‖u‖ ≤ B * ‖y‖ := by
  obtain ⟨B,hb,h⟩ := range_estimate _ hP
  refine ⟨B, hb, fun m y hy => ?_⟩
  obtain ⟨u,hu,hn⟩ := h _ ((neutral_iff A m y).mp hy)
  exact ⟨u,hu,hn.trans (mul_le_mul_of_nonneg_left (norm_slot_le m y) hb.le)⟩

theorem Expansion.approximate [CompleteSpace X] [CompleteSpace Y]
    {A : ℕ → X →L[ℝ] Y} {L : ℝ → X →L[ℝ] Y} {C : ℝ}
    (h : Expansion k L A C) (hc : 0 < C) (hP : IsClosed (Set.range (block k A))) :
    ∃ D > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ (m : Fin (k+1)) (y : Y),
      y ∈ (obstacles A m).dualCoannihilator →
      ∃ v, ‖L r v - r^m.val • y‖ ≤ D * r^(k+1) * ‖y‖ ∧ ‖v‖ ≤ D * ‖y‖ := by
  obtain ⟨B,hb,hb'⟩ := bounded_jets hP
  let D := ((k : ℝ)+1) * (C+1) * B
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D,hd,fun r hr hr' m y hy => ?_⟩
  obtain ⟨u,he,hu⟩ := hb' m y hy
  have hf := h.forward hc.le hr hr' u
  rw [he, evaluate_slot] at hf
  refine ⟨evaluate r u, hf.trans ?_, (evaluate_bound hr hr' u).trans ?_⟩
  · calc
      _ ≤ ((k : ℝ)+1) * (C+1) * r^(k+1) * (B * ‖y‖) := by gcongr; linarith
      _ = _ := by unfold D; ring
  · calc
      _ ≤ ((k : ℝ)+1) * (B * ‖y‖) := by gcongr
      _ = ((k : ℝ)+1) * 1 * B * ‖y‖ := by ring
      _ ≤ _ := by unfold D; gcongr; linarith

end Gromov.Physics.Projected
