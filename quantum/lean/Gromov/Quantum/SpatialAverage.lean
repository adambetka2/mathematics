module

public import Gromov.Quantum.LatticeCone

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Gromov.Quantum.Transfer Real

namespace Gromov.Quantum.Cone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : H →L[ℝ] H} {Ω : H} {S : H →ₗᵢ[ℝ] H}

def spatialMean (S : H →ₗᵢ[ℝ] H) (M : ℕ) (x : H) : H :=
  (M:ℝ)⁻¹ • ∑ j ∈ Finset.range M, S^[j] x

def timeSum (T : H →L[ℝ] H) (N : ℕ) (x : H) : H :=
  ∑ j ∈ Finset.range N, T^[j] x

theorem cost (B : Block T Ω) (N : ℕ) (x : H) :
    ‖timeSum T N x‖ ≤ (N:ℝ) * ‖x‖ := by
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.range N) (fun j _ => B.iter_contract x j)

theorem residual (T : H →L[ℝ] H) (N : ℕ) (x : H) :
    x - (timeSum T N x - T (timeSum T N x)) = T^[N] x := by
  unfold timeSum
  rw [map_sum, ← Finset.sum_sub_distrib]
  simp only [← Function.iterate_succ_apply' T _ x, Finset.sum_range_sub', sub_sub_cancel,
    Function.iterate_zero_apply]

theorem near_mean {M : ℕ} (hm : 0 < M) {x : H} {d : ℝ}
    (hd : ∀ j < M, ‖S^[j] x - x‖ ≤ d) :
    ‖x‖ ≤ ‖spatialMean S M x‖ + d := by
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hm
  have he : spatialMean S M x - x = (M:ℝ)⁻¹ • ∑ j ∈ Finset.range M, (S^[j] x - x) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub, inv_smul_smul₀ hm'.ne']
    rfl
  have hl : ‖spatialMean S M x - x‖ ≤ d := by
    rw [he, norm_smul, norm_of_nonneg (inv_nonneg.mpr hm'.le), inv_mul_le_iff₀ hm']
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.range M)
      (fun j hj => hd j (Finset.mem_range.mp hj))
  rw [norm_sub_rev] at hl
  linarith only [norm_sub_norm_le x (spatialMean S M x), hl]

theorem mean_shift (h : Function.Commute T S) (M N : ℕ) (x : H) :
    spatialMean S M (T^[N] x) = T^[N] (spatialMean S M x) := by
  unfold spatialMean
  simp only [← pow_apply_eq_iterate, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_apply_eq_iterate, pow_apply_eq_iterate, h.iterate_iterate N j x]

theorem repair_mean (B : Block T Ω) (h : Function.Commute T S) {M N : ℕ} (hm : 0 < M)
    {x : H} {d : ℝ} (hd : ∀ j < M, ‖S^[j] (T^[N] x) - T^[N] x‖ ≤ d) :
    ‖x - (timeSum T N x - T (timeSum T N x))‖ ≤ ‖spatialMean S M x‖ + d := by
  rw [residual]
  refine (near_mean hm hd).trans ?_
  rw [mean_shift h]
  exact add_le_add_left (B.iter_contract _ _) _

theorem local_correction (B : Block T Ω) (h : Function.Commute T S)
    {M s : ℕ} (hm : 0 < M) (x : H)
    (hf : ∀ j : ℕ, 0 < j → j < M →
      ‖S^[j] (T^[(s+2)*j] x) - T^[(s+2)*j] x‖^2 ≤ 8/((s:ℝ)+1) * ‖x‖^2) :
    let N := (s+2)*(M-1)
    let y := timeSum T N x
    ‖y‖ ≤ (N:ℝ) * ‖x‖ ∧
      ‖x - (y - T y)‖ ≤ ‖spatialMean S M x‖ + √(8/((s:ℝ)+1)) * ‖x‖ := by
  intro N y
  refine ⟨cost B _ _, repair_mean B h hm ?_⟩
  intro j hj
  by_cases hz : j = 0
  · rw [hz, Function.iterate_zero_apply, sub_self, norm_zero]
    positivity
  have hn : (s+2)*j ≤ N := Nat.mul_le_mul_left _ (by omega)
  let k := N-(s+2)*j
  have he : S^[j] (T^[N] x) - T^[N] x =
      T^[k] (S^[j] (T^[(s+2)*j] x) - T^[(s+2)*j] x) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, Function.iterate_add_apply]
    change S^[j] (T^[k] (T^[(s+2)*j] x)) - _ = _
    rw [← h.iterate_iterate k j]
    simp only [k, ← pow_apply_eq_iterate, map_sub]
  rw [he]
  refine (B.iter_contract _ k).trans ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  exact hf j (Nat.pos_of_ne_zero hz) hj

end Gromov.Quantum.Cone
