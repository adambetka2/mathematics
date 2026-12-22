module

public import Gromov.Quantum.Currents
public import Gromov.Quantum.Susceptibility
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Filter Topology Finset
namespace Gromov.Quantum.Transfer

open Susceptibility
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : H →L[ℝ] H} {Ω h : H} {p : ℝ} (B : Block T Ω)

include B

private theorem form (x : H) :
    ⟪x,x - T^[2] x⟫ = ‖x‖^2 - ‖T x‖^2 := by
  rw [inner_sub_right, real_inner_self_eq_norm_sq, Function.iterate_succ_apply',
    Function.iterate_one, ← B.symm, real_inner_self_eq_norm_sq]

private theorem form_nonneg (x : H) : 0 ≤ ‖x‖^2 - ‖T x‖^2 :=
  sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (B.contract x) _)

private theorem form_cs (x y : H) :
    ⟪x - T^[2] x,y⟫^2 ≤ (‖x‖^2 - ‖T x‖^2) * (‖y‖^2 - ‖T y‖^2) := by
  have hc := YMMassGap.psdBilin_cauchy_schwarz
    (fun u v : H => ⟪u,v - T^[2] v⟫)
    (fun _ _ _ => inner_add_left _ _ _) (fun _ _ _ => real_inner_smul_left _ _ _)
    (fun u v => by
      rw [inner_sub_right, inner_sub_right, ← move B u v, real_inner_comm v u,
        real_inner_comm v (T^[2] u)])
    (fun x => by rw [form B]; exact form_nonneg B x) y x
  rwa [form B y, form B x, real_inner_comm, mul_comm] at hc

theorem Block.series_identity (h : H) (N : ℕ) :
    let y := series T h 2 N
    2 * ⟪h,y⟫ - (‖y‖^2 - ‖T y‖^2) =
      ∑ k ∈ range (2*N), ⟪h,T^[2*k] h⟫ := by
  dsimp only
  rw [← form B, telescope, inner_sub_right, real_inner_comm h (series T h 2 N),
    series, inner_sum, sum_inner]
  have hh : ∑ i ∈ range N, ⟪T^[2*i] h,T^[2*N] h⟫ =
      ∑ i ∈ range N, ⟪h,T^[2*(N+i)] h⟫ := by
    refine sum_congr rfl fun i _ => ?_
    rw [move B, ← Function.iterate_add_apply, Nat.mul_add, Nat.add_comm]
  rw [hh, two_mul N, sum_range_add]
  ring

private theorem energy_le (h : H) (N : ℕ) :
    ‖series T h 2 N‖^2 - ‖T (series T h 2 N)‖^2 ≤
      ∑ k ∈ range N, ⟪h,T^[2*k] h⟫ := by
  rw [← form B, telescope, series, sum_inner]
  refine sum_le_sum fun k _ => ?_
  rw [inner_sub_right, move B, move B, ← Function.iterate_add_apply]
  exact sub_le_self _ (nonneg B h _)

theorem Block.truncated_current {N : ℕ}
    (hs : ∑ k ∈ range N, ⟪h,T^[2*k] h⟫ ≤ p) :
    Current T (h - T^[2*N] h) p := by
  intro g
  rw [← telescope T h 2 N]
  exact (form_cs B _ g).trans (mul_le_mul_of_nonneg_right
    ((energy_le B h N).trans hs) (form_nonneg B g))

theorem Block.current_of_even_sum (hs : ∀ N : ℕ, ∑ k ∈ range N, ⟪h,T^[2*k] h⟫ ≤ p) :
    Current T h p := by
  have hsum : Summable (fun k : ℕ => ⟪h,T^[2*k] h⟫) :=
    summable_of_sum_range_le (fun k => nonneg B h _) hs
  have ht : Tendsto (fun n : ℕ => T^[n] h) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [even B, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      hsum.tendsto_atTop_zero.sqrt
  have he : Tendsto (fun n : ℕ => T^[2*n] h) atTop (𝓝 0) :=
    ht.comp (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by decide : 0 < 2))
      tendsto_id)
  intro g
  have hh := (((tendsto_const_nhds (x := h)).sub he).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := g))).pow 2
  rw [sub_zero] at hh
  exact le_of_tendsto hh (.of_forall fun N => B.truncated_current (hs N) g)

theorem Block.even_sum_of_current (hp : 0 ≤ p) (hc : Current T h p) (N : ℕ) :
    ∑ k ∈ range N, ⟪h,T^[2*k] h⟫ ≤ p := by
  let y := series T h 2 N
  have h₁ : ⟪h,y⟫ = ∑ k ∈ range N, ⟪h,T^[2*k] h⟫ := by
    unfold y
    rw [series, inner_sum]
  have h₂ : ⟪h,y⟫^2 ≤ p * ⟪h,y⟫ := by
    exact (hc y).trans (mul_le_mul_of_nonneg_left ((energy_le B h N).trans_eq h₁.symm) hp)
  rw [← h₁]
  by_contra! hbad
  rw [sq] at h₂
  exact (mul_lt_mul_of_pos_right hbad (hp.trans_lt hbad)).not_ge h₂

theorem Block.current_iff_even_sum (hp : 0 ≤ p) :
    Current T h p ↔ ∀ N : ℕ, ∑ k ∈ range N, ⟪h,T^[2*k] h⟫ ≤ p :=
  ⟨B.even_sum_of_current hp, B.current_of_even_sum⟩

theorem Block.corrected_of_partial_sum {a C ε : ℝ} {N : ℕ} (hN : 0 < N)
    (he : 0 ≤ ε) (hs : ∑ k ∈ range N, ⟪h,T^[2*k] h⟫ ≤ p)
    (hb : 2*a*p ≤ C * ‖h‖^2) (hr : p ≤ N * (ε * ‖h‖)^2) :
    Corrected T h a C ε := by
  have hp : 0 ≤ p := (sum_nonneg (fun _ _ => nonneg B h _)).trans hs
  refine ⟨_,p,B.truncated_current hs,hp,hb,?_⟩
  rw [sub_sub_cancel, ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg he (norm_nonneg _)),
    ← even B h (2*N)]
  apply le_of_mul_le_mul_left _ ((Nat.cast_pos (α := ℝ)).mpr hN)
  have hl : ∑ _k ∈ range N, ⟪h,T^[2*(2*N)] h⟫ ≤ p := by
    refine le_trans (sum_le_sum (fun k hk => ?_)) hs
    have := mem_range.mp hk
    exact decreasing B h (by omega)
  rw [sum_const, card_range, nsmul_eq_mul] at hl
  exact hl.trans hr

end Gromov.Quantum.Transfer
