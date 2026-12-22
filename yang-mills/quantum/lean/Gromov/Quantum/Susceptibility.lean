module

public import Gromov.Quantum.Transfer
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
namespace Gromov.Quantum.Susceptibility

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (T : H →L[ℝ] H) (f : H)

def Integrated (M : ℝ) : Prop :=
  ∀ n : ℕ, ∑ k ∈ range n, ⟪f,T^[k] f⟫ ≤ M * ‖f‖^2

def series (b N : ℕ) : H := ∑ k ∈ range N, T^[b*k] f

theorem telescope (b N : ℕ) :
    series T f b N - T^[b] (series T f b N) = f - T^[b*N] f := by
  induction N with
  | zero =>
    rw [← pow_apply_eq_iterate]
    simp [series]
  | succ N ih =>
    have ha : series T f b (N+1) = series T f b N + T^[b*N] f := sum_range_succ _ _
    have hb (x y : H) : T^[b] (x+y) = T^[b] x + T^[b] y := by
      simp only [← pow_apply_eq_iterate, map_add]
    rw [ha, hb, Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply]
    linear_combination (norm := abel) ih

variable {T f} {M : ℝ} {Ω : H}
variable (B : Transfer.Block T Ω)

section Moments

include B

theorem move (x y : H) (n : ℕ) :
    ⟪T^[n] x,y⟫ = ⟪x,T^[n] y⟫ := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', B.symm, ih, Function.iterate_succ_apply]

theorem even (f : H) (n : ℕ) : ⟪f,T^[2*n] f⟫ = ‖T^[n] f‖^2 := by
  rw [two_mul, Function.iterate_add_apply, ← move B, real_inner_self_eq_norm_sq]

theorem odd (f : H) (n : ℕ) : ⟪f,T^[2*n+1] f⟫ = ⟪T^[n] f,T (T^[n] f)⟫ := by
  rw [show 2*n+1 = n+(n+1) by omega, Function.iterate_add_apply,
    Function.iterate_succ_apply', ← move B]

theorem nonneg (f : H) (k : ℕ) : 0 ≤ ⟪f,T^[k] f⟫ := by
  rcases Nat.even_or_odd k with ⟨n,hn⟩ | ⟨n,hn⟩
  · rw [show k = 2*n by omega, even B]
    exact sq_nonneg _
  · rw [show k = 2*n+1 by omega, odd B]
    exact B.pos _

private theorem next_sq (x : H) : ‖T x‖^2 ≤ ⟪x,T x⟫ := by
  have hc := YMMassGap.psdBilin_cauchy_schwarz (fun u v : H => ⟪u,T v⟫)
    (fun _ _ _ => inner_add_left _ _ _) (fun _ _ _ => real_inner_smul_left _ _ _)
    (fun u v => by rw [← B.symm, real_inner_comm]) B.pos x (T x)
  rw [← B.symm x (T x), real_inner_self_eq_norm_sq] at hc
  by_cases hp : 0 < ‖T x‖^2
  · apply le_of_mul_le_mul_right _ hp
    rw [← sq]
    exact hc.trans (mul_le_mul_of_nonneg_left (B.upper _) (B.pos _))
  · exact (le_of_not_gt hp).trans (B.pos _)

theorem decreasing (f : H) : Antitone (fun k : ℕ => ⟪f,T^[k] f⟫) := by
  apply antitone_nat_of_succ_le
  intro k
  rcases Nat.even_or_odd k with ⟨n,hn⟩ | ⟨n,hn⟩
  · rw [show k = 2*n by omega, odd B, even B]
    exact B.upper _
  · rw [show k+1 = 2*(n+1) by omega, show k = 2*n+1 by omega, even B, odd B,
      Function.iterate_succ_apply']
    exact next_sq B _

theorem gram (f : H) (b N : ℕ) :
    ‖series T f b N‖^2 =
      ∑ i ∈ range N, ∑ j ∈ range N, ⟪f,T^[b*(i+j)] f⟫ := by
  rw [← real_inner_self_eq_norm_sq, series, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [move B, ← Function.iterate_add_apply, ← Nat.left_distrib]

end Moments

omit [InnerProductSpace ℝ H] in
private theorem norm_bound {x y : H} {c : ℝ} (h : ‖y‖^2 ≤ c * ‖x‖^2) :
    ‖y‖ ≤ Real.sqrt c * ‖x‖ := by
  have hh := Real.le_sqrt_of_sq_le h
  rwa [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hh

variable (h : Integrated T f M)
include B

theorem residual_of_sum (b N : ℕ)
    (hsum : ∑ k ∈ range (2*(b*N)+1), ⟪f,T^[k] f⟫ ≤ M * ‖f‖^2) :
    ‖f - (series T f b N - T^[b] (series T f b N))‖ ≤
      Real.sqrt (M / ((2:ℝ)*b*N+1)) * ‖f‖ := by
  rw [telescope, sub_sub_cancel]
  apply norm_bound
  rw [← even B f (b*N), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hs : ∑ _k ∈ range (2*(b*N)+1), ⟪f,T^[2*(b*N)] f⟫ ≤ M * ‖f‖^2 :=
    (sum_le_sum (fun k hk =>
      decreasing B f (show k ≤ 2*(b*N) from Nat.le_of_lt_succ (mem_range.mp hk)))).trans
        hsum
  rw [sum_const, card_range, nsmul_eq_mul] at hs
  push_cast at hs
  rwa [mul_comm, mul_assoc (2:ℝ)]

include h in
theorem residual (b N : ℕ) :
    ‖f - (series T f b N - T^[b] (series T f b N))‖ ≤
      Real.sqrt (M / ((2:ℝ)*b*N+1)) * ‖f‖ :=
  residual_of_sum B b N (h _)

include h in
theorem cost {b : ℕ} (hb : 0 < b) (N : ℕ) :
    ‖series T f b N‖ ≤ Real.sqrt (N*M) * ‖f‖ := by
  apply norm_bound
  rw [gram B]
  have hr (i : ℕ) : ∑ j ∈ range N, ⟪f,T^[b*(i+j)] f⟫ ≤ M * ‖f‖^2 := by
    refine le_trans (sum_le_sum (fun j _ => ?_)) (h N)
    exact decreasing B f ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ hb))
  simpa [nsmul_eq_mul, mul_assoc] using sum_le_sum (s := range N) (fun i _ => hr i)

theorem sampled (b N : ℕ)
    (h₀ : ∑ k ∈ range (b*N+1), ⟪f,T^[k] f⟫ ≤ M * ‖f‖^2) :
    (b:ℝ) * (∑ i ∈ range N, ⟪f,T^[b*(i+1)] f⟫) ≤ (M-1) * ‖f‖^2 := by
  have hs (n : ℕ) : (b:ℝ) * (∑ i ∈ range n, ⟪f,T^[b*(i+1)] f⟫) ≤
      ∑ j ∈ range (b*n), ⟪f,T^[j+1] f⟫ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, Nat.mul_succ, sum_range_add]
      apply add_le_add ih
      have hh : ∑ _j ∈ range b, ⟪f,T^[b*n+b] f⟫ ≤
          ∑ j ∈ range b, ⟪f,T^[b*n+j+1] f⟫ := by
        refine sum_le_sum fun j hj => ?_
        have hj' := mem_range.mp hj
        exact decreasing B f (by omega)
      rwa [sum_const, card_range, nsmul_eq_mul] at hh
  rw [sum_range_succ', Function.iterate_zero_apply, real_inner_self_eq_norm_sq] at h₀
  linarith only [hs N, h₀]

theorem cost_of_sum {b : ℕ} (hb : 0 < b) (N : ℕ)
    (hsum : ∑ k ∈ range (b*N+1), ⟪f,T^[k] f⟫ ≤ M * ‖f‖^2) :
    ‖series T f b N‖ ≤ Real.sqrt (1 + N*(M-1)/b) * ‖f‖ := by
  apply norm_bound
  rw [gram B]
  cases N with
  | zero => simp
  | succ n =>
    let S := ∑ j ∈ range (n+1), ⟪f,T^[b*(j+1)] f⟫
    have hr (i : ℕ) :
        ∑ j ∈ range (n+1), ⟪f,T^[b*(i+1+j)] f⟫ ≤ S := by
      refine sum_le_sum fun j _ => ?_
      exact decreasing B f (Nat.mul_le_mul_left b (by omega))
    have h₀ : ∑ j ∈ range (n+1), ⟪f,T^[b*(0+j)] f⟫ ≤ S + ‖f‖^2 := by
      simp only [zero_add]
      rw [sum_range_succ', Nat.mul_zero, Function.iterate_zero_apply,
        real_inner_self_eq_norm_sq]
      apply add_le_add_left
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ n))
        (fun i _ _ => nonneg B f _)
    have h₁ := sum_le_sum (s := range n) (fun i _ => hr i)
    rw [sum_const, card_range, nsmul_eq_mul] at h₁
    have hc : S ≤ (M-1) * ‖f‖^2 / (b:ℝ) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact sampled B b (n+1) hsum
    rw [sum_range_succ']
    refine (add_le_add h₁ h₀).trans ?_
    calc
      _ = ((n+1:ℕ):ℝ) * S + ‖f‖^2 := by push_cast; ring
      _ ≤ ((n+1:ℕ):ℝ) * ((M-1) * ‖f‖^2 / b) + ‖f‖^2 :=
        add_le_add_left (mul_le_mul_of_nonneg_left hc (by positivity)) _
      _ = _ := by ring

include h in
theorem block_cost {b : ℕ} (hb : 0 < b) (N : ℕ) :
    ‖series T f b N‖ ≤ Real.sqrt (1 + N*(M-1)/b) * ‖f‖ :=
  cost_of_sum B hb N (h _)

theorem finite_block {b N : ℕ} (hb : 0 < b) (hN : 0 < N)
    {C : ℝ} (hC : 0 ≤ C)
    (hsum : ∑ k ∈ range (2*(b*N)+1), ⟪f,T^[k] f⟫ ≤ C*b * ‖f‖^2) :
    let y := series T f b N
    ‖y‖ ≤ Real.sqrt (1 + N*C) * ‖f‖ ∧
      ‖f - (y - T^[b] y)‖ ≤ Real.sqrt (C / (2*N)) * ‖f‖ := by
  have hc : ∑ k ∈ range (b*N+1), ⟪f,T^[k] f⟫ ≤ C*b * ‖f‖^2 :=
    (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : b*N+1 ≤ 2*(b*N)+1))
      (fun i _ _ => nonneg B f _)).trans hsum
  constructor
  · refine (cost_of_sum B hb N hc).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg _))
    apply add_le_add_right
    rw [div_le_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) N]
  · refine (residual_of_sum B b N hsum).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg _))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hC]

private theorem change_nonneg (b : ℕ) (x : H) : 0 ≤ ⟪x,x - T^[b] x⟫ := by
  rw [inner_sub_right]
  exact sub_nonneg.mpr (decreasing B x (Nat.zero_le b))

private theorem change_cs (b : ℕ) (x y : H) :
    ⟪x,y - T^[b] y⟫^2 ≤ ⟪x,x - T^[b] x⟫ * ⟪y,y - T^[b] y⟫ := by
  refine YMMassGap.psdBilin_cauchy_schwarz (fun u v : H => ⟪u,v - T^[b] v⟫)
    (fun _ _ _ => inner_add_left _ _ _) (fun _ _ _ => real_inner_smul_left _ _ _)
    ?_ (change_nonneg B b) x y
  intro u v
  rw [inner_sub_right, inner_sub_right, ← move B u v, real_inner_comm v u,
    real_inner_comm v (T^[b] u)]

include h

private theorem series_energy (b N : ℕ) :
    (b:ℝ) * ⟪series T f b N,series T f b N - T^[b] (series T f b N)⟫ ≤
      (M-1+b) * ‖f‖^2 := by
  rw [telescope, series, sum_inner]
  have hs : ∑ i ∈ range N, ⟪T^[b*i] f, f - T^[b*N] f⟫ ≤
      ∑ i ∈ range (N+1), ⟪f,T^[b*i] f⟫ := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ N))
      (fun i _ _ => nonneg B f _))
    apply sum_le_sum
    intro i _
    rw [inner_sub_right, move B, move B, ← Function.iterate_add_apply]
    exact sub_le_self _ (nonneg B f _)
  rw [sum_range_succ', Nat.mul_zero, Function.iterate_zero_apply,
    real_inner_self_eq_norm_sq] at hs
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) b),
    sampled B b N (h _)]

theorem dirichlet (b : ℕ) :
    (b:ℝ) * ‖f‖^2 ≤ (M-1+b) * ⟪f,f - T^[b] f⟫ := by
  by_cases hz : f = 0
  · simp [hz]
  let L := (b:ℝ) * ‖f‖^2 - (M-1+b) * ⟪f,f - T^[b] f⟫
  by_contra! hbad
  have hL : 0 < L := sub_pos.mpr hbad
  obtain ⟨N,hN⟩ := exists_nat_gt (2*M*‖f‖^2 / L)
  rw [div_lt_iff₀ hL] at hN
  have hc := change_cs B b f (series T f b N)
  have he := series_energy B h b N
  have hd := change_nonneg B b f
  rw [telescope, inner_sub_right, real_inner_self_eq_norm_sq] at hc
  rw [telescope] at he
  have hn : L ≤ 2*b * ⟪f,T^[b*N] f⟫ := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hz))
    unfold L
    linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) b),
      mul_le_mul_of_nonneg_left he hd,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (sq_nonneg ⟪f,T^[b*N] f⟫)]
  have hs : ∑ _k ∈ range (b*N), ⟪f,T^[b*N] f⟫ ≤ M * ‖f‖^2 :=
    (sum_le_sum fun k hk => decreasing B f (mem_range.mp hk).le).trans (h (b*N))
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul] at hs
  linarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) N),hs,hN]

theorem same_support {b : ℕ} (hb : 0 < b) {C : ℝ} (hC : 0 ≤ C) (hm : M-1 ≤ C*b) :
    ‖f - (f - T^[b] f)‖ ≤ Real.sqrt (C / (C+2)) * ‖f‖ := by
  rw [sub_sub_cancel]
  apply norm_bound
  rw [← even B f b, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hd := (dirichlet B h (2*b)).trans
    (mul_le_mul_of_nonneg_right (add_le_add_left hm _) (change_nonneg B (2*b) f))
  rw [inner_sub_right, real_inner_self_eq_norm_sq, Nat.cast_mul, Nat.cast_ofNat] at hd
  apply le_of_mul_le_mul_left _ ((Nat.cast_pos (α := ℝ)).mpr hb)
  linarith only [hd]

end Gromov.Quantum.Susceptibility

namespace Gromov.Quantum.Susceptibility

section SharpMoments

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {T : H →L[ℝ] H} {f Ω : H} {M : ℝ}

theorem moment_log_convex (B : Transfer.Block T Ω) (x : H) (k : ℕ) :
    ⟪x, T^[k + 1] x⟫ ^ 2 ≤ ⟪x, T^[k] x⟫ * ⟪x, T^[k + 2] x⟫ := by
  have hc := YMMassGap.psdBilin_cauchy_schwarz (fun u v : H => ⟪u, T^[k] v⟫)
    (fun _ _ _ => inner_add_left _ _ _) (fun _ _ _ => real_inner_smul_left _ _ _)
    (fun u v => by rw [← move B, real_inner_comm]) (fun u => nonneg B u k) x (T x)
  have h1 : ⟪x, T^[k] (T x)⟫ = ⟪x, T^[k + 1] x⟫ := by
    rw [← Function.iterate_succ_apply]
  have h2 : ⟪T x, T^[k] (T x)⟫ = ⟪x, T^[k + 2] x⟫ := by
    rw [← Function.iterate_succ_apply, B.symm, ← Function.iterate_succ_apply' T (k + 1) x]
  rwa [h1, h2] at hc

theorem moment_power_le (B : Transfer.Block T Ω) (x : H) (s : ℕ) :
    ⟪x, T^[s] x⟫ ^ (s + 1) ≤ ‖x‖ ^ 2 * ⟪x, T^[s + 1] x⟫ ^ s := by
  induction s with
  | zero =>
    simp
  | succ s ih =>
    have hlc := moment_log_convex B x s
    have hnn := nonneg B x (s + 1)
    rcases hnn.eq_or_lt with h0 | hpos
    · rw [← h0, zero_pow (by omega)]
      exact mul_nonneg (sq_nonneg _) (pow_nonneg (nonneg B x _) _)
    · have hpow : (⟪x, T^[s + 1] x⟫ ^ 2) ^ (s + 1) ≤
          (⟪x, T^[s] x⟫ * ⟪x, T^[s + 2] x⟫) ^ (s + 1) :=
        pow_le_pow_left₀ (sq_nonneg _) hlc (s + 1)
      rw [← pow_mul, mul_pow] at hpow
      have hmul : ⟪x, T^[s] x⟫ ^ (s + 1) * ⟪x, T^[s + 2] x⟫ ^ (s + 1) ≤
          (‖x‖ ^ 2 * ⟪x, T^[s + 1] x⟫ ^ s) * ⟪x, T^[s + 2] x⟫ ^ (s + 1) :=
        mul_le_mul_of_nonneg_right ih (pow_nonneg (nonneg B x _) _)
      have hcomb : ⟪x, T^[s + 1] x⟫ ^ (s + 2) * ⟪x, T^[s + 1] x⟫ ^ s ≤
          (‖x‖ ^ 2 * ⟪x, T^[s + 2] x⟫ ^ (s + 1)) * ⟪x, T^[s + 1] x⟫ ^ s := by
        calc
          ⟪x, T^[s + 1] x⟫ ^ (s + 2) * ⟪x, T^[s + 1] x⟫ ^ s
              = ⟪x, T^[s + 1] x⟫ ^ (2 * (s + 1)) := by rw [← pow_add]; congr 1; omega
          _ ≤ ⟪x, T^[s] x⟫ ^ (s + 1) * ⟪x, T^[s + 2] x⟫ ^ (s + 1) := hpow
          _ ≤ (‖x‖ ^ 2 * ⟪x, T^[s + 1] x⟫ ^ s) * ⟪x, T^[s + 2] x⟫ ^ (s + 1) := hmul
          _ = (‖x‖ ^ 2 * ⟪x, T^[s + 2] x⟫ ^ (s + 1)) * ⟪x, T^[s + 1] x⟫ ^ s := by ring
      exact le_of_mul_le_mul_right hcomb (pow_pos hpos s)

theorem pow_mul_one_sub_le_of_sign {s : ℕ} (hs : 0 < s) {r₀ r : ℝ}
    (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hsign : (r - r₀) * ((s : ℝ) * (1 - r₀) - r₀) ≤ 0) :
    r ^ s * (1 - r) ≤ r₀ ^ s * (1 - r₀) := by
  have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have h1r₀ : 0 < 1 - r₀ := sub_pos.mpr hr₀1
  let w₁ : ℝ := (s : ℝ) / ((s : ℝ) + 1)
  let w₂ : ℝ := 1 / ((s : ℝ) + 1)
  have hw₁ : 0 ≤ w₁ := by positivity
  have hw₂ : 0 ≤ w₂ := by positivity
  have hw : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp
  let x₁ : ℝ := r / r₀
  let x₂ : ℝ := (1 - r) / (1 - r₀)
  have hx₁ : 0 ≤ x₁ := div_nonneg hr0 hr₀0.le
  have hx₂ : 0 ≤ x₂ := div_nonneg (sub_nonneg.mpr hr1) h1r₀.le
  have hmean := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hx₁ hx₂ hw
  have hsum : w₁ * x₁ + w₂ * x₂ ≤ 1 := by
    have hid : (s : ℝ) * x₁ + x₂ - ((s : ℝ) + 1) =
        (r - r₀) * ((s : ℝ) * (1 - r₀) - r₀) / (r₀ * (1 - r₀)) := by
      dsimp only [x₁, x₂]
      field_simp
      ring
    have hle : (s : ℝ) * x₁ + x₂ ≤ (s : ℝ) + 1 := by
      have hdiv : (r - r₀) * ((s : ℝ) * (1 - r₀) - r₀) / (r₀ * (1 - r₀)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hsign (mul_pos hr₀0 h1r₀).le
      linarith
    dsimp only [w₁, w₂]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_one hs1]
    linarith
  have hgeom : x₁ ^ w₁ * x₂ ^ w₂ ≤ 1 := hmean.trans hsum
  have hpow : (x₁ ^ w₁ * x₂ ^ w₂) ^ (s + 1) ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by positivity) hgeom (s + 1)
  have hlhs : (x₁ ^ w₁ * x₂ ^ w₂) ^ (s + 1) = x₁ ^ s * x₂ := by
    rw [mul_pow, ← Real.rpow_natCast (x₁ ^ w₁), ← Real.rpow_natCast (x₂ ^ w₂),
      ← Real.rpow_mul hx₁, ← Real.rpow_mul hx₂]
    have hw1' : w₁ * ((s + 1 : ℕ) : ℝ) = (s : ℝ) := by
      dsimp only [w₁]; push_cast; field_simp
    have hw2' : w₂ * ((s + 1 : ℕ) : ℝ) = 1 := by
      dsimp only [w₂]; push_cast; field_simp
    rw [hw1', hw2', Real.rpow_natCast, Real.rpow_one]
  rw [hlhs] at hpow
  have hden : 0 < r₀ ^ s * (1 - r₀) := mul_pos (pow_pos hr₀0 s) h1r₀
  have hfrac : x₁ ^ s * x₂ = (r ^ s * (1 - r)) / (r₀ ^ s * (1 - r₀)) := by
    dsimp only [x₁, x₂]
    rw [div_pow, div_mul_div_comm]
  rw [hfrac, div_le_one hden] at hpow
  exact hpow

theorem pow_mul_one_sub_le_max (s : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r ^ s * (1 - r) ≤ (s : ℝ) ^ s / ((s : ℝ) + 1) ^ (s + 1) := by
  cases s with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_add, pow_one, div_one, one_mul]
    linarith
  | succ m =>
    let s := m + 1
    have hs : 0 < s := by positivity
    let r₀ : ℝ := (s : ℝ) / ((s : ℝ) + 1)
    have hr₀0 : 0 < r₀ := by positivity
    have hr₀1 : r₀ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hzero : (s : ℝ) * (1 - r₀) - r₀ = 0 := by
      dsimp only [r₀]; field_simp; ring
    have hle := pow_mul_one_sub_le_of_sign hs hr₀0 hr₀1 hr0 hr1 (by rw [hzero, mul_zero])
    have heq : r₀ ^ s * (1 - r₀) = (s : ℝ) ^ s / ((s : ℝ) + 1) ^ (s + 1) := by
      dsimp only [r₀]
      have h1 : 1 - (s : ℝ) / ((s : ℝ) + 1) = 1 / ((s : ℝ) + 1) := by field_simp; ring
      rw [h1, div_pow, div_mul_div_comm, mul_one, ← pow_succ]
    simpa only [s] using hle.trans_eq heq

theorem moment_ratio_bounds (B : Transfer.Block T Ω) (h : Integrated T f M)
    {b : ℕ} (hb : 0 < b) (hpos : 0 < ‖T^[b] f‖ ^ 2) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ‖T^[b] f‖ ^ 2 ≤ r ^ (2 * b) * ‖f‖ ^ 2 ∧
      ‖T^[b] f‖ ^ 2 ≤ (M - 1) * (r ^ (2 * b - 1) * (1 - r)) * ‖f‖ ^ 2 := by
  let a : ℕ → ℝ := fun k => ⟪f, T^[k] f⟫
  have ha0 : a 0 = ‖f‖ ^ 2 := by simp [a]
  have ha2b : a (2 * b) = ‖T^[b] f‖ ^ 2 := even B f b
  have ha2b_pos : 0 < a (2 * b) := by rwa [ha2b]
  have ha2b1_pos : 0 < a (2 * b + 1) := by
    have hlc := moment_log_convex B f (2 * b - 1)
    have h1 : 2 * b - 1 + 1 = 2 * b := by omega
    have h2 : 2 * b - 1 + 2 = 2 * b + 1 := by omega
    rw [h1, h2] at hlc
    have hnn := nonneg B f (2 * b + 1)
    rcases hnn.eq_or_lt with h0 | hp
    · exfalso
      have hle : a (2 * b) ^ 2 ≤ 0 := by
        change ⟪f, T^[2 * b] f⟫ ^ 2 ≤ 0
        rw [← h0, mul_zero] at hlc
        exact hlc
      nlinarith [sq_pos_of_pos ha2b_pos]
    · exact hp
  let r : ℝ := a (2 * b + 1) / a (2 * b)
  have hr_pos : 0 < r := div_pos ha2b1_pos ha2b_pos
  have hr_le : r ≤ 1 := (div_le_one ha2b_pos).mpr (decreasing B f (Nat.le_succ _))

  have hfwd_step (k : ℕ) : 0 < a (2 * b + k) ∧ r * a (2 * b + k) ≤ a (2 * b + k + 1) := by
    induction k with
    | zero =>
      refine ⟨ha2b_pos, ?_⟩
      simp only [add_zero, r]
      exact (div_mul_cancel₀ _ ha2b_pos.ne').le
    | succ k ih =>
      have hk_pos : 0 < a (2 * b + k + 1) := lt_of_lt_of_le (mul_pos hr_pos ih.1) ih.2
      refine ⟨hk_pos, ?_⟩
      have hlc : a (2 * b + k + 1) ^ 2 ≤ a (2 * b + k) * a (2 * b + k + 2) :=
        moment_log_convex B f (2 * b + k)
      have hmul : r * a (2 * b + k) * a (2 * b + k + 1) ≤ a (2 * b + k + 1) ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right ih.2 hk_pos.le
      have hle : a (2 * b + k) * (r * a (2 * b + k + 1)) ≤ a (2 * b + k) * a (2 * b + k + 2) := by
        linarith only [hmul, hlc]
      exact le_of_mul_le_mul_left hle ih.1
  have hfwd (d : ℕ) : a (2 * b) * r ^ d ≤ a (2 * b + d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, ← mul_assoc, mul_comm (a (2 * b) * r ^ d) r]
      exact (mul_le_mul_of_nonneg_left ih hr_pos.le).trans (hfwd_step d).2

  have hbwd_step (j : ℕ) (hj : j ≤ 2 * b) : a (2 * b - j + 1) ≤ r * a (2 * b - j) := by
    induction j with
    | zero =>
      simp only [Nat.sub_zero, r]
      exact (div_mul_cancel₀ _ ha2b_pos.ne').ge
    | succ j ih =>
      have hj' : j ≤ 2 * b := by omega
      have hih := ih hj'
      let m := 2 * b - (j + 1)
      have hm1 : m + 1 = 2 * b - j := by omega
      have hm2 : m + 2 = 2 * b - j + 1 := by omega
      have hlc : a (m + 1) ^ 2 ≤ a m * a (m + 2) := moment_log_convex B f m
      have hm1_pos : 0 < a (m + 1) :=
        lt_of_lt_of_le ha2b_pos (decreasing B f (by omega : m + 1 ≤ 2 * b))
      rw [← hm2, ← hm1] at hih
      have hmul : a m * a (m + 2) ≤ a m * (r * a (m + 1)) :=
        mul_le_mul_of_nonneg_left hih (nonneg B f m)
      have hle : a (m + 1) * a (m + 1) ≤ (r * a m) * a (m + 1) := by
        rw [← sq]; linarith only [hlc, hmul]
      exact le_of_mul_le_mul_right hle hm1_pos
  have hbwd (j : ℕ) (hj : j ≤ 2 * b) : a (2 * b) ≤ r ^ j * a (2 * b - j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hih := ih (by omega)
      have hstep := hbwd_step (j + 1) hj
      have heq : 2 * b - (j + 1) + 1 = 2 * b - j := by omega
      rw [heq] at hstep
      calc
        a (2 * b) ≤ r ^ j * a (2 * b - j) := hih
        _ ≤ r ^ j * (r * a (2 * b - (j + 1))) :=
          mul_le_mul_of_nonneg_left hstep (pow_nonneg hr_pos.le j)
        _ = r ^ (j + 1) * a (2 * b - (j + 1)) := by rw [pow_succ]; ring

  have hunif (j : ℕ) : a (2 * b) * r ^ j ≤ r ^ (2 * b - 1) * a (j + 1) := by
    by_cases hle : j + 1 ≤ 2 * b
    · have hb1 := hbwd (2 * b - (j + 1)) (by omega)
      have hsub : 2 * b - (2 * b - (j + 1)) = j + 1 := by omega
      rw [hsub] at hb1
      have hmul := mul_le_mul_of_nonneg_right hb1 (pow_nonneg hr_pos.le j)
      calc
        a (2 * b) * r ^ j ≤ r ^ (2 * b - (j + 1)) * a (j + 1) * r ^ j := hmul
        _ = r ^ (2 * b - (j + 1) + j) * a (j + 1) := by rw [pow_add]; ring
        _ = r ^ (2 * b - 1) * a (j + 1) := by congr 2; omega
    · have hge : 2 * b ≤ j + 1 := by omega
      have hf1 := hfwd (j + 1 - 2 * b)
      have hadd : 2 * b + (j + 1 - 2 * b) = j + 1 := by omega
      rw [hadd] at hf1
      have hmul := mul_le_mul_of_nonneg_left hf1 (pow_nonneg hr_pos.le (2 * b - 1))
      calc
        a (2 * b) * r ^ j = r ^ (2 * b - 1) * (a (2 * b) * r ^ (j + 1 - 2 * b)) := by
          rw [mul_left_comm, ← pow_add]; congr 2; omega
        _ ≤ r ^ (2 * b - 1) * a (j + 1) := hmul

  have hsum (N : ℕ) : a (2 * b) * ∑ j ∈ range N, r ^ j ≤ r ^ (2 * b - 1) * ((M - 1) * ‖f‖ ^ 2) := by
    have h1 : a (2 * b) * ∑ j ∈ range N, r ^ j ≤ r ^ (2 * b - 1) * ∑ j ∈ range N, a (j + 1) := by
      rw [mul_sum, mul_sum]
      exact sum_le_sum fun j _ => hunif j
    have h2 : ∑ j ∈ range N, a (j + 1) ≤ (M - 1) * ‖f‖ ^ 2 := by
      have hN := h (N + 1)
      rw [sum_range_succ', Function.iterate_zero_apply, real_inner_self_eq_norm_sq] at hN
      linarith only [hN]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg hr_pos.le _))

  have hr_lt : r < 1 := by
    rcases hr_le.lt_or_eq with hlt | hr1
    · exact hlt
    · exfalso
      obtain ⟨N, hN⟩ := exists_nat_gt ((M - 1) * ‖f‖ ^ 2 / a (2 * b))
      have h1 := hsum N
      rw [hr1] at h1
      simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, one_mul] at h1
      rw [div_lt_iff₀ ha2b_pos] at hN
      linarith

  have hlim : a (2 * b) ≤ (M - 1) * (r ^ (2 * b - 1) * (1 - r)) * ‖f‖ ^ 2 := by
    have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
    have hgeom : ∀ N : ℕ, a (2 * b) * (1 - r ^ N) ≤ (1 - r) * (r ^ (2 * b - 1) * ((M - 1) * ‖f‖ ^ 2)) := by
      intro N
      have hs := mul_le_mul_of_nonneg_left (hsum N) h1r.le
      have hg : (1 - r) * (∑ j ∈ range N, r ^ j) = 1 - r ^ N := by
        rw [mul_comm, ← neg_sub r 1, mul_neg, geom_sum_mul]; ring
      linarith only [hs, show (1 - r) * (a (2 * b) * ∑ j ∈ range N, r ^ j) =
        a (2 * b) * ((1 - r) * ∑ j ∈ range N, r ^ j) by ring,
        congrArg (a (2 * b) * ·) hg]
    have htend : Filter.Tendsto (fun N : ℕ => a (2 * b) * (1 - r ^ N)) Filter.atTop
        (nhds (a (2 * b) * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt))
    have hle := le_of_tendsto htend (Filter.Eventually.of_forall hgeom)
    simp only [sub_zero, mul_one] at hle
    linarith only [hle]
  have hfirst : ‖T^[b] f‖ ^ 2 ≤ r ^ (2 * b) * ‖f‖ ^ 2 := by
    have h0 := hbwd (2 * b) le_rfl
    rw [Nat.sub_self, ha0, ha2b] at h0
    exact h0
  exact ⟨r, hr_pos, hr_lt, hfirst, by rwa [ha2b] at hlim⟩

theorem same_support_sharp_low (B : Transfer.Block T Ω) (h : Integrated T f M)
    {b : ℕ} (hb : 0 < b) {S : ℝ} (hS : 0 ≤ S) (hm : M - 1 ≤ S) :
    ‖T^[b] f‖ ^ 2 ≤
      ((2 * b - 1 : ℕ) : ℝ) ^ (2 * b - 1) / ((2 * b : ℕ) : ℝ) ^ (2 * b) * S * ‖f‖ ^ 2 := by
  rcases (sq_nonneg ‖T^[b] f‖).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · obtain ⟨r, hr0, hr1, _, h2⟩ := moment_ratio_bounds B h hb hpos
    have hpow := pow_mul_one_sub_le_max (2 * b - 1) hr0.le hr1.le
    have hidx : (2 * b - 1 : ℕ) + 1 = 2 * b := by omega
    have hcast : ((2 * b - 1 : ℕ) : ℝ) + 1 = ((2 * b : ℕ) : ℝ) := by exact_mod_cast hidx
    rw [hidx, hcast] at hpow
    have hS1 : (M - 1) * (r ^ (2 * b - 1) * (1 - r)) ≤ S * (r ^ (2 * b - 1) * (1 - r)) :=
      mul_le_mul_of_nonneg_right hm (mul_nonneg (pow_nonneg hr0.le _) (sub_nonneg.mpr hr1.le))
    have hS2 : S * (r ^ (2 * b - 1) * (1 - r)) ≤
        S * (((2 * b - 1 : ℕ) : ℝ) ^ (2 * b - 1) / ((2 * b : ℕ) : ℝ) ^ (2 * b)) :=
      mul_le_mul_of_nonneg_left hpow hS
    calc
      ‖T^[b] f‖ ^ 2 ≤ (M - 1) * (r ^ (2 * b - 1) * (1 - r)) * ‖f‖ ^ 2 := h2
      _ ≤ (S * (((2 * b - 1 : ℕ) : ℝ) ^ (2 * b - 1) / ((2 * b : ℕ) : ℝ) ^ (2 * b))) * ‖f‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hS1.trans hS2) (sq_nonneg _)
      _ = ((2 * b - 1 : ℕ) : ℝ) ^ (2 * b - 1) / ((2 * b : ℕ) : ℝ) ^ (2 * b) * S * ‖f‖ ^ 2 := by ring

theorem same_support_sharp_high (B : Transfer.Block T Ω) (h : Integrated T f M)
    {b : ℕ} (hb : 0 < b) {S : ℝ} (hS : ((2 * b - 1 : ℕ) : ℝ) ≤ S) (hm : M - 1 ≤ S) :
    ‖T^[b] f‖ ^ 2 ≤ (S / (S + 1)) ^ (2 * b) * ‖f‖ ^ 2 := by
  have hSpos : 0 < S := lt_of_lt_of_le (by exact_mod_cast (show 0 < 2 * b - 1 by omega)) hS
  rcases (sq_nonneg ‖T^[b] f‖).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · obtain ⟨r, hr0, hr1, h1, h2⟩ := moment_ratio_bounds B h hb hpos
    let r₀ : ℝ := S / (S + 1)
    have hr₀0 : 0 < r₀ := by positivity
    have hr₀1 : r₀ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    by_cases hle : r ≤ r₀
    · exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0.le hle _) (sq_nonneg _))
    · have hgt : r₀ ≤ r := le_of_not_ge hle
      have hsign : (r - r₀) * (((2 * b - 1 : ℕ) : ℝ) * (1 - r₀) - r₀) ≤ 0 := by
        have hfac : ((2 * b - 1 : ℕ) : ℝ) * (1 - r₀) - r₀ ≤ 0 := by
          have h1r₀ : 1 - r₀ = 1 / (S + 1) := by dsimp only [r₀]; field_simp; ring
          rw [h1r₀]
          dsimp only [r₀]
          rw [mul_one_div, sub_nonpos]
          exact div_le_div_of_nonneg_right hS (by positivity)
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hgt) hfac
      have hpow := pow_mul_one_sub_le_of_sign (s := 2 * b - 1) (by omega) hr₀0 hr₀1
        hr0.le hr1.le hsign
      have hS1 : (M - 1) * (r ^ (2 * b - 1) * (1 - r)) ≤ S * (r ^ (2 * b - 1) * (1 - r)) :=
        mul_le_mul_of_nonneg_right hm (mul_nonneg (pow_nonneg hr0.le _) (sub_nonneg.mpr hr1.le))
      have hS2 : S * (r ^ (2 * b - 1) * (1 - r)) ≤ S * (r₀ ^ (2 * b - 1) * (1 - r₀)) :=
        mul_le_mul_of_nonneg_left hpow hSpos.le
      have heq : S * (r₀ ^ (2 * b - 1) * (1 - r₀)) = r₀ ^ (2 * b) := by
        have h1r₀ : S * (1 - r₀) = r₀ := by dsimp only [r₀]; field_simp; ring
        have hidx : 2 * b - 1 + 1 = 2 * b := by omega
        calc
          S * (r₀ ^ (2 * b - 1) * (1 - r₀)) = r₀ ^ (2 * b - 1) * (S * (1 - r₀)) := by ring
          _ = r₀ ^ (2 * b - 1) * r₀ := by rw [h1r₀]
          _ = r₀ ^ (2 * b - 1 + 1) := (pow_succ r₀ (2 * b - 1)).symm
          _ = r₀ ^ (2 * b) := by rw [hidx]
      exact h2.trans (mul_le_mul_of_nonneg_right ((hS1.trans hS2).trans_eq heq) (sq_nonneg _))

def sharpBound (b : ℕ) (S : ℝ) : ℝ :=
  if S ≤ ((2 * b - 1 : ℕ) : ℝ) then
    ((2 * b - 1 : ℕ) : ℝ) ^ (2 * b - 1) / ((2 * b : ℕ) : ℝ) ^ (2 * b) * S
  else
    (S / (S + 1)) ^ (2 * b)

theorem same_support_sharp (B : Transfer.Block T Ω) (h : Integrated T f M)
    {b : ℕ} (hb : 0 < b) {S : ℝ} (hS : 0 ≤ S) (hm : M - 1 ≤ S) :
    ‖f - (f - T^[b] f)‖ ≤ Real.sqrt (sharpBound b S) * ‖f‖ := by
  rw [sub_sub_cancel]
  apply norm_bound
  unfold sharpBound
  split_ifs with hle
  · exact same_support_sharp_low B h hb hS hm
  · exact same_support_sharp_high B h hb (le_of_not_ge hle) hm

theorem same_support_sharp_exact {b : ℕ} (hb : 0 < b) {S : ℝ} (hS : 0 ≤ S) :
    ∃ (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (Ω f : EuclideanSpace ℝ (Fin 3)),
      Transfer.Block T Ω ∧ ⟪f, Ω⟫ = 0 ∧ ‖f‖ = 1 ∧
      Integrated T f (1 + S) ∧ ‖T^[b] f‖ ^ 2 = sharpBound b S := by
  let lam : ℝ :=
    if S ≤ ((2 * b - 1 : ℕ) : ℝ) then ((2 * b - 1 : ℕ) : ℝ) / ((2 * b : ℕ) : ℝ) else S / (S + 1)
  let p : ℝ :=
    if S ≤ ((2 * b - 1 : ℕ) : ℝ) then S / ((2 * b - 1 : ℕ) : ℝ) else 1
  have h2b1_pos : (0 : ℝ) < ((2 * b - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * b - 1 by omega)
  have h2b_pos : (0 : ℝ) < ((2 * b : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * b by omega)
  have hlam0 : 0 ≤ lam := by dsimp only [lam]; split_ifs <;> positivity
  have hlam1 : lam < 1 := by
    dsimp only [lam]
    split_ifs
    · rw [div_lt_one h2b_pos]; exact_mod_cast (show 2 * b - 1 < 2 * b by omega)
    · rw [div_lt_one (by positivity)]; linarith
  have hp0 : 0 ≤ p := by dsimp only [p]; split_ifs <;> positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    split_ifs with hle
    · exact (div_le_one h2b1_pos).mpr hle
    · exact le_rfl
  let diagL : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun v => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![v.ofLp 0, lam * v.ofLp 1, 0]
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c v => by
        ext i; fin_cases i <;> simp [mul_left_comm] }
  let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    diagL.toContinuousLinearMap
  let Ω : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]
  let f : EuclideanSpace ℝ (Fin 3) :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, Real.sqrt p, Real.sqrt (1 - p)]
  have hT_apply (v : EuclideanSpace ℝ (Fin 3)) :
      (T v).ofLp 0 = v.ofLp 0 ∧ (T v).ofLp 1 = lam * v.ofLp 1 ∧ (T v).ofLp 2 = 0 := by
    exact ⟨rfl, rfl, rfl⟩
  have hT_iter (k : ℕ) (hk : 0 < k) :
      (T^[k] f).ofLp 0 = 0 ∧ (T^[k] f).ofLp 1 = lam ^ k * Real.sqrt p ∧ (T^[k] f).ofLp 2 = 0 := by
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        simp only [Nat.zero_add, Function.iterate_one, pow_one]
        exact ⟨rfl, rfl, rfl⟩
      | succ m =>
        rw [Function.iterate_succ_apply']
        obtain ⟨h0, h1, h2⟩ := ih (by omega)
        refine ⟨by rw [(hT_apply _).1, h0], ?_, (hT_apply _).2.2⟩
        rw [(hT_apply _).2.1, h1, pow_succ']; ring
  have hinner_eq (u v : EuclideanSpace ℝ (Fin 3)) :
      ⟪u, v⟫ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 + u.ofLp 2 * v.ofLp 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [mul_comm]
  have hΩnorm : ‖Ω‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, hinner_eq]
    simp [Ω]
  have hfnorm : ‖f‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, hinner_eq]
    change 0 * 0 + Real.sqrt p * Real.sqrt p + Real.sqrt (1 - p) * Real.sqrt (1 - p) = 1 ^ 2
    rw [Real.mul_self_sqrt hp0, Real.mul_self_sqrt (sub_nonneg.mpr hp1)]
    ring
  have hB : Transfer.Block T Ω := by
    refine ⟨hΩnorm, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [T, diagL, Ω]
    · intro u v
      rw [hinner_eq, hinner_eq, (hT_apply u).1, (hT_apply u).2.1, (hT_apply u).2.2,
        (hT_apply v).1, (hT_apply v).2.1, (hT_apply v).2.2]
      ring
    · intro u
      rw [hinner_eq, (hT_apply u).1, (hT_apply u).2.1, (hT_apply u).2.2]
      nlinarith [sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1)]
    · intro u
      rw [hinner_eq, ← real_inner_self_eq_norm_sq, hinner_eq,
        (hT_apply u).1, (hT_apply u).2.1, (hT_apply u).2.2]
      nlinarith [sq_nonneg (u.ofLp 1), sq_nonneg (u.ofLp 2)]
  have horth : ⟪f, Ω⟫ = 0 := by
    rw [hinner_eq]
    simp [f, Ω]
  have hmom (k : ℕ) (hk : 0 < k) : ⟪f, T^[k] f⟫ = p * lam ^ k := by
    rw [hinner_eq, (hT_iter k hk).1, (hT_iter k hk).2.1, (hT_iter k hk).2.2]
    change 0 * 0 + Real.sqrt p * (lam ^ k * Real.sqrt p) + Real.sqrt (1 - p) * 0 = p * lam ^ k
    simp only [mul_zero, zero_add, add_zero]
    rw [mul_left_comm, Real.mul_self_sqrt hp0, mul_comm]
  have hratio : p * lam / (1 - lam) = S := by
    dsimp only [p, lam]
    split_ifs with hle
    · have hsub : 1 - ((2 * b - 1 : ℕ) : ℝ) / ((2 * b : ℕ) : ℝ) = 1 / ((2 * b : ℕ) : ℝ) := by
        have hcast : ((2 * b : ℕ) : ℝ) - ((2 * b - 1 : ℕ) : ℝ) = 1 := by
          have : 2 * b = (2 * b - 1) + 1 := by omega
          exact_mod_cast (show (2 * b : ℤ) - (2 * b - 1 : ℕ) = 1 by omega)
        field_simp; linarith
      rw [hsub]
      field_simp
    · have hSpos : 0 < S := lt_of_lt_of_le h2b1_pos (le_of_not_ge hle)
      field_simp; ring
  have hint : Integrated T f (1 + S) := by
    intro n
    rw [hfnorm, one_pow, mul_one]
    cases n with
    | zero => simp; linarith
    | succ m =>
      rw [sum_range_succ', Function.iterate_zero_apply, real_inner_self_eq_norm_sq, hfnorm, one_pow]
      have htail : ∑ k ∈ range m, ⟪f, T^[k + 1] f⟫ ≤ S := by
        have hrewrite : ∑ k ∈ range m, ⟪f, T^[k + 1] f⟫ = (p * lam) * ∑ k ∈ range m, lam ^ k := by
          rw [mul_sum]
          refine sum_congr rfl fun k _ => ?_
          rw [hmom (k + 1) (Nat.succ_pos k), pow_succ']; ring
        rw [hrewrite, ← hratio, div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp0 hlam0)
        have h1l : 0 < 1 - lam := sub_pos.mpr hlam1
        rw [← one_div, le_div_iff₀ h1l, ← neg_sub lam 1, mul_neg, geom_sum_mul]
        linarith [pow_nonneg hlam0 m]
      linarith
  have hnorm_b : ‖T^[b] f‖ ^ 2 = sharpBound b S := by
    rw [← even hB f b, hmom (2 * b) (by omega)]
    dsimp only [p, lam, sharpBound]
    split_ifs with hle
    · have hidx : 2 * b = (2 * b - 1) + 1 := by omega
      have hne1 : ((2 * b - 1 : ℕ) : ℝ) ≠ 0 := h2b1_pos.ne'
      rw [div_pow, hidx, pow_succ]
      rw [← hidx]
      field_simp [hne1]
    · rw [one_mul]
  exact ⟨T, Ω, f, hB, horth, hfnorm, hint, hnorm_b⟩

end SharpMoments

end Gromov.Quantum.Susceptibility
