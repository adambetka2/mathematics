module

public import Gromov.Quantum.Cone

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Gromov.Quantum.Susceptibility Gromov.Quantum.Transfer
open Filter Topology
namespace Gromov.Quantum.Cone

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {T : H →L[ℝ] H} {Ω : H} {S : H →ₗᵢ[ℝ] H}
  {D : K →L[ℝ] K} {ω : K}

def diff (S : H →ₗᵢ[ℝ] H) (x : H) := S x - x

theorem shift_norm (S : H →ₗᵢ[ℝ] H) (x : H) (i : ℕ) : ‖S^[i] x‖ = ‖x‖ := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', S.norm_map, ih]

theorem shift_sub (S : H →ₗᵢ[ℝ] H) (i : ℕ) (u v : H) :
    S^[i] (u-v) = S^[i] u - S^[i] v := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply', ih, map_sub]

theorem shift_adj (S : H →ₗᵢ[ℝ] H) (x y : H) (k : ℕ) :
    ⟪S^[k] x,(diff S)^[k] y⟫ = (-1:ℝ)^k * ⟪(diff S)^[k] x,y⟫ := by
  have hh (u v : H) : ⟪S u,diff S v⟫ = -⟪diff S u,v⟫ := by
    rw [diff, diff, inner_sub_right, inner_sub_left, S.inner_map_map]
    ring
  have hc : Function.Commute (diff S) S := by
    intro z
    simp [diff]
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hh, hc.iterate_right k,
        ih, Function.iterate_succ_apply, pow_succ]
    ring

def patch (T : H →L[ℝ] H) (S : H →ₗᵢ[ℝ] H) (x : H) (s k : ℕ) : Grid :=
  fun i j => ⟪S^[k] x,T^[(2*s+2)*k+i+j] (S^[i] x)⟫

theorem vertical (B : Block T Ω) (S : H →ₗᵢ[ℝ] H) (x : H) (s k i : ℕ) :
    Ray T (patch T S x s k i) (s*k) (‖x‖^2) := by
  refine ⟨S^[k] x,T^[(s+2)*k+i] (S^[i] x), ?_, ?_⟩
  · rw [shift_norm, sq]
    exact mul_le_mul_of_nonneg_left ((B.iter_contract _ _).trans_eq (shift_norm S x i))
      (norm_nonneg _)
  · intro j
    rw [patch, ← Function.iterate_add_apply, show (2*s+2)*k+i+j =
      s*k+j+((s+2)*k+i) by ring]

theorem horizontal (S : H →ₗᵢ[ℝ] H) (T : H →L[ℝ] H) (x : H) (s k m i j : ℕ) :
    side^[m] (patch T S x s k) i j =
      ⟪S^[k] x,T^[(2*s+2)*k+i+j+m] (S^[i] ((diff S)^[m] x))⟫ := by
  induction m generalizing i j with
  | zero => rfl
  | succ m ih =>
    have hsub (n : ℕ) (u v : H) : T^[n] (u-v) = T^[n] u - T^[n] v := by
      simp only [← pow_apply_eq_iterate, map_sub]
    rw [Function.iterate_succ_apply',side,ih,ih,Function.iterate_succ_apply' (diff S),
        diff,shift_sub,hsub,inner_sub_right,Function.iterate_succ_apply S]
    simp only [show (2*s+2)*k+(i+1)+j+m = (2*s+2)*k+i+j+(m+1) by omega,
      show (2*s+2)*k+i+(j+1)+m = (2*s+2)*k+i+j+(m+1) by omega]

def filtered (T : H →L[ℝ] H) (S : H →ₗᵢ[ℝ] H) (s : ℕ) :=
  diff S ∘ T^[s+2]

theorem commute_diff (h : Function.Commute T S) : Function.Commute T (diff S) := by
  intro u
  rw [diff,map_sub,h u,diff]

theorem power (h : Function.Commute T S) (x : H) (s k : ℕ) :
    (filtered T S s)^[k] x = (diff S)^[k] (T^[(s+2)*k] x) := by
  rw [filtered, (commute_diff h).symm.iterate_right _ |>.comp_iterate,
    Function.comp_apply, Function.iterate_mul]

theorem norm_identity (B : Block T Ω) (h : Function.Commute T S) (x : H) (s k : ℕ) :
    |side^[2*k] (patch T S x s k) 0 0| = ‖(filtered T S s)^[k] x‖^2 := by
  rw [horizontal, Function.iterate_zero_apply, show (2*s+2)*k+0+0+2*k =
    (s+2)*k+(s+2)*k by ring, Function.iterate_add_apply, ← move B,
    h.iterate_iterate _ _, (commute_diff h).iterate_iterate _ _,
    two_mul, Function.iterate_add_apply, shift_adj, real_inner_self_eq_norm_sq,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (sq_nonneg _), power h]

theorem cs (B : Block T Ω) (h : Function.Commute T S) (x : H) (s k : ℕ) :
    (‖(filtered T S s)^[k] x‖^2)^2 ≤ ‖x‖^2 * ‖(filtered T S s)^[2*k] x‖^2 := by
  have hh := abs_real_inner_le_norm (S^[k] x) ((filtered T S s)^[2*k] x)
  rw [shift_norm, power h x s (2*k), show (s+2)*(2*k)=(2*s+2)*k+0+0+2*k by ring,
    ← (commute_diff h).iterate_iterate _ _ _, ← Function.iterate_zero_apply S
      ((diff S)^[2*k] x), ← horizontal, norm_identity B h] at hh
  have hb := pow_le_pow_left₀ (sq_nonneg _) hh 2
  rw [mul_pow, Function.iterate_zero_apply, (commute_diff h).iterate_iterate _ _ _] at hb
  simpa only [power h, show (s+2)*(2*k)=(2*s+2)*k+0+0+2*k by ring] using hb

theorem remove_cost {a : ℕ → ℝ} {M q : ℝ} (hq : 0 < q)
    (nn : ∀ i, 0 ≤ a i) (hs : ∀ k, (a k)^2 ≤ a 0 * a (2*k))
    (h : ∀ᶠ i in atTop, a i ≤ q^i * M) : a 1 ≤ q*a 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let C := max M (∑ i ∈ Finset.range N, a i / q^i)
  have he (i : ℕ) : a i ≤ C * Real.exp (-(-Real.log q) * (i:ℝ)) := by
    rw [neg_neg,mul_comm (Real.log q),Real.exp_natCast_mul,Real.exp_log hq]
    apply (div_le_iff₀ (pow_pos hq i)).mp
    by_cases hn : N ≤ i
    · exact le_max_of_le_left ((div_le_iff₀ (pow_pos hq i)).mpr
        (by rw [mul_comm]; exact hN i hn))
    · exact le_max_of_le_right (Finset.single_le_sum
        (f := fun j => a j / q^j) (fun j _ => div_nonneg (nn j) (pow_pos hq j).le)
          (Finset.mem_range.mpr (by omega : i < N)))
  simpa only [neg_neg,Real.exp_log hq] using
    YMMassGap.psd_one_le_exp_of_exp_decay nn hs he

def Tilt (T : H →L[ℝ] H) (S : H →ₗᵢ[ℝ] H) (D : K →L[ℝ] K) (x : H) (s : ℕ) : Prop :=
  ∃ M : ℝ, ∀ᶠ k in atTop, ∀ j, Ray D (fun i => patch T S x s k i j) (s*k) M

theorem Tilt.filtered_le {x : H} {s : ℕ} (a : Tilt T S D x s)
    (B : Block T Ω) (E : Block D ω) (h : Function.Commute T S) :
    ‖S (T^[s+2] x) - T^[s+2] x‖^2 ≤ 8/((s:ℝ)+1) * ‖x‖^2 := by
  obtain ⟨M,ha⟩ := a
  refine remove_cost (a := fun k => ‖(filtered T S s)^[k] x‖^2) (M := max M (‖x‖^2))
    (by positivity) (fun _ => sq_nonneg _) (cs B h x s) ?_
  filter_upwards [ha] with k hk
  rw [← norm_identity B h x s k]
  apply grid E B s k _ _ 0 0
  · intro j
    obtain ⟨u,v,hh,hy⟩ := hk j
    exact ⟨u,v,le_max_of_le_left hh,hy⟩
  · intro i
    obtain ⟨u,v,hh,hy⟩ := vertical B S x s k i
    exact ⟨u,v,le_max_of_le_right hh,hy⟩

theorem Tilt.repair {x : H} {s : ℕ} {d : ℝ} (a : Tilt T S D x s)
    (B : Block T Ω) (E : Block D ω) (h : Function.Commute T S)
    (hx : d * ‖x‖^2 ≤ ‖S x - x‖^2) :
    ‖x - (x - T^[s+2] x)‖^2 ≤ (1-(d-8/((s:ℝ)+1))/4) * ‖x‖^2 := by
  have hc := pow_le_pow_left₀ (norm_nonneg _) (B.iter_contract (S x + x) (s+2)) 2
  have he : T^[s+2] (S x + x) = S (T^[s+2] x) + T^[s+2] x := by
    rw [← h.iterate_left _ x]
    simp only [← pow_apply_eq_iterate, map_add]
  rw [he, norm_add_sq_real, norm_add_sq_real, S.norm_map, S.norm_map] at hc
  have hf := a.filtered_le B E h
  rw [norm_sub_sq_real, S.norm_map] at hf hx
  rw [sub_sub_cancel]
  linarith only [hf,hx,hc]

theorem stepBound_pos (s : ℕ) : 0 < stepBound s := by
  unfold stepBound
  cases s with
  | zero => norm_num
  | succ m => positivity

theorem Tilt.filtered_le_sharp {x : H} {s : ℕ} (a : Tilt T S D x s)
    (B : Block T Ω) (E : Block D ω) (h : Function.Commute T S) :
    ‖S (T^[s + 2] x) - T^[s + 2] x‖ ^ 2 ≤ (8 * stepBound s) * ‖x‖ ^ 2 := by
  obtain ⟨M, ha⟩ := a
  refine remove_cost (a := fun k => ‖(filtered T S s)^[k] x‖ ^ 2) (M := max M (‖x‖ ^ 2))
    (mul_pos (by norm_num) (stepBound_pos s)) (fun _ => sq_nonneg _) (cs B h x s) ?_
  filter_upwards [ha] with k hk
  rw [← norm_identity B h x s k]
  apply grid_sharp E B s k _ _ 0 0
  · intro j
    obtain ⟨u, v, hh, hy⟩ := hk j
    exact ⟨u, v, le_max_of_le_left hh, hy⟩
  · intro i
    obtain ⟨u, v, hh, hy⟩ := vertical B S x s k i
    exact ⟨u, v, le_max_of_le_right hh, hy⟩

theorem Tilt.repair_sharp {x : H} {s : ℕ} {d : ℝ} (a : Tilt T S D x s)
    (B : Block T Ω) (E : Block D ω) (h : Function.Commute T S)
    (hx : d * ‖x‖ ^ 2 ≤ ‖S x - x‖ ^ 2) :
    ‖x - (x - T^[s + 2] x)‖ ^ 2 ≤ (1 - (d - 8 * stepBound s) / 4) * ‖x‖ ^ 2 := by
  have hc := pow_le_pow_left₀ (norm_nonneg _) (B.iter_contract (S x + x) (s + 2)) 2
  have he : T^[s + 2] (S x + x) = S (T^[s + 2] x) + T^[s + 2] x := by
    rw [← h.iterate_left _ x]
    simp only [← pow_apply_eq_iterate, map_add]
  rw [he, norm_add_sq_real, norm_add_sq_real, S.norm_map, S.norm_map] at hc
  have hf := a.filtered_le_sharp B E h
  rw [norm_sub_sq_real, S.norm_map] at hf hx
  rw [sub_sub_cancel]
  linarith only [hf, hx, hc]

theorem Tilt.repair_s3 {x : H} (a : Tilt T S D x 3)
    (B : Block T Ω) (E : Block D ω) (h : Function.Commute T S)
    (hx : 2 * ‖x‖ ^ 2 ≤ ‖S x - x‖ ^ 2) :
    ‖x - (x - T^[5] x)‖ ^ 2 ≤ (91 / 128 : ℝ) * ‖x‖ ^ 2 := by
  have hr := a.repair_sharp B E h hx
  have hval : (1 - (2 - 8 * stepBound 3) / 4 : ℝ) = 91 / 128 := by
    unfold stepBound; norm_num
  simpa only [hval] using hr

end Gromov.Quantum.Cone
