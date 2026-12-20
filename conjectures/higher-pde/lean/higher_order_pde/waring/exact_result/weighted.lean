module

public import higher_order_pde.waring.exact_result.isotropic

@[expose] public section

/-! The three moments needed to detect a rank-two block at each degree. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Exact.Lower
open Finset Filter Topology
open scoped ContDiff
open Gromov.Targets

variable {n p q : ℕ}

/-- The constant term can absorb coordinates which do not see the input. -/
def LineIdentity (p : ℕ) (w u c : R q) (K : ℝ) : Prop :=
  ∀ b t : ℝ, (∑ i, w i * (c i + t * u i + b) ^ p) = t + K

variable {w u c : R q} {K : ℝ}

theorem LineIdentity.shift (h : LineIdentity p w u c K) (m : ℕ) (hm : m ≤ p) (b t : ℝ) :
    (∑ i, w i * (c i + t * u i + b) ^ m) = if m = p then t + K else 0 := by
  induction hm using Nat.decreasingInduction generalizing b with
  | self => simp [h b t]
  | of_succ k hk ih =>
    have hh (i : Fin q) : HasDerivAt (fun s : ℝ => w i * (c i + t * u i + s) ^ (k+1))
        (((k:ℝ)+1) * (w i * (c i + t * u i + b) ^ k)) b := by
      convert (((hasDerivAt_id' b).const_add (c i + t * u i)).pow (k+1)).const_mul (w i) using 1
      simp
      ring
    have he := HasDerivAt.fun_sum (u := univ) (fun i _ => hh i)
    have hz : (fun s : ℝ => ∑ i, w i * (c i + t * u i + s) ^ (k+1)) =
        fun _ => if k+1 = p then t+K else 0 := funext ih
    rw [hz] at he
    have hu := he.unique (hasDerivAt_const _ _)
    rw [← mul_sum] at hu
    rw [ite_eq_right hk.ne]
    exact (mul_eq_zero.mp hu).resolve_left (by positivity)

theorem LineIdentity.zero (h : LineIdentity p w u c K) (k : ℕ) (hk : k < p) :
    ∑ i, w i * c i ^ k = 0 := by
  simpa [hk.ne] using h.shift k hk.le 0 0

theorem LineIdentity.first (h : LineIdentity p w u c K) (k : ℕ) (hk : k < p) (t : ℝ) :
    (∑ i, w i * u i * (c i + t * u i) ^ k) = if k+1 = p then (↑p : ℝ)⁻¹ else 0 := by
  have hh (i : Fin q) : HasDerivAt (fun s : ℝ => w i * (c i + s * u i) ^ (k+1))
      (((k:ℝ)+1) * (w i * u i * (c i + t * u i) ^ k)) t := by
    convert ((((hasDerivAt_id' t).mul_const (u i)).const_add (c i)).pow (k+1)).const_mul
      (w i) using 1
    simp
    ring
  have he := HasDerivAt.fun_sum (u := univ) (fun i _ => hh i)
  have hz : (fun s : ℝ => ∑ i, w i * (c i + s * u i) ^ (k+1)) =
      fun s => if k+1 = p then s+K else 0 := by
    funext s
    simpa using h.shift (k+1) hk 0 s
  rw [hz,← mul_sum] at he
  split
  · rename_i hkp
    simp only [hkp, ite_true] at he
    have hu := he.unique ((hasDerivAt_id' t).add_const K)
    rw [← hkp, Nat.cast_add, Nat.cast_one]
    apply mul_left_cancel₀ (show (k : ℝ)+1 ≠ 0 by positivity)
    rw [hu,mul_inv_cancel₀ (by positivity)]
  · rename_i hkp
    simp only [ite_eq_right hkp] at he
    exact (mul_eq_zero.mp (he.unique (hasDerivAt_const _ _))).resolve_left (by positivity)

theorem LineIdentity.one (h : LineIdentity p w u c K) (k : ℕ) (hk : k < p) :
    (∑ i, w i * u i * c i ^ k) = if k+1 = p then (↑p : ℝ)⁻¹ else 0 := by
  simpa using h.first k hk 0

theorem LineIdentity.two (h : LineIdentity p w u c K) (k : ℕ) (hk : k+1 < p) :
    ∑ i, w i * u i ^ 2 * c i ^ k = 0 := by
  have hh (i : Fin q) : HasDerivAt (fun s : ℝ => w i * u i * (c i + s * u i) ^ (k+1))
      (((k:ℝ)+1) * (w i * u i ^ 2 * c i ^ k)) 0 := by
    convert ((((hasDerivAt_id' (0 : ℝ)).mul_const (u i)).const_add (c i)).pow (k+1)).const_mul
      (w i * u i) using 1
    simp
    ring
  have he := HasDerivAt.fun_sum (u := univ) (fun i _ => hh i)
  have hz : (fun s : ℝ => ∑ i, w i * u i * (c i + s * u i) ^ (k+1)) =
      fun _ => if k+1+1 = p then (↑p : ℝ)⁻¹ else 0 := funext (h.first _ hk)
  rw [hz,← mul_sum] at he
  exact (mul_eq_zero.mp (he.unique (hasDerivAt_const _ _))).resolve_left (by positivity)

end HigherOrderPDE.Waring.Exact.Lower
