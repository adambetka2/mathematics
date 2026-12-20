module

public import higher_order_pde.waring.exact_result
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-! Choose p+1 distinct nodes. The first p moments vanish but the
sum of simple fractions never vanishes away from the nodes. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Cone
open Finset Filter Topology
open scoped ContDiff
open Gromov.Targets
open HigherOrderPDE.Waring.Exact.Lower

variable {n p q : ℕ}

open HigherOrderPDE.Waring.Exact (node node_injective moments)

structure Knots (p : ℕ) where
  c : R (p+1)
  moments : ∀ k, k ≤ p → (∑ j, (c j)^p * (node j)^k) = if k = p then 1 else 0

def root (p : ℕ) (u : ℝ) :=
  if 0 < u then u ^ ((p:ℝ)⁻¹) else -((-u) ^ ((p:ℝ)⁻¹))

theorem root_pow (ho : Odd p) (u : ℝ) : root p u ^ p = u := by
  unfold root
  split
  · rename_i h; exact Real.rpow_inv_natCast_pow h.le ho.pos.ne'
  · rename_i h
    rw [ho.neg_pow,Real.rpow_inv_natCast_pow (neg_nonneg.mpr (le_of_not_gt h)) ho.pos.ne',neg_neg]

theorem root_smooth (p : ℕ) {u : ℝ} (hu : u ≠ 0) : ContDiffAt ℝ ∞ (root p) u := by
  rcases hu.lt_or_gt with h|h
  · have : -u ≠ 0 := neg_ne_zero.mpr hu
    have hh : ContDiffAt ℝ ∞ (fun x : ℝ => -((-x)^((p : ℝ)⁻¹))) u := by fun_prop
    apply hh.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with z hz
    exact ite_eq_right (not_lt.mpr (le_of_lt (show z < 0 from hz)))
  · have hh : ContDiffAt ℝ ∞ (fun x : ℝ => x ^ ((p:ℝ)⁻¹)) u := by fun_prop
    apply hh.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with z hz
    exact ite_eq_left hz

theorem knots (ho : Odd p) : Nonempty (Knots p) := by
  obtain ⟨a,ha⟩ := moments (p := p+1) (by have := ho.pos; omega)
  refine ⟨⟨fun i => root p (a i),fun k hk => ?_⟩⟩
  simp_rw [root_pow ho]
  exact ha k (by omega)

def gap (t : ℝ) (i : Fin (p+1)) := (p:ℝ) + 2 + Real.exp t - node i

theorem gap_pos (t : ℝ) (i : Fin (p+1)) : 0 < gap t i := by
  have hi : (i.val:ℝ) ≤ p := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  unfold gap node
  push_cast
  linarith [Real.exp_pos t]

variable (K : Knots p)

lemma Knots.cancel (t : ℝ) (k l : ℕ) (h : k+l < p) :
    ∑ i, K.c i ^ p * (node i)^k * (gap t i)^l = 0 := by
  induction l generalizing k with
  | zero =>
    simp only [pow_zero,mul_one]
    rw [K.moments _ (by omega),ite_eq_right (by omega)]
  | succ l ih =>
    let z := (p:ℝ) + 2 + Real.exp t
    calc
      _ = z * (∑ i, K.c i ^ p * (node i)^k * gap t i ^ l) -
          ∑ i, K.c i ^ p * (node i)^(k+1) * gap t i ^ l := by
        rw [mul_sum,← sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        rw [pow_succ,pow_succ]
        unfold gap z
        ring
      _ = 0 := by rw [ih k (by omega),ih (k+1) (by omega),mul_zero,sub_zero]

def Knots.rate (t : ℝ) := ∑ i, K.c i ^ p / gap t i

theorem Knots.rate_ne (t : ℝ) : K.rate t ≠ 0 := by
  intro h
  let a := fun i => K.c i ^ p / gap t i
  have hh (k : ℕ) (hk : k ≤ p) : ∑ i, a i * (node i)^k = 0 := by
    induction k with
    | zero => simpa [a,Knots.rate] using h
    | succ k ih =>
      let z := (p:ℝ) + 2 + Real.exp t
      calc
        _ = z * (∑ i, a i * node i ^ k) - ∑ i, K.c i ^ p * node i ^ k := by
          rw [mul_sum,← sum_sub_distrib]
          apply sum_congr rfl
          intro i _
          have := (gap_pos t i).ne'
          rw [pow_succ]
          unfold a
          field_simp
          unfold gap z
          ring
        _ = 0 := by
          rw [ih (by omega),K.moments k (by omega),ite_eq_right (by omega),mul_zero,sub_zero]
  have haz : a = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    node_injective (fun i => hh i.val (Nat.le_of_lt_succ i.isLt))
  have hz (i : Fin (p+1)) : K.c i ^ p = 0 :=
    (div_eq_zero_iff.mp (show K.c i ^ p / gap t i = 0 from congrFun haz i)).resolve_right
      (gap_pos t i).ne'
  have hu := K.moments p le_rfl
  simp [hz] at hu

end HigherOrderPDE.Waring.Cone
