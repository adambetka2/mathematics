module

public import gromov.quantum.gtg.evolution.balance

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Topology
open Finset Set Real
namespace Gromov.Quantum.GTG.Evolution

namespace Slab
variable {X : Type*} [Fintype X] [Nonempty X] {K : X → X → ℝ} {α : ℝ}

def push (K : X → X → ℝ) (f : X → ℝ) (x : X) := ∑ y, K x y * f y

private theorem lower (lo : ∀ x y, α ≤ K x y) (hi : ∀ x y, K x y ≤ 1)
    (ha : 0 ≤ α) (h f : X → ℝ) (hp : ∀ y, 0 < h y)
    (a : ℝ) (le : ∀ y, a*h y ≤ f y) (x : X) :
    ((1-α)*a + α*((∑ y, f y)/(∑ y, h y))) * push K h x ≤ push K f x := by
  let H := ∑ y, h y
  let F := ∑ y, f y
  have hH : 0 < H := sum_pos (fun y _ => hp y) univ_nonempty
  have he : a*H ≤ F := by
    unfold H F
    rw [mul_sum]
    exact sum_le_sum fun y _ => le y
  have hh : push K h x ≤ H :=
    sum_le_sum fun y _ => mul_le_of_le_one_left (hp y).le (hi x y)
  have hmix : α*(F-a*H) ≤ push K f x - a*push K h x := by
    unfold F H push
    rw [mul_sum, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun y _ => ?_
    exact (mul_le_mul_of_nonneg_right (lo x y) (sub_nonneg.mpr (le y))).trans_eq (by ring)
  have ht := mul_le_mul_of_nonneg_left hh
    (mul_nonneg ha (sub_nonneg.mpr ((le_div_iff₀ hH).mpr he)))
  have eq : α*(F/H-a)*H = α*(F-a*H) := by
    rw [mul_assoc,sub_mul,div_mul_cancel₀ _ hH.ne']
  rw [eq] at ht
  change ((1-α)*a + α*(F/H))*push K h x ≤ _
  linarith only [hmix,ht]

/-- Propagate a common interval for normalized readings. The boundary weight
is evolved together with the observable. No stationary law is required. -/
theorem weighted_squeeze {B : X → X → ℝ} (d : X → ℝ) (hd : ∀ x, 0 < d x)
    (factor : ∀ x y, K x y = d x * (B x y * d y))
     (lo : ∀ x y, α ≤ B x y) (hi : ∀ x y, B x y ≤ 1)
    (ha : 0 < α) (h f : X → ℝ) (hp : ∀ y, 0 < h y)
    {a b : ℝ} (init : ∀ y, a*h y ≤ f y ∧ f y ≤ b*h y) (n : ℕ) :
    (∀ y, 0 < (push K)^[n] h y) ∧
    ∃ l r : ℝ, r-l = (1-α)^n * (b-a) ∧
      ∀ y, l * (push K)^[n] h y ≤ (push K)^[n] f y ∧
        (push K)^[n] f y ≤ r * (push K)^[n] h y := by
  induction n with
  | zero => exact ⟨hp,a,b,by simp,init⟩
  | succ n ih =>
    obtain ⟨ph,l,r,he,hr⟩ := ih
    let H := (push K)^[n] h
    let F := (push K)^[n] f
    let U := fun z => d z * H z
    let V := fun z => d z * F z
    let μ := (∑ y, V y)/(∑ y, U y)
    have pu (z : X) : 0 < U z := mul_pos (hd z) (ph z)
    have prod (A : X → ℝ) (x : X) :
        push K A x = d x * push B (fun z => d z * A z) x := by
      unfold push
      rw [mul_sum]
      exact sum_congr rfl fun z _ => by rw [factor]; ring
    simp only [Function.iterate_succ_apply']
    refine ⟨?_,(1-α)*l+α*μ,(1-α)*r+α*μ,?_,?_⟩
    · intro y
      rw [prod]
      exact mul_pos (hd y) (sum_pos (fun z _ =>
        mul_pos (ha.trans_le (lo y z)) (pu z)) univ_nonempty)
    · rw [pow_succ', mul_assoc, ← he]
      ring
    intro x
    have hu := lower lo hi ha.le U (fun y => -V y) pu (-r) (fun y => by
      rw [neg_mul, neg_le_neg_iff]
      unfold U V
      rw [mul_left_comm r]
      exact mul_le_mul_of_nonneg_left (hr y).2 (hd y).le) x
    have neg : push B (fun y => -V y) x = -push B V x := by
      simp only [push,mul_neg,sum_neg_distrib]
    rw [neg,sum_neg_distrib,neg_div] at hu
    change _ * push K H x ≤ push K F x ∧ push K F x ≤ _ * push K H x
    rw [prod H,prod F]
    constructor
    · rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (hd x).le
      exact lower lo hi ha.le U V pu l (fun y => by
        unfold U V
        rw [mul_left_comm l]
        exact mul_le_mul_of_nonneg_left (hr y).1 (hd y).le) x
    · rw [mul_left_comm ((1-α)*r+α*μ)]
      apply mul_le_mul_of_nonneg_left _ (hd x).le
      change push B V x ≤ ((1-α)*r+α*μ)*push B U x
      unfold μ
      linarith only [hu]

theorem squeeze (lo : ∀ x y, α ≤ K x y) (hi : ∀ x y, K x y ≤ 1)
    (ha : 0 < α) (h f : X → ℝ) (hp : ∀ y, 0 < h y)
    {a b : ℝ} (init : ∀ y, a*h y ≤ f y ∧ f y ≤ b*h y) (n : ℕ) :
    (∀ y, 0 < (push K)^[n] h y) ∧
    ∃ l r : ℝ, r-l = (1-α)^n * (b-a) ∧
      ∀ y, l * (push K)^[n] h y ≤ (push K)^[n] f y ∧
        (push K)^[n] f y ≤ r * (push K)^[n] h y := by
  exact weighted_squeeze (fun _ => 1) (fun _ => one_pos) (fun _ _ => by ring)
    lo hi ha h f hp init n

end Slab

end Gromov.Quantum.GTG.Evolution
