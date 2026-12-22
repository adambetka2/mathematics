module

public import MassGap.SelfRotor.Charge

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace YMMassGap.SelfRotor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def shift (y z : H) := y - (1/3:ℝ) • z

def pair (y z v w : H) := ⟪shift y z, shift v w⟫ - ⟪z,w⟫/9

theorem expand (y z v w : H) :
    pair y z v w = ⟪y,v⟫ - (⟪y,w⟫+⟪z,v⟫)/3 := by
  simp only [pair,shift,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  ring

theorem energy (y z v w : H) (mag : ℝ) (ward : ⟪y,w⟫+⟪z,v⟫ = 3*mag) :
    ⟪y,v⟫ - mag = pair y z v w := by
  rw [expand,ward]
  ring

structure Leg (y u z : H) (M δ : ℝ) : Prop where
  size : ‖y‖ ≤ M
  field : ‖z‖ ≤ M
  tail : ‖y-u‖ ≤ δ*M

variable {y u z v r w : H} {M δ : ℝ}

theorem shift_bound (h : Leg y u z M δ) : ‖shift y z‖ ≤ 2*M := by
  have ht := norm_sub_le y ((1/3:ℝ) • z)
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3)] at ht
  unfold shift
  linarith only [h.size,h.field,ht,norm_nonneg y]

theorem shift_tail (h : Leg y u z M δ) : ‖shift y z - shift u z‖ ≤ δ*M := by
  rw [shift,shift,sub_sub_sub_cancel_right]
  exact h.tail

theorem approximate (h : Leg y u z M δ) (hδ : δ ≤ 1) :
    ‖shift u z‖ ≤ 3*M := by
  have hm := (norm_nonneg y).trans h.size
  have ht := norm_sub_norm_le (shift u z) (shift y z)
  rw [norm_sub_rev] at ht
  linarith only [ht,shift_tail h,shift_bound h,mul_le_mul_of_nonneg_right hδ hm]

theorem pair_error (h : Leg y u z M δ) (k : Leg v r w M δ) (hδ : δ ≤ 1) :
    |pair y z v w - pair u z r w| ≤ 5*M^2*δ := by
  have hm := (norm_nonneg y).trans h.size
  have ht := (norm_nonneg _).trans h.tail
  have h₁ := (abs_real_inner_le_norm (shift y z - shift u z) (shift v w)).trans
    (mul_le_mul (shift_tail h) (shift_bound k) (norm_nonneg _) ht)
  have h₂ := (abs_real_inner_le_norm (shift u z) (shift v w - shift r w)).trans
    (mul_le_mul (approximate h hδ) (shift_tail k) (norm_nonneg _) (by positivity))
  rw [show pair y z v w - pair u z r w =
    ⟪shift y z - shift u z, shift v w⟫ + ⟪shift u z, shift v w - shift r w⟫ by
      rw [pair,pair,inner_sub_left,inner_sub_right]; ring]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem pair_bound (h : Leg y u z M δ) (k : Leg v r w M δ) :
    |pair y z v w| ≤ 5*M^2 := by
  have hm := (norm_nonneg y).trans h.size
  have h₁ := (abs_real_inner_le_norm (shift y z) (shift v w)).trans
    (mul_le_mul (shift_bound h) (shift_bound k) (norm_nonneg _) (by positivity))
  have h₂ := (abs_real_inner_le_norm z w).trans
    (mul_le_mul h.field k.field (norm_nonneg _) hm)
  rw [pair]
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<9)]
  nlinarith only [h₁,h₂,sq_nonneg M]

def insert (σ : ℝ) (y z v w : H) := ⟪y,w⟫ + σ*⟪z,v⟫

theorem insert_error (h : Leg y u z M δ) (k : Leg v r w M δ)
    {σ : ℝ} (hs : |σ| ≤ 1) :
    |insert σ y z v w - insert σ u z r w| ≤ 2*M^2*δ := by
  have hm := (norm_nonneg y).trans h.size
  have ht := (norm_nonneg _).trans h.tail
  have h₁ := (abs_real_inner_le_norm (y-u) w).trans
    (mul_le_mul h.tail k.field (norm_nonneg _) ht)
  have h₂ := (abs_real_inner_le_norm z (v-r)).trans
    (mul_le_mul h.field k.tail (norm_nonneg _) hm)
  rw [show insert σ y z v w - insert σ u z r w =
    ⟪y-u,w⟫ + σ*⟪z,v-r⟫ by
      rw [insert,insert,inner_sub_left,inner_sub_right]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add h₁ (mul_le_mul hs h₂ (abs_nonneg _) zero_le_one)).trans_eq (by ring)

theorem continuity {L A : Type*} [Fintype L] [Fintype A]
    (T : L → ℝ) (P : A → ℝ) (c : L → A → ℝ) (l : L → ℝ) (a : A → ℝ)
    (link : ∀ i, T i = -∑ j, c i j) (face : ∀ j, P j = ∑ i, c i j) :
    (∑ i, l i*T i) + (∑ j, a j*P j) = ∑ i, ∑ j, (a j-l i)*c i j := by
  simp only [link,face,mul_neg,Finset.mul_sum,sub_mul,Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun j i => a j*c i j)]
  ring

theorem penalty {s E g : ℝ} :
    exp (g*s)*exp (-(E+g)*s) = exp (-E*s) := by
  rw [← Real.exp_add]
  congr 1
  ring

end YMMassGap.SelfRotor
