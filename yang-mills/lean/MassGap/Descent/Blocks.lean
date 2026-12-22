module

public import MassGap.Descent.Filter
public import MassGap.Descent.Stencil

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace YMMassGap.Descent

def cost (N : ℕ) : ℝ := 128 * length N ^ 5

theorem cost_pos (N : ℕ) : 0 < cost N := by unfold cost length; positivity

theorem cost_reach (N j : ℕ) :
    128 * ((steps N j:ℝ)*width j)^5 ≤ cost N * 32^j := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (Nat.cast_nonneg _) (width_pos j).le) (reach N j) 5)
    (show (0:ℝ) ≤ 128 by norm_num)).trans ?_
  rw [mul_pow,← pow_mul,Nat.mul_comm j 5,pow_mul]
  unfold cost
  exact le_of_eq (by ring)

variable {A : Type*} [NormedRing A]

structure Product (N j : ℕ) (d M : ℝ) (x : A) : Prop where
  split : ∃ q b r c : A,
    ‖q‖ ≤ cost N * 32^j * d ∧ ‖b‖ ≤ d ∧
    Filtered j (steps N j) (cost N * 32^j * (4*M)) r ∧ ‖c‖ ≤ 4*M ∧
    (x = q*b + r*c ∨ x = b*q + c*r)

structure Ward (N j : ℕ) (d M : ℝ) (z : A) : Prop where
  commutator : ∃ x y : A, z = x-y ∧ Product N j d M x ∧ Product N j d M y

theorem factors (j N : ℕ) : (2:ℝ)^(steps N j) = 2^N * (32^j)^4 := by
  unfold steps
  rw [pow_add,pow_mul,← pow_mul (32:ℝ),Nat.mul_comm j 4,pow_mul (32:ℝ)]
  norm_num

theorem prod_bound {q b r c : A} {d M W t : ℝ} (ht : 0 < t)
    (hq : ‖q‖ ≤ W*d) (hb : ‖b‖ ≤ d)
    (hr : t*‖r‖ ≤ W*(4*M)) (hc : ‖c‖ ≤ 4*M) :
    ‖q‖ * ‖b‖ + ‖r‖ * ‖c‖ ≤ W*(d^2 + 16*M^2/t) := by
  have h₁ := mul_le_mul hq hb (norm_nonneg _) ((norm_nonneg _).trans hq)
  have h₂ := mul_le_mul ((le_div_iff₀ ht).mpr (by rwa [mul_comm] : ‖r‖ * t ≤ W * (4*M)))
    hc (norm_nonneg _) ((norm_nonneg _).trans ((le_div_iff₀ ht).mpr (by rwa [mul_comm])))
  exact (add_le_add h₁ h₂).trans (le_of_eq (by ring))

theorem Product.bound {N j : ℕ} {d M : ℝ} {x : A} (h : Product N j d M x) :
    ‖x‖ ≤ cost N * 32^j * (d^2 + 16*M^2 / 2^(steps N j)) := by
  obtain ⟨q,b,r,c,hq,hb,hr,hc,he⟩ := h.split
  have hh := prod_bound (by positivity) hq hb hr.bound hc
  rcases he with rfl|rfl
  · exact (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans hh)
  · rw [mul_comm ‖q‖,mul_comm ‖r‖] at hh
    exact (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans hh)

theorem Ward.bound {N j : ℕ} {d M : ℝ} {z : A} (h : Ward N j d M z) :
    ‖z‖ ≤ 2 * cost N * 32^j * (d^2 + 16*M^2 / (2^N * (32^j)^4)) := by
  obtain ⟨x,y,rfl,hx,hy⟩ := h.commutator
  have hu := (norm_sub_le x y).trans (add_le_add hx.bound hy.bound)
  rw [factors] at hu
  linarith only [hu]

end YMMassGap.Descent
