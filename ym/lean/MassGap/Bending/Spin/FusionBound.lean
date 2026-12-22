module

public import MassGap.Bending.Spin.Weight

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
namespace YMMassGap.Bending.YM.Spin

variable {E J X : Type*} [Fintype E] [Fintype J] [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem charge (a x : ℕ) {δ : ℝ} (hd : δ = 0 ∨ a = 0 ∨ a = 1) :
    ∑ i ∈ range (a+1), (|drift a x i| * factor δ i)*(dim x i/mass a x) ≤
    (1-δ)*(price a*price (a+(x:ℝ))/3) := by
  simp_rw [← mul_div_assoc, mul_comm (_ * factor _ _) (dim _ _)]
  rcases hd with h|h|h
  · subst δ
    simpa [factor] using weighted a x
  · subst a
    simp [dim,drift,cas,mass,price]
  · subst a
    simpa only [Nat.cast_one,← mul_div_assoc] using (tip x δ).le

omit [Fintype E] in
theorem edge (L : Law E J) (e : E) {δ : ℝ} (hd : δ = 0 ∨ L.a e = 0 ∨ L.a e = 1)
    (hu : δ ≤ 1/2) (z : J → X)
    (hz : ∀ j, ‖z j‖ ≤ factor δ ((L.left e).tag j)*L.w j) :
    ‖∑ j, L.symbol e j • z j‖ ≤
      (1-δ)*(price (L.a e)*price (L.a e+(L.x e:ℝ))/3) := by
  let c := fun j => |L.symbol e j| * factor δ ((L.left e).tag j)
  have hc : ∀ j, 0 ≤ c j := by
    intro j
    refine mul_nonneg (abs_nonneg _) ?_
    unfold factor
    split <;> linarith
  have bound {p : J → ℝ} (s : Split J (L.a e) (L.x e) p) (h : ∀ j, (L.left e).tag j = s.tag j) :
      ∑ j, c j*p j ≤ (1-δ)*(price (L.a e)*price (L.a e+(L.x e:ℝ))/3) := by
    simp only [c,Law.symbol,h]
    rw [expectation s (fun i => |drift (L.a e) (L.x e) i| * factor δ i)]
    exact charge _ _ hd
  have hh : ∑ j, 2*‖L.symbol e j • z j‖ ≤ ∑ j, (c j*L.p j + c j*L.q j) := by
    refine sum_le_sum fun j _ => ?_
    rw [norm_smul,Real.norm_eq_abs]
    have h₀ := mul_le_mul_of_nonneg_left (hz j) (abs_nonneg (L.symbol e j))
    have h₁ := mul_le_mul_of_nonneg_left (L.means j) (hc j)
    unfold c at *
    linarith only [h₀,h₁]
  rw [← mul_sum,sum_add_distrib] at hh
  exact (norm_sum_le _ _).trans (by linarith only [hh,bound (L.left e) (fun _ => rfl),
                                      bound (L.right e) (L.agree e)])

theorem weighted_pair (L : Law E J) {δ : ℝ} (hu : δ ≤ 1/2)
    (hd : ∀ e, δ = 0 ∨ L.a e = 0 ∨ L.a e = 1)
    (z : J → X) (hz : ∀ e j, ‖z j‖ ≤ factor δ ((L.left e).tag j)*L.w j) :
    ‖∑ j, (∑ e, L.symbol e j) • z j‖ ≤
    ∑ e, (1-δ)*(price (L.a e)*price (L.a e+(L.x e:ℝ))/3) := by
  simp_rw [sum_smul]
  rw [sum_comm]
  exact (norm_sum_le _ _).trans (sum_le_sum fun e _ => edge L e (hd e) hu z (hz e))

structure Ledger (out : X) (s t δ : ℝ) where
  E : Type
  I : Type
  J : Type
  D : Type
  [links : Fintype E]
  [first : Fintype I]
  [second : Fintype J]
  [channels : Fintype D]
  l : I → ℝ
  r : J → ℝ
  lp : ∀ i, 0 ≤ l i
  rp : ∀ j, 0 ≤ r j
  u : I → E → ℝ
  v : J → E → ℝ
  vp : ∀ j e, 0 ≤ v j e
  perLink : ∀ e, ∑ i, l i*u i e ≤ s
  total : ∑ j, ∑ e, r j*v j e ≤ t
  law : I → J → Law E D
  spins : ∀ i j e, price ((law i j).a e)*price ((law i j).a e+((law i j).x e:ℝ)) ≤ u i e*v j e
  tips : ∀ i j e, δ = 0 ∨ (law i j).a e = 0 ∨ (law i j).a e = 1
  terms : I → J → D → X
  paid : ∀ i j e d, ‖terms i j d‖ ≤ factor δ (((law i j).left e).tag d)*(law i j).w d
  value : out = ∑ j, ∑ i, (l i*r j) •
    (∑ d, (∑ e, (law i j).symbol e d) • terms i j d)

attribute [instance] Ledger.links Ledger.first Ledger.second Ledger.channels

variable {out : X} {s t δ : ℝ}

theorem atom (W : Ledger out s t δ) (hu : δ ≤ 1/2) (i : W.I) (j : W.J) :
    ‖(W.l i*W.r j) • (∑ d, (∑ e, (W.law i j).symbol e d) • W.terms i j d)‖ ≤
      ∑ e, (1-δ)/3*(W.l i*W.u i e)*(W.r j*W.v j e) := by
  have hp := mul_nonneg (W.lp i) (W.rp j)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_left
    (weighted_pair (W.law i j) hu (W.tips i j) _ (W.paid i j)) hp).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  have h := mul_le_mul_of_nonneg_left (W.spins i j e)
    (mul_nonneg hp (show 0 ≤ 1-δ by linarith))
  linarith only [h]

theorem assemble (W : Ledger out s t δ) (hs : 0 ≤ s) (hu : δ ≤ 1/2) :
    ‖out‖ ≤ (1-δ)/3*s*t := by
  have hp : 0 ≤ (1-δ)/3 := by linarith
  have h : ‖out‖ ≤ ∑ j, ∑ i, ∑ e, (1-δ)/3*(W.l i*W.u i e)*(W.r j*W.v j e) := by
    conv_lhs => rw [W.value]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => atom W hu i j)
  refine h.trans ((le_trans ?_ (mul_le_mul_of_nonneg_left W.total (mul_nonneg hp hs))))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (W.perLink e) hp)
    (mul_nonneg (W.rp j) (W.vp j e))

def ByFusion (z : X) (s t δ : ℝ) :=
  ∃ a : ℕ → X, Tendsto a atTop (𝓝 z) ∧ ∀ n, Nonempty (Ledger (a n) s t δ)

theorem limiting {z : X} (h : ByFusion z s t δ) (hs : 0 ≤ s) (hu : δ ≤ 1/2) :
    ‖z‖ ≤ (1-δ)/3*s*t := by
  obtain ⟨a,ha,hh⟩ := h
  exact le_of_tendsto ha.norm (Eventually.of_forall fun n => assemble (hh n).some hs hu)

end YMMassGap.Bending.YM.Spin
