module

public import MassGap.Lattice.Slab.Moments

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

def Contracts (S : DiscreteOSSystem) (n : ℕ) (q : ℝ) : Prop :=
  ∀ x : OSHilbert S, ⟪x,osVac S⟫ = 0 → moment S x n ≤ q * ‖x‖^2

def Comparison (S D : DiscreteOSSystem) (n m : ℕ) (e ρ η : ℝ) : Prop :=
  ∀ v : OSHilbert D, ⟪v,osVac D⟫ = 0 →
    ∃ (x : OSHilbert S) (u w : OSHilbert D),
      ⟪x,osVac S⟫ = 0 ∧ v = u + w ∧ ⟪u,w⟫ = 0 ∧ ‖x‖^2 = ‖u‖^2 ∧
      moment D u m ≤ moment S x n + e * ‖u‖^2 ∧
      moment D w m ≤ ρ * ‖w‖^2 ∧
      ⟪(osTransfer D)^[m] u,w⟫ ≤ η * ‖u‖ * ‖w‖

lemma iter_add (S : DiscreteOSSystem) (n : ℕ) (x y : OSHilbert S) :
    (osTransfer S)^[n] (x+y) = (osTransfer S)^[n] x + (osTransfer S)^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

lemma iter_scale (S : DiscreteOSSystem) (n : ℕ) (c : ℝ) (x : OSHilbert S) :
    (osTransfer S)^[n] (c • x) = c • (osTransfer S)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_smul]

lemma mixed (S : DiscreteOSSystem) (n : ℕ) (u w : OSHilbert S) :
    moment S (u+w) n = moment S u n + moment S w n + 2 * ⟪(osTransfer S)^[n] u,w⟫ := by
  unfold moment
  rw [iter_add,inner_add_left,inner_add_right,inner_add_right,
    ← move S u w, real_inner_comm _ w]
  ring

lemma square_price {a d t s : ℝ} (hs : 0 < s) :
    2 * (t*a*d) ≤ t^2/s * a^2 + s * d^2 := by
  apply le_of_mul_le_mul_left _ hs
  rw [mul_add, ← mul_assoc s (_ / _), mul_div_cancel₀ _ hs.ne']
  linarith only [sq_nonneg (t*a-s*d)]

theorem refine_bound {S D : DiscreteOSSystem} {n m : ℕ} {e ρ η q s : ℝ}
    (coarse : Contracts S n q)
    (test : Comparison S D n m e ρ η) (he : 0 ≤ e)
    (hs : 0 < s) (hρ : ρ + s ≤ q) :
    Contracts D m (q + (e + η^2/s)) := by
  intro v hv
  obtain ⟨x,u,w,hx,rfl,huw,hn,hu,hw,hc⟩ := test v hv
  have hold := coarse x hx
  rw [hn] at hold
  rw [mixed, norm_add_sq_real, huw]
  have hslack : 0 ≤ e + η^2/s := by positivity
  linarith only [hold,hu,hw,hc,square_price (t := η) (a := ‖u‖) (d := ‖w‖) hs,
    mul_le_mul_of_nonneg_right hρ (sq_nonneg ‖w‖),
    mul_nonneg hslack (sq_nonneg ‖w‖)]

theorem block_root {S : DiscreteOSSystem} {n : ℕ} {r : ℝ}
    (hn : 0 < n) (hr : 0 < r) (hb : Contracts S n (r^n)) :
    Contracts S 1 r := by
  intro v hv
  by_contra! h
  have hnz : v ≠ 0 := by
    intro hz
    simp [hz,moment] at h
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hnz)
  let c := moment S v 1 / ‖v‖^2
  have hrc : r < c := (lt_div_iff₀ hp).mpr h
  have hz : moment S v 0 = ‖v‖^2 := real_inner_self_eq_norm_sq _
  have low := moment_lower S (hr.trans hrc) (show 0 < moment S v 0 by rwa [hz])
    (show c * moment S v 0 ≤ moment S v 1 by rw [hz]; exact (div_mul_cancel₀ _ hp.ne').le) n
  rw [hz] at low
  exact (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hrc hr.le hn.ne') hp).not_ge
    (low.trans (hb v hv))

theorem iterate_bound {D : ℕ → DiscreteOSSystem} {n : ℕ → ℕ}
    {e ρ η s : ℕ → ℝ} {q : ℝ} (seed : Contracts (D 0) (n 0) q)
    (test : ∀ i, Comparison (D i) (D (i+1)) (n i) (n (i+1)) (e i) (ρ i) (η i))
    (he : ∀ i, 0 ≤ e i) (hs : ∀ i, 0 < s i) (hρ : ∀ i, ρ i + s i ≤ q) (j : ℕ) :
    Contracts (D j) (n j) (q + ∑ i ∈ Finset.range j, (e i + (η i)^2 / s i)) := by
  induction j with
  | zero => simpa using seed
  | succ j ih =>
    rw [Finset.sum_range_succ,← add_assoc]
    refine refine_bound ih (test j) (he j) (hs j) ((hρ j).trans (le_add_of_nonneg_right ?_))
    exact Finset.sum_nonneg fun i _ => add_nonneg (he i) (div_nonneg (sq_nonneg _) (hs i).le)

end YMMassGap.Slab
end
