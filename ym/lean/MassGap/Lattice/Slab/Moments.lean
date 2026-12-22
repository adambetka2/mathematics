module

public import MassGap.Lattice.Slab.Decay

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

variable (S : DiscreteOSSystem)

def moment (v : OSHilbert S) (n : ℕ) : ℝ := ⟪v, (osTransfer S)^[n] v⟫

lemma move (x y : OSHilbert S) (n : ℕ) :
    ⟪(osTransfer S)^[n] x, y⟫ = ⟪x, (osTransfer S)^[n] y⟫ := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', osTransfer_symm, ih, Function.iterate_succ_apply]

lemma diagonal (x : OSHilbert S) (n k : ℕ) :
    moment S x (n + (k + n)) = moment S ((osTransfer S)^[n] x) k := by
  unfold moment
  rw [move, Function.iterate_add_apply, Function.iterate_add_apply]

lemma moment_double (x : OSHilbert S) (n : ℕ) :
    moment S x (2*n) = ‖(osTransfer S)^[n] x‖^2 := by
  rw [show 2*n = n + (0+n) by omega, diagonal]
  exact real_inner_self_eq_norm_sq _

lemma moment_nonneg (x : OSHilbert S) (k : ℕ) : 0 ≤ moment S x k := by
  rcases Nat.even_or_odd k with ⟨n,hn⟩ | ⟨n,hn⟩
  · rw [show k = 2*n by omega, moment_double]; positivity
  · rw [show k = n + (1+n) by omega, diagonal]
    exact osTransfer_nonneg _ _

theorem moment_cs (x : OSHilbert S) (k n : ℕ) :
    (moment S x (k+n))^2 ≤ moment S x k * moment S x (n+(k+n)) := by
  rw [diagonal]
  unfold moment
  rw [Function.iterate_add_apply]
  refine psdBilin_cauchy_schwarz (fun u v : OSHilbert S => ⟪u,(osTransfer S)^[k] v⟫)
    (fun _ _ _ => inner_add_left _ _ _) (fun _ _ _ => real_inner_smul_left _ _ _)
    (fun u v => ?_) (fun u => moment_nonneg S u k) x ((osTransfer S)^[n] x)
  rw [← move, real_inner_comm]

lemma iter_vacuum_orth {x : OSHilbert S} (hx : ⟪x,osVac S⟫ = 0) (k : ℕ) :
    ⟪(osTransfer S)^[k] x, osVac S⟫ = 0 := by
  rw [move, Function.iterate_fixed (osTransfer_vac S), hx]

theorem moment_lower {x : OSHilbert S} {c : ℝ} (hc : 0 < c)
    (h0 : 0 < moment S x 0) (h1 : c * moment S x 0 ≤ moment S x 1) (n : ℕ) :
    c^n * moment S x 0 ≤ moment S x n := by
  have step (k : ℕ) : 0 < moment S x k ∧ c * moment S x k ≤ moment S x (k+1) := by
    induction k with
    | zero => exact ⟨h0,h1⟩
    | succ k ih =>
      have hp := (mul_pos hc ih.1).trans_le ih.2
      have hh := moment_cs S x k 1
      rw [show 1+(k+1) = k+1+1 by omega] at hh
      refine ⟨hp,le_of_mul_le_mul_left ?_ ih.1⟩
      linarith only [hh, mul_le_mul_of_nonneg_right ih.2 hp.le]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hc.le).trans (step n).2

theorem wilson_norm {b : ℝ} (hb : 0 < b ∧ b < 1 / 72) (n : ℕ)
    {x : OSHilbert (wilson4DInfiniteOS b hb)}
    (hx : ⟪x,osVac (wilson4DInfiniteOS b hb)⟫ = 0) :
    ‖(osTransfer (wilson4DInfiniteOS b hb))^[n] x‖ ≤ (18*b)^n * ‖x‖ := by
  have h := hasTransferGap_iter_norm (wilson_gap hb).1 n hx
  rwa [neg_neg, mul_comm (Real.log _), Real.exp_natCast_mul,
    Real.exp_log (mul_pos (by norm_num) hb.1)] at h

theorem upper_of_norm {q : ℝ} (n : ℕ) {x : OSHilbert S}
    (h : ‖(osTransfer S)^[n] x‖ ≤ q * ‖x‖) :
    moment S x n ≤ q * ‖x‖^2 := by
  unfold moment
  calc
    _ ≤ ‖x‖ * ‖(osTransfer S)^[n] x‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ ‖x‖ * (q * ‖x‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by ring

theorem moment_twice {x : OSHilbert S} (n : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (h : ‖(osTransfer S)^[n] ((osTransfer S)^[n] x)‖ ≤ q * ‖(osTransfer S)^[n] x‖) :
    moment S x (2*n) ≤ q * moment S x n := by
  by_cases hp : 0 < moment S x (2*n)
  · have hc := moment_cs S x n n
    rw [diagonal, ← two_mul] at hc
    have hu := upper_of_norm S n h
    rw [← moment_double] at hu
    apply le_of_mul_le_mul_right _ hp
    linarith only [hc, mul_le_mul_of_nonneg_left hu (moment_nonneg S x n)]
  · exact (le_of_not_gt hp).trans (mul_nonneg hq (moment_nonneg S x n))

theorem no_survival {C : ContinuousOSSystem} {β a : ℕ → ℝ}
    (hb : ∀ i, 0 < β i ∧ β i < 1 / 72)
    (h : Survival.Scaling C (fun i => wilson4DInfiniteOS (β i) (hb i)) a) :
    ¬ Survival.Survives C := by
  intro hs
  obtain ⟨K,hK,he⟩ := Survival.bounded_rate (m := fun i => -Real.log (18 * β i))
    h (fun i => (wilson_gap (hb i)).1) hs
  have hl : Tendsto (fun i => K * a i) atTop (𝓝 0) := by
    simpa using h.zero.const_mul K
  obtain ⟨i,hi,hlow⟩ := (he.and (hl.eventually (gt_mem_nhds (show (0:ℝ) < 3/4 by norm_num)))).exists
  have hp := (hb i).1
  have ht := (hb i).2
  have hu := Real.log_le_sub_one_of_pos (show 0 < 18 * β i by linarith)
  linarith

end YMMassGap.Slab
end
