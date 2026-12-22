module

public import Gromov.Quantum.GaussianBridge
public import Gromov.Quantum.LocalSweep.Poincare

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Gromov.Quantum.Transfer
namespace Gromov.Quantum.LocalSweep

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {Q : W →L[ℝ] W} {Ω : W}

theorem iter_pos (B : Block Q Ω) (x : W) (N : ℕ) : 0 ≤ ⟪x,Q^[N] x⟫ := by
  induction N using Nat.twoStepInduction generalizing x with
  | zero => simp
  | one => exact B.pos x
  | more n ih _ =>
    rw [Function.iterate_succ_apply', ← B.symm, Function.iterate_succ_apply]
    exact ih (Q x)

def loss (Q : W →L[ℝ] W) (N : ℕ) (x : W) : ℝ := ‖x‖^2 - ⟪x,Q^[N] x⟫

theorem loss_nonneg (B : Block Q Ω) (x : W) (N : ℕ) : 0 ≤ loss Q N x := by
  have hh := (le_abs_self _).trans (abs_real_inner_le_norm x (Q^[N] x))
  exact sub_nonneg.mpr (hh.trans ((mul_le_mul_of_nonneg_left (B.iter_contract x N)
    (norm_nonneg _)).trans_eq (sq _).symm))

theorem iter_eq (Q : W →L[ℝ] W) (x : W) (j : ℕ) : Q^[j] x = (Q^j) x := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ']; rfl

theorem rounds (B : Block Q Ω) (x : W) (N : ℕ) :
    loss Q N x ≤ (N:ℝ) * loss Q 1 x := by
  have hd (j : ℕ) : ⟪x,Q^[j] x⟫ - ⟪x,Q^[j+1] x⟫ ≤ loss Q 1 x := by
    induction j with
    | zero => simp [loss]
    | succ j ih =>
      have hh := iter_pos B (x-Q x) j
      have hm : Q^[j] (x-Q x) = Q^[j] x - Q^[j] (Q x) := by
        simp only [iter_eq, map_sub]
      rw [hm, inner_sub_left, inner_sub_right, inner_sub_right, B.symm, B.symm,
        ← Function.iterate_succ_apply, ← Function.iterate_succ_apply' Q j x,
        ← Function.iterate_succ_apply' Q (j+1) x] at hh
      linarith only [hh, ih]
  induction N with
  | zero => simp [loss]
  | succ N ih =>
    rw [Nat.cast_succ]
    have h := hd N
    unfold loss at *
    linarith only [h, ih]

theorem compare (B : Block Q Ω) (L V : W) (N : ℕ) {a : ℝ} (ha : 0 < a) :
    a * loss Q N L ≤ (1+a) * (a * ‖L-V‖^2 + loss Q N V) := by
  have hh := loss_nonneg B (a • (L-V) - V) N
  have hp := mul_nonneg (show 0 ≤ a * (1+a) by positivity) (iter_pos B (L-V) N)
  simp only [loss, iter_eq, map_smul, map_sub, norm_sub_sq_real, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq] at hh hp ⊢
  linarith only [hh, hp]

theorem reflected {L u v : W} {b w : ℝ}
    (hu : ‖u‖^2 ≤ b) (hv : ‖v‖^2 ≤ b) (hc : ⟪u,v⟫ = w)
    (hl : ⟪L,u⟫ = b) (hr : ⟪L,v⟫ = b) :
    ‖L - (2:ℝ)⁻¹ • (u+v)‖^2 + (b-w)/2 ≤ ‖L‖^2 - b := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real,
    real_inner_smul_right, inner_add_right, hl, hr, hc]
  linarith only [hu,hv]

theorem two_sided (B : Block Q Ω) (N : ℕ) {L u v : W} {b w a : ℝ}
    (ha : 0 < a) (hu : ‖u‖^2 ≤ b) (hv : ‖v‖^2 ≤ b) (hc : ⟪u,v⟫ = w)
    (hl : ⟪L,u⟫ = b) (hr : ⟪L,v⟫ = b)
    (he : (N:ℝ) * loss Q 1 ((2:ℝ)⁻¹ • (u+v)) ≤ a * ((b-w)/2)) :
    loss Q N L ≤ (1+a) * (‖L‖^2-b) := by
  have hh := (rounds B _ N).trans he
  have hx := reflected hu hv hc hl hr
  apply le_of_mul_le_mul_left _ ha
  have h := compare B L ((2:ℝ)⁻¹ • (u+v)) N ha
  linarith only [h, mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+a by positivity),
    mul_le_mul_of_nonneg_left hx (show 0 ≤ a * (1+a) by positivity)]

end Gromov.Quantum.LocalSweep

namespace Gromov.Quantum.LocalSweep
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem local_correction {L V Z : W} {b w price : ℝ} (hb : ⟪L,V⟫ = b)
    (hv : ‖V‖^2 + (b-w)/2 ≤ b) (hp : 0 ≤ price) (hw : w ≤ b)
    (hc : ⟪Z,V⟫^2 ≤ price * ((b-w)/2)) :
    b ≤ ‖L-Z‖^2 + price := by
  have h := sq_nonneg ‖(L-Z)-V‖
  rw [norm_sub_sq_real, inner_sub_left, hb] at h
  have ht : 2*⟪Z,V⟫ ≤ price + (b-w)/2 := by
    apply le_of_sq_le_sq _ (add_nonneg hp (div_nonneg (sub_nonneg.mpr hw) (by norm_num)))
    linarith only [hc, sq_nonneg (price-(b-w)/2)]
  linarith only [h,hv,ht]

end Gromov.Quantum.LocalSweep
