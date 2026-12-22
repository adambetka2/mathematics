module

public import Gromov.Quantum.Transfer
public import MassGap.Feedback.Bridge

@[expose] public section
noncomputable section
set_option autoImplicit false
open Gromov.Quantum.Transfer
open scoped RealInnerProductSpace
namespace YMMassGap.Response

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : H →L[ℝ] H} {Ω : H}

def loss (T : H →L[ℝ] H) (x u : H) :=
  ‖x‖^2 - 4*⟪T x,u⟫ + 2*‖u‖^2 + 2*‖T u‖^2

def normal (T : H →L[ℝ] H) (x u : H) : Prop := u + T (T u) = T x

theorem remainder (B : Block T Ω) {x u : H} (hu : normal T x u) (v : H) :
    loss T x v = loss T x u + 2*‖v-u‖^2 + 2*‖T (v-u)‖^2 := by
  have he (z : H) : ⟪T x,z⟫ = ⟪z,u⟫ + ⟪T z,T u⟫ := by
    rw [← show u + T (T u) = T x from hu,inner_add_left,B.symm,
      real_inner_comm z u,real_inner_comm (T z) (T u)]
  unfold loss
  rw [map_sub,norm_sub_sq_real,norm_sub_sq_real,he,he,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  ring

theorem unique (B : Block T Ω) {x u v : H} (hu : normal T x u) (hv : normal T x v) :
    u = v := by
  have hh : ‖u-v‖^2 ≤ 0 := by
    linarith only [remainder B hu v,remainder B hv u,sq_nonneg ‖v-u‖,
      sq_nonneg ‖T (u-v)‖,sq_nonneg ‖T (v-u)‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))))

theorem centered (B : Block T Ω) {x u : H} (hx : ⟪x,Ω⟫ = 0) (hu : normal T x u) :
    ⟪u,Ω⟫ = 0 := by
  have h := congrArg (fun z => ⟪z,Ω⟫) (show u + T (T u) = T x from hu)
  simp only [inner_add_left,B.symm,B.fixed,hx] at h
  linarith

variable [CompleteSpace H]

theorem solve (B : Block T Ω) :
    ∃ R : H →L[ℝ] H, ∀ x, R x + T (T (R x)) = x := by
  let A : H →L[ℝ] H := (1/2:ℝ) • (1 - T.comp T)
  have hc : ‖A‖ ≤ 1/2 := by
    refine A.opNorm_le_bound (by norm_num) fun x => ?_
    change ‖(1/2:ℝ) • (x-T (T x))‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sub_sq_real,← B.symm,real_inner_self_eq_norm_sq]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (B.contract (T x)) 2,sq_nonneg ‖T x‖]
  have hi : IsUnit (1 - A) := IsUnit.one_sub_of_norm_lt_one (hc.trans_lt (by norm_num))
  let G := Ring.inverse (1 - A)
  refine ⟨(1/2:ℝ) • G,fun x => ?_⟩
  have he : G x - (1/2:ℝ) • (G x - T (T (G x))) = x := by
    change ((1 - A) * G) x = _
    rw [Ring.mul_inverse_cancel _ hi]
    rfl
  change (1/2:ℝ) • G x + T (T ((1/2:ℝ) • G x)) = x
  rw [map_smul,map_smul]
  rw [smul_sub] at he
  have ht : G x = (1/2:ℝ) • G x + (1/2:ℝ) • G x := by
    rw [← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  exact (show (1/2:ℝ) • G x + (1/2:ℝ) • T (T (G x)) =
    G x - ((1/2:ℝ) • G x - (1/2:ℝ) • T (T (G x))) by
      conv_rhs => lhs; rw [ht]
      abel).trans he

theorem realization (B : Block T Ω) :
    ∃ Q U : H →L[ℝ] H, ∀ x, normal T x (U x) ∧
      Q x + T (T (Q x)) = x - T (T x) ∧
      loss T x (U x) = ⟪x,Q x⟫ ∧
      ∀ v, loss T x v = ⟪x,Q x⟫ + 2*‖v-U x‖^2 + 2*‖T (v-U x)‖^2 := by
  obtain ⟨R,hr⟩ := solve B
  let U := T.comp R
  let Q : H →L[ℝ] H := 1 - (2:ℝ) • (T.comp U)
  refine ⟨Q,U,fun x => ?_⟩
  have hn : normal T x (U x) := by
    have hm := congrArg T (hr x)
    rw [map_add] at hm
    exact hm
  have he : U x + T (T (U x)) = T x := hn
  have hh : Q x = x - (2:ℝ) • T (U x) := rfl
  have hq : Q x + T (T (Q x)) = x - T (T x) := by
    have hf := congrArg T he
    rw [map_add] at hf
    rw [hh,map_sub,map_smul,map_sub,map_smul,← hf,two_smul,two_smul]
    abel
  have hv : loss T x (U x) = ⟪x,Q x⟫ := by
    have hf := congrArg (fun z => ⟪z,U x⟫) he
    rw [inner_add_left,B.symm,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hf
    rw [loss,hh,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,← B.symm]
    linarith only [hf]
  exact ⟨hn,hq,hv,fun v => (remainder B hn v).trans (by rw [hv])⟩

end YMMassGap.Response
