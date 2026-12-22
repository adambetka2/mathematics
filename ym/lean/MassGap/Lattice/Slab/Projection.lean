module

public import MassGap.Lattice.Slab.SplitResult
public import MassGap.Lattice.Slab.Later

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

open Excitation

variable {S D : DiscreteOSSystem} {n m : ℕ} {r ρ : ℝ}

lemma scaled_moment (S : DiscreteOSSystem) (v : OSHilbert S) (n : ℕ) (t : ℝ) :
    moment S (t • v) n = t^2 * moment S v n := by
  rw [moment,iter_scale,real_inner_smul_left,real_inner_smul_right,moment]
  ring

lemma leakage {Y : OSHilbert D} (hY : ‖Y‖ = 1) (hm : moment D Y m = r)
    (hu : moment D Y (2*m) ≤ ρ * r) :
    ‖(osTransfer D)^[m] Y - r • Y‖ ≤ Real.sqrt (r*(ρ-r)) := by
  rw [moment_double] at hu
  rw [moment] at hm
  refine (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt ?_)
  rw [norm_sub_sq_real,norm_smul,hY,Real.norm_eq_abs,mul_one,sq_abs,
    real_inner_smul_right,real_inner_comm Y _,hm]
  linarith only [hu]

theorem line_comparison {X : OSHilbert S} {Y : OSHilbert D}
    (hx : ⟪X,osVac S⟫ = 0) (hy : ⟪Y,osVac D⟫ = 0) (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1)
    (hn : moment S X n = r) (hm : moment D Y m = r)
    (hf : ∀ v : OSHilbert D, ⟪v,osVac D⟫ = 0 → ⟪Y,v⟫ = 0 → moment D v m ≤ ρ * ‖v‖^2)
    (hu : moment D Y (2*m) ≤ ρ * r) :
    Comparison S D n m 0 ρ (Real.sqrt (r*(ρ-r))) := by
  intro v hv
  let t := ⟪v,Y⟫
  let w := v - t • Y
  have hw : ⟪Y,w⟫ = 0 := by
    unfold w t
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      hY,one_pow,mul_one,real_inner_comm,sub_self]
  have hw' : ⟪w,osVac D⟫ = 0 := by
    rw [show w = v - t • Y from rfl,inner_sub_left,real_inner_smul_left,hv,hy,mul_zero,sub_zero]
  refine ⟨t • X,t • Y,w,?_,(add_sub_cancel _ _).symm,?_,?_,?_,hf _ hw' hw,?_⟩
  · rw [real_inner_smul_left,hx,mul_zero]
  · rw [real_inner_smul_left,hw,mul_zero]
  · rw [norm_smul,norm_smul,hX,hY]
  · rw [scaled_moment,scaled_moment,hn,hm,zero_mul,add_zero]
  · let z := (osTransfer D)^[m] Y - r • Y
    have hz : ⟪z,w⟫ = ⟪(osTransfer D)^[m] Y,w⟫ := by
      unfold z
      rw [inner_sub_left,real_inner_smul_left,hw,mul_zero,sub_zero]
    rw [iter_scale,real_inner_smul_left,← hz,norm_smul,hY,mul_one,Real.norm_eq_abs]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,mul_comm (Real.sqrt _),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (leakage hY hm hu) (norm_nonneg _))) (abs_nonneg _)

variable {b d : ℝ}

def unitP (hb : Window b) : OSHilbert (wilson4DInfiniteOS b hb) :=
  ‖plaqExcitedVec b hb‖⁻¹ • plaqExcitedVec b hb

lemma unitP_properties (hb : Window b) :
    ⟪unitP hb,osVac (wilson4DInfiniteOS b hb)⟫ = 0 ∧ ‖unitP hb‖ = 1 ∧
    ∀ k, moment _ (unitP hb) k = signal b k := by
  have hp := wilson4D_plaq_os_norm_pos hb
  unfold unitP
  refine ⟨?_,?_,fun k => ?_⟩
  · rw [real_inner_smul_left,plaqExcitedVec_orth_vac hb,mul_zero]
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  · rw [scaled_moment, signal, covariance_eq hb k, variance_eq hb, inv_pow, div_eq_mul_inv, mul_comm]

theorem wilson_comparison (hb : Window b) (hd : Window d)
    (he : signal d (2*n) = signal b n) :
    Comparison (wilson4DInfiniteOS b hb) (wilson4DInfiniteOS d hd) n (2*n)
      0 ((18*d)^(2*n)) (Real.sqrt (signal b n * ((18*d)^(2*n) - signal b n))) := by
  obtain ⟨hx,hX,hu⟩ := unitP_properties hb
  obtain ⟨hy,hY,hv⟩ := unitP_properties hd
  refine line_comparison hx hy hX hY (hu n) ((hv _).trans he)
    (fun v h _ => upper_of_norm _ _ (wilson_norm hd _ h)) ?_
  rw [hv,← he]
  exact (doubling hd _).2

end YMMassGap.Slab
end
