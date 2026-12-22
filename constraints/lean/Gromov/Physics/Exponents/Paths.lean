module

public import Gromov.Physics.Exponents.Dichotomy

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Exponents
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Frames
open Projected Projected.Bridge Projected.Transfer Projected.Channels
open CostLaw

def path (j : Fin 3) (s : ℝ) : ℝ := ![0,1,s] j

theorem path_bound (j : Fin 3) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) : |path j s| ≤ 1 := by
  fin_cases j <;> simp [path,abs_of_pos hs,hs']

def power (j : Fin 3) (i : Fin 10) : ℕ :=
  if j = 0 then (if MomentTable.power i = 0 then 8 else 10)
  else if j = 1 then 8 else 8+MomentTable.power i

theorem scales (j : Fin 3) (i : Fin 10) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    s^(power j i) ≤ denom i s (path j s) ∧ denom i s (path j s) ≤ 2*s^(power j i) := by
  have hp : MomentTable.power i = 0 ∨ MomentTable.power i = 1 ∨ MomentTable.power i = 2 := by
    unfold MomentTable.power; split_ifs <;> simp
  have h₁ : s^10 ≤ s^8 := pow_le_pow_of_le_one hs.le hs' (by decide)
  have h₂ : s^10 ≤ s^9 := pow_le_pow_of_le_one hs.le hs' (by decide)
  have h₃ : 0 ≤ s^10 := by positivity
  rcases hp with h|h|h <;> fin_cases j <;>
    norm_num [power,h,CostLaw.denom,path,abs_of_pos hs] <;> constructor <;> linarith

open Polynomial in
def poly (f : Y) (d : ℕ) (j : Fin 3) (i : Fin 10) : Polynomial ℝ :=
  Polynomial.X ^ d * ∑ l : Fin 82, if (addr l).mode = i then
    C (data f l) * (![0,1,Polynomial.X] j)^(addr l).parameter.val *
      Polynomial.X ^ (addr l).radius.val else 0

open Polynomial in
theorem evaluate (f : Y) (d : ℕ) (j : Fin 3) (i : Fin 10) {s : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) :
    |(poly f d j i).eval s| =
      s^d * |Q (path j s) (s^2) f i| * denom i s (path j s) := by
  have hv : Polynomial.eval s (![0,1,Polynomial.X] j : Polynomial ℝ) = path j s := by
    fin_cases j <;> simp [path]
  have hw : (poly f d j i).eval s = s^d * Dipole.polynomial (data f) i s (path j s) := by
    rw [poly,eval_mul,eval_pow,eval_X,eval_finsetSum,Dipole.polynomial,MomentTable.evaluation]
    congr 1
    apply sum_congr rfl
    intro l _
    split <;> simp [hv]
  have he : Dipole.polynomial (data f) i s (path j s) =
      denom i s (path j s) * Q (path j s) (s^2) f i :=
    (matches_all s).at hs le_rfl (path_bound j hs hs') f i
  rw [hw,he,abs_mul,abs_pow,abs_of_pos hs,abs_mul,abs_of_pos (denom_pos i hs _)]
  ring

def Lower (f : Y) (d : ℕ) (j : Fin 3) : Prop :=
  ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ s : ℝ, 0 < s → s ≤ δ →
    ∀ x, L (path j s) (s^2) x = f → c ≤ s^d * ‖x‖

theorem component (f : Y) (d : ℕ) (j : Fin 3) (i : Fin 10) :
    (∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ ∀ s : ℝ, 0 < s → s ≤ δ →
      s^d * |Q (path j s) (s^2) f i| ≤ M) ∨ Lower f (d+1) j := by
  rcases dichotomy (poly f (d+1) j i) (power j i) with
    ⟨M,η,hm,hη,hh⟩|⟨c,η,hc,hη,hh⟩
  · left
    refine ⟨M,min η 1,hm,by positivity,fun s hs hs' => ?_⟩
    have hu := hs'.trans (min_le_right _ _)
    have h := hh s hs (hs'.trans (min_le_left _ _))
    rw [evaluate f _ j i hs hu, pow_succ, pow_succ] at h
    have hd := (scales j i hs hu).1
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < s^(power j i)*s)).mp
    calc
      _ = s^d*s*|Q (path j s) (s^2) f i| * s^(power j i) := by ring
      _ ≤ s^d*s*|Q (path j s) (s^2) f i| * denom i s (path j s) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ _ := h
  · right
    obtain ⟨C,δ,hC,hδ,hδ',H⟩ := right_inverse
    have hC' : 0 < C := by linarith
    refine ⟨c/(4*C),min (min η 1) (Real.sqrt δ),by positivity,by positivity,fun s hs hs' x hx => ?_⟩
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := (show (s ≤ η ∧ s ≤ 1) ∧ s ≤ Real.sqrt δ by
      simpa only [le_min_iff] using hs')
    obtain ⟨R,hR⟩ := H _ _ (path_bound j hs h₂) (pow_pos hs 2) ((Real.le_sqrt hs.le hδ.le).mp h₃)
    have hl := hR.lower x
    rw [hx] at hl
    have hq : |Q (path j s) (s^2) f i| ≤ 2*C*‖x‖ := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ _).trans ((le_add_of_nonneg_left (norm_nonneg f)).trans hl)
    have hd := (scales j i hs h₂).2
    have hp := denom_pos i hs (path j s)
    rw [div_le_iff₀ (by positivity : 0 < 4*C)]
    apply (mul_le_mul_iff_left₀ (pow_pos hs (power j i))).mp
    calc
      _ ≤ _ := hh s hs h₁
      _ = _ := evaluate f _ j i hs h₂
      _ ≤ s^(d+1)*(2*C*‖x‖)*(2*s^(power j i)) := by gcongr
      _ = _ := by ring

end Gromov.Physics.Exponents
