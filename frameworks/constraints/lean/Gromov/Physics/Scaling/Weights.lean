module

public import Gromov.Physics.Scaling.Spatial

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Scaling
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash

abbrev F := ℝ × Vec 3
abbrev Input := Tower 3 7 F
abbrev BG := Tower 3 7 (SMat 3 × SMat 3)

def blow (r : ℝ) (f : Vec 3 → F) (y : Vec 3) : F := (r^2)⁻¹ • f (r⁻¹ • y)

def weighted (d : ℕ) (r : ℝ) (f : Vec 3 → F) (x : Vec 3) : Input :=
  fun i => r^(d-i.val) • iteratedFDeriv ℝ i.val f x

def Same (d : ℕ) (u v : Input) : Prop := ∀ i : Fin 8, i.val ≤ d → u i = v i

theorem weighted_smooth (d : ℕ) {f : Vec 3 → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × Vec 3 => weighted d w.1.2 f w.2) := by
  apply contDiff_pi.mpr
  intro i
  exact (((contDiff_snd.comp contDiff_fst).pow _).smul
    ((hf.iteratedFDeriv_right (by simp : (∞ : ℕ∞ω) + i.val ≤ ∞)).comp contDiff_snd))

theorem weighted_agrees (d : ℕ) {r : ℝ} (hr : 0 < r)
    {f : Vec 3 → F} (hf : ContDiff ℝ ∞ f) (x : Vec 3) :
    Same d (weighted d r f x) (r^(d+2) • jet 7 (blow r f) (r • x)) := by
  intro i hi
  change r^(d-i.val) • iteratedFDeriv ℝ i.val f x =
    r^(d+2) • iteratedFDeriv ℝ i.val (fun y => (r^2)⁻¹ • f (r⁻¹ • y)) (r • x)
  have hc : ContDiff ℝ ∞ (fun y : Vec 3 => f (r⁻¹ • y)) := hf.comp (by fun_prop)
  rw [iteratedFDeriv_const_smul_apply' (hc.contDiffAt.of_le (by simp)),
    iteratedFDeriv_comp_const_smul _ (hf.of_le (by simp))]
  dsimp only
  rw [inv_smul_smul₀ hr.ne', smul_smul, smul_smul]
  congr 1
  rw [pow_add r d 2, mul_inv_cancel_right₀ (pow_ne_zero 2 hr.ne'), inv_pow, ← div_eq_mul_inv,
    eq_div_iff (pow_ne_zero i.val hr.ne'), ← pow_add, Nat.sub_add_cancel hi]

theorem same_zero {u v : Input} {d : ℕ} (h : Same d u v) :
    jetVal0 7 u = jetVal0 7 v := by
  simp only [jetVal0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rw [h ⟨0,by decide⟩ (Nat.zero_le _)]

theorem same_one {u v : Input} {d : ℕ} (h : Same d u v) (hd : 1 ≤ d) (i : Fin 3) :
    jetVal1 7 (by decide) i u = jetVal1 7 (by decide) i v := by
  simp only [jetVal1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rw [h _ hd]

theorem same_two {u v : Input} {d : ℕ} (h : Same d u v) (hd : 2 ≤ d) (i j : Fin 3) :
    jetVal2 7 (by decide) i j u = jetVal2 7 (by decide) i j v := by
  simp only [jetVal2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rw [h _ hd]

theorem same_three {u v : Input} (h : Same 3 u v) (i j k : Fin 3) :
    DiffOp3.jetVal3 7 (by decide) i j k u = DiffOp3.jetVal3 7 (by decide) i j k v := by
  simp only [DiffOp3.jetVal3, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rw [h _ le_rfl]

end Gromov.Physics.Scaling
