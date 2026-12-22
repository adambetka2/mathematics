module

public import Gromov.Physics.Sobolev.Sup

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Sobolev
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation
open scoped NNReal ENNReal Topology
open Gromov.Physics.Dilation (insert)

structure Controlled (w : E → ℝ) (C : ℝ) : Prop where
  pos : ∀ x, 0 ≤ w x
  mem : MemLp w 2 μB
  bound : lpNorm w 2 μB ≤ C

theorem Controlled.add {u v : E → ℝ} {a b : ℝ} (h : Controlled u a) (g : Controlled v b) :
    Controlled (u+v) (a+b) :=
  ⟨fun x => add_nonneg (h.pos x) (g.pos x), h.mem.add g.mem,
   (lpNorm_add_le h.mem (by norm_num)).trans (add_le_add h.bound g.bound)⟩

def scaled (a : ℝ) (f : E → ℝ) : E → ℝ := a⁻¹ • f

theorem scale (f : E → ℝ) (hf : ∀ x, 0 ≤ f x) (hc : Continuous f) (hm : MemLp f 2 volume)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : lpNorm f 2 volume ≤ b*a) :
    Controlled (scaled a f) b ∧ ∀ x, f x = scaled a f x * a := by
  have hh : lpNorm f 2 μB ≤ b*a := by
    rw [← toReal_eLpNorm] at hu ⊢
    exact (ENNReal.toReal_mono hm.eLpNorm_ne_top
      (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans hu
  constructor
  · refine ⟨fun x => mul_nonneg (inv_nonneg.mpr ha) (hf x),
      (hm.mono_measure Measure.restrict_le_self).const_smul _,?_⟩
    rw [scaled,lpNorm_const_smul,coe_nnNorm,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ha)]
    rcases ha.eq_or_lt with h|h
    · simpa [← h] using hb
    · exact (inv_mul_le_iff₀ h).mpr (hh.trans_eq (mul_comm _ _))
  · intro x
    rcases ha.eq_or_lt with h|h
    · rw [← h,mul_zero] at hu
      have he := Measure.eq_of_ae_eq
        ((lpNorm_eq_zero hm (by norm_num)).mp (le_antisymm hu lpNorm_nonneg)) hc continuous_const
      simp [he,scaled]
    · change f x = a⁻¹ * f x * a
      field_simp

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem square_four (f : CcInfB V) :
    lpNorm (fun x => ‖f.1 x‖^2) 2 volume = (lpNorm f.1 4 volume)^2 := by
  have he := eLpNorm_norm_rpow (μ := volume) (p := 2) f.1
    (CcInfB.contDiff f).continuous.aestronglyMeasurable (show (0:ℝ) < 2 by norm_num)
  norm_num [show (2:ℝ≥0∞) * 2 = 4 by norm_num] at he
  rw [← toReal_eLpNorm,he,ENNReal.toReal_pow,toReal_eLpNorm]

def w1 (f : CcInfB V) (a : ℝ) := scaled a (fun x => ‖f.1 x‖)
def w2 (f : CcInfB V) (a : ℝ) := scaled (a^2) (fun x => ‖f.1 x‖^2)

theorem weight1 (f : CcInfB V) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : lpNorm f.1 2 volume ≤ b*a) :
    Controlled (w1 f a) b ∧ ∀ x, ‖f.1 x‖ = w1 f a x * a :=
  scale _ (fun x => norm_nonneg _) (CcInfB.contDiff f).continuous.norm
    (CcInfB.memLp_R3 f).norm ha hb (by rw [lpNorm_norm (CcInfB.memLp_R3 f).aestronglyMeasurable]; exact hu)

theorem weight2 (f : CcInfB V) {a b : ℝ}
    (hu : lpNorm f.1 4 volume ≤ b*a) :
    Controlled (w2 f a) (b^2) ∧ ∀ x, ‖f.1 x‖^2 = w2 f a x * a^2 := by
  have h := (CcInfB.contDiff f).continuous.norm.pow 2
  have hc : HasCompactSupport (fun x => ‖f.1 x‖ ^ 2) :=
    (CcInfB.hasCompactSupport f).comp_left (g := fun z => ‖z‖^2) (by simp)
  apply scale _ (fun x => sq_nonneg _) h (h.memLp_of_hasCompactSupport hc) (sq_nonneg _) (sq_nonneg _)
  rw [square_four,← mul_pow]
  exact pow_le_pow_left₀ lpNorm_nonneg hu 2

end Gromov.Physics.Sobolev
