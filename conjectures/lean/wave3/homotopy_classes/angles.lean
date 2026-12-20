module
public import wave3.homotopy_classes.statement
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Convex.Contractible
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori Real Matrix
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

namespace Spin

theorem angles {c s : ℝ → ℝ} (hc : Continuous c) (hs : Continuous s)
    (hpc : Function.Periodic c (2*π)) (hps : Function.Periodic s (2*π))
    (hu : ∀ t, c t ^ 2 + s t ^ 2 = 1) :
    ∃ b : ℝ → ℝ, Continuous b ∧ (∀ t, cos (b t) = c t) ∧ (∀ t, sin (b t) = s t) ∧
      ∀ n : ℤ, ∃ m : ℤ, ∀ t, b (t+n*(2*π)) = b t + m*(2*π) := by
  let f (t : ℝ) : Circle := ⟨⟨c t,s t⟩,by
    change (⟨c t,s t⟩ : ℂ) ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right]
    rw [Complex.norm_def]
    change √(c t*c t + s t*s t) = 1
    rw [← sq,← sq,hu,Real.sqrt_one]⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  obtain ⟨e,he⟩ := Circle.exp_surjective (f 0)
  obtain ⟨b,⟨_,hb⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨f,hf⟩ 0 e he
  have eq (t : ℝ) : Circle.exp (b t) = f t := congrFun hb t
  refine ⟨b,b.continuous,fun t => ?_,fun t => ?_,fun n => ?_⟩
  · have h := congrArg (fun z : Circle => (z:ℂ).re) (eq t)
    simpa [f,Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin] using h
  · have h := congrArg (fun z : Circle => (z:ℂ).im) (eq t)
    simpa [f,Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin] using h
  · have hp (t : ℝ) : Circle.exp (b (t+n*(2*π))) = Circle.exp (b t) := by
      rw [eq,eq]
      apply Subtype.ext
      change (⟨c _,s _⟩ : ℂ) = ⟨c t,s t⟩
      rw [hpc.int_mul n t,hps.int_mul n t]
    obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp (hp 0)
    refine ⟨m,?_⟩
    have H : (fun t => b (t+n*(2*π))) = fun t => b t + m*(2*π) := by
      apply Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) _ 0 hm
      funext t
      exact (hp t).trans ((Circle.periodic_exp.int_mul m) (b t)).symm
    exact fun t => congrFun H t
end Spin
end Wave3.Classes
