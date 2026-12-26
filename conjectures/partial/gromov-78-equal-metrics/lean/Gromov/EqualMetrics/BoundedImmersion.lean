module

public import Gromov.EqualMetrics.ImmersiveFold

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set Gromov.Targets
open scoped Manifold ContDiff
variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]
variable {T : Type} [Fintype T]


namespace Fine

def bounded (x : ℝ) := 1 / (1 + Real.exp x)

lemma bounded_deriv (x : ℝ) :
    HasDerivAt bounded (-Real.exp x / (1 + Real.exp x)^2) x := by
  have h := (hasDerivAt_const x (1:ℝ)).div ((Real.hasDerivAt_exp x).const_add 1)
    (show (1:ℝ) + Real.exp x ≠ 0 by positivity)
  simpa only [zero_mul,one_mul,zero_sub] using! h

lemma bounded_smooth : ContDiff ℝ ∞ bounded :=
  (contDiff_const (c := (1:ℝ))).div (contDiff_const.add Real.contDiff_exp) fun x =>
    (show (1:ℝ) + Real.exp x ≠ 0 by positivity)

lemma bounded_rank {d : ℕ} {f : R n → R d} {x : R n}
    (hf : DifferentiableAt ℝ f x) (hi : Function.Injective (fderiv ℝ f x)) :
    Function.Injective (fderiv ℝ (fun x i => bounded (f x i)) x) := by
  let g (i : Fin d) (y : R n) := f y i
  have hg (i : Fin d) : DifferentiableAt ℝ (g i) x := (differentiableAt_pi.mp hf) i
  have h (i : Fin d) := (bounded_deriv (g i x)).comp_hasFDerivAt x (hg i).hasFDerivAt
  have he := (hasFDerivAt_pi.mpr h).fderiv
  intro u v huv
  change fderiv ℝ (fun x i => (bounded ∘ g i) x) _ u = fderiv ℝ (fun x i => (bounded ∘ g i) x) _ v at huv
  rw [he] at huv
  apply hi
  funext i
  have hp := congrFun huv i
  change (-Real.exp (g i x) / (1 + Real.exp (g i x))^2) * (fderiv ℝ (g i) x u) =
    (-Real.exp (g i x) / (1 + Real.exp (g i x))^2) * (fderiv ℝ (g i) x v) at hp
  have hn : -Real.exp (g i x) / (1 + Real.exp (g i x))^2 ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (Real.exp_pos _).ne') (by positivity)
  have heq := mul_left_cancel₀ hn hp
  unfold g at heq
  rw [fderiv_apply hf] at heq
  exact heq

lemma bounded_background [Nonempty M] (hn : 0 < n) :
    ∃ (d : ℕ) (τ : M → R d), Immersion n τ ∧ ∀ x, ‖τ x‖ ≤ 1 := by
  obtain ⟨d,f,hf,hi⟩ := background (M := M) hn
  refine ⟨d,fun x i => bounded (f x i),⟨?_,?_⟩,?_⟩
  · intro c
    exact contDiffOn_pi.mpr fun i => bounded_smooth.comp_contDiffOn (contDiffOn_pi.mp (hf c) i)
  · intro c x hx
    refine bounded_rank ?_ (hi c x hx)
    exact ((hf c).contDiffAt (c.val.open_target.mem_nhds hx)).differentiableAt (by simp)
  · intro x
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    change ‖1 / (1 + Real.exp (f x i))‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (Real.exp_pos _).le)

end Fine

end Gromov.EqualMetrics.Folding
end
