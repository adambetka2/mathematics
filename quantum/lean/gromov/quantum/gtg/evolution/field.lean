module

public import gromov.quantum.gtg.evolution.vacuum

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Topology
open Finset Set Real
namespace Gromov.Quantum.GTG.Evolution

namespace Vacuum

def along (x : Space) (i : Fin 3) (s : ℝ) : Space :=
  fun j => x j + if j = i then s else 0

/-- Spatial eigenvalue calculated by differentiating an actual coordinate slice. -/
theorem spatial (p : Mode) (x : Space) (i : Fin 3) :
    deriv (deriv (fun s => profile p (along x i s))) 0 = -(p.k i)^2 * profile p x := by
  let θ := p.phase + ∑ j, p.k j * x j
  have he : (fun s => profile p (along x i s)) = fun s => cos (θ+p.k i*s) := by
    funext s
    simp [profile,along,θ,mul_add,sum_add_distrib,add_assoc]
  have arg (s : ℝ) : HasDerivAt (fun r => θ+p.k i*r) (p.k i) s := by
    simpa using (((hasDerivAt_id' s).const_mul (p.k i)).const_add θ)
  have first : deriv (fun s => cos (θ+p.k i*s)) =
      fun s => -sin (θ+p.k i*s)*p.k i := by
    funext s
    exact (arg s).cos.deriv
  erw [he,first,((arg 0).sin.neg.mul_const (p.k i)).deriv]
  simp only [mul_zero,add_zero,profile,θ]
  ring

/-- Euclidean Klein–Gordon equation away from the contact, in 3+1 dimensions.
The positive-time branch has the derivative jump normalization in green. -/
theorem euclidean (m : ℝ) (p : Mode) (hp : 0 < omega m p) (x : Space) (t : ℝ) :
    deriv (deriv (line m p)) t * profile p x +
      line m p t * (∑ i, deriv (deriv (fun s => profile p (along x i s))) 0)
      = m^2 * (line m p t * profile p x) := by
  have first : deriv (line m p) = fun r => -omega m p * line m p r :=
    funext fun r => (green m p hp r).1.deriv
  rw [first,(green m p hp t).2.1.deriv]
  simp only [spatial, ← sum_mul, sum_neg_distrib]
  ring

/-- A nonzero massless momentum beats any proposed uniform decay rate,
even with arbitrary fixed prefactor once time is chosen large enough. -/
theorem slow {γ A : ℝ} (hg : 0 < γ) (ha : 1 ≤ A) :
    ∃ (p : Mode) (t : ℝ), 0 < omega 0 p ∧ 0 < t ∧
      A * exp (-γ*t) * line 0 p 0 < line 0 p t := by
  let p : Mode := ⟨![γ/2,0,0],0⟩
  have hw : omega 0 p = γ/2 := by
    simp [omega,p,Fin.sum_univ_succ,Real.sqrt_sq (by positivity : 0 ≤ γ/2)]
  have hp : 0 < A := by linarith
  let t := (log A + 1)/(γ/2)
  have ht : 0 < t := div_pos (by linarith [log_nonneg ha]) (by positivity)
  have e : log A + -γ*t < -(γ/2)*t := by
    have eq : t * (γ/2) = log A+1 := div_mul_cancel₀ _ (by positivity)
    linarith
  have l := exp_lt_exp.mpr e
  rw [exp_add,exp_log hp] at l
  refine ⟨p,t,hw.symm ▸ (by positivity : 0 < γ/2),ht,?_⟩
  simp only [line,hw,mul_zero,exp_zero,← mul_div_assoc,mul_one]
  exact div_lt_div_of_pos_right l (by positivity)

end Vacuum

end Gromov.Quantum.GTG.Evolution
