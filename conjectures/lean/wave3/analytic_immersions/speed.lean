module
public import wave3.analytic_immersions.statement
@[expose] public section
noncomputable section
namespace Wave3.Warp
open Real Function Set
open scoped ContDiff
variable {m : ℕ}

lemma Speed.diff (a : Speed) : Differentiable ℝ a.f := a.smooth.differentiable (by simp)

lemma Speed.dp (a : Speed) : Periodic (deriv a.f) P := by
  intro t
  have h := (a.diff (t+P)).hasDerivAt.comp t ((hasDerivAt_id' t).add_const P)
  have e : (a.f ∘ fun x => x+P) = a.f := funext a.per
  simpa only [e,mul_one] using h.deriv.symm

def loss (f : Fin m → Speed) (t : ℝ) := ∑ i, (deriv (f i).f t)^2

lemma loss_smooth (f : Fin m → Speed) : ContDiff ℝ ω (loss f) := by
  apply ContDiff.sum
  intro i _
  have h : ContDiff ℝ (ω + 1) (f i).f := (f i).smooth
  exact (contDiff_succ_iff_deriv.mp h).2.2.pow 2

lemma loss_per (f : Fin m → Speed) : Periodic (loss f) P := by
  intro x
  exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ((f i).dp x)

lemma residual (a : Speed) (f : Fin m → Speed) :
    ∃ (N : ℕ) (g : Speed), 0 < (N:ℝ) ∧ ∀ t,
      (g.f t)^2 = (a.f t)^2 - loss f t / (N:ℝ)^2 := by
  let L t := loss f t / (a.f t)^2
  have hc : Continuous L := (loss_smooth f).continuous.div (a.smooth.continuous.pow 2)
    (fun t => (sq_pos_of_pos (a.pos t)).ne')
  have hp : Periodic L P := fun t => by unfold L; rw [a.per t,loss_per f t]
  have p : 0 < P := by unfold P; positivity
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr p.le) hc.continuousOn
  obtain ⟨N,hN⟩ := exists_nat_gt (√(L x))
  have hn := (sqrt_nonneg _).trans_lt hN
  let r (t : ℝ) := (a.f t)^2 - loss f t / (N:ℝ)^2
  have pos (t : ℝ) : 0 < r t := by
    obtain ⟨y,hy,he⟩ := hp.exists_mem_Ico₀ p t
    have H : L t < (N:ℝ)^2 := he.trans_lt ((hx (Ico_subset_Icc_self hy)).trans_lt
      ((Real.sqrt_lt' hn).mp hN))
    have z := (div_lt_iff₀ (sq_pos_of_pos (a.pos t))).mp H
    exact sub_pos.mpr ((div_lt_iff₀ (sq_pos_of_pos hn)).mpr (by rwa [mul_comm]))
  have h : ContDiff ℝ ω r := (a.smooth.pow 2).sub ((loss_smooth f).div_const _)
  have per : Periodic r P := fun t => by unfold r; rw [a.per t,loss_per f t]
  exact ⟨N,⟨fun t => √(r t),fun t => sqrt_pos.mpr (pos t),h.sqrt (fun t => (pos t).ne'),
    fun t => congrArg Real.sqrt (per t)⟩,hn,fun t => Real.sq_sqrt (pos t).le⟩
end Wave3.Warp
