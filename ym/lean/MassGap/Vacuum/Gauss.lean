module

public import MassGap.Vacuum.Balance

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology YMMassGap.Bending YMMassGap.Response

namespace YMMassGap.Vacuum

variable {S : Spectrum} {E : Experiment S}

structure Geometry (E : Experiment S) where
  gradient : ℕ → ℝ → ℝ
  diagonal : ℕ → ℝ → ℝ
  incident : ℕ → ℝ → ℝ
  disjoint : ℕ → ℝ → ℝ
  positive : ∀ n, 0 < E.κ n
  diagonal_nonneg : ∀ n t, S.cut < t → 0 ≤ diagonal n t
  energy : ∀ n t, S.cut < t → (E.cutoff n).M t = E.κ n * gradient n t
  hessian : ∀ n t, S.cut < t →
    E.split.bend n t = E.κ n ^ 2 * (diagonal n t + incident n t + disjoint n t)
  star : ∀ n t, S.cut < t → gradient n t / 3 + 2 * diagonal n t / 5 ≤ incident n t
  outer : ∀ n t, S.cut < t → incident n t ≤ 6 * disjoint n t

namespace Geometry
variable (G : Geometry E) {t δ : ℝ}

def reduced (n : ℕ) (t : ℝ) :=
  8 * E.κ n / 9 * (E.cutoff n).M t +
    22/15 * E.κ n ^ 2 * G.diagonal n t + E.split.vacuum n t

theorem lower (n : ℕ) (ht : S.cut < t) : G.reduced n t ≤ E.net n t := by
  unfold reduced
  rw [G.energy n t ht]
  apply Crossing.gauss_bound (G.positive n) (G.star n t ht) (G.outer n t ht)
  rw [Experiment.net,G.hessian n t ht,G.energy n t ht]
  ring

def Test (δ : ℝ) : Prop :=
  ∃ᶠ t : ℝ in atTop, ∃ᶠ n in atTop, δ * (E.cutoff n).M t ≤ G.reduced n t

theorem survives (h : G.Test δ) : E.Survives δ := by
  intro r hr
  apply (h.and_eventually (eventually_gt_atTop S.cut)).mono
  rintro t ⟨hn,ht⟩
  apply hn.mono
  intro n hδ
  have hM := (E.cutoff n).nonneg.trans ((E.cutoff n).le_mean
    ((E.refinement.cut n).trans_lt ht))
  exact (mul_le_mul_of_nonneg_right hr.le hM).trans (hδ.trans (G.lower n ht))

def discarded (n : ℕ) (t : ℝ) :=
  E.κ n ^ 2 * (7/6 * (G.incident n t - G.gradient n t/3 - 2*G.diagonal n t/5)
    + (G.disjoint n t - G.incident n t/6))

theorem accounting (n : ℕ) (ht : S.cut < t) :
    E.net n t = G.reduced n t + G.discarded n t := by
  rw [Experiment.net,reduced,discarded,G.energy n t ht,G.hessian n t ht]
  ring

theorem obstruction (ht : S.cut < t)
    (loss : Tendsto (fun n => G.discarded n t) atTop atTop) :
    ∀ᶠ n in atTop, G.reduced n t < δ * (E.cutoff n).M t := by
  have h := (E.net_limit ht).sub ((mean_convergence E.refinement ht).const_mul δ)
  filter_upwards [h.eventually_lt_const
    (lt_add_one (second S t / S.D t - δ*S.M t)),
    loss.eventually (eventually_gt_atTop (second S t / S.D t - δ*S.M t + 1))] with n ha hb
  linarith only [G.accounting n ht,ha,hb]

end Geometry
end YMMassGap.Vacuum
