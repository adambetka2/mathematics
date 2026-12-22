module

public import MassGap.Crossing.Dynamics
public import MassGap.Response
public import MassGap.Feedback

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology Gromov.Quantum.Transfer
open YMMassGap.Bending YMMassGap.Response
open scoped RealInnerProductSpace
namespace YMMassGap.Vacuum

theorem flexibility_slope {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : H} {U : ℝ → H →L[ℝ] H} (x : H) (u : ℝ → H) (S : Spectrum)
    {t : ℝ} (ht : S.cut < t) (hx : ‖x‖ = 1)
    (hs : ∀ᶠ h in 𝓝[>] (0:ℝ), Block (U h) Ω ∧ normal (U h) x (u h) ∧
      Feedback.tilted S t h = ⟪x,U h x⟫ ∧
      Feedback.tilted S t (2*h) = ⟪x,U h (U h x)⟫) :
    Tendsto (fun h => loss (U h) x (u h)/h) (𝓝[>] (0:ℝ)) (𝓝 (S.M t)) :=
  quantum_slope x u (Feedback.tilted S t)
    (by simp [Feedback.tilted,hx,(S.pos ht).ne']) (Feedback.tilted_cost S ht) hs

structure Experiment (S : Spectrum) where
  cutoff : ℕ → Spectrum
  κ : ℕ → ℝ
  refinement : Refinement cutoff S
  split : Split cutoff κ

namespace Experiment
variable {S : Spectrum} (E : Experiment S) {t δ : ℝ}

def net (n : ℕ) (t : ℝ) :=
  E.split.bend n t + E.κ n / 2 * (E.cutoff n).M t + E.split.vacuum n t

def Survives (δ : ℝ) : Prop :=
  ∀ r : ℝ, r < δ → ∃ᶠ t : ℝ in atTop, ∃ᶠ n in atTop,
    r * (E.cutoff n).M t ≤ E.net n t

theorem net_limit (ht : S.cut < t) :
    Tendsto (fun n => E.net n t) atTop (𝓝 (second S t / S.D t)) :=
  (square_convergence E.refinement ht).congr fun n =>
    E.split.balance n t ((E.refinement.cut n).trans_lt ht)

theorem price_limit (live : S.Excited) (ht : S.cut < t) :
    Tendsto (fun n => E.net n t / (E.cutoff n).M t) atTop (𝓝 (second S t / S.N t)) := by
  have hp := S.pos ht
  have hm : 0 < S.M t := div_pos (S.moment_pos live ht) hp
  have h := (E.net_limit ht).div (mean_convergence E.refinement ht) hm.ne'
  rw [Spectrum.M, div_div_div_cancel_right₀ hp.ne'] at h
  exact h

theorem survives_iff (live : S.Excited) : E.Survives δ ↔ δ ≤ S.edge := by
  have pos (t : ℝ) (ht : S.cut < t) :
      ∀ᶠ n in atTop, 0 < (E.cutoff n).M t :=
    (mean_convergence E.refinement ht).eventually_const_lt
      (div_pos (S.moment_pos live ht) (S.pos ht))
  constructor
  · intro test
    by_contra! h
    obtain ⟨r,hr,hδ⟩ := exists_between h
    obtain ⟨t,hn,ht,hu⟩ := ((test r hδ).and_eventually
      ((eventually_gt_atTop S.cut).and ((Crossing.edge_limit live).eventually_lt_const hr))).exists
    obtain ⟨n,hlo,hp,hi⟩ := (hn.and_eventually
      ((pos t ht).and ((E.price_limit live ht).eventually_lt_const hu))).exists
    exact hi.not_ge ((le_div_iff₀ hp).mpr hlo)
  · intro h r hr
    apply Eventually.frequently
    filter_upwards [eventually_gt_atTop S.cut,
      (Crossing.edge_limit live).eventually_const_lt (hr.trans_le h)] with t ht hu
    apply Eventually.frequently
    filter_upwards [pos t ht,(E.price_limit live ht).eventually_const_lt hu] with n hp hi
    exact (lt_div_iff₀ hp).mp hi |>.le

end Experiment
end YMMassGap.Vacuum
